/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue

/-!
# General facts of real analysis

Facts used by the paper's proofs that the pinned Mathlib does not state in the form needed.
They concern real functions only and nothing of the model.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

/-- **RES-38**, part 1 (used in the proofs of `lem:od_statics`, of `prop:od_vs_oo`, in
step `step:prop:od_vs_oo:crossing`, and of `lem:no_entry`). If `f` is
continuous on `[s,t]` with `f(s) < 0 ≤ f(t)`, there is a first zero `t₀ ∈ (s,t]`: `f(t₀) = 0`,
`f < 0` on `[s,t₀)`, and every derivative of `f` at `t₀` (within `[s,t]`) is nonnegative. -/
theorem exists_first_zero {f : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hf : ContinuousOn f (Icc s t))
    (hs : f s < 0) (ht : 0 ≤ f t) :
    ∃ t₀ ∈ Ioc s t, f t₀ = 0 ∧ (∀ u ∈ Ico s t₀, f u < 0) ∧
      ∀ d, HasDerivWithinAt f d (Icc s t) t₀ → 0 ≤ d := by
  -- `t₀` is the least element of the closed set `Z` where `f ≥ 0`
  set Z := Icc s t ∩ f ⁻¹' Ici 0
  have hZb : BddBelow Z := ⟨s, fun u hu => hu.1.1⟩
  have hmem : sInf Z ∈ Z := (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨t, ⟨hst.le, le_rfl⟩, ht⟩ hZb
  set t₀ := sInf Z
  have hsub : Ico s t₀ ⊆ Icc s t := fun u hu => ⟨hu.1, hu.2.le.trans hmem.1.2⟩
  have hlow : ∀ u ∈ Ico s t₀, f u < 0 := fun u hu => by
    by_contra h
    exact absurd (csInf_le hZb ⟨hsub hu, not_lt.1 h⟩) (not_le.2 hu.2)
  have hst₀ : s < t₀ := by
    refine lt_of_le_of_ne hmem.1.1 fun h => ?_
    have : 0 ≤ f s := by rw [h]; exact hmem.2
    exact absurd this (not_le.2 hs)
  -- `f(t₀) ≤ 0` as the limit of negative values from the left
  have hle : f t₀ ≤ 0 :=
    ContinuousWithinAt.closure_le (g := fun _ => (0 : ℝ))
      (by rw [closure_Ico hst₀.ne]; exact ⟨hst₀.le, le_rfl⟩)
      ((hf t₀ hmem.1).mono hsub) continuousWithinAt_const fun u hu => (hlow u hu).le
  have h0 : f t₀ = 0 := le_antisymm hle hmem.2
  refine ⟨t₀, ⟨hst₀, hmem.1.2⟩, h0, hlow, fun d hd => ?_⟩
  -- the difference quotients from the left are positive
  have hd' := (hasDerivWithinAt_iff_tendsto_slope' fun h : t₀ ∈ Ico s t₀ => lt_irrefl _ h.2).1
    (hd.mono hsub)
  have : (𝓝[Ico s t₀] t₀).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hst₀]; infer_instance
  refine ge_of_tendsto hd' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
  rw [slope_def_field, h0]
  exact div_nonneg_of_nonpos (by linarith [hlow u hu]) (by linarith [hu.2])

/-- **RES-38**, part 2. If `f` is continuous on `[s,t]` with `f(s) ≥ 0 > f(t)`, there is a last
zero `t₁ ∈ [s,t)`: `f(t₁) = 0`, `f < 0` on `(t₁,t]`, and every derivative of `f` at `t₁`
(within `[s,t]`) is nonpositive. -/
theorem exists_last_zero {f : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hf : ContinuousOn f (Icc s t))
    (hs : 0 ≤ f s) (ht : f t < 0) :
    ∃ t₁ ∈ Ico s t, f t₁ = 0 ∧ (∀ u ∈ Ioc t₁ t, f u < 0) ∧
      ∀ d, HasDerivWithinAt f d (Icc s t) t₁ → d ≤ 0 := by
  -- `t₁` is the largest element of the closed set `Z` where `f ≥ 0`
  set Z := Icc s t ∩ f ⁻¹' Ici 0
  have hZb : BddAbove Z := ⟨t, fun u hu => hu.1.2⟩
  have hmem : sSup Z ∈ Z := (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
    ⟨s, ⟨le_rfl, hst.le⟩, hs⟩ hZb
  set t₁ := sSup Z
  have hsub : Ioc t₁ t ⊆ Icc s t := fun u hu => ⟨hmem.1.1.trans hu.1.le, hu.2⟩
  have hhigh : ∀ u ∈ Ioc t₁ t, f u < 0 := fun u hu => by
    by_contra h
    exact absurd (le_csSup hZb ⟨hsub hu, not_lt.1 h⟩) (not_le.2 hu.1)
  have ht₁ : t₁ < t := by
    refine lt_of_le_of_ne hmem.1.2 fun h => ?_
    have : 0 ≤ f t := by rw [← h]; exact hmem.2
    exact absurd this (not_le.2 ht)
  -- `f(t₁) ≤ 0` as the limit of negative values from the right
  have hle : f t₁ ≤ 0 :=
    ContinuousWithinAt.closure_le (g := fun _ => (0 : ℝ))
      (by rw [closure_Ioc ht₁.ne]; exact ⟨le_rfl, ht₁.le⟩)
      ((hf t₁ hmem.1).mono hsub) continuousWithinAt_const fun u hu => (hhigh u hu).le
  have h0 : f t₁ = 0 := le_antisymm hle hmem.2
  refine ⟨t₁, ⟨hmem.1.1, ht₁⟩, h0, hhigh, fun d hd => ?_⟩
  -- the difference quotients from the right are negative
  have hd' := (hasDerivWithinAt_iff_tendsto_slope' fun h : t₁ ∈ Ioc t₁ t => lt_irrefl _ h.1).1
    (hd.mono hsub)
  have : (𝓝[Ioc t₁ t] t₁).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT ht₁]; infer_instance
  refine le_of_tendsto hd' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
  rw [slope_def_field, h0]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hhigh u hu]) (by linarith [hu.1])

/-- **RES-38**, consequence (a). If `f` is continuous on `[s,t]` and has a negative derivative
(within `[s,t]`) at each of its zeros in `[s,t]`, then `f(s) < 0` implies `f(t) < 0`. -/
theorem neg_of_deriv_neg_at_zeros {f : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hf : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Icc s t, f u = 0 → ∃ d, HasDerivWithinAt f d (Icc s t) u ∧ d < 0)
    (hs : f s < 0) : f t < 0 := by
  by_contra ht
  obtain ⟨t₀, ht₀, h0, -, hder⟩ := exists_first_zero hst hf hs (not_lt.1 ht)
  obtain ⟨d, hdd, hneg⟩ := hd t₀ (Ioc_subset_Icc_self ht₀) h0
  exact absurd (hder d hdd) (not_le.2 hneg)

/-- **RES-38**, consequence (b). If `f` is continuous on `[s,t]` and has a positive derivative
(within `[s,t]`) at each of its zeros in `[s,t]`, then `f(s) ≥ 0` implies `f(t) ≥ 0`. -/
theorem nonneg_of_deriv_pos_at_zeros {f : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hf : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Icc s t, f u = 0 → ∃ d, HasDerivWithinAt f d (Icc s t) u ∧ 0 < d)
    (hs : 0 ≤ f s) : 0 ≤ f t := by
  by_contra ht
  obtain ⟨t₁, ht₁, h0, -, hder⟩ := exists_last_zero hst hf hs (not_le.1 ht)
  obtain ⟨d, hdd, hpos⟩ := hd t₁ (Ico_subset_Icc_self ht₁) h0
  exact absurd (hder d hdd) (not_le.2 hpos)

/-- **STEP-02** (auxiliary; the continuity half of the inverse-function fact ML-09, as used in
Lemma B.2, step `step:lem:optimal_firms:feasible`, for parts 3 and 4 of STEP-02). The inverse of a
strictly increasing function on an interval is continuous: if `G` is strictly increasing on an
order-connected set `I`, the values `t x` lie eventually in `I`, and `G(t x) → G(t₀)` with `t₀ ∈ I`,
then `t x → t₀`. Mathlib has this as the continuity of order isomorphisms (`OrderIso.continuous`);
this is the form the proofs need, with no inverse function and no subtype. -/
theorem tendsto_of_strictMonoOn_comp {α : Type*} {G : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hG : StrictMonoOn G I) {F : Filter α} {t : α → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (ht : ∀ᶠ x in F, t x ∈ I) (hlim : Tendsto (fun x ↦ G (t x)) F (𝓝 (G t₀))) :
    Tendsto t F (𝓝 t₀) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- below `t₀`: through a point `c ∈ I` between `a` and `t₀`, if there is one
    by_cases hc : ∃ c ∈ I, a < c ∧ c < t₀
    · obtain ⟨c, hcI, hac, hct⟩ := hc
      filter_upwards [ht, (tendsto_order.1 hlim).1 _ (hG hcI ht₀ hct)] with x hx hGx
      by_contra! hle
      exact absurd hGx (not_lt.2 (hG.monotoneOn hx hcI (hle.trans hac.le)))
    · filter_upwards [ht] with x hx
      by_contra! hle
      exact hc ⟨(a + t₀) / 2, hI.out hx ht₀ ⟨by linarith, by linarith⟩, by linarith,
        by linarith⟩
  · -- above `t₀`: symmetrically
    by_cases hc : ∃ c ∈ I, t₀ < c ∧ c < a
    · obtain ⟨c, hcI, htc, hca⟩ := hc
      filter_upwards [ht, (tendsto_order.1 hlim).2 _ (hG ht₀ hcI htc)] with x hx hGx
      by_contra! hle
      exact absurd hGx (not_lt.2 (hG.monotoneOn hcI hx (hca.le.trans hle)))
    · filter_upwards [ht] with x hx
      by_contra! hle
      exact hc ⟨(a + t₀) / 2, hI.out ht₀ hx ⟨by linarith, by linarith⟩, by linarith,
        by linarith⟩

end DemOlig
