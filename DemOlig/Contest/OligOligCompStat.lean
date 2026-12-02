/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.OligOlig

/-!
# Oligarchies of different size and breadth

Appendix B.7 (`appendix:oo_asym`) of the paper, Lemma B.9 (`lem:asym_brackets`): two oligarchies
with populations `P i`, firm numbers `N i` and a common capacity `δ`, and the brackets that the
peace condition lies between. Section 4.3 (`subsec:olig_olig`), Proposition 3
(`prop:symmetric_peace`): its part 1 from the steps of `Contest/OligOlig.lean`, and its parts 2
and 3, the comparative statics of peace in breadth and capacity. Lemma B.10 (`lem:size`): size
bounds the peace. The contest is `p.contest (oligarchies N P δ)`; nation `i`'s rival is `i.rev`.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

/-- **RES-31** (Appendix B.7, `appendix:oo_asym`, Setup). Two oligarchies with firm numbers
`N i`, populations `P i` and a common capacity `δ`. -/
def oligarchies (N P : Fin 2 → ℝ) (δ : ℝ) : Fin 2 → Nation := fun i ↦ ⟨.olig (N i), P i, δ⟩

namespace Params

variable (p : Params)

/-- **RES-31** (Appendix B.7, `appendix:oo_asym`, equation (B.17), `eq:asym-deterrence`). Nation
`i`'s payoff from victory normalised by `Π(0,N_i;P_i)`, `ω_i = [1 + P_j/(P_i(1−ν_i))]^ρ`, with
`ν_i = N_i/P_i`. -/
noncomputable def ωAsym (N P : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (1 + P i.rev / (P i * (1 - N i / P i))) ^ p.ρ

/-- **RES-31**. Nation `i`'s payoff from defeat normalised by `Π(0,N_i;P_i)`,
`λ_i = ρ/(1−ρ) [ν_j P_j/(P_i + P_j(1−ν_j))]^(1−ρ) [ν_i/(1−ν_i)]^ρ`. -/
noncomputable def lamAsym (N P : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  p.ρ / (1 - p.ρ) *
    (N i.rev / P i.rev * P i.rev / (P i + P i.rev * (1 - N i.rev / P i.rev))) ^ (1 - p.ρ) *
    (N i / P i / (1 - N i / P i)) ^ p.ρ

/-- **RES-31**. The factor `κ_δ = κ δ (1−δ)^(γη/(1−αη)) ψ(δ)^(−(1−ν^s))` common to the full
strengths of oligarchies at the capacity `δ`. -/
noncomputable def κδ (δ : ℝ) : ℝ :=
  p.κ * δ * (1 - δ) ^ (p.γ * p.η / (1 - p.α * p.η)) * p.ψ δ ^ (-(1 - p.νbar))

/-- **RES-31**. The dependence of full strength on the elite share, `ν^(ν^s) (1−ν)^(1−ν^s)`. -/
noncomputable def strengthProfile (ν : ℝ) : ℝ := ν ^ p.νbar * (1 - ν) ^ (1 - p.νbar)

/-- **RES-31** (Appendix B.7, `appendix:oo_asym`, equation (B.17), `eq:asym-deterrence`). For
`0 < N i < P i` and `δ ∈ (0,1)`: the normalised payoffs are `ω_i > 1` and `λ_i > 0`, and
`s̄_i = κ_δ P_i ν_i^(ν^s) (1−ν_i)^(1−ν^s)` with `κ_δ > 0`. -/
theorem asym_payoffs_eq {N P : Fin 2 → ℝ} {δ : ℝ} (hN : ∀ k, 0 < N k) (hNP : ∀ k, N k < P k)
    (hδ : δ ∈ Ioo 0 1) (i : Fin 2) :
    p.barrierProfit 0 (N i) (P i + P i.rev) / p.barrierProfit 0 (N i) (P i) = p.ωAsym N P i ∧
      1 < p.ωAsym N P i ∧
      p.wage 0 (N i.rev) (P i + P i.rev) / p.barrierProfit 0 (N i) (P i) = p.lamAsym N P i ∧
      0 < p.lamAsym N P i ∧
      p.oligFullStrength δ (N i) (P i) = p.κδ δ * P i * p.strengthProfile (N i / P i) ∧
      0 < p.κδ δ := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hPi : 0 < P i := (hN i).trans (hNP i)
  have hPj : 0 < P i.rev := (hN i.rev).trans (hNP i.rev)
  have hNi := hN i
  have hNj := hN i.rev
  have hPNi : 0 < P i - N i := sub_pos.2 (hNP i)
  have hPNj : 0 < P i.rev - N i.rev := sub_pos.2 (hNP i.rev)
  have hQi : N i < P i + P i.rev := by linarith [hNP i]
  have hQj : N i.rev < P i + P i.rev := by linarith [hNP i.rev]
  have hk : 0 < p.ρ / (1 - p.ρ) := div_pos hρ hρ1
  obtain ⟨W0, -, -⟩ := p.warPayoff_eq (hN i) (hNP i)
  obtain ⟨WQ, -, -⟩ := p.warPayoff_eq (hN i) hQi
  obtain ⟨-, LQ, -⟩ := p.warPayoff_eq (hN i.rev) hQj
  simp only [oligWinPayoff, oligDefeatPayoff] at W0 WQ LQ
  -- the base of `Π(0,N_i;P_i)` is `(k b)⁻¹` with `k = ρ/(1−ρ)`, `b = ν_i/(1−ν_i)`
  have hb : N i / P i / (1 - N i / P i) = N i / (P i - N i) := by field_simp
  have ha : N i.rev / P i.rev * P i.rev / (P i + P i.rev * (1 - N i.rev / P i.rev)) =
      N i.rev / (P i + P i.rev - N i.rev) := by
    rw [div_mul_cancel₀ _ hPj.ne', mul_sub, mul_one, mul_div_cancel₀ _ hPj.ne', add_sub_assoc]
  have eB : (1 - p.ρ) / p.ρ * ((P i - N i) / N i) = (p.ρ / (1 - p.ρ) * (N i / (P i - N i)))⁻¹ := by
    field_simp
  have hω : p.ωAsym N P i = ((P i + P i.rev - N i) / (P i - N i)) ^ p.ρ := by
    rw [ωAsym]; congr 1; field_simp; ring
  have hκδ : 0 < p.κδ δ := by
    have := p.κ_pos
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hψ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
    have := hδ.1
    rw [κδ]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, hκδ⟩
  · rw [W0, WQ, ← Real.div_rpow (by positivity) (by positivity), hω]
    congr 1
    field_simp
  · rw [hω]
    refine Real.one_lt_rpow ?_ hρ
    rw [one_lt_div hPNi]; linarith
  · rw [W0, LQ, eB, Real.inv_rpow (by positivity), div_inv_eq_mul, lamAsym, hb, ha,
      Real.mul_rpow hk.le (by positivity), Real.mul_rpow hk.le (by positivity)]
    have hkk : (p.ρ / (1 - p.ρ)) ^ (1 - p.ρ) * (p.ρ / (1 - p.ρ)) ^ p.ρ = p.ρ / (1 - p.ρ) := by
      rw [← Real.rpow_add hk, sub_add_cancel, Real.rpow_one]
    calc _ = ((p.ρ / (1 - p.ρ)) ^ (1 - p.ρ) * (p.ρ / (1 - p.ρ)) ^ p.ρ) *
          (N i.rev / (P i + P i.rev - N i.rev)) ^ (1 - p.ρ) * (N i / (P i - N i)) ^ p.ρ := by ring
      _ = _ := by rw [hkk]
  · have hν1 : 0 < 1 - N i / P i := by rw [sub_pos, div_lt_one hPi]; exact hNP i
    have hν1' : 0 < 1 - N i.rev / P i.rev := by rw [sub_pos, div_lt_one hPj]; exact hNP i.rev
    rw [lamAsym]; positivity
  · rw [oligFullStrength, p.barrierStrength_eq ⟨hδ.1.le, hδ.2⟩ (hN i) (hNP i), κδ, strengthProfile]
    ring

/-- **RES-31**. For armaments in `[0, δ]`, nation `i` is deterred iff
`σ(τ_j) s̄_j (π(τ_i) − λ_i) ≥ s̄_i (ω_i − π(τ_i))`; this implies `π(τ_i) > λ_i`, and is then
equivalent to `σ(τ_j) s̄_j ≥ s̄_i σ^*(τ_i)` with `σ^*` at `(ω_i, λ_i)`. -/
theorem deterred_asym_iff {N P : Fin 2 → ℝ} {δ : ℝ} (hN : ∀ k, 0 < N k)
    (hNP : ∀ k, N k < P k) (hδ : δ ∈ Ioo 0 1) {a : Fin 2 → ℝ} (ha : ∀ k, a k ∈ Icc 0 δ)
    (i : Fin 2) :
    ((p.contest (oligarchies N P δ)).Deterred i a ↔
      p.oligFullStrength δ (N i) (P i) * (p.ωAsym N P i - p.π (a i)) ≤
        p.σ δ (a i.rev) * p.oligFullStrength δ (N i.rev) (P i.rev) *
          (p.π (a i) - p.lamAsym N P i)) ∧
    ((p.contest (oligarchies N P δ)).Deterred i a → p.lamAsym N P i < p.π (a i)) ∧
    (p.lamAsym N P i < p.π (a i) → ((p.contest (oligarchies N P δ)).Deterred i a ↔
      p.oligFullStrength δ (N i) (P i) * p.σstar (p.ωAsym N P i) (p.lamAsym N P i) (a i) ≤
        p.σ δ (a i.rev) * p.oligFullStrength δ (N i.rev) (P i.rev))) := by
  have hPi : 0 < P i := (hN i).trans (hNP i)
  have hmem : ∀ k, a k ∈ Ico 0 1 := fun k ↦ ⟨(ha k).1, (ha k).2.trans_lt hδ.2⟩
  obtain ⟨hW, hω1, hL, -, -, -⟩ := p.asym_payoffs_eq hN hNP hδ i
  have hsi : 0 < p.oligFullStrength δ (N i) (P i) := p.barrierStrength_pos hδ (hN i) (hNP i)
  have hsj : 0 < p.oligFullStrength δ (N i.rev) (P i.rev) :=
    p.barrierStrength_pos hδ (hN i.rev) (hNP i.rev)
  have hσ := p.barrierStrength_div_eq_σ hδ (hmem i.rev) (hN i.rev) (hNP i.rev)
  have hσ0 := p.σ_nonneg hδ (ha i.rev)
  have hPi0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ (hN i) (hNP i)
  have hI := p.barrierProfit_div_eq_π (hmem i) (hN i) (hNP i)
  have hπ1 : p.π (a i) ≤ 1 := p.π_le_one ⟨(ha i).1, (ha i).2.trans hδ.2.le⟩
  -- the population after a war is `P 0 + P 1 = P i + P j`
  have hQ : P 0 + P 1 = P i + P i.rev := by fin_cases i <;> simp [add_comm]
  rw [div_eq_iff hPi0.ne'] at hW hL hI
  obtain ⟨s, hs⟩ : ∃ s, s = p.σ δ (a i.rev) * p.oligFullStrength δ (N i.rev) (P i.rev) :=
    ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hstr : p.barrierStrength (a i.rev) (N i.rev) (P i.rev) = s := by
    rw [hs, ← hσ, div_mul_cancel₀ _ hsj.ne']
  -- the condition: `q W + (1−q) L ≤ I` with `q = s̄_i/(s̄_i + s)`, divided by `Π(0,N_i;P_i)` and
  -- multiplied by `s̄_i + s`
  have hdet : (p.contest (oligarchies N P δ)).Deterred i a ↔
      p.oligFullStrength δ (N i) (P i) * (p.ωAsym N P i - p.π (a i)) ≤
        s * (p.π (a i) - p.lamAsym N P i) := by
    change p.oligFullStrength δ (N i) (P i) / (p.oligFullStrength δ (N i) (P i) +
        p.barrierStrength (a i.rev) (N i.rev) (P i.rev)) * p.barrierProfit 0 (N i) (P 0 + P 1) +
      (1 - p.oligFullStrength δ (N i) (P i) / (p.oligFullStrength δ (N i) (P i) +
        p.barrierStrength (a i.rev) (N i.rev) (P i.rev))) * p.wage 0 (N i.rev) (P 0 + P 1) ≤
      p.barrierProfit (a i) (N i) (P i) ↔ _
    rw [hstr, hQ, hW, hL, hI]
    have hd : 0 < p.oligFullStrength δ (N i) (P i) + s := by linarith
    have e : p.oligFullStrength δ (N i) (P i) / (p.oligFullStrength δ (N i) (P i) + s) *
          (p.ωAsym N P i * p.barrierProfit 0 (N i) (P i)) +
        (1 - p.oligFullStrength δ (N i) (P i) / (p.oligFullStrength δ (N i) (P i) + s)) *
          (p.lamAsym N P i * p.barrierProfit 0 (N i) (P i)) =
        (p.oligFullStrength δ (N i) (P i) * p.ωAsym N P i + s * p.lamAsym N P i) /
          (p.oligFullStrength δ (N i) (P i) + s) * p.barrierProfit 0 (N i) (P i) := by
      field_simp; ring
    rw [e, mul_le_mul_iff_of_pos_right hPi0, div_le_iff₀ hd]
    constructor <;> intro h <;> linarith
  rw [← hs, hdet]
  have hpos : 0 < p.oligFullStrength δ (N i) (P i) * (p.ωAsym N P i - p.π (a i)) :=
    mul_pos hsi (by linarith)
  refine ⟨Iff.rfl, fun h ↦ ?_, fun hl ↦ ?_⟩
  · by_contra! hle
    have : s * (p.π (a i) - p.lamAsym N P i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    linarith
  · rw [σstar, ← mul_div_assoc, div_le_iff₀ (sub_pos.2 hl)]

/-- **RES-55** (auxiliary). For `0 < N i < P i` and `δ ∈ (0,1)`, the margin of nation `i`'s
deterrence condition (RES-31), `h_i(a) = σ(a_j) s̄_j (π(a_i) − λ_i) − s̄_i (ω_i − π(a_i))`:
for armaments in `[0, δ]`, nation `i` is deterred iff `h_i(a) ≥ 0`; `h_i` is continuous on the
box `[0, δ]²`; and lowering `a_i` with `a_j` fixed keeps `h_i ≥ 0`. -/
noncomputable def asymMargin (N P : Fin 2 → ℝ) (δ : ℝ) (i : Fin 2) (a : Fin 2 → ℝ) : ℝ :=
  p.σ δ (a i.rev) * p.oligFullStrength δ (N i.rev) (P i.rev) * (p.π (a i) - p.lamAsym N P i) -
    p.oligFullStrength δ (N i) (P i) * (p.ωAsym N P i - p.π (a i))

/-- **RES-55** (auxiliary). The properties of `asymMargin`. -/
theorem asymMargin_props {N P : Fin 2 → ℝ} {δ : ℝ} (hN : ∀ k, 0 < N k)
    (hNP : ∀ k, N k < P k) (hδ : δ ∈ Ioo 0 1) (i : Fin 2) :
    (∀ a : Fin 2 → ℝ, (∀ k, a k ∈ Icc 0 δ) →
      ((p.contest (oligarchies N P δ)).Deterred i a ↔ 0 ≤ p.asymMargin N P δ i a)) ∧
    ContinuousOn (p.asymMargin N P δ i) (Set.pi univ fun _ ↦ Icc 0 δ) ∧
    ∀ a b : Fin 2 → ℝ, (∀ k, a k ∈ Icc 0 δ) → (∀ k, b k ∈ Icc 0 δ) → b i ≤ a i →
      b i.rev = a i.rev → 0 ≤ p.asymMargin N P δ i a → 0 ≤ p.asymMargin N P δ i b := by
  have hsj : 0 < p.oligFullStrength δ (N i.rev) (P i.rev) :=
    p.barrierStrength_pos hδ (hN i.rev) (hNP i.rev)
  refine ⟨fun a ha ↦ ?_, ?_, fun a b ha hb hba hrev h ↦ ?_⟩
  · rw [(p.deterred_asym_iff hN hNP hδ ha i).1, asymMargin, sub_nonneg]
  · -- `π` on `[0,1]` and `σ` on `[0, δ]` (RES-20, RES-22), composed with the projections
    have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hδ.2.le
    have hπc : ContinuousOn p.π (Icc 0 δ) := p.π_props.1.mono hsub
    have hσc : ContinuousOn (p.σ δ) (Icc 0 δ) := by
      -- from the closed form: `σ = s(·,1;2)/s̄^O(1)` on `[0, δ] ⊆ [0,1)`
      have hs := p.barrierStrength_pos hδ one_pos one_lt_two
      have hc := (p.barrierStrength_peak one_pos one_lt_two).1.mono
        (fun t (ht : t ∈ Icc 0 δ) ↦ (⟨ht.1, ht.2.trans_lt hδ.2⟩ : t ∈ Ico (0 : ℝ) 1))
      refine (hc.div_const (p.oligFullStrength δ 1 2)).congr fun t ht ↦ ?_
      exact (p.barrierStrength_div_eq_σ hδ ⟨ht.1, ht.2.trans_lt hδ.2⟩ one_pos one_lt_two).symm
    have hproj : ∀ k, MapsTo (fun a : Fin 2 → ℝ ↦ a k) (Set.pi univ fun _ ↦ Icc 0 δ) (Icc 0 δ) :=
      fun k a ha ↦ ha k (mem_univ k)
    have hπi := hπc.comp (continuous_apply i).continuousOn (hproj i)
    have hσj := hσc.comp (continuous_apply i.rev).continuousOn (hproj i.rev)
    exact ((hσj.mul continuousOn_const).mul (hπi.sub continuousOn_const)).sub
      (continuousOn_const.mul (continuousOn_const.sub hπi))
  · -- `π(b_i) ≥ π(a_i)` raises the first term and lowers the second
    have hπ : p.π (a i) ≤ p.π (b i) := p.π_props.2.1.antitoneOn
      ⟨(hb i).1, (hb i).2.trans hδ.2.le⟩ ⟨(ha i).1, (ha i).2.trans hδ.2.le⟩ hba
    have hsi : 0 < p.oligFullStrength δ (N i) (P i) := p.barrierStrength_pos hδ (hN i) (hNP i)
    have hσ0 := p.σ_nonneg hδ (ha i.rev)
    have hc : 0 ≤ p.σ δ (a i.rev) * p.oligFullStrength δ (N i.rev) (P i.rev) := by positivity
    rw [asymMargin] at h ⊢
    rw [hrev]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : p.π (a i) - p.lamAsym N P i ≤
      p.π (b i) - p.lamAsym N P i) hc
    have h2 := mul_le_mul_of_nonneg_left (by linarith : p.ωAsym N P i - p.π (b i) ≤
      p.ωAsym N P i - p.π (a i)) hsi.le
    linarith

/-- **RES-55** (Appendix B.7, `appendix:oo_asym`, Lemma B.9, `lem:asym_brackets`), part 1. For
`0 < N i < P i` and `δ ∈ (0,1)`: where the two oligarchies are at peace, the equilibrium armament
exists, an equilibrium of the limit game by Lemma B.5, `lem:equilibrium` (AUD-05). The paper takes
the smallest pair from part 1 of that lemma, for its contests (A3, free exit); the direct proof
here needs neither: the componentwise minimum keeps each rival's tax of one pair. -/
theorem lem_asym_brackets_part1 {N P : Fin 2 → ℝ} {δ : ℝ} (hN : ∀ k, 0 < N k)
    (hNP : ∀ k, N k < P k) (hδ : δ ∈ Ioo 0 1)
    (hpeace : (p.contest (oligarchies N P δ)).Peace) :
    ∃ a, (p.contest (oligarchies N P δ)).IsEquilibriumArmament a := by
  -- the set `S` of mutually deterring pairs is a closed subset of the box `K = [0, δ]²`
  set K : Set (Fin 2 → ℝ) := Set.pi univ fun _ ↦ Icc 0 δ with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKcl : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hmemK : ∀ a : Fin 2 → ℝ, a ∈ K ↔ ∀ k, a k ∈ Icc 0 δ := fun a ↦
    ⟨fun h k ↦ h k (mem_univ k), fun h k _ ↦ h k⟩
  have hprops := fun i ↦ p.asymMargin_props hN hNP hδ i
  have hS : {a | (p.contest (oligarchies N P δ)).MutuallyDeterring a} =
      (K ∩ p.asymMargin N P δ 0 ⁻¹' Ici 0) ∩ (K ∩ p.asymMargin N P δ 1 ⁻¹' Ici 0) := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
    constructor
    · rintro ⟨harms, hdet⟩
      have ha : ∀ k, a k ∈ Icc 0 δ := harms
      exact ⟨⟨(hmemK a).2 ha, ((hprops 0).1 a ha).1 (hdet 0)⟩,
        ⟨(hmemK a).2 ha, ((hprops 1).1 a ha).1 (hdet 1)⟩⟩
    · rintro ⟨⟨hK0, h0⟩, -, h1⟩
      have ha := (hmemK a).1 hK0
      refine ⟨ha, fun i ↦ ?_⟩
      fin_cases i
      exacts [((hprops 0).1 a ha).2 h0, ((hprops 1).1 a ha).2 h1]
  have hScpt : IsCompact {a | (p.contest (oligarchies N P δ)).MutuallyDeterring a} := by
    rw [hS]
    exact hKc.of_isClosed_subset
      (((hprops 0).2.1.preimage_isClosed_of_isClosed hKcl isClosed_Ici).inter
        ((hprops 1).2.1.preimage_isClosed_of_isClosed hKcl isClosed_Ici))
      fun a ha ↦ ha.1.1
  -- minimisers of each coordinate (ML-04)
  obtain ⟨a, haS, hamin⟩ := hScpt.exists_isMinOn hpeace (continuous_apply 0).continuousOn
  obtain ⟨b, hbS, hbmin⟩ := hScpt.exists_isMinOn hpeace (continuous_apply 1).continuousOn
  -- their componentwise minimum is mutually deterring
  have ha : ∀ k, a k ∈ Icc 0 δ := haS.1
  have hb : ∀ k, b k ∈ Icc 0 δ := hbS.1
  set c : Fin 2 → ℝ := fun k ↦ min (a k) (b k) with hc
  have hcK : ∀ k, c k ∈ Icc 0 δ := fun k ↦
    ⟨le_min (ha k).1 (hb k).1, (min_le_left _ _).trans (ha k).2⟩
  have hcS : (p.contest (oligarchies N P δ)).MutuallyDeterring c := by
    refine ⟨hcK, fun i ↦ ((hprops i).1 c hcK).2 ?_⟩
    rcases le_total (a i.rev) (b i.rev) with h | h
    · exact (hprops i).2.2 a c ha hcK (min_le_left _ _) (min_eq_left h)
        (((hprops i).1 a ha).1 (haS.2 i))
    · exact (hprops i).2.2 b c hb hcK (min_le_right _ _) (min_eq_right h)
        (((hprops i).1 b hb).1 (hbS.2 i))
  refine ⟨c, hcS, fun e he i ↦ ?_⟩
  fin_cases i
  · exact (min_le_left _ _).trans (hamin he)
  · exact (min_le_right _ _).trans (hbmin he)

/-- **RES-55**, part 2 (equation (B.18), `eq:asym-necessary`). Peace requires, for each `i`,
`λ_i < 1` and `(ω_i − 1)/(1 − λ_i) ≤ s̄_j/s̄_i`. AUD-15: no free exit is needed. -/
theorem lem_asym_brackets_part2 {N P : Fin 2 → ℝ} {δ : ℝ} (hN : ∀ k, 0 < N k)
    (hNP : ∀ k, N k < P k) (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs)
    (hpeace : (p.contest (oligarchies N P δ)).Peace) (i : Fin 2) :
    p.lamAsym N P i < 1 ∧
      (p.ωAsym N P i - 1) / (1 - p.lamAsym N P i) ≤
        p.oligFullStrength δ (N i.rev) (P i.rev) / p.oligFullStrength δ (N i) (P i) := by
  obtain ⟨a, harms, hdet⟩ := hpeace
  have ha : ∀ k, a k ∈ Icc 0 δ := harms
  obtain ⟨hiff, hl, -⟩ := p.deterred_asym_iff hN hNP hδ ha i
  obtain ⟨-, hω1, -, -, -, -⟩ := p.asym_payoffs_eq hN hNP hδ i
  have hsi : 0 < p.oligFullStrength δ (N i) (P i) := p.barrierStrength_pos hδ (hN i) (hNP i)
  have hsj : 0 < p.oligFullStrength δ (N i.rev) (P i.rev) :=
    p.barrierStrength_pos hδ (hN i.rev) (hNP i.rev)
  have hπl := hl (hdet i)
  have hπ1 : p.π (a i) ≤ 1 := p.π_le_one ⟨(ha i).1, (ha i).2.trans hδ.2.le⟩
  have hl1 : p.lamAsym N P i < 1 := hπl.trans_le hπ1
  -- `σ(a_j) ≤ 1` under A3 (RES-22)
  obtain ⟨-, hσm, -, hσ1, -⟩ := p.σ_props hδ hδs
  have hσle : p.σ δ (a i.rev) ≤ 1 := by
    rw [← hσ1]; exact hσm.monotoneOn (ha i.rev) ⟨hδ.1.le, le_rfl⟩ (ha i.rev).2
  have hσ0 := p.σ_nonneg hδ (ha i.rev)
  have h := hiff.1 (hdet i)
  -- `s̄_i(ω_i − π) ≤ s̄_j(π − λ_i)`, and `(ω_i − 1)(π − λ_i) ≤ (ω_i − π)(1 − λ_i)`
  have h' : p.oligFullStrength δ (N i) (P i) * (p.ωAsym N P i - p.π (a i)) ≤
      p.oligFullStrength δ (N i.rev) (P i.rev) * (p.π (a i) - p.lamAsym N P i) := by
    have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hsj.le hσle)
      (sub_pos.2 hπl).le
    linarith
  have hcross : (p.ωAsym N P i - 1) * (p.π (a i) - p.lamAsym N P i) ≤
      (p.ωAsym N P i - p.π (a i)) * (1 - p.lamAsym N P i) := by
    have : 0 ≤ (p.ωAsym N P i - p.lamAsym N P i) * (1 - p.π (a i)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (p.ωAsym N P i - p.π (a i)) * (1 - p.lamAsym N P i) -
      (p.ωAsym N P i - 1) * (p.π (a i) - p.lamAsym N P i) =
      (p.ωAsym N P i - p.lamAsym N P i) * (1 - p.π (a i)) by ring]
  refine ⟨hl1, ?_⟩
  rw [div_le_div_iff₀ (sub_pos.2 hl1) hsi]
  -- multiply by `π − λ_i > 0` and compare
  have hpl : 0 < p.π (a i) - p.lamAsym N P i := sub_pos.2 hπl
  refine le_of_mul_le_mul_right ?_ hpl
  have e1 := mul_le_mul_of_nonneg_left hcross hsi.le
  have e2 := mul_le_mul_of_nonneg_right h' (sub_pos.2 hl1).le
  linarith [e1, e2]

/-- **RES-55**, part 3 (equation (B.19), `eq:asym-sufficient`). Peace holds if, for each `i`,
`λ_i < π(δ)` and `(ω_i − π(δ))/(π(δ) − λ_i) ≤ s̄_j/s̄_i`. The paper's A3 (`δ ≤ τ^s`) is not
needed: `σ(δ) = 1` at every capacity. -/
theorem lem_asym_brackets_part3 {N P : Fin 2 → ℝ} {δ : ℝ} (hN : ∀ k, 0 < N k)
    (hNP : ∀ k, N k < P k) (hδ : δ ∈ Ioo 0 1)
    (h : ∀ i, p.lamAsym N P i < p.π δ ∧
      (p.ωAsym N P i - p.π δ) / (p.π δ - p.lamAsym N P i) ≤
        p.oligFullStrength δ (N i.rev) (P i.rev) / p.oligFullStrength δ (N i) (P i)) :
    (p.contest (oligarchies N P δ)).Peace := by
  -- the conditions are deterrence of both nations at `(δ, δ)`, where `σ(δ) = 1`
  have hc : ∀ k, (fun _ : Fin 2 ↦ δ) k ∈ Icc 0 δ := fun _ ↦ ⟨hδ.1.le, le_rfl⟩
  refine ⟨fun _ ↦ δ, hc, fun i ↦ ?_⟩
  obtain ⟨hl, hle⟩ := h i
  have hsi : 0 < p.oligFullStrength δ (N i) (P i) := p.barrierStrength_pos hδ (hN i) (hNP i)
  rw [(p.deterred_asym_iff hN hNP hδ hc i).2.2 hl, p.σ_self hδ, one_mul, mul_comm, σstar,
    ← le_div_iff₀ hsi]
  exact hle

/-- **RES-55**, part 4. The two bounds coincide as `δ → 0`: if `λ_i < 1`, then
`(ω_i − π(δ))/(π(δ) − λ_i) → (ω_i − 1)/(1 − λ_i)`; `ω_i` and `λ_i` do not involve `δ`, and
neither does `s̄_j/s̄_i`. -/
theorem lem_asym_brackets_part4 {N P : Fin 2 → ℝ} (hN : ∀ k, 0 < N k)
    (hNP : ∀ k, N k < P k) (i : Fin 2) :
    (p.lamAsym N P i < 1 →
      Tendsto (fun d ↦ (p.ωAsym N P i - p.π d) / (p.π d - p.lamAsym N P i)) (𝓝[>] 0)
        (𝓝 ((p.ωAsym N P i - 1) / (1 - p.lamAsym N P i)))) ∧
    ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ δ' ∈ Ioo (0 : ℝ) 1,
      p.oligFullStrength δ (N i.rev) (P i.rev) / p.oligFullStrength δ (N i) (P i) =
        p.oligFullStrength δ' (N i.rev) (P i.rev) / p.oligFullStrength δ' (N i) (P i) := by
  refine ⟨fun hl ↦ ?_, fun δ hδ δ' hδ' ↦ ?_⟩
  · -- `π(δ) → π(0) = 1` (RES-20, RES-27)
    have hc : ContinuousAt p.π 0 := (p.hasDerivAt_π ⟨le_rfl, one_pos⟩).continuousAt
    have ht : Tendsto p.π (𝓝[>] 0) (𝓝 1) := by
      rw [← p.π_props.2.2.1]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds.sub ht).div (ht.sub tendsto_const_nhds) (sub_pos.2 hl).ne'
  · -- `s̄_k = κ_δ P_k ν_k^(ν^s) (1−ν_k)^(1−ν^s)`: the common factor `κ_δ` cancels (RES-31)
    obtain ⟨-, -, -, -, hi, hκ⟩ := p.asym_payoffs_eq hN hNP hδ i
    obtain ⟨-, -, -, -, hj, -⟩ := p.asym_payoffs_eq hN hNP hδ i.rev
    obtain ⟨-, -, -, -, hi', hκ'⟩ := p.asym_payoffs_eq hN hNP hδ' i
    obtain ⟨-, -, -, -, hj', -⟩ := p.asym_payoffs_eq hN hNP hδ' i.rev
    rw [hi, hj, hi', hj', mul_assoc, mul_assoc (p.κδ δ), mul_div_mul_left _ _ hκ.ne',
      mul_assoc, mul_assoc (p.κδ δ'), mul_div_mul_left _ _ hκ'.ne']

/-! ### Armed peace between oligarchies (Proposition 3) -/

/-- **STEP-11** (proof of Proposition 3, `prop:symmetric_peace`, step
`step:prop:symmetric_peace:statics`). For identical
oligarchies, the margin of the peace condition, `M = π(δ) − (ω+λ)/2`, as a function of the
elite share `ν` and the capacity `δ`. -/
noncomputable def symMargin (ν δ : ℝ) : ℝ := p.π δ - (p.ω ν + p.lam ν) / 2

/-- **STEP-11** (auxiliary). For `c > 0`, `x ↦ x ln(1 + c/x)` is monotone on `(0,∞)`: its
derivative is `ln(1 + c/x) − c/(x+c) ≥ 0`. -/
theorem mul_log_one_add_div_monotoneOn {c : ℝ} (hc : 0 < c) :
    MonotoneOn (fun x : ℝ ↦ x * Real.log (1 + c / x)) (Ioi 0) := by
  have heq : ∀ x ∈ Ioi (0 : ℝ), x * (Real.log (x + c) - Real.log x) =
      x * Real.log (1 + c / x) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [← Real.log_div (by linarith) hx0.ne']
    congr 2
    field_simp
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x * (Real.log (x + c) - Real.log x))
      (Real.log (x + c) - Real.log x - c / (x + c)) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (x + c)) (1 / (x + c)) x := by
      simpa using ((hasDerivAt_id x).add_const c).log (by simp; linarith)
    have h2 := Real.hasDerivAt_log hx0.ne'
    refine ((hasDerivAt_id' x).mul (h1.sub h2)).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp
    ring
  refine MonotoneOn.congr ?_ heq
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : (0 : ℝ) < x := hx
    rw [(hderiv x hx).deriv, ← Real.log_div (by linarith) hx0.ne', sub_nonneg]
    have := Real.one_sub_inv_le_log_of_pos (x := (x + c) / x) (by positivity)
    have e : 1 - ((x + c) / x)⁻¹ = c / (x + c) := by field_simp; ring
    linarith

/-- **STEP-11** (auxiliary). For `δ ∈ (0,1)`, with `x = (1−α)η` and `c = (1−γ)δ/(1−δ)`:
`−ln π(δ) = [ln(1/(1−δ)) + x ln(1 + c/x)]/(1−αη)`. -/
theorem neg_log_π_eq_sep {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    -Real.log (p.π δ) = Real.log (1 / (1 - δ)) / (1 - p.α * p.η) +
      (1 - p.α) * p.η * Real.log (1 + (1 - p.γ) * δ / (1 - δ) / ((1 - p.α) * p.η)) /
        (1 - p.α * p.η) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hd := p.one_sub_αη_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hy : 0 < 1 + (1 - p.γ) * δ / (1 - δ) / ((1 - p.α) * p.η) := by
    have := hδ.1; positivity
  rw [p.neg_log_π_eq ⟨hδ.1.le, hδ.2⟩]
  have hψ : p.ψ δ / ((1 - p.α) * p.η) =
      (1 - δ) * (1 + (1 - p.γ) * δ / (1 - δ) / ((1 - p.α) * p.η)) := by
    have key : ∀ x : ℝ, x ≠ 0 → (x * (1 - δ) + (1 - p.γ) * δ) / x =
        (1 - δ) * (1 + (1 - p.γ) * δ / (1 - δ) / x) := by
      intro x hx; field_simp
    rw [ψ]; exact key _ ha.ne'
  rw [hψ, Real.log_mul h1δ.ne' hy.ne', one_div, Real.log_inv, c1,
    show p.ρ = (1 - p.α) * p.η / (1 - p.α * p.η) from rfl]
  generalize Real.log (1 - δ) = L
  generalize Real.log (1 + (1 - p.γ) * δ / (1 - δ) / ((1 - p.α) * p.η)) = Y
  field_simp
  ring

/-- **STEP-11** (auxiliary). Between parameters that differ only in `η`, the margin `M` is
strictly smaller at the larger `η`: `ρ` rises, hence `ω` and `λ`, and `π(δ)` falls. -/
theorem symMargin_lt_of_η_lt {q₁ q₂ : Params} (hα : q₁.α = q₂.α) (hγ : q₁.γ = q₂.γ)
    (hη : q₁.η < q₂.η) {ν δ : ℝ} (hν : ν ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) :
    q₂.symMargin ν δ < q₁.symMargin ν δ := by
  have ha0 := q₂.α_pos
  have ha1 := q₂.α_lt_one
  have he1 := q₁.η_pos
  have hd₁ := q₁.one_sub_αη_pos
  have hd₂ := q₂.one_sub_αη_pos
  rw [hα] at hd₁
  -- `ρ` rises with `η`
  have hρ : q₁.ρ < q₂.ρ := by
    rw [ρ, ρ, hα, div_lt_div_iff₀ hd₁ hd₂]
    nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hη)]
  have hρ1 := q₁.ρ_pos
  have hρ2 := q₂.ρ_lt_one
  have hρ1' := q₁.ρ_lt_one
  -- `ω` and `λ` rise with `ρ`
  have hν1 : 0 < 1 - ν := sub_pos.2 hν.2
  have hν2 : 0 < 2 - ν := by linarith [hν.2]
  have hbase : 1 < (2 - ν) / (1 - ν) := by rw [one_lt_div hν1]; linarith
  have hω : q₁.ω ν < q₂.ω ν := Real.rpow_lt_rpow_of_exponent_lt hbase hρ
  have hk : q₁.ρ / (1 - q₁.ρ) < q₂.ρ / (1 - q₂.ρ) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hω0 : 0 < q₁.ω ν := by rw [ω]; positivity
  have hlam : q₁.lam ν < q₂.lam ν := by
    rw [lam, lam]
    have hf : 0 < ν / (2 - ν) := div_pos hν.1 hν2
    have h0 : 0 < q₁.ρ / (1 - q₁.ρ) := div_pos hρ1 (by linarith)
    exact mul_lt_mul'' (mul_lt_mul_of_pos_right hk hf) hω (by positivity) hω0.le
  -- `π(δ)` falls with `η`: `−ln π = (L + g(x))/(1−αη)` with `g(x) = x ln(1 + c/x)`
  have hπ : q₂.π δ < q₁.π δ := by
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hL : 0 < Real.log (1 / (1 - δ)) :=
      Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨h1δ, by linarith [hδ.1]⟩)
    have hc : 0 < (1 - q₂.γ) * δ / (1 - δ) := by
      have := sub_pos.2 q₂.γ_lt_one; have := hδ.1; positivity
    have e1 := q₁.neg_log_π_eq_sep hδ
    have e2 := q₂.neg_log_π_eq_sep hδ
    rw [hα, hγ] at e1
    have hx₁ : 0 < (1 - q₂.α) * q₁.η := mul_pos (sub_pos.2 ha1) he1
    have hx : (1 - q₂.α) * q₁.η ≤ (1 - q₂.α) * q₂.η :=
      mul_le_mul_of_nonneg_left hη.le (sub_pos.2 ha1).le
    have hg := mul_log_one_add_div_monotoneOn hc hx₁ (hx₁.trans_le hx) hx
    simp only at hg
    have hcx : 0 ≤ (1 - q₂.γ) * δ / (1 - δ) / ((1 - q₂.α) * q₁.η) := by positivity
    have hg0 : 0 ≤ (1 - q₂.α) * q₁.η * Real.log (1 + (1 - q₂.γ) * δ / (1 - δ) /
        ((1 - q₂.α) * q₁.η)) :=
      mul_nonneg hx₁.le (Real.log_nonneg (by linarith))
    have hD : 1 - q₂.α * q₂.η < 1 - q₂.α * q₁.η := by nlinarith
    have t1 : Real.log (1 / (1 - δ)) / (1 - q₂.α * q₁.η) <
        Real.log (1 / (1 - δ)) / (1 - q₂.α * q₂.η) := div_lt_div_of_pos_left hL hd₂ hD
    have t2 := div_le_div_of_nonneg_left (hg0.trans hg) hd₂ hD.le
    have t3 := div_le_div_of_nonneg_right hg hd₁.le
    have hlog : -Real.log (q₁.π δ) < -Real.log (q₂.π δ) := by
      rw [e1, e2]; linarith
    have hp1 := q₁.π_pos ⟨hδ.1.le, hδ.2⟩
    have hp2 := q₂.π_pos ⟨hδ.1.le, hδ.2⟩
    exact (Real.log_lt_log_iff hp2 hp1).1 (by linarith)
  simp only [symMargin]
  linarith

/-- **STEP-11** (auxiliary). Between parameters that differ only in `γ`, the margin `M` is
strictly larger at the larger `γ`: `ρ`, `ω`, `λ` do not change and `ψ(δ)` falls. -/
theorem symMargin_lt_of_γ_lt {q₁ q₂ : Params} (hα : q₁.α = q₂.α) (hη : q₁.η = q₂.η)
    (hγ : q₁.γ < q₂.γ) {ν δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    q₁.symMargin ν δ < q₂.symMargin ν δ := by
  have hρ : q₁.ρ = q₂.ρ := by rw [ρ, ρ, hα, hη]
  have hω : q₁.ω ν = q₂.ω ν := by rw [ω, ω, hρ]
  have hlam : q₁.lam ν = q₂.lam ν := by rw [lam, lam, hω, hρ]
  have hπ : q₁.π δ < q₂.π δ := by
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hψ1 := (q₁.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
    have hψ2 := (q₂.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
    have hψ : q₂.ψ δ < q₁.ψ δ := by
      rw [ψ, ψ, hα, hη]; nlinarith [hδ.1]
    have ha : 0 < (1 - q₂.α) * q₂.η := mul_pos (sub_pos.2 q₂.α_lt_one) q₂.η_pos
    rw [π, π, hα, hη, hρ]
    have hb : (1 - q₂.α) * q₂.η * (1 - δ) / q₁.ψ δ < (1 - q₂.α) * q₂.η * (1 - δ) / q₂.ψ δ :=
      div_lt_div_of_pos_left (by positivity) hψ2 hψ
    have := q₂.ρ_pos
    refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hb this) ?_
    have := q₂.one_sub_αη_pos
    positivity
  simp only [symMargin]
  rw [hω, hlam]
  linarith

/-- **STEP-11** (the claim of the step). `M` is strictly decreasing in `ν ∈ (0,1)` and in
`δ ∈ (0,1)`, strictly decreasing in `η ∈ (0,1)` and strictly increasing in `γ ∈ (0,1)` (the
other parameters fixed). -/
theorem prop_symmetric_peace_step2_1 :
    (∀ δ ∈ Ioo (0 : ℝ) 1, StrictAntiOn (fun ν ↦ p.symMargin ν δ) (Ioo 0 1)) ∧
    (∀ ν ∈ Ioo (0 : ℝ) 1, StrictAntiOn (fun δ ↦ p.symMargin ν δ) (Ioo 0 1)) ∧
    (∀ ν ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ (e₁ e₂ : ℝ) (h₁ : e₁ ∈ Ioo 0 1)
      (h₂ : e₂ ∈ Ioo 0 1), e₁ < e₂ →
        (p.withη e₂ h₂).symMargin ν δ < (p.withη e₁ h₁).symMargin ν δ) ∧
    ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ (g₁ g₂ : ℝ) (h₁ : g₁ ∈ Ioo 0 1)
      (h₂ : g₂ ∈ Ioo 0 1), g₁ < g₂ →
        (p.withγ g₁ h₁).symMargin ν δ < (p.withγ g₂ h₂).symMargin ν δ := by
  obtain ⟨hω, hl, -⟩ := p.ω_lam_props
  refine ⟨fun δ _ x hx y hy hxy ↦ ?_, fun ν _ x hx y hy hxy ↦ ?_,
    fun ν hν δ hδ e₁ e₂ h₁ h₂ he ↦ symMargin_lt_of_η_lt (q₁ := p.withη e₁ h₁)
      (q₂ := p.withη e₂ h₂) rfl rfl he hν hδ,
    fun ν _ δ hδ g₁ g₂ h₁ h₂ hg ↦ symMargin_lt_of_γ_lt (q₁ := p.withγ g₁ h₁)
      (q₂ := p.withγ g₂ h₂) rfl rfl hg hδ⟩
  · simp only [symMargin]
    linarith [hω hx hy hxy, hl hx hy hxy]
  · simp only [symMargin]
    linarith [p.π_props.2.1 ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy]

/-- **STEP-48** (auxiliary). Under the hypotheses of STEP-09, if there is peace: `τ̲ ∈ (0, δ]`,
the deterring common taxes are `[τ̲, δ]`, and `σ(τ̲) = σ^*(τ̲)`. -/
theorem τlow_eq_of (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeace : (p.contest (identicalOligarchies N P δ)).Peace) :
    p.τlow N P δ ∈ Ioc 0 δ ∧
      {τ | τ ∈ Icc 0 δ ∧
          (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} =
        Icc (p.τlow N P δ) δ ∧
      p.σ δ (p.τlow N P δ) = p.σstar (p.ω (N / P)) (p.lam (N / P)) (p.τlow N P δ) := by
  obtain ⟨τl, hτl, hS, hσl, -⟩ :=
    (p.symmetric_peace_condition hPOP hN hNP hδ hδs hτ₀ hA5).2 hpeace
  have hleast := (p.τlow_spec hPOP hN hNP hδ hδs hτ₀ hA5 hpeace).1
  rw [hS] at hleast
  have h : p.τlow N P δ = τl := hleast.unique (isLeast_Icc hτl.2)
  rw [h]
  exact ⟨hτl, hS, hσl⟩

/-- **STEP-48** (auxiliary). A common tax `τ ∈ [0, δ]` with `λ < π(τ)` and `σ^*(τ) ≤ σ(τ)` is a
deterring common tax (RES-23). -/
theorem common_deterring_of {N P δ τ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    (hτ : τ ∈ Icc 0 δ) (hl : p.lam (N / P) < p.π τ)
    (hσ : p.σstar (p.ω (N / P)) (p.lam (N / P)) τ ≤ p.σ δ τ) :
    τ ∈ {τ | τ ∈ Icc 0 δ ∧
      (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} := by
  have hc : ∀ k, (fun _ : Fin 2 ↦ τ) k ∈ Icc 0 δ := fun _ ↦ hτ
  exact ⟨hτ, hc, fun i ↦ (p.deterred_identical_iff_σstar hN hNP hδ hc i).2 ⟨hl, hσ⟩⟩

/-- **STEP-48** (proof of Proposition 3, `prop:symmetric_peace`, step
`step:prop:symmetric_peace:armament`). Assume (POP), A3 and free exit. Where there is peace,
the smallest deterring common tax `τ̲` is strictly increasing in the elite share `ν` and in
the capacity `δ ∈ (0, τ^s]`: peace at the broader elite (larger capacity) implies peace at the
narrower (smaller) one, with a strictly smaller `τ̲` (AUD-06). -/
theorem prop_symmetric_peace_step2_2 (hPOP : p.POP) :
    (∀ {N₁ P₁ N₂ P₂ δ τ₁ τ₂ : ℝ}, 0 < N₁ → N₁ < P₁ → 0 < N₂ → N₂ < P₂ → N₁ / P₁ < N₂ / P₂ →
      δ ∈ Ioo 0 1 → δ ≤ p.τs → τ₁ ∈ Ico 0 1 → p.wage τ₁ N₁ P₁ ≤ p.barrierProfit τ₁ N₁ P₁ →
      τ₂ ∈ Ico 0 1 → p.wage τ₂ N₂ P₂ ≤ p.barrierProfit τ₂ N₂ P₂ →
      (p.contest (identicalOligarchies N₂ P₂ δ)).Peace →
      (p.contest (identicalOligarchies N₁ P₁ δ)).Peace ∧ p.τlow N₁ P₁ δ < p.τlow N₂ P₂ δ) ∧
    ∀ {N P δ₁ δ₂ τ₀ : ℝ}, 0 < N → N < P → 0 < δ₁ → δ₁ < δ₂ → δ₂ ≤ p.τs →
      τ₀ ∈ Ico 0 1 → p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P →
      (p.contest (identicalOligarchies N P δ₂)).Peace →
      (p.contest (identicalOligarchies N P δ₁)).Peace ∧ p.τlow N P δ₁ < p.τlow N P δ₂ := by
  obtain ⟨hωm, hlm, -, -, h1, hωl⟩ := p.ω_lam_props
  refine ⟨fun {N₁ P₁ N₂ P₂ δ τ₁ τ₂} hN₁ hNP₁ hN₂ hNP₂ hν hδ hδs hτ₁ hA₁ hτ₂ hA₂ hp₂ ↦ ?_,
    fun {N P δ₁ δ₂ τ₀} hN hNP hδ₁ hδ₁₂ hδs hτ₀ hA hp₂ ↦ ?_⟩
  · have hP₁ : 0 < P₁ := hN₁.trans hNP₁
    have hP₂ : 0 < P₂ := hN₂.trans hNP₂
    have hν₁ : N₁ / P₁ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN₁ hP₁, (div_lt_one hP₁).2 hNP₁⟩
    have hν₂ : N₂ / P₂ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN₂ hP₂, (div_lt_one hP₂).2 hNP₂⟩
    have hω := hωm hν₁ hν₂ hν
    have hl := hlm hν₁ hν₂ hν
    have spc₁ := p.symmetric_peace_condition hPOP hN₁ hNP₁ hδ hδs hτ₁ hA₁
    have spc₂ := p.symmetric_peace_condition hPOP hN₂ hNP₂ hδ hδs hτ₂ hA₂
    have hp₁ : (p.contest (identicalOligarchies N₁ P₁ δ)).Peace :=
      spc₁.1.2 (by linarith [spc₂.1.1 hp₂])
    refine ⟨hp₁, ?_⟩
    obtain ⟨hτl₁, hS₁, hσl₁⟩ := p.τlow_eq_of hPOP hN₁ hNP₁ hδ hδs hτ₁ hA₁ hp₁
    obtain ⟨hτl₂, hS₂, hσl₂⟩ := p.τlow_eq_of hPOP hN₂ hNP₂ hδ hδs hτ₂ hA₂ hp₂
    set t := p.τlow N₂ P₂ δ with ht
    have htS : t ∈ {τ | τ ∈ Icc 0 δ ∧
        (p.contest (identicalOligarchies N₂ P₂ δ)).MutuallyDeterring fun _ ↦ τ} := by
      rw [hS₂]; exact ⟨le_rfl, hτl₂.2⟩
    have hc : ∀ k, (fun _ : Fin 2 ↦ t) k ∈ Icc 0 δ := fun _ ↦ htS.1
    obtain ⟨hπt, -⟩ := (p.deterred_identical_iff_σstar hN₂ hNP₂ hδ hc 0).1 (htS.2.2 0)
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨htS.1.1, htS.1.2.trans hδ.2.le⟩
    -- `σ^*` is strictly larger at the broader elite
    have hω2 : 1 < p.ω (N₂ / P₂) := h1.trans (hωl _ hν₂).1
    obtain ⟨-, -, hso, hsl⟩ := p.σstar_props (l := p.lam (N₁ / P₁)) hω2
    have hlt : p.σstar (p.ω (N₁ / P₁)) (p.lam (N₁ / P₁)) t <
        p.σstar (p.ω (N₂ / P₂)) (p.lam (N₂ / P₂)) t :=
      (hso t ht01 (hl.trans hπt) hω).trans (hsl t ht01 (hl.trans hπt) hπt hl)
    have ht1 := p.common_deterring_of hN₁ hNP₁ hδ htS.1 (hl.trans hπt) (by linarith)
    rw [hS₁] at ht1
    refine lt_of_le_of_ne ht1.1 fun heq ↦ ?_
    rw [heq] at hσl₁
    linarith
  · have hδ₂ : δ₂ ∈ Ioo 0 1 := ⟨hδ₁.trans hδ₁₂, hδs.trans_lt p.τs_spec.1.2⟩
    have hδ₁' : δ₁ ∈ Ioo 0 1 := ⟨hδ₁, hδ₁₂.trans hδ₂.2⟩
    have hδs₁ : δ₁ ≤ p.τs := hδ₁₂.le.trans hδs
    have spc₁ := p.symmetric_peace_condition hPOP hN hNP hδ₁' hδs₁ hτ₀ hA
    have spc₂ := p.symmetric_peace_condition hPOP hN hNP hδ₂ hδs hτ₀ hA
    have hπ := p.π_props.2.1 ⟨hδ₁.le, hδ₁'.2.le⟩ ⟨hδ₂.1.le, hδ₂.2.le⟩ hδ₁₂
    have hp₁ : (p.contest (identicalOligarchies N P δ₁)).Peace :=
      spc₁.1.2 (by linarith [spc₂.1.1 hp₂])
    refine ⟨hp₁, ?_⟩
    obtain ⟨hτl₁, hS₁, hσl₁⟩ := p.τlow_eq_of hPOP hN hNP hδ₁' hδs₁ hτ₀ hA hp₁
    obtain ⟨hτl₂, hS₂, hσl₂⟩ := p.τlow_eq_of hPOP hN hNP hδ₂ hδs hτ₀ hA hp₂
    set t := p.τlow N P δ₂ with ht
    rcases lt_or_ge δ₁ t with hlt | hle
    · exact hτl₁.2.trans_lt hlt
    have htS : t ∈ {τ | τ ∈ Icc 0 δ₂ ∧
        (p.contest (identicalOligarchies N P δ₂)).MutuallyDeterring fun _ ↦ τ} := by
      rw [hS₂]; exact ⟨le_rfl, hτl₂.2⟩
    have hc : ∀ k, (fun _ : Fin 2 ↦ t) k ∈ Icc 0 δ₂ := fun _ ↦ htS.1
    obtain ⟨hπt, -⟩ := (p.deterred_identical_iff_σstar hN hNP hδ₂ hc 0).1 (htS.2.2 0)
    -- `σ_{δ₁}(t) > σ_{δ₂}(t)`: `σ_δ(t) = s(t)/s(δ)`, and `s` rises on `[0, τ^s]`
    have ht0 : t ∈ Ioo 0 1 := ⟨hτl₂.1, hle.trans_lt hδ₁'.2⟩
    have hs := p.barrierStrength_pos ht0 one_pos one_lt_two
    have hs₁ := p.barrierStrength_pos hδ₁' one_pos one_lt_two
    have hsmono := (p.barrierStrength_peak one_pos one_lt_two).2.2.1
      ⟨hδ₁.le, hδs₁⟩ ⟨hδ₂.1.le, hδs⟩ hδ₁₂
    have e₁ := p.barrierStrength_div_eq_σ hδ₁' ⟨ht0.1.le, ht0.2⟩ one_pos one_lt_two
    have e₂ := p.barrierStrength_div_eq_σ hδ₂ ⟨ht0.1.le, ht0.2⟩ one_pos one_lt_two
    have hσlt : p.σ δ₂ t < p.σ δ₁ t := by
      rw [← e₁, ← e₂, oligFullStrength, oligFullStrength]
      exact div_lt_div_of_pos_left hs hs₁ hsmono
    have ht1 := p.common_deterring_of hN hNP hδ₁' ⟨ht0.1.le, hle⟩ hπt (by linarith)
    rw [hS₁] at ht1
    refine lt_of_le_of_ne ht1.1 fun heq ↦ ?_
    rw [heq] at hσl₁
    linarith

/-- **STEP-12** (proof of Proposition 3, `prop:symmetric_peace`, part 3). Nation `i` satisfies
`C_i(x)` at a common peace income `x` if `λ_i < x` and `(ω_i − x)/(x − λ_i) ≤ s̄_j/s̄_i`: it is
deterred by its rival's full army at the peace income `x`. -/
def BracketCond (δ : ℝ) (N P : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) : Prop :=
  p.lamAsym N P i < x ∧
    (p.ωAsym N P i - x) / (x - p.lamAsym N P i) ≤
      p.oligFullStrength δ (N i.rev) (P i.rev) / p.oligFullStrength δ (N i) (P i)

/-- **STEP-12** (auxiliary). `ν ↦ ν^(ν^s) (1−ν)^(1−ν^s)` is strictly increasing on `(0, ν^s]`: its
logarithm is `ν^s ln ν^s + (1−ν^s) ln(1−ν^s) − Λ(ν)` and `Λ` falls there (RES-17, part 2). -/
theorem strengthProfile_strictMonoOn : StrictMonoOn p.strengthProfile (Ioc 0 p.νbar) := by
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hb1' : p.νbar < 1 := by linarith [p.ρ_pos]
  have hpos : ∀ y ∈ Ioc 0 p.νbar, 0 < p.strengthProfile y := fun y hy ↦ by
    have : 0 < 1 - y := by linarith [hy.2]
    have := hy.1
    rw [strengthProfile]; positivity
  -- `ln(ν^(ν^s) (1−ν)^(1−ν^s)) = ν^s ln ν^s + (1−ν^s) ln(1−ν^s) − Λ(ν)`
  have e : ∀ y ∈ Ioc 0 p.νbar, Real.log (p.strengthProfile y) =
      p.νbar * Real.log p.νbar + (1 - p.νbar) * Real.log (1 - p.νbar) - p.Λ y := fun y hy ↦ by
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    rw [strengthProfile, Λ, Real.log_mul (Real.rpow_pos_of_pos hy.1 _).ne'
      (Real.rpow_pos_of_pos hy1 _).ne', Real.log_rpow hy.1, Real.log_rpow hy1,
      Real.log_div (by linarith) hy1.ne', Real.log_div hb0.ne' hy.1.ne']
    ring
  intro a ha b hb hab
  rw [← Real.log_lt_log_iff (hpos a ha) (hpos b hb), e a ha, e b hb]
  linarith [p.prop_strength_part2.1 ha hb hab]

/-- **STEP-12** (auxiliary). For `0 < N < P` and `δ ∈ (0,1)`,
`s̄^O = κ_δ P ν^(ν^s) (1−ν)^(1−ν^s)` with `κ_δ > 0` (RES-31). -/
theorem oligFullStrength_eq_profile {δ N P : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    p.oligFullStrength δ N P = p.κδ δ * P * p.strengthProfile (N / P) ∧ 0 < p.κδ δ := by
  obtain ⟨-, -, -, -, h, hκ⟩ := p.asym_payoffs_eq (N := fun _ ↦ N) (P := fun _ ↦ P)
    (fun _ ↦ hN) (fun _ ↦ hNP) hδ 0
  exact ⟨h, hκ⟩

/-- **STEP-12** (auxiliary). For `ρ > 1/2` and `0 < u < v < 1`:
`(v/(2−v))^(1−ρ) (u/(1−u))^ρ < (u/(2−u))^(1−ρ) (v/(1−v))^ρ`. With `r = (v/(2−v))/(u/(2−u)) > 1`,
`v/(1−v) ≥ r u/(1−u)` and `r^(1−ρ) < r^ρ`. -/
theorem lam_cross_aux {ρ u v : ℝ} (hρ : 1 / 2 < ρ) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    (v / (2 - v)) ^ (1 - ρ) * (u / (1 - u)) ^ ρ < (u / (2 - u)) ^ (1 - ρ) * (v / (1 - v)) ^ ρ := by
  have h2u : 0 < 2 - u := by linarith
  have h2v : 0 < 2 - v := by linarith
  have h1u : 0 < 1 - u := by linarith
  have h1v : 0 < 1 - v := by linarith
  have hA0 : 0 < u / (2 - u) := div_pos hu h2u
  have hB0 : 0 < u / (1 - u) := div_pos hu h1u
  obtain ⟨r, hr⟩ : ∃ r, r = v / (2 - v) / (u / (2 - u)) := ⟨_, rfl⟩
  have hr1 : 1 < r := by
    rw [hr, one_lt_div hA0, div_lt_div_iff₀ h2u h2v]; nlinarith
  have hra : v / (2 - v) = r * (u / (2 - u)) := by rw [hr, div_mul_cancel₀ _ hA0.ne']
  have hrb : r * (u / (1 - u)) ≤ v / (1 - v) := by
    have e : v / (2 - v) / (u / (2 - u)) * (u / (1 - u)) =
        v * (2 - u) / ((2 - v) * (1 - u)) := by
      field_simp
    rw [hr, e, div_le_div_iff₀ (mul_pos h2v h1u) h1v]
    nlinarith [mul_pos (hu.trans huv) (sub_pos.2 huv)]
  have hrρ : r ^ (1 - ρ) < r ^ ρ := Real.rpow_lt_rpow_of_exponent_lt hr1 (by linarith)
  have hb : r ^ ρ * (u / (1 - u)) ^ ρ ≤ (v / (1 - v)) ^ ρ := by
    rw [← Real.mul_rpow (by linarith) hB0.le]
    exact Real.rpow_le_rpow (by positivity) hrb (by linarith)
  rw [hra, Real.mul_rpow (by linarith) hA0.le]
  have hA : 0 < (u / (2 - u)) ^ (1 - ρ) := Real.rpow_pos_of_pos hA0 _
  have hB : 0 < (u / (1 - u)) ^ ρ := Real.rpow_pos_of_pos hB0 _
  calc r ^ (1 - ρ) * (u / (2 - u)) ^ (1 - ρ) * (u / (1 - u)) ^ ρ
      < r ^ ρ * (u / (2 - u)) ^ (1 - ρ) * (u / (1 - u)) ^ ρ :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hrρ hA) hB
    _ = (u / (2 - u)) ^ (1 - ρ) * (r ^ ρ * (u / (1 - u)) ^ ρ) := by ring
    _ ≤ (u / (2 - u)) ^ (1 - ρ) * (v / (1 - v)) ^ ρ := mul_le_mul_of_nonneg_left hb hA.le

/-- **STEP-12** (auxiliary). At equal populations the rival's factor of `λ_i` is
`ν_j P_j/(P_i + P_j(1−ν_j)) = ν_j/(2−ν_j)`. -/
theorem rival_share_eq {M Q Q' : ℝ} (hQ : 0 < Q) (hQQ : Q' = Q) :
    M / Q * Q / (Q' + Q * (1 - M / Q)) = M / Q / (2 - M / Q) := by
  rw [hQQ, div_mul_cancel₀ _ hQ.ne', show Q + Q * (1 - M / Q) = Q * (2 - M / Q) by ring,
    div_mul_eq_div_div]

/-- **STEP-12**. Assume (POP). Let `P₁ = P₂`, `0 < ν₁ < ν₂ ≤ ν^s` (nation `0` is the narrower),
`δ ∈ (0,1)` and `x ∈ (0,1]`. Then `C₂(x)` implies `C₁(x)`; and as a function of `N₂` with `N₁`
fixed, over `ν₂ ∈ (0, ν^s]`, the left-hand side of `C₂(x)` is strictly increasing (where
`λ₂ < x`) and its right-hand side strictly decreasing. -/
theorem prop_symmetric_peace_step3 (hPOP : p.POP) {N P : Fin 2 → ℝ} {δ x : ℝ} (hP : 0 < P 0)
    (hPP : P 0 = P 1) (hN₀ : 0 < N 0) (hν : N 0 / P 0 < N 1 / P 1) (hν₂ : N 1 / P 1 ≤ p.νbar)
    (hδ : δ ∈ Ioo 0 1) (hx : x ∈ Ioc 0 1) :
    (p.BracketCond δ N P 1 x → p.BracketCond δ N P 0 x) ∧
    StrictMonoOn (fun M ↦ (p.ωAsym ![N 0, M] P 1 - x) / (x - p.lamAsym ![N 0, M] P 1))
      {M | M / P 1 ∈ Ioc 0 p.νbar ∧ p.lamAsym ![N 0, M] P 1 < x} ∧
    StrictAntiOn (fun M ↦ p.oligFullStrength δ (N 0) (P 0) / p.oligFullStrength δ M (P 1))
      (Ioc 0 (p.νbar * P 1)) := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hb1' : p.νbar < 1 := by linarith
  have hP1 : 0 < P 1 := hPP ▸ hP
  have hν₀ : 0 < N 0 / P 0 := div_pos hN₀ hP
  have hν₁1 : N 1 / P 1 < 1 := hν₂.trans_lt hb1'
  have hν₀1 : N 0 / P 0 < 1 := hν.trans hν₁1
  have hN₁ : 0 < N 1 := by
    have := hν₀.trans hν; rwa [div_pos_iff_of_pos_right hP1] at this
  have hNP : ∀ k, N k < P k := by
    intro k; fin_cases k
    · exact (div_lt_one hP).1 hν₀1
    · exact (div_lt_one hP1).1 hν₁1
  have hNk : ∀ k, 0 < N k := by intro k; fin_cases k; exacts [hN₀, hN₁]
  have hr0 : (0 : Fin 2).rev = 1 := rfl
  have hr1 : (1 : Fin 2).rev = 0 := rfl
  have hspos : ∀ y ∈ Ioc 0 p.νbar, 0 < p.strengthProfile y := fun y hy ↦ by
    have : 0 < 1 - y := by linarith [hy.2]
    have := hy.1
    rw [strengthProfile]; positivity
  have hx1 := hx.2
  refine ⟨fun ⟨hl1, hC1⟩ ↦ ?_, ?_, ?_⟩
  · obtain ⟨-, hω0, -, -, -, -⟩ := p.asym_payoffs_eq hNk hNP hδ 0
    obtain ⟨hs0, hκ⟩ := p.oligFullStrength_eq_profile hδ hN₀ (hNP 0)
    obtain ⟨hs1, -⟩ := p.oligFullStrength_eq_profile hδ hN₁ (hNP 1)
    -- `ω₀ < ω₁`
    have hωlt : p.ωAsym N P 0 < p.ωAsym N P 1 := by
      simp only [ωAsym, hr0, hr1]
      have h0 : 0 < 1 - N 0 / P 0 := by linarith
      have h1 : 0 < 1 - N 1 / P 1 := by linarith
      refine Real.rpow_lt_rpow (by positivity) ?_ hρ
      have e0 : P 1 / (P 0 * (1 - N 0 / P 0)) = 1 / (1 - N 0 / P 0) := by
        rw [← hPP]; field_simp
      have e1 : P 0 / (P 1 * (1 - N 1 / P 1)) = 1 / (1 - N 1 / P 1) := by
        rw [hPP]; field_simp
      rw [e0, e1]
      have : 1 - N 1 / P 1 < 1 - N 0 / P 0 := by linarith
      gcongr
    -- `λ₀ < λ₁` (POP: `ρ > 1/2`)
    have hllt : p.lamAsym N P 0 < p.lamAsym N P 1 := by
      simp only [lamAsym, hr0, hr1]
      rw [rival_share_eq hP1 hPP, rival_share_eq hP hPP.symm, mul_assoc, mul_assoc]
      exact mul_lt_mul_of_pos_left (lam_cross_aux (by unfold POP at hPOP; linarith) hν₀ hν hν₁1)
        (div_pos hρ hρ1)
    -- `s̄₀ < s̄₁`
    have hslt : p.oligFullStrength δ (N 0) (P 0) < p.oligFullStrength δ (N 1) (P 1) := by
      have hP01 : p.κδ δ * P 1 = p.κδ δ * P 0 := by rw [hPP]
      rw [hs0, hs1, hP01]
      exact mul_lt_mul_of_pos_left (p.strengthProfile_strictMonoOn ⟨hν₀, (hν.trans_le hν₂).le⟩
        ⟨hν₀.trans hν, hν₂⟩ hν) (by positivity)
    have hs0pos : 0 < p.oligFullStrength δ (N 0) (P 0) := p.barrierStrength_pos hδ hN₀ (hNP 0)
    simp only [BracketCond, hr0, hr1] at hC1 ⊢
    refine ⟨hllt.trans hl1, ?_⟩
    have hd0 : 0 < x - p.lamAsym N P 0 := by linarith
    have hd1 : 0 < x - p.lamAsym N P 1 := by linarith
    have hf : (p.ωAsym N P 0 - x) / (x - p.lamAsym N P 0) ≤
        (p.ωAsym N P 1 - x) / (x - p.lamAsym N P 1) := by
      rw [div_le_div_iff₀ hd0 hd1]
      have e1 := mul_le_mul_of_nonneg_right (by linarith : p.ωAsym N P 0 - x ≤
        p.ωAsym N P 1 - x) hd1.le
      have e2 := mul_le_mul_of_nonneg_left (by linarith : x - p.lamAsym N P 1 ≤
        x - p.lamAsym N P 0) (by linarith : (0 : ℝ) ≤ p.ωAsym N P 1 - x)
      linarith
    have hss : p.oligFullStrength δ (N 0) (P 0) / p.oligFullStrength δ (N 1) (P 1) ≤
        p.oligFullStrength δ (N 1) (P 1) / p.oligFullStrength δ (N 0) (P 0) := by
      rw [div_le_div_iff₀ (hs0pos.trans hslt) hs0pos]
      exact mul_self_le_mul_self hs0pos.le hslt.le
    linarith
  · rintro a ⟨ha, hal⟩ b ⟨hb, hbl⟩ hab
    have hpa : 0 < a := by have := ha.1; rwa [div_pos_iff_of_pos_right hP1] at this
    have ha1 : a / P 1 < 1 := ha.2.trans_lt hb1'
    have hb1 : b / P 1 < 1 := hb.2.trans_lt hb1'
    have hNa : ∀ k, 0 < (![N 0, a] : Fin 2 → ℝ) k := by
      intro k; fin_cases k; exacts [hN₀, hpa]
    have hNPa : ∀ k, (![N 0, a] : Fin 2 → ℝ) k < P k := by
      intro k; fin_cases k
      · exact hNP 0
      · exact (div_lt_one hP1).1 ha1
    obtain ⟨-, hωa, -, -, -, -⟩ := p.asym_payoffs_eq hNa hNPa hδ 1
    have hab' : a / P 1 < b / P 1 := div_lt_div_of_pos_right hab hP1
    have h1a : 0 < 1 - a / P 1 := by linarith
    have h1b : 0 < 1 - b / P 1 := by linarith
    have hωlt : p.ωAsym ![N 0, a] P 1 < p.ωAsym ![N 0, b] P 1 := by
      simp only [ωAsym, hr1, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine Real.rpow_lt_rpow (by positivity) ?_ hρ
      gcongr
    have hlle : p.lamAsym ![N 0, a] P 1 ≤ p.lamAsym ![N 0, b] P 1 := by
      simp only [lamAsym, hr1, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hν0' : 0 < 1 - N 0 / P 0 := by linarith
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hρ.le)
        (by positivity)
      rw [div_le_div_iff₀ h1a h1b]
      nlinarith
    simp only
    have hda : 0 < x - p.lamAsym ![N 0, a] P 1 := by linarith
    have hdb : 0 < x - p.lamAsym ![N 0, b] P 1 := by linarith
    rw [div_lt_div_iff₀ hda hdb]
    have e1 := mul_le_mul_of_nonneg_left (by linarith : x - p.lamAsym ![N 0, b] P 1 ≤
      x - p.lamAsym ![N 0, a] P 1) (by linarith : (0 : ℝ) ≤ p.ωAsym ![N 0, a] P 1 - x)
    have e2 := mul_lt_mul_of_pos_right (by linarith : p.ωAsym ![N 0, a] P 1 - x <
      p.ωAsym ![N 0, b] P 1 - x) hda
    linarith
  · intro a ha b hb hab
    have hs0pos : 0 < p.oligFullStrength δ (N 0) (P 0) := p.barrierStrength_pos hδ hN₀ (hNP 0)
    have hbP : b < P 1 := hb.2.trans_lt (by nlinarith)
    have haP : a < P 1 := hab.trans hbP
    obtain ⟨ea, hκ⟩ := p.oligFullStrength_eq_profile hδ ha.1 haP
    obtain ⟨eb, -⟩ := p.oligFullStrength_eq_profile hδ hb.1 hbP
    have hmem : ∀ y ∈ Ioc 0 (p.νbar * P 1), y / P 1 ∈ Ioc 0 p.νbar := fun y hy ↦
      ⟨div_pos hy.1 hP1, (div_le_iff₀ hP1).2 hy.2⟩
    have hsa : 0 < p.oligFullStrength δ a (P 1) := by
      rw [ea]; have := hspos _ (hmem a ha); positivity
    simp only
    refine div_lt_div_of_pos_left hs0pos hsa ?_
    rw [ea, eb]
    exact mul_lt_mul_of_pos_left (p.strengthProfile_strictMonoOn (hmem a ha) (hmem b hb)
      (div_lt_div_of_pos_right hab hP1)) (by positivity)

/-- **RES-29** (Section 4.3, `subsec:olig_olig`, Proposition 3, `prop:symmetric_peace`; proof
in Appendix B.6, `appendix:symmetric_peace`), part 1, first claim. Assume (POP), A3
(`0 < δ ≤ τ^s`) and free exit at some tax (A5), and let two identical oligarchies (A8) with
`0 < N < P` face each other. There is peace iff `π(δ) ≥ (ω+λ)/2`, with `ν = N/P`. -/
theorem prop_symmetric_peace_part1_1 (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    (p.contest (identicalOligarchies N P δ)).Peace ↔
      (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π δ :=
  (p.symmetric_peace_condition hPOP hN hNP hδ hδs hτ₀ hA5).1

/-- **RES-29**, part 1, second claim. If there is peace, the equilibrium armament is `(τ̲, τ̲)`,
where `τ̲ ∈ (0, δ]` is the smallest deterring common tax. -/
theorem prop_symmetric_peace_part1_2 (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeace : (p.contest (identicalOligarchies N P δ)).Peace) :
    ∃ τl ∈ Ioc 0 δ,
      IsLeast {τ | τ ∈ Icc 0 δ ∧
        (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} τl ∧
      (p.contest (identicalOligarchies N P δ)).IsEquilibriumArmament fun _ ↦ τl := by
  obtain ⟨h1, h2, h3⟩ := p.τlow_spec hPOP hN hNP hδ hδs hτ₀ hA5 hpeace
  exact ⟨_, h2, h1, h3⟩

/-- **RES-29**, part 1, third claim. Wherever there is peace, the workers of both nations earn
less after a war, whoever wins, than at any tax `τ ≤ δ`: after a war every worker earns
`w(0,N;2P)`, since both elites have `N` firms (DEF-16). -/
theorem prop_symmetric_peace_part1_3 (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeace : (p.contest (identicalOligarchies N P δ)).Peace) :
    ∀ τ ∈ Icc 0 δ, p.wage 0 N (2 * P) < p.wage τ N P :=
  p.symmetric_peace_workers hPOP hN hNP hδ hδs hτ₀ hA5 hpeace

/-- **RES-29**, part 2 (proof in Appendix B.7, `appendix:oo_asym`). Between identical
oligarchies, `π(δ) − (ω+λ)/2` decreases in `ν`, `δ`, `η` and increases in `γ`; under (POP), A3
and free exit, where there is peace, `τ̲` increases strictly in `ν` and in `δ` (AUD-06). -/
theorem prop_symmetric_peace_part2 (hPOP : p.POP) :
    ((∀ δ ∈ Ioo (0 : ℝ) 1, StrictAntiOn (fun ν ↦ p.symMargin ν δ) (Ioo 0 1)) ∧
      (∀ ν ∈ Ioo (0 : ℝ) 1, StrictAntiOn (fun δ ↦ p.symMargin ν δ) (Ioo 0 1)) ∧
      (∀ ν ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ (e₁ e₂ : ℝ) (h₁ : e₁ ∈ Ioo 0 1)
        (h₂ : e₂ ∈ Ioo 0 1), e₁ < e₂ →
          (p.withη e₂ h₂).symMargin ν δ < (p.withη e₁ h₁).symMargin ν δ) ∧
      ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ (g₁ g₂ : ℝ) (h₁ : g₁ ∈ Ioo 0 1)
        (h₂ : g₂ ∈ Ioo 0 1), g₁ < g₂ →
          (p.withγ g₁ h₁).symMargin ν δ < (p.withγ g₂ h₂).symMargin ν δ) ∧
    (∀ {N₁ P₁ N₂ P₂ δ τ₁ τ₂ : ℝ}, 0 < N₁ → N₁ < P₁ → 0 < N₂ → N₂ < P₂ → N₁ / P₁ < N₂ / P₂ →
      δ ∈ Ioo 0 1 → δ ≤ p.τs → τ₁ ∈ Ico 0 1 → p.wage τ₁ N₁ P₁ ≤ p.barrierProfit τ₁ N₁ P₁ →
      τ₂ ∈ Ico 0 1 → p.wage τ₂ N₂ P₂ ≤ p.barrierProfit τ₂ N₂ P₂ →
      (p.contest (identicalOligarchies N₂ P₂ δ)).Peace →
      (p.contest (identicalOligarchies N₁ P₁ δ)).Peace ∧ p.τlow N₁ P₁ δ < p.τlow N₂ P₂ δ) ∧
    ∀ {N P δ₁ δ₂ τ₀ : ℝ}, 0 < N → N < P → 0 < δ₁ → δ₁ < δ₂ → δ₂ ≤ p.τs →
      τ₀ ∈ Ico 0 1 → p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P →
      (p.contest (identicalOligarchies N P δ₂)).Peace →
      (p.contest (identicalOligarchies N P δ₁)).Peace ∧ p.τlow N P δ₁ < p.τlow N P δ₂ :=
  ⟨p.prop_symmetric_peace_step2_1, p.prop_symmetric_peace_step2_2 hPOP⟩

/-- **RES-29**, part 3. Under (POP), with equal sizes and `ν₁ < ν₂ ≤ ν^s`, at a common peace
income: if the broader elite is deterred by its rival's full army, so is the narrower one, and
the broader elite becomes strictly harder to deter as `ν₂` rises. -/
theorem prop_symmetric_peace_part3 (hPOP : p.POP) {N P : Fin 2 → ℝ} {δ x : ℝ} (hP : 0 < P 0)
    (hPP : P 0 = P 1) (hN₀ : 0 < N 0) (hν : N 0 / P 0 < N 1 / P 1) (hν₂ : N 1 / P 1 ≤ p.νbar)
    (hδ : δ ∈ Ioo 0 1) (hx : x ∈ Ioc 0 1) :
    (p.BracketCond δ N P 1 x → p.BracketCond δ N P 0 x) ∧
    StrictMonoOn (fun M ↦ (p.ωAsym ![N 0, M] P 1 - x) / (x - p.lamAsym ![N 0, M] P 1))
      {M | M / P 1 ∈ Ioc 0 p.νbar ∧ p.lamAsym ![N 0, M] P 1 < x} ∧
    StrictAntiOn (fun M ↦ p.oligFullStrength δ (N 0) (P 0) / p.oligFullStrength δ M (P 1))
      (Ioc 0 (p.νbar * P 1)) :=
  p.prop_symmetric_peace_step3 hPOP hP hPP hN₀ hν hν₂ hδ hx

/-! ### Size between oligarchies (Lemma B.10, `lem:size`) -/

/-- **STEP-13** (proof of Lemma B.10, `lem:size`). The constant
`C = (1−αη)(1−δ)^(−γη/(1−αη)) max{1, ψ(δ)/ψ(0)}`. -/
noncomputable def sizeConst (δ : ℝ) : ℝ :=
  (1 - p.α * p.η) * (1 - δ) ^ (-(p.γ * p.η / (1 - p.α * p.η))) * max 1 (p.ψ δ / p.ψ 0)

/-- **STEP-13**. The bound `C̄ = (1−αη)(1−τ^s)^(−γη/(1−αη)) max{1, (1−γ)/((1−α)η)}`. -/
noncomputable def sizeConstBar : ℝ :=
  (1 - p.α * p.η) * (1 - p.τs) ^ (-(p.γ * p.η / (1 - p.α * p.η))) *
    max 1 ((1 - p.γ) / ((1 - p.α) * p.η))

/-- **STEP-13** (auxiliary). For `δ ∈ (0,1)` and `τ ∈ [0, δ]`, `σ(τ) ≤ (τ/δ) C/(1−αη)`: the
second factor of (B.2) (`eq:strength-ratio`) is at most `(1−δ)^(−γη/(1−αη))`, and as `ψ` is affine,
`ψ(τ) ≥ min{ψ(0), ψ(δ)}`, so the third is at most `max{1, ψ(δ)/ψ(0)}`. -/
theorem σ_le_sizeConst {δ τ : ℝ} (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Icc 0 δ) :
    p.σ δ τ ≤ τ / δ * (p.sizeConst δ / (1 - p.α * p.η)) := by
  have hd := p.one_sub_αη_pos
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have h1τ : 0 < 1 - τ := by linarith [hτ.2, hδ.2]
  have he : 0 ≤ p.γ * p.η / (1 - p.α * p.η) := by
    have := p.γ_pos; have := p.η_pos; positivity
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hb1' : 0 ≤ 1 - p.νbar := by linarith [p.ρ_pos]
  have hb2 : 1 - p.νbar ≤ 1 := by linarith
  have hψτ := (p.ψ_bounds ⟨hτ.1, by linarith [hτ.2, hδ.2]⟩).1
  have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  have hψ0 := (p.ψ_bounds ⟨le_rfl, zero_le_one⟩).1
  -- the second factor: `((1−τ)/(1−δ))^e ≤ (1−δ)^(−e)`
  have h1 : ((1 - τ) / (1 - δ)) ^ (p.γ * p.η / (1 - p.α * p.η)) ≤
      (1 - δ) ^ (-(p.γ * p.η / (1 - p.α * p.η))) := by
    rw [Real.div_rpow h1τ.le h1δ.le, Real.rpow_neg h1δ.le, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one h1τ.le (by linarith [hτ.1]) he)
  -- the third factor: `ψ(τ) ≥ min{ψ(0), ψ(δ)}`, as `ψ` is affine
  set m := max 1 (p.ψ δ / p.ψ 0) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hratio : p.ψ δ / p.ψ τ ≤ m := by
    have haff : p.ψ τ = p.ψ 0 + τ * p.ψ' := by simp only [ψ, ψ']; ring
    have haffδ : p.ψ δ = p.ψ 0 + δ * p.ψ' := by simp only [ψ, ψ']; ring
    rcases le_total 0 p.ψ' with h | h
    · refine (div_le_div_of_nonneg_left hψδ.le hψ0 ?_).trans (le_max_right _ _)
      rw [haff]; nlinarith [hτ.1]
    · refine le_trans ?_ hm1
      rw [div_le_one hψτ, haff, haffδ]; nlinarith [hτ.2]
  have h2 : (p.ψ δ / p.ψ τ) ^ (1 - p.νbar) ≤ m := by
    calc (p.ψ δ / p.ψ τ) ^ (1 - p.νbar) ≤ m ^ (1 - p.νbar) :=
          Real.rpow_le_rpow (by positivity) hratio hb1'
      _ ≤ m ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hb2
      _ = m := Real.rpow_one m
  have hC : p.sizeConst δ / (1 - p.α * p.η) =
      (1 - δ) ^ (-(p.γ * p.η / (1 - p.α * p.η))) * m := by
    rw [sizeConst, ← hm]; field_simp
  rw [σ, hC, mul_assoc]
  have hτδ : 0 ≤ τ / δ := div_nonneg hτ.1 hδ.1.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hτδ

/-- **STEP-13** (auxiliary). Under A3, `C ≤ C̄`: `δ ≤ τ^s < 1` and
`ψ(δ) ≤ max{ψ(0), ψ(1)}` with `ψ(1) = 1−γ`. -/
theorem sizeConst_le {δ : ℝ} (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) :
    p.sizeConst δ ≤ p.sizeConstBar := by
  have hd := p.one_sub_αη_pos
  have hs1 := p.τs_spec.1
  have h1s : 0 < 1 - p.τs := sub_pos.2 hs1.2
  have he : 0 ≤ p.γ * p.η / (1 - p.α * p.η) := by
    have := p.γ_pos; have := p.η_pos; positivity
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have h1 : (1 - δ) ^ (-(p.γ * p.η / (1 - p.α * p.η))) ≤
      (1 - p.τs) ^ (-(p.γ * p.η / (1 - p.α * p.η))) :=
    Real.rpow_le_rpow_of_nonpos h1s (by linarith) (by linarith)
  -- `ψ(δ) ≤ max{ψ(0), ψ(1)}`, `ψ(1) = 1−γ`
  have hψ0 : p.ψ 0 = (1 - p.α) * p.η := (p.ψ_identities 0).1
  have h2 : max 1 (p.ψ δ / p.ψ 0) ≤ max 1 ((1 - p.γ) / ((1 - p.α) * p.η)) := by
    rw [hψ0]
    refine max_le (le_max_left _ _) ?_
    · rw [div_le_iff₀ ha]
      have hψ : p.ψ δ = (1 - p.α) * p.η * (1 - δ) + (1 - p.γ) * δ := rfl
      rcases le_total ((1 - p.α) * p.η) (1 - p.γ) with h | h
      · have : p.ψ δ ≤ 1 - p.γ := by rw [hψ]; nlinarith [hδ.1, hδ.2]
        calc p.ψ δ ≤ 1 - p.γ := this
          _ = (1 - p.γ) / ((1 - p.α) * p.η) * ((1 - p.α) * p.η) := (div_mul_cancel₀ _ ha.ne').symm
          _ ≤ max 1 ((1 - p.γ) / ((1 - p.α) * p.η)) * ((1 - p.α) * p.η) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
      · have : p.ψ δ ≤ (1 - p.α) * p.η := by rw [hψ]; nlinarith [hδ.1, hδ.2]
        calc p.ψ δ ≤ 1 * ((1 - p.α) * p.η) := by linarith
          _ ≤ max 1 ((1 - p.γ) / ((1 - p.α) * p.η)) * ((1 - p.α) * p.η) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le
  rw [sizeConst, sizeConstBar]
  have := Real.rpow_pos_of_pos (sub_pos.2 hδ.2) (-(p.γ * p.η / (1 - p.α * p.η)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hd.le) h2 (by positivity) (by positivity)

/-- **STEP-13**. Assume A3, with any elite shares, and let `r = P₂/P₁`. If the two oligarchies
are at peace, then `δ ≤ C/((1+r)^ρ − 1)`; and `C ≤ C̄`. Hence there is war whenever
`(1+r)^ρ > 1 + C̄/δ`, a threshold that depends on `δ` and the parameters only. -/
theorem lem_size_step1 {N P : Fin 2 → ℝ} {δ : ℝ} (hN : ∀ k, 0 < N k)
    (hNP : ∀ k, N k < P k) (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) :
    ((p.contest (oligarchies N P δ)).Peace →
      δ ≤ p.sizeConst δ / ((1 + P 1 / P 0) ^ p.ρ - 1)) ∧
    p.sizeConst δ ≤ p.sizeConstBar ∧
    (1 + p.sizeConstBar / δ < (1 + P 1 / P 0) ^ p.ρ → ¬ (p.contest (oligarchies N P δ)).Peace) := by
  have hρ := p.ρ_pos
  have hd := p.one_sub_αη_pos
  have hP0 : 0 < P 0 := (hN 0).trans (hNP 0)
  have hP1 : 0 < P 1 := (hN 1).trans (hNP 1)
  have hr : 0 < P 1 / P 0 := div_pos hP1 hP0
  have hden : 0 < (1 + P 1 / P 0) ^ p.ρ - 1 :=
    sub_pos.2 (Real.one_lt_rpow (by linarith) hρ)
  have hr0 : (0 : Fin 2).rev = 1 := rfl
  have hr1 : (1 : Fin 2).rev = 0 := rfl
  -- the main bound: `(1+r)^ρ − 1 ≤ C/δ`
  have hmain : (p.contest (oligarchies N P δ)).Peace →
      (1 + P 1 / P 0) ^ p.ρ - 1 ≤ p.sizeConst δ / δ := by
    rintro ⟨a, harms, hdet⟩
    have ha : ∀ k, a k ∈ Icc 0 δ := harms
    obtain ⟨hiff0, hl0, -⟩ := p.deterred_asym_iff hN hNP hδ ha 0
    obtain ⟨hiff1, hl1, -⟩ := p.deterred_asym_iff hN hNP hδ ha 1
    obtain ⟨-, hω0, -, hlp0, -, -⟩ := p.asym_payoffs_eq hN hNP hδ 0
    obtain ⟨-, hω1, -, hlp1, -, -⟩ := p.asym_payoffs_eq hN hNP hδ 1
    have D0 := hiff0.1 (hdet 0)
    have D1 := hiff1.1 (hdet 1)
    rw [hr0] at D0
    rw [hr1] at D1
    have hπl1 := hl1 (hdet 1)
    have hs0 : 0 < p.oligFullStrength δ (N 0) (P 0) := p.barrierStrength_pos hδ (hN 0) (hNP 0)
    have hs1 : 0 < p.oligFullStrength δ (N 1) (P 1) := p.barrierStrength_pos hδ (hN 1) (hNP 1)
    set s0 := p.oligFullStrength δ (N 0) (P 0) with hs0def
    set s1 := p.oligFullStrength δ (N 1) (P 1) with hs1def
    have ha1 : a 1 ∈ Ico 0 1 := ⟨(ha 1).1, (ha 1).2.trans_lt hδ.2⟩
    have hπ0 : p.π (a 0) ≤ 1 := p.π_le_one ⟨(ha 0).1, (ha 0).2.trans hδ.2.le⟩
    have hπ1 : p.π (a 1) ≤ 1 := p.π_le_one ⟨ha1.1, ha1.2.le⟩
    -- `σ(a₀) ∈ [0,1]` under A3
    obtain ⟨-, hσm, -, hσδ, -⟩ := p.σ_props hδ hδs
    have hσ0le : p.σ δ (a 0) ≤ 1 := by
      rw [← hσδ]; exact hσm.monotoneOn (ha 0) ⟨hδ.1.le, le_rfl⟩ (ha 0).2
    have hσ0 := p.σ_nonneg hδ (ha 0)
    have hσ1 := p.σ_nonneg hδ (ha 1)
    -- nation 1: `π(a₁) ≥ s̄₁/(s̄₀+s̄₁)`, so `a₁/(1−αη) ≤ s̄₀/s̄₁`
    have hP1bound : s1 < (s0 + s1) * p.π (a 1) := by
      have : p.σ δ (a 0) * s0 * (p.π (a 1) - p.lamAsym N P 1) ≤ s0 * p.π (a 1) := by
        have h := mul_le_mul_of_nonneg_right hσ0le (sub_pos.2 hπl1).le
        nlinarith
      nlinarith
    have hexp := (p.π_decline ha1).2.2.2.2.1
    have hπw := (p.π_decline ha1).2.2.2.1
    have hu : 0 < s0 / s1 := div_pos hs0 hs1
    have hexpu : Real.exp (-(s0 / s1)) < Real.exp (-(a 1 / (1 - p.α * p.η))) := by
      have h1 : Real.exp (-(s0 / s1)) ≤ s1 / (s0 + s1) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        have := Real.add_one_le_exp (s0 / s1)
        have e : (s1 / (s0 + s1))⁻¹ = s0 / s1 + 1 := by field_simp
        linarith
      have h2 : s1 / (s0 + s1) < p.π (a 1) := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    have hτbound : a 1 / (1 - p.α * p.η) < s0 / s1 := by
      have := Real.exp_lt_exp.1 hexpu; linarith
    -- nation 0: `ω₀ − 1 ≤ σ(a₁) s̄₁/s̄₀`
    have hπl0 := hl0 (hdet 0)
    have hω0bound : s0 * (p.ωAsym N P 0 - 1) ≤ p.σ δ (a 1) * s1 := by
      have h1 : s0 * (p.ωAsym N P 0 - 1) ≤ s0 * (p.ωAsym N P 0 - p.π (a 0)) :=
        mul_le_mul_of_nonneg_left (by linarith) hs0.le
      have h2 : p.σ δ (a 1) * s1 * (p.π (a 0) - p.lamAsym N P 0) ≤ p.σ δ (a 1) * s1 :=
        mul_le_of_le_one_right (by positivity) (by linarith)
      linarith
    -- `σ(a₁) ≤ (a₁/δ)·C/(1−αη) ≤ (C/δ)(s̄₀/s̄₁)`
    have hσb := p.σ_le_sizeConst hδ (ha 1)
    have hC0 : 0 ≤ p.sizeConst δ := by
      have := Real.rpow_pos_of_pos (sub_pos.2 hδ.2) (-(p.γ * p.η / (1 - p.α * p.η)))
      rw [sizeConst]
      exact mul_nonneg (by positivity) ((zero_le_one).trans (le_max_left _ _))
    have hσ' : p.σ δ (a 1) ≤ p.sizeConst δ / δ * (s0 / s1) := by
      refine hσb.trans ?_
      have e : a 1 / δ * (p.sizeConst δ / (1 - p.α * p.η)) =
          p.sizeConst δ / δ * (a 1 / (1 - p.α * p.η)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hτbound.le (div_nonneg hC0 hδ.1.le)
    -- `ω₀ ≥ (1+r)^ρ`
    have hωr : (1 + P 1 / P 0) ^ p.ρ ≤ p.ωAsym N P 0 := by
      simp only [ωAsym, hr0]
      have hν1 : 0 < 1 - N 0 / P 0 := by rw [sub_pos, div_lt_one hP0]; exact hNP 0
      have hν1' : 1 - N 0 / P 0 ≤ 1 := by linarith [div_pos (hN 0) hP0]
      refine Real.rpow_le_rpow (by positivity) ?_ hρ.le
      have : P 1 / P 0 ≤ P 1 / (P 0 * (1 - N 0 / P 0)) :=
        div_le_div_of_nonneg_left hP1.le (by positivity)
          (mul_le_of_le_one_right hP0.le hν1')
      linarith
    have : p.ωAsym N P 0 - 1 ≤ p.sizeConst δ / δ := by
      have h := hω0bound.trans (mul_le_mul_of_nonneg_right hσ' hs1.le)
      have e : p.sizeConst δ / δ * (s0 / s1) * s1 = s0 * (p.sizeConst δ / δ) := by
        field_simp
      rw [e] at h
      exact le_of_mul_le_mul_left h hs0
    linarith
  have hCC := p.sizeConst_le hδ hδs
  refine ⟨fun hp ↦ ?_, hCC, fun hlt hp ↦ ?_⟩
  · rw [le_div_iff₀ hden]
    have := hmain hp
    rw [le_div_iff₀ hδ.1] at this
    linarith
  · have h := hmain hp
    have : p.sizeConst δ / δ ≤ p.sizeConstBar / δ := div_le_div_of_nonneg_right hCC hδ.1.le
    linarith

/-- **RES-32** (Appendix B.7, `appendix:oo_asym`, Lemma B.10, `lem:size`). Under A3, with any
elite shares, peace between two oligarchies requires
`δ ≤ C̄/((1 + P₂/P₁)^ρ − 1)`, a capacity of at most the order `(P₂/P₁)^(−ρ)`; and at every
capacity `δ ∈ (0, τ^s]` there is a size ratio, independent of the elite shares, above which
there is war. -/
theorem lem_size :
    (∀ {N P : Fin 2 → ℝ} {δ : ℝ}, (∀ k, 0 < N k) → (∀ k, N k < P k) → δ ∈ Ioo 0 1 →
      δ ≤ p.τs → (p.contest (oligarchies N P δ)).Peace →
        δ ≤ p.sizeConstBar / ((1 + P 1 / P 0) ^ p.ρ - 1)) ∧
    ∀ δ ∈ Ioc 0 p.τs, ∃ r₀ : ℝ, ∀ {N P : Fin 2 → ℝ}, (∀ k, 0 < N k) → (∀ k, N k < P k) →
      r₀ < P 1 / P 0 → ¬ (p.contest (oligarchies N P δ)).Peace := by
  have hρ := p.ρ_pos
  refine ⟨fun {N P δ} hN hNP hδ hδs hp ↦ ?_, fun δ hδ ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := p.lem_size_step1 hN hNP hδ hδs
    have hP0 : 0 < P 0 := (hN 0).trans (hNP 0)
    have hP1 : 0 < P 1 := (hN 1).trans (hNP 1)
    have hden : 0 < (1 + P 1 / P 0) ^ p.ρ - 1 :=
      sub_pos.2 (Real.one_lt_rpow (by have := div_pos hP1 hP0; linarith) hρ)
    exact (h1 hp).trans (div_le_div_of_nonneg_right h2 hden.le)
  · have hδ' : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt p.τs_spec.1.2⟩
    have hCb : 0 ≤ p.sizeConstBar :=
      (p.sizeConst_le hδ' hδ.2).trans' (by
        have := Real.rpow_pos_of_pos (sub_pos.2 hδ'.2) (-(p.γ * p.η / (1 - p.α * p.η)))
        have := p.one_sub_αη_pos
        rw [sizeConst]
        exact mul_nonneg (by positivity) ((zero_le_one).trans (le_max_left _ _)))
    have hK : 0 < 1 + p.sizeConstBar / δ := by have := div_nonneg hCb hδ.1.le; linarith
    refine ⟨(1 + p.sizeConstBar / δ) ^ p.ρ⁻¹ - 1, fun {N P} hN hNP hr ↦ ?_⟩
    refine (p.lem_size_step1 hN hNP hδ' hδ.2).2.2 ?_
    have hbase : (1 + p.sizeConstBar / δ) ^ p.ρ⁻¹ < 1 + P 1 / P 0 := by linarith
    have := Real.rpow_lt_rpow (by positivity) hbase hρ
    rwa [Real.rpow_inv_rpow hK.le hρ.ne'] at this

end Params

end DemOlig
