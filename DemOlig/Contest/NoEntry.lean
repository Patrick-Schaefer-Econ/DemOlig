/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.OligOligCompStat
public import DemOlig.Contest.OligDem

/-!
# No entry under deterrence

Lemma B.15 (`lem:no_entry`, Appendix B.10, `appendix:no_entry`; Section 4.1,
`subsec:contest_setup`): at a tax with a high enough peace income, the elite's income falls in
the number of firms when the tax adjusts to hold the budget or the strength fixed, so that an
elite at peace gains nothing from admitting entrants. A tax "adjusting near `τ`" is a function
`t` of `u = ln N'`, continuous at `ln N` with `t(ln N) = τ`, solving the defining equation for
`u` near `ln N`.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

/-- **STEP-38** (auxiliary; ML-09). The implicit function of a separable equation
`G(t) + H(u) = G(τ) + H(u₀)`, with `G` strictly increasing and continuous on an open interval
around `τ`, differentiable at `τ` with a nonzero derivative `g`, and `H` differentiable at `u₀`
with derivative `h`: a solution `t` through `τ` exists near `u₀`, continuous at `u₀`, with
`t'(u₀) = g⁻¹ · (−h)`. -/
theorem exists_implicit_sep {G H : ℝ → ℝ} {a b τ u₀ g h : ℝ} (hτ : τ ∈ Ioo a b)
    (hGm : StrictMonoOn G (Ioo a b)) (hGc : ContinuousOn G (Ioo a b))
    (hG : HasDerivAt G g τ) (hg : g ≠ 0) (hH : HasDerivAt H h u₀) :
    ∃ t : ℝ → ℝ, t u₀ = τ ∧ ContinuousAt t u₀ ∧
      (∀ᶠ u in 𝓝 u₀, t u ∈ Ioo a b ∧ G (t u) + H u = G τ + H u₀) ∧
      HasDerivAt t (g⁻¹ * -h) u₀ := by
  obtain ⟨c, hac, hcτ⟩ := exists_between hτ.1
  obtain ⟨d, hτd, hdb⟩ := exists_between hτ.2
  have hsub : Icc c d ⊆ Ioo a b := fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  have hc' : c ∈ Ioo a b := ⟨hac, hcτ.trans hτ.2⟩
  have hd' : d ∈ Ioo a b := ⟨hτ.1.trans hτd, hdb⟩
  obtain ⟨Ginv, hGinv⟩ : ∃ f : ℝ → ℝ, f = Function.invFunOn G (Ioo a b) := ⟨_, rfl⟩
  have hev : ∀ᶠ y in 𝓝 (G τ), Ginv y ∈ Ioo a b ∧ G (Ginv y) = y := by
    filter_upwards [Ioo_mem_nhds (hGm hc' hτ hcτ) (hGm hτ hd' hτd)] with y hy
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Ioo (hcτ.trans hτd).le (hGc.mono hsub) hy
    rw [hGinv]
    exact Function.invFunOn_pos ⟨x, ⟨hac.trans hx.1, hx.2.trans hdb⟩, hxy⟩
  have hy₀ : Ginv (G τ) = τ := hGm.injOn hev.self_of_nhds.1 hτ hev.self_of_nhds.2
  have hlim : Tendsto (fun y ↦ G (Ginv y)) (𝓝 (G τ)) (𝓝 (G (Ginv (G τ)))) := by
    rw [hev.self_of_nhds.2]
    exact tendsto_id.congr' (hev.mono fun y hy ↦ hy.2.symm)
  have hcont : ContinuousAt Ginv (G τ) :=
    tendsto_of_strictMonoOn_comp ordConnected_Ioo hGm hev.self_of_nhds.1
      (hev.mono fun y hy ↦ hy.1) hlim
  have hinv : HasDerivAt Ginv g⁻¹ (G τ) :=
    HasDerivAt.of_local_left_inverse hcont (by rw [hy₀]; exact hG) hg (hev.mono fun y hy ↦ hy.2)
  have hH' : HasDerivAt (fun u ↦ G τ + H u₀ - H u) (-h) u₀ := hH.const_sub _
  have hH0 : G τ + H u₀ - H u₀ = G τ := by ring
  have hHt : Tendsto (fun u ↦ G τ + H u₀ - H u) (𝓝 u₀) (𝓝 (G τ)) := by
    have := hH'.continuousAt.tendsto
    rwa [hH0] at this
  have hd : HasDerivAt (fun u ↦ Ginv (G τ + H u₀ - H u)) (g⁻¹ * -h) u₀ :=
    hinv.comp_of_eq u₀ hH' hH0.symm
  refine ⟨fun u ↦ Ginv (G τ + H u₀ - H u), by simp only [hH0, hy₀], hd.continuousAt, ?_, hd⟩
  filter_upwards [hHt.eventually hev] with u hu
  exact ⟨hu.1, by rw [hu.2]; ring⟩

namespace Params

variable (p : Params)

/-- **STEP-38** (auxiliary). `σ(τ) > 0` for `δ, τ ∈ (0,1)`. -/
theorem σ_pos {δ τ : ℝ} (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Ioo 0 1) : 0 < p.σ δ τ := by
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hψτ := (p.ψ_bounds ⟨hτ.1.le, hτ.2.le⟩).1
  have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  have h0 := hτ.1
  have h1 := hδ.1
  rw [σ]
  positivity

/-- **STEP-38** (auxiliary). `s(t,M) = σ(t) s̄^O(M)` for `t ∈ [0,1)` and `0 < M < P`. -/
theorem barrierStrength_eq_σ_mul {δ t M P : ℝ} (hδ : δ ∈ Ioo 0 1) (ht : t ∈ Ico 0 1)
    (hM : 0 < M) (hMP : M < P) :
    p.barrierStrength t M P = p.σ δ t * p.oligFullStrength δ M P := by
  have hs : 0 < p.oligFullStrength δ M P := p.barrierStrength_pos hδ hM hMP
  rw [← p.barrierStrength_div_eq_σ hδ ht hM hMP, div_mul_cancel₀ _ hs.ne']

/-- **STEP-38** (auxiliary). `ln s(t,M) = ln σ(t) + ln s̄^O(M)` for `t ∈ (0,1)` and `0 < M < P`:
the strength separates into a function of the tax and a function of the firms. -/
theorem log_barrierStrength_sep {δ t M P : ℝ} (hδ : δ ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (hM : 0 < M) (hMP : M < P) :
    Real.log (p.barrierStrength t M P) =
      Real.log (p.σ δ t) + Real.log (p.oligFullStrength δ M P) := by
  have hs : 0 < p.oligFullStrength δ M P := p.barrierStrength_pos hδ hM hMP
  rw [p.barrierStrength_eq_σ_mul hδ ⟨ht.1.le, ht.2⟩ hM hMP,
    Real.log_mul (p.σ_pos hδ ht).ne' hs.ne']

/-- **STEP-38** (auxiliary). `ln s̄^O(M) = K + ν^s ln(M/P) + (1−ν^s) ln(1−M/P)` on `(0,P)`, with `K`
independent of `M` (RES-06). -/
theorem log_oligFullStrength_sep {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    ∃ K : ℝ, ∀ M, 0 < M → M < P → Real.log (p.oligFullStrength δ M P) =
      K + p.νbar * Real.log (M / P) + (1 - p.νbar) * Real.log (1 - M / P) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hψ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  have hκ := p.κ_pos
  have hδ0 := hδ.1
  refine ⟨Real.log (p.κ * P * δ * (1 - δ) ^ (p.γ * p.η / (1 - p.α * p.η)) *
    p.ψ δ ^ (-(1 - p.νbar))), fun M hM hMP ↦ ?_⟩
  have hν : 0 < M / P := div_pos hM hP
  have hν1 : 0 < 1 - M / P := by rw [sub_pos, div_lt_one hP]; exact hMP
  have e : p.oligFullStrength δ M P = (p.κ * P * δ * (1 - δ) ^ (p.γ * p.η / (1 - p.α * p.η)) *
      p.ψ δ ^ (-(1 - p.νbar))) * ((M / P) ^ p.νbar * (1 - M / P) ^ (1 - p.νbar)) := by
    rw [oligFullStrength, p.barrierStrength_eq ⟨hδ.1.le, hδ.2⟩ hM hMP]
    ring
  rw [e, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (x := (M / P) ^ p.νbar) (by positivity) (by positivity), Real.log_rpow hν,
    Real.log_rpow hν1]
  ring

/-- **STEP-38** (auxiliary). `∂ ln s̄^O/∂ ln N = (ν^s − ν)/(1 − ν)` at `0 < N < P`. -/
theorem hasDerivAt_log_oligFullStrength_firms {δ N P : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N)
    (hNP : N < P) :
    HasDerivAt (fun u ↦ Real.log (p.oligFullStrength δ (Real.exp u) P))
      ((p.νbar - N / P) / (1 - N / P)) (Real.log N) := by
  have hP : 0 < P := hN.trans hNP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hlogN : Real.log N < Real.log P := Real.log_lt_log hN hNP
  obtain ⟨K, hK⟩ := p.log_oligFullStrength_sep hδ hP
  have hin : HasDerivAt (fun u ↦ 1 - Real.exp u / P) (-(N / P)) (Real.log N) := by
    have h := ((Real.hasDerivAt_exp (Real.log N)).div_const P).const_sub 1
    rwa [Real.exp_log hN] at h
  have hin0 : 1 - Real.exp (Real.log N) / P ≠ 0 := by rw [Real.exp_log hN]; exact hν1.ne'
  have h := (((hasDerivAt_id (Real.log N)).sub_const (Real.log P)).const_mul p.νbar).add
    ((hin.log hin0).const_mul (1 - p.νbar))
  refine ((h.const_add K).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iio_mem_nhds hlogN] with u hu
    have he : Real.exp u < P := by rw [← Real.exp_log hP]; exact Real.exp_lt_exp.2 hu
    rw [hK _ (Real.exp_pos u) he, Real.log_div (Real.exp_pos u).ne' hP.ne', Real.log_exp]
    simp only [Pi.add_apply, id]
    ring
  · rw [Real.exp_log hN]
    field_simp
    ring

/-- **STEP-38** (auxiliary). `G = logBudgetTax` has the derivative `(1 − ε_τ)/(τ(1−τ))` on
`(0,1)` (RES-12). -/
theorem hasDerivAt_logBudgetTax {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    HasDerivAt p.logBudgetTax ((1 - p.ετ τ) / (τ * (1 - τ))) τ := by
  refine ((p.hasDerivAt_log_barrierProfit_tax hτ hN hNP).2.sub_const
    (p.logBudgetFirms N P)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
  rw [p.log_budget_sep ht hN hNP]
  ring

/-- **STEP-38** (auxiliary). `Φ(e^u) = logBudgetFirms (e^u) P` has the derivative `1 − ε_N` at
`ln N` (RES-12). -/
theorem hasDerivAt_logBudgetFirms {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    HasDerivAt (fun u ↦ p.logBudgetFirms (Real.exp u) P) (1 - p.εN (N / P)) (Real.log N) := by
  refine (((p.hasDerivAt_log_barrierProfit_firms ⟨hτ.1.le, hτ.2⟩ hN hNP).2 hτ.1).sub_const
    (p.logBudgetTax τ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (Real.log_lt_log hN hNP)] with u hu
  have hP : 0 < P := hN.trans hNP
  have he : Real.exp u < P := by rw [← Real.exp_log hP]; exact Real.exp_lt_exp.2 hu
  rw [p.log_budget_sep hτ (Real.exp_pos u) he]
  ring

/-- **STEP-38** (auxiliary). `ln Π` separates in the tax and the firms (RES-12). -/
theorem log_barrierProfit_sep {t τ M N P : ℝ} (ht : t ∈ Ico 0 1) (hτ : τ ∈ Ico 0 1) (hM : 0 < M)
    (hMP : M < P) (hN : 0 < N) (hNP : N < P) :
    Real.log (p.barrierProfit t M P) = Real.log (p.barrierProfit t N P) +
      Real.log (p.barrierProfit τ M P) - Real.log (p.barrierProfit τ N P) := by
  rw [p.log_barrierProfit_eq ht hM hMP, p.log_barrierProfit_eq ht hN hNP,
    p.log_barrierProfit_eq hτ hM hMP, p.log_barrierProfit_eq hτ hN hNP]
  ring

/-- **STEP-38** (auxiliary). The chain rule for `ln Π` along a tax `t(u)` through `τ`, equation
(B.13) (`eq:pf_elast`): `d ln Π(t(u), e^u; P)/du = −ε_τ/(τ(1−τ)) · t' − ε_N` at `u = ln N`. -/
theorem hasDerivAt_log_barrierProfit_along {t : ℝ → ℝ} {τ N P d : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hN : 0 < N) (hNP : N < P) (ht0 : t (Real.log N) = τ) (hd : HasDerivAt t d (Real.log N))
    (hmem : ∀ᶠ u in 𝓝 (Real.log N), t u ∈ Ioo 0 1) :
    HasDerivAt (fun u ↦ Real.log (p.barrierProfit (t u) (Real.exp u) P))
      (-(p.ετ τ / (τ * (1 - τ))) * d + -p.εN (N / P)) (Real.log N) := by
  have hP : 0 < P := hN.trans hNP
  have hτ' : τ ∈ Ico 0 1 := ⟨hτ.1.le, hτ.2⟩
  have hA := (p.hasDerivAt_log_barrierProfit_tax hτ hN hNP).1.comp_of_eq (Real.log N) hd ht0.symm
  have hC := (p.hasDerivAt_log_barrierProfit_firms hτ' hN hNP).1
  refine ((hA.add hC).sub_const (Real.log (p.barrierProfit τ N P))).congr_of_eventuallyEq ?_
  filter_upwards [hmem, Iio_mem_nhds (Real.log_lt_log hN hNP)] with u hu hu'
  have he : Real.exp u < P := by rw [← Real.exp_log hP]; exact Real.exp_lt_exp.2 hu'
  rw [p.log_barrierProfit_sep ⟨hu.1.le, hu.2⟩ hτ' (Real.exp_pos u) he hN hNP]
  rfl

/-- **STEP-38** (auxiliary). At a given tax, `Π` falls strictly in the number of firms (RES-12). -/
theorem barrierProfit_lt_of_firms {τ N N' P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNN' : N < N')
    (hN'P : N' < P) : p.barrierProfit τ N' P < p.barrierProfit τ N P := by
  have hNP : N < P := hNN'.trans hN'P
  have hN' : 0 < N' := hN.trans hNN'
  have hP : 0 < P := hN.trans hNP
  have hρ := p.ρ_pos
  have h1 : N / P < N' / P := div_lt_div_of_pos_right hNN' hP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N' / P := by rw [sub_pos, div_lt_one hP]; exact hN'P
  have hν2 : 0 < 1 - N / P := by linarith
  have hodds : (N / P) / (1 - N / P) < (N' / P) / (1 - N' / P) := by
    rw [div_lt_div_iff₀ hν2 hν1]
    nlinarith
  have hl := Real.log_lt_log (div_pos hν hν2) hodds
  rw [← Real.log_lt_log_iff (p.barrierProfit_pos hτ hN' hN'P) (p.barrierProfit_pos hτ hN hNP),
    p.log_barrierProfit_eq hτ hN' hN'P, p.log_barrierProfit_eq hτ hN hNP]
  nlinarith

/-- **STEP-38** (proof of Lemma B.15, `lem:no_entry`, step 1), part 1. Assume (POP). For
`τ ∈ (0,1)` with `π(τ) ≥ 2^(ρ−1)`: `ε_π(τ) ≤ 0.16`, `ε_τ(τ) ≤ 0.16 < ρ < ε_N(ν)` for every
`ν ∈ (0,1)`, `ε_σ(τ) ≥ 0.8`, and hence `τ < τ^s` and `τ < τ^R`. -/
theorem lem_no_entry_step1_1 (hPOP : p.POP) {τ : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hπ : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ) :
    p.επ τ ≤ 0.16 ∧ p.ετ τ ≤ 0.16 ∧ 0.16 < p.ρ ∧ (∀ ν ∈ Ioo (0 : ℝ) 1, p.ρ < p.εN ν) ∧
      0.8 ≤ p.εσ τ ∧ τ < p.τs ∧ τ < p.τR := by
  have hρ45 : 4 / 5 ≤ p.ρ := hPOP
  have hρ := p.ρ_pos
  -- Lemma B.1 (`lem:low_taxes`): `ε_π < 0.16` and `ε_σ > 0.8`
  obtain ⟨hs, hcap, hconst, hεσ8⟩ := (p.lem_low_taxes hτ).2 hPOP hπ
  have hεπ : p.επ τ ≤ 0.16 := by linarith
  obtain ⟨-, -, -, -, -, hετ, hTle, -⟩ := p.elasticities_eq hτ
  have hT : 0 < p.taxRatio τ := by
    have := hτ.1
    have h1 : 0 < 1 - τ := sub_pos.2 hτ.2
    have hd := p.one_sub_αη_pos
    rw [taxRatio]
    positivity
  have hπ0 : 0 < p.επ τ := hT.trans_le hTle
  have hετle : p.ετ τ ≤ 0.16 := by
    rw [hετ]
    have : (1 - τ) * p.επ τ ≤ 1 * p.επ τ :=
      mul_le_mul_of_nonneg_right (by linarith [hτ.1]) hπ0.le
    linarith
  have hεN : ∀ ν ∈ Ioo (0 : ℝ) 1, p.ρ < p.εN ν := by
    intro ν hν
    have h1 : 0 < 1 - ν := sub_pos.2 hν.2
    rw [εN, lt_div_iff₀ h1]
    nlinarith [hν.1, hρ]
  have hεσ : 0.8 ≤ p.εσ τ := hεσ8.le
  have hτs : τ < p.τs := by
    obtain ⟨hs0, hs1⟩ := p.τs_spec
    by_contra! h
    have hm := p.scaledBracket_props.2.2.1.monotoneOn ⟨hs0.1.le, hs0.2⟩ ⟨hτ.1.le, hτ.2⟩ h
    rw [εσ] at hεσ
    linarith
  have hτR : τ < p.τR := by
    obtain ⟨hR0, hR1⟩ := p.τR_spec
    by_contra! h
    have hm := p.ετ_strictMonoOn.2.monotoneOn ⟨hR0.1.le, hR0.2.le⟩ ⟨hτ.1.le, hτ.2.le⟩ h
    linarith
  exact ⟨hεπ, hετle, by linarith, hεN, hεσ, hτs, hτR⟩

/-- **STEP-38**, part 2. At a constant budget: under the hypotheses of part 1 and `0 < N < P`,
the tax `t(N')` near `τ` with `B(t(N'),N') = B(τ,N)` exists, and
`d ln Π(t(N'),N';P)/d ln N' = (ε_τ(τ) − ε_N(ν))/(1 − ε_τ(τ)) < 0` at `N' = N`. -/
theorem lem_no_entry_step1_2 (hPOP : p.POP) {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hπ : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ) (hN : 0 < N) (hNP : N < P) :
    ∃ t : ℝ → ℝ, t (Real.log N) = τ ∧ ContinuousAt t (Real.log N) ∧
      (∀ᶠ u in 𝓝 (Real.log N), p.budget (t u) (Real.exp u) P = p.budget τ N P) ∧
      HasDerivAt (fun u ↦ Real.log (p.barrierProfit (t u) (Real.exp u) P))
        ((p.ετ τ - p.εN (N / P)) / (1 - p.ετ τ)) (Real.log N) ∧
      (p.ετ τ - p.εN (N / P)) / (1 - p.ετ τ) < 0 := by
  obtain ⟨-, hετ, hρ, hεN, -, -, hτR⟩ := p.lem_no_entry_step1_1 hPOP hτ hπ
  obtain ⟨hR, -⟩ := p.τR_spec
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have hε1 : 0 < 1 - p.ετ τ := by linarith
  have h0 := hτ.1.ne'
  have h1 := (sub_pos.2 hτ.2).ne'
  have hg : (1 - p.ετ τ) / (τ * (1 - τ)) ≠ 0 :=
    (div_pos hε1 (mul_pos hτ.1 (sub_pos.2 hτ.2))).ne'
  have hc : ContinuousOn p.logBudgetTax (Ioo 0 p.τR) := fun x hx ↦
    (p.hasDerivAt_logBudgetTax ⟨hx.1, hx.2.trans hR.2⟩ one_pos
      one_lt_two).continuousAt.continuousWithinAt
  obtain ⟨t, ht0, htc, hev, htd⟩ := exists_implicit_sep (a := 0) (b := p.τR) ⟨hτ.1, hτR⟩
    (p.logBudgetTax_strictMonoOn.mono Ioo_subset_Ioc_self) hc
    (p.hasDerivAt_logBudgetTax hτ hN hNP) hg (p.hasDerivAt_logBudgetFirms hτ hN hNP)
  refine ⟨t, ht0, htc, ?_, ?_, div_neg_of_neg_of_pos (by linarith [hεN _ hν]) hε1⟩
  · filter_upwards [hev, Iio_mem_nhds (Real.log_lt_log hN hNP)] with u hu hu'
    have he : Real.exp u < P := by rw [← Real.exp_log hP]; exact Real.exp_lt_exp.2 hu'
    have ht1 : t u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.1, hu.1.2.trans hR.2⟩
    have e := hu.2
    simp only [Real.exp_log hN] at e
    refine Real.log_injOn_pos (p.budget_pos ht1 (Real.exp_pos u) he) (p.budget_pos hτ hN hNP) ?_
    rw [p.log_budget_sep ht1 (Real.exp_pos u) he, p.log_budget_sep hτ hN hNP]
    exact e
  · refine (p.hasDerivAt_log_barrierProfit_along hτ hN hNP ht0 htd
      (hev.mono fun u hu ↦ ⟨hu.1.1, hu.1.2.trans hR.2⟩)).congr_deriv ?_
    have := hε1.ne'
    field_simp
    ring

/-- **STEP-38**, part 3. At a constant strength: the tax `t(N')` near `τ` with
`s(t(N'),N') = s(τ,N)` exists, and
`d ln Π(t(N'),N';P)/d ln N' = −ρ/(1−ν) + (ν^s−ν)/(1−ν) · ε_π(τ)/ε_σ(τ) < 0` at `N' = N`. -/
theorem lem_no_entry_step1_3 (hPOP : p.POP) {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hπ : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ) (hN : 0 < N) (hNP : N < P) :
    ∃ t : ℝ → ℝ, t (Real.log N) = τ ∧ ContinuousAt t (Real.log N) ∧
      (∀ᶠ u in 𝓝 (Real.log N),
        p.barrierStrength (t u) (Real.exp u) P = p.barrierStrength τ N P) ∧
      HasDerivAt (fun u ↦ Real.log (p.barrierProfit (t u) (Real.exp u) P))
        (-(p.ρ / (1 - N / P)) + (p.νbar - N / P) / (1 - N / P) * (p.επ τ / p.εσ τ))
        (Real.log N) ∧
      -(p.ρ / (1 - N / P)) + (p.νbar - N / P) / (1 - N / P) * (p.επ τ / p.εσ τ) < 0 := by
  obtain ⟨hεπ, -, hρ16, -, hεσ, hτs, -⟩ := p.lem_no_entry_step1_1 hPOP hτ hπ
  obtain ⟨hs, -⟩ := p.τs_spec
  have hρ45 : 4 / 5 ≤ p.ρ := hPOP
  have hP : 0 < P := hN.trans hNP
  have hν0 : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hσ0 : 0 < p.εσ τ := by linarith
  have h0 := hτ.1.ne'
  have h1 := (sub_pos.2 hτ.2).ne'
  have hg : p.εσ τ / τ ≠ 0 := (div_pos hσ0 hτ.1).ne'
  have hσd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ Real.log (p.σ p.τs t)) (p.εσ x / x) x := by
    intro x hx
    refine (p.hasDerivAt_log_σ hs hx).congr_deriv ?_
    rw [p.one_div_sub_strengthBracket hx.1.ne', εσ]
  have hm : StrictMonoOn (fun t ↦ Real.log (p.σ p.τs t)) (Ioo 0 p.τs) := by
    intro x hx y hy hxy
    exact Real.log_lt_log (p.σ_pos hs ⟨hx.1, hx.2.trans hs.2⟩)
      ((p.σ_props hs le_rfl).2.1 ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy)
  have hc : ContinuousOn (fun t ↦ Real.log (p.σ p.τs t)) (Ioo 0 p.τs) := fun x hx ↦
    (hσd x ⟨hx.1, hx.2.trans hs.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t, ht0, htc, hev, htd⟩ := exists_implicit_sep (a := 0) (b := p.τs) ⟨hτ.1, hτs⟩ hm hc
    (hσd τ hτ) hg (p.hasDerivAt_log_oligFullStrength_firms hs hN hNP)
  refine ⟨t, ht0, htc, ?_, ?_, ?_⟩
  · filter_upwards [hev, Iio_mem_nhds (Real.log_lt_log hN hNP)] with u hu hu'
    have he : Real.exp u < P := by rw [← Real.exp_log hP]; exact Real.exp_lt_exp.2 hu'
    have ht1 : t u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.1, hu.1.2.trans hs.2⟩
    have e := hu.2
    simp only [Real.exp_log hN] at e
    refine Real.log_injOn_pos (p.barrierStrength_pos ht1 (Real.exp_pos u) he)
      (p.barrierStrength_pos hτ hN hNP) ?_
    rw [p.log_barrierStrength_sep hs ht1 (Real.exp_pos u) he,
      p.log_barrierStrength_sep hs hτ hN hNP]
    exact e
  · refine (p.hasDerivAt_log_barrierProfit_along hτ hN hNP ht0 htd
      (hev.mono fun u hu ↦ ⟨hu.1.1, hu.1.2.trans hs.2⟩)).congr_deriv ?_
    rw [(p.elasticities_eq hτ).2.2.2.2.2.1, εN]
    have := hσ0.ne'
    have := hν1.ne'
    field_simp
    ring
  · -- `(ν^s − ν)/(1 − ν) ≤ ν^s < 1/5` and `0 ≤ ε_π/ε_σ ≤ 1/5`
    obtain ⟨-, hb1⟩ := p.νbar_mem
    obtain ⟨hb0, -⟩ := p.νbar_mem
    have hx : (p.νbar - N / P) / (1 - N / P) ≤ 1 / 5 := by
      rw [div_le_iff₀ hν1]
      nlinarith
    have hT : 0 ≤ p.επ τ := by
      obtain ⟨-, -, -, -, -, -, hTle, -⟩ := p.elasticities_eq hτ
      have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
      have hd := p.one_sub_αη_pos
      have := hτ.1
      have : 0 ≤ p.taxRatio τ := by rw [taxRatio]; positivity
      linarith
    have hy0 : 0 ≤ p.επ τ / p.εσ τ := div_nonneg hT hσ0.le
    have hy : p.επ τ / p.εσ τ ≤ 1 / 5 := by
      rw [div_le_iff₀ hσ0]
      linarith
    have hxy : (p.νbar - N / P) / (1 - N / P) * (p.επ τ / p.εσ τ) ≤ 1 / 25 := by
      calc _ ≤ 1 / 5 * (p.επ τ / p.εσ τ) := mul_le_mul_of_nonneg_right hx hy0
        _ ≤ 1 / 5 * (1 / 5) := mul_le_mul_of_nonneg_left hy (by norm_num)
        _ = 1 / 25 := by norm_num
    have hρν : p.ρ ≤ p.ρ / (1 - N / P) := by
      rw [le_div_iff₀ hν1]
      nlinarith
    linarith

/-- **STEP-38**, part 4. Globally, at a constant or larger strength: under the hypotheses of
part 1, if `0 < N < N' < P`, `τ' ∈ (0, τ^s]` and `s(τ',N') ≥ s(τ,N)`, then
`Π(τ',N';P) < Π(τ,N;P)`. -/
theorem lem_no_entry_step1_4 (hPOP : p.POP) {τ N N' P t' : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hπ : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ) (hN : 0 < N) (hNN' : N < N') (hN'P : N' < P)
    (ht' : t' ∈ Ioc 0 p.τs) (hs : p.barrierStrength τ N P ≤ p.barrierStrength t' N' P) :
    p.barrierProfit t' N' P < p.barrierProfit τ N P := by
  have hNP : N < P := hNN'.trans hN'P
  have hN' : 0 < N' := hN.trans hNN'
  have hP : 0 < P := hN.trans hNP
  have hρ := p.ρ_pos
  have hρ45 : 4 / 5 ≤ p.ρ := hPOP
  obtain ⟨hτs, -⟩ := p.τs_spec
  have ht'1 : t' < 1 := ht'.2.trans_lt hτs.2
  have hτ' : τ ∈ Ico 0 1 := ⟨hτ.1.le, hτ.2⟩
  have ht'm : t' ∈ Ioo (0 : ℝ) 1 := ⟨ht'.1, ht'1⟩
  have ht'i : t' ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'1.le⟩
  have hτi : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  -- the case of a higher tax
  rcases lt_or_ge τ t' with h | h
  · calc p.barrierProfit t' N' P
        < p.barrierProfit τ N' P :=
          p.lem_optimal_firms_step1_3.2.2 N' P hN' hN'P hτ' ⟨ht'.1.le, ht'1⟩ h
      _ < p.barrierProfit τ N P := p.barrierProfit_lt_of_firms hτ' hN hNN' hN'P
  -- `ln π + 0.2 ln σ` is nondecreasing on `[t', τ]`
  have hder : ∀ x ∈ Icc t' τ, x ∈ Ioo (0 : ℝ) 1 ∧
      HasDerivAt (fun y ↦ - -Real.log (p.π y) + 0.2 * Real.log (p.σ τ y))
        (-(p.negLogDerivπ x) + 0.2 * (1 / x - p.strengthBracket x)) x := by
    intro x hx
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨ht'.1.trans_le hx.1, hx.2.trans_lt hτ.2⟩
    exact ⟨hx1, (p.π_decline ⟨hx1.1.le, hx1.2⟩).1.neg.add
      ((p.hasDerivAt_log_σ hτ hx1).const_mul 0.2)⟩
  have hmono : MonotoneOn (fun y ↦ - -Real.log (p.π y) + 0.2 * Real.log (p.σ τ y)) (Icc t' τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hder x hx).2.continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun x hx ↦ (hder x ⟨hx.1.le, hx.2.le⟩).2.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨hx1, hd⟩ := hder x ⟨hx.1.le, hx.2.le⟩
      rw [hd.deriv]
      have hπx : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π x :=
        hπ.trans (p.π_props.2.1.antitoneOn ⟨hx1.1.le, hx1.2.le⟩ hτi hx.2.le)
      obtain ⟨h1, -, -, -, h2, -, -⟩ := p.lem_no_entry_step1_1 hPOP hx1 hπx
      have e : -(p.negLogDerivπ x) + 0.2 * (1 / x - p.strengthBracket x) =
          (-p.επ x + 0.2 * p.εσ x) / x := by
        rw [p.one_div_sub_strengthBracket hx1.1.ne', επ, εσ]
        have := hx1.1.ne'
        field_simp
      rw [e]
      exact div_nonneg (by linarith) hx1.1.le
  have hm := hmono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  simp only [neg_neg, p.σ_self hτ, Real.log_one, mul_zero, add_zero] at hm
  -- the strength constraint in logarithms
  obtain ⟨K, hK⟩ := p.log_oligFullStrength_sep hτ hP
  have hls := Real.log_le_log (p.barrierStrength_pos hτ hN hNP) hs
  rw [p.log_barrierStrength_sep hτ hτ hN hNP, p.log_barrierStrength_sep hτ ht'm hN' hN'P,
    p.σ_self hτ, Real.log_one, hK N hN hNP, hK N' hN' hN'P] at hls
  -- the elite shares
  have hν : 0 < N / P := div_pos hN hP
  have hν' : 0 < N' / P := div_pos hN' hP
  have hlt : N / P < N' / P := div_lt_div_of_pos_right hNN' hP
  have h1ν' : 0 < 1 - N' / P := by rw [sub_pos, div_lt_one hP]; exact hN'P
  have h1ν : 0 < 1 - N / P := by linarith
  have ha : 0 < Real.log (N' / P) - Real.log (N / P) := sub_pos.2 (Real.log_lt_log hν hlt)
  have hb : Real.log (1 - N' / P) - Real.log (1 - N / P) < 0 :=
    sub_neg.2 (Real.log_lt_log h1ν' (by linarith))
  -- `Π(t,M) = π(t) Π(0,M)`
  have hPi : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ M, 0 < M → M < P → Real.log (p.barrierProfit t M P) =
      Real.log (p.π t) + Real.log (p.barrierProfit 0 M P) := by
    intro t ht M hM hMP
    have h0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hM hMP
    rw [← p.barrierProfit_div_eq_π ⟨ht.1.le, ht.2⟩ hM hMP,
      Real.log_div (p.barrierProfit_pos ⟨ht.1.le, ht.2⟩ hM hMP).ne' h0.ne']
    ring
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hPi' : Real.log (p.barrierProfit 0 N' P) - Real.log (p.barrierProfit 0 N P) =
      -p.ρ * (Real.log (N' / P) - Real.log (N / P)) +
        p.ρ * (Real.log (1 - N' / P) - Real.log (1 - N / P)) := by
    rw [p.log_barrierProfit_eq h0 hN' hN'P, p.log_barrierProfit_eq h0 hN hNP,
      Real.log_div hν'.ne' h1ν'.ne', Real.log_div hν.ne' h1ν.ne']
    ring
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hρb : 0.2 * p.νbar - p.ρ < 0 := by linarith
  have hρc : 0 < 0.2 * (1 - p.νbar) + p.ρ := by linarith
  have h1 := mul_neg_of_neg_of_pos hρb ha
  have h2 := mul_neg_of_pos_of_neg hρc hb
  rw [← Real.log_lt_log_iff (p.barrierProfit_pos ⟨ht'.1.le, ht'1⟩ hN' hN'P)
    (p.barrierProfit_pos hτ' hN hNP), hPi t' ht'm N' hN' hN'P, hPi τ hτ N hN hNP]
  nlinarith

/-- **STEP-39** (auxiliary). `w(0,N;Q)` rises strictly in `N` on `(0,Q)` (RES-14). -/
theorem wage_zero_lt {N N' Q : ℝ} (hN : 0 < N) (hNN' : N < N') (hN'Q : N' < Q) :
    p.wage 0 N Q < p.wage 0 N' Q := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hN' : 0 < N' := hN.trans hNN'
  have hNQ : N < Q := hNN'.trans hN'Q
  have h1 : 0 < Q - N := sub_pos.2 hNQ
  have h2 : 0 < Q - N' := sub_pos.2 hN'Q
  obtain ⟨-, W, -⟩ := p.warPayoff_eq hN hNQ
  obtain ⟨-, W', -⟩ := p.warPayoff_eq hN' hN'Q
  simp only [oligDefeatPayoff] at W W'
  rw [W, W']
  refine Real.rpow_lt_rpow (by positivity) ?_ hρ1
  refine mul_lt_mul_of_pos_left ?_ (div_pos hρ hρ1)
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- **STEP-39** (auxiliary). Deterrence of nation `1` by RES-31, written for a pair `(t, τ₁)`. -/
theorem deterred_one_iff {N P : Fin 2 → ℝ} {δ t τ₁ : ℝ} (hN : ∀ k, 0 < N k)
    (hNP : ∀ k, N k < P k) (hδ : δ ∈ Ioo 0 1) (ht : t ∈ Icc 0 δ) (hτ₁ : τ₁ ∈ Icc 0 δ) :
    ((p.contest (oligarchies N P δ)).Deterred 1 ![t, τ₁] ↔
      p.oligFullStrength δ (N 1) (P 1) * (p.ωAsym N P 1 - p.π τ₁) ≤
        p.σ δ t * p.oligFullStrength δ (N 0) (P 0) * (p.π τ₁ - p.lamAsym N P 1)) ∧
    ((p.contest (oligarchies N P δ)).Deterred 1 ![t, τ₁] → p.lamAsym N P 1 < p.π τ₁) :=
  have h := p.deterred_asym_iff hN hNP hδ (a := ![t, τ₁]) (Fin.forall_fin_two.2 ⟨ht, hτ₁⟩) 1
  ⟨h.1, h.2.1⟩

/-- **STEP-39** (proof of Lemma B.15, `lem:no_entry`, step 2), part 1: against an
oligarchy. Assume (POP) and A3. Two oligarchies as in RES-31 (nation `0` with `N₀` firms,
nation `1` with `N₁` firms at the tax `τ₁`, held fixed, AUD-10). Let nation `0` be at a tax
`τ ∈ (0, δ]` with `π(τ) ≥ 2^(ρ−1)` that is the smallest tax in `[0, δ]` at which nation `1` is
deterred. If `N₀ < N' < P₀` and nation `1` is deterred at `(τ', τ₁)` when nation `0` has `N'`
firms, then `Π(τ',N';P₀) < Π(τ,N₀;P₀)`; and if moreover `N' ≤ (1−ρ)P₀` and `N₁ ≤ (1−ρ)P₁`,
nation `0`'s attack payoff with `N'` firms is below that with `N₀` firms. -/
theorem lem_no_entry_step2_1 (hPOP : p.POP) {N P : Fin 2 → ℝ} {δ τ τ₁ τ' N' : ℝ}
    (hN : ∀ k, 0 < N k) (hNP : ∀ k, N k < P k) (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs)
    (hτ₁ : τ₁ ∈ Icc 0 δ) (hτ : τ ∈ Ioc 0 δ) (hπ : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ)
    (hleast : IsLeast {t | t ∈ Icc 0 δ ∧ (p.contest (oligarchies N P δ)).Deterred 1 ![t, τ₁]} τ)
    (hN' : N 0 < N') (hN'P : N' < P 0) (hτ' : τ' ∈ Icc 0 δ)
    (hdet : (p.contest (oligarchies ![N', N 1] P δ)).Deterred 1 ![τ', τ₁]) :
    p.barrierProfit τ' N' (P 0) < p.barrierProfit τ (N 0) (P 0) ∧
      (N' ≤ (1 - p.ρ) * P 0 → N 1 ≤ (1 - p.ρ) * P 1 →
        p.attackPayoff δ (P 0) (P 1) (p.barrierStrength τ₁ (N 1) (P 1))
            (p.wage 0 (N 1) (P 0 + P 1)) N' <
          p.attackPayoff δ (P 0) (P 1) (p.barrierStrength τ₁ (N 1) (P 1))
            (p.wage 0 (N 1) (P 0 + P 1)) (N 0)) := by
  have hP0 : 0 < P 0 := (hN 0).trans (hNP 0)
  have hP1 : 0 < P 1 := (hN 1).trans (hNP 1)
  have hN'0 : 0 < N' := (hN 0).trans hN'
  have hN2 : ∀ k, 0 < (![N', N 1] : Fin 2 → ℝ) k := Fin.forall_fin_two.2 ⟨hN'0, hN 1⟩
  have hNP2 : ∀ k, (![N', N 1] : Fin 2 → ℝ) k < P k := Fin.forall_fin_two.2 ⟨hN'P, hNP 1⟩
  have hτδ : τ ∈ Icc 0 δ := ⟨hτ.1.le, hτ.2⟩
  have hτ1 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans_lt hδ.2⟩
  obtain ⟨hdet0, hmin⟩ := hleast
  -- nation `1`'s payoffs: only `λ₁` depends on nation `0`'s firms, and it rises in them
  have hω : p.ωAsym ![N', N 1] P 1 = p.ωAsym N P 1 := rfl
  obtain ⟨-, hω1, hL, -, -, -⟩ := p.asym_payoffs_eq hN hNP hδ 1
  obtain ⟨-, -, hL', -, -, -⟩ := p.asym_payoffs_eq hN2 hNP2 hδ 1
  have hPi1 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ (hN 1) (hNP 1)
  have hlam : p.lamAsym N P 1 < p.lamAsym ![N', N 1] P 1 := by
    rw [← hL, ← hL']
    refine div_lt_div_of_pos_right ?_ hPi1
    exact p.wage_zero_lt (hN 0) hN' (by change N' < P 1 + P 0; linarith)
  -- `A = s̄₁ (ω₁ − π(τ₁)) > 0`
  have hπ₁ : p.π τ₁ ≤ 1 := p.π_le_one ⟨hτ₁.1, hτ₁.2.trans hδ.2.le⟩
  have hfull1 : 0 < p.oligFullStrength δ (N 1) (P 1) := p.barrierStrength_pos hδ (hN 1) (hNP 1)
  have hfull0 : 0 < p.oligFullStrength δ (N 0) (P 0) := p.barrierStrength_pos hδ (hN 0) (hNP 0)
  have hfull' : 0 < p.oligFullStrength δ N' (P 0) := p.barrierStrength_pos hδ hN'0 hN'P
  obtain ⟨A, hA⟩ : ∃ A, A = p.oligFullStrength δ (N 1) (P 1) * (p.ωAsym N P 1 - p.π τ₁) :=
    ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact mul_pos hfull1 (by linarith)
  obtain ⟨hiff, hgap⟩ := p.deterred_one_iff hN hNP hδ hτδ hτ₁
  obtain ⟨hiff', hgap'⟩ := p.deterred_one_iff hN2 hNP2 hδ hτ' hτ₁
  have hc0 : 0 < p.π τ₁ - p.lamAsym N P 1 := sub_pos.2 (hgap hdet0.2)
  have hc' : 0 < p.π τ₁ - p.lamAsym ![N', N 1] P 1 := sub_pos.2 (hgap' hdet)
  have hA' : A ≤ p.σ δ τ' * p.oligFullStrength δ N' (P 0) *
      (p.π τ₁ - p.lamAsym ![N', N 1] P 1) := by
    rw [hA, ← hω]
    exact hiff'.1 hdet
  -- at the smallest tax, deterrence binds: `s(τ,N₀) c ≤ A`
  have hbind : p.σ δ τ * p.oligFullStrength δ (N 0) (P 0) * (p.π τ₁ - p.lamAsym N P 1) ≤ A := by
    have hcon : ContinuousWithinAt (p.σ δ) (Ico 0 τ) τ :=
      ((p.σ_props hδ hδs).1 τ hτδ).mono fun x hx ↦ ⟨hx.1, hx.2.le.trans hτ.2⟩
    have hlim : Tendsto (fun t ↦ p.σ δ t * p.oligFullStrength δ (N 0) (P 0) *
        (p.π τ₁ - p.lamAsym N P 1)) (𝓝[Ico 0 τ] τ)
        (𝓝 (p.σ δ τ * p.oligFullStrength δ (N 0) (P 0) * (p.π τ₁ - p.lamAsym N P 1))) :=
      (hcon.tendsto.mul_const _).mul_const _
    have : (𝓝[Ico 0 τ] τ).NeBot := right_nhdsWithin_Ico_neBot hτ.1
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htδ : t ∈ Icc 0 δ := ⟨ht.1, ht.2.le.trans hτ.2⟩
    by_contra! hlt
    have hd := (p.deterred_one_iff hN hNP hδ htδ hτ₁).1.2 (by rw [← hA]; exact hlt.le)
    exact absurd (hmin ⟨htδ, hd⟩) (not_le.2 ht.2)
  -- hence `τ' > 0` and the strength at `(τ', N')` is at least that at `(τ, N₀)`
  have hτ'0 : 0 < τ' := by
    rcases hτ'.1.eq_or_lt with h | h
    · rw [← h, (p.σ_props hδ hδs).2.2.1] at hA'
      simp only [zero_mul] at hA'
      linarith
    · exact h
  have hτ'1 : τ' ∈ Ioo (0 : ℝ) 1 := ⟨hτ'0, hτ'.2.trans_lt hδ.2⟩
  have hs : p.barrierStrength τ (N 0) (P 0) = p.σ δ τ * p.oligFullStrength δ (N 0) (P 0) :=
    p.barrierStrength_eq_σ_mul hδ ⟨hτ1.1.le, hτ1.2⟩ (hN 0) (hNP 0)
  have hs' : p.barrierStrength τ' N' (P 0) = p.σ δ τ' * p.oligFullStrength δ N' (P 0) :=
    p.barrierStrength_eq_σ_mul hδ ⟨hτ'1.1.le, hτ'1.2⟩ hN'0 hN'P
  have hs'0 : 0 < p.barrierStrength τ' N' (P 0) := p.barrierStrength_pos hτ'1 hN'0 hN'P
  have hcmp : p.barrierStrength τ (N 0) (P 0) ≤ p.barrierStrength τ' N' (P 0) := by
    refine le_of_mul_le_mul_right ?_ hc0
    rw [← hs] at hbind
    rw [← hs'] at hA'
    calc _ ≤ A := hbind
      _ ≤ _ := hA'
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hs'0.le
  refine ⟨p.lem_no_entry_step1_4 hPOP hτ1 hπ (hN 0) hN' hN'P
    ⟨hτ'0, hτ'.2.trans hδs⟩ hcmp, fun hN'le hN1le ↦ ?_⟩
  -- the attack payoff (RES-53)
  have hN0le : N 0 ≤ (1 - p.ρ) * P 0 := hN'.le.trans hN'le
  have hfe := p.freeExit_zero_of_le (hN 0) (hNP 0) hN0le
  have hL1 := (p.freeExit_bounds ⟨le_rfl, one_pos⟩ (hN 0) (hNP 0) hfe).2.2.2.2 (P 1) (N 1) (hN 1)
    hN1le
  have hL0 : 0 < p.wage 0 (N 1) (P 0 + P 1) :=
    (p.wage_spec ⟨le_rfl, one_pos⟩ (hN 1) (by linarith [hNP 1])).2.2.1
  have hs₂ : 0 ≤ p.barrierStrength τ₁ (N 1) (P 1) := by
    rw [p.barrierStrength_eq_σ_mul hδ ⟨hτ₁.1, hτ₁.2.trans_lt hδ.2⟩ (hN 1) (hNP 1)]
    exact mul_nonneg (p.σ_nonneg hδ hτ₁) hfull1.le
  exact p.lem_no_entrants hPOP hδ hP0 hP1 hs₂ ⟨hL0.le, hL1.le⟩ ⟨hN 0, hN0le⟩ ⟨hN'0, hN'le⟩ hN'

/-- **STEP-39**, part 2: against a democracy. Assume (POP) and A7 (AUD-20: A3 is not needed), let
the oligarchy choose
its tax given its firms and be at peace with `N` firms, with equilibrium tax `τ̲^D(N)`. If
`N < N' ≤ (1−ρ)P` (which gives free exit) and `τ'` deters with `N'` firms, then
`Π(τ',N';P) < Π(τ̲^D(N),N;P)`; and, for any peacetime strength `s₂ ≥ 0` of the democracy (its
budget held fixed), the attack payoff with `N'` firms is below that with `N` firms. -/
theorem lem_no_entry_step2_2 (hPOP : p.POP) {N N' P δ τ' : ℝ} (hN : 0 < N) (hNN' : N < N')
    (hN'P : N' ≤ (1 - p.ρ) * P) (hδ : δ ∈ Ioo 0 1)
    (hpeace : (p.contest (oligDem N P P δ)).Peace) (hτ' : τ' ∈ Icc 0 δ)
    (hdet : p.TaxDeters δ N' P P τ') :
    p.barrierProfit τ' N' P < p.barrierProfit (p.τlowD δ N P P) N P ∧
      ∀ s₂ : ℝ, 0 ≤ s₂ →
        p.attackPayoff δ P P s₂ (p.demIncomeZero δ) N' <
          p.attackPayoff δ P P s₂ (p.demIncomeZero δ) N := by
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hρ := p.ρ_pos
  have hN'0 : 0 < N' := hN.trans hNN'
  have hP : 0 < P := by
    by_contra! h
    have : (1 - p.ρ) * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ1.le h
    linarith
  have hρP : (1 - p.ρ) * P < P := by nlinarith
  have hN'P' : N' < P := hN'P.trans_lt hρP
  have hNP : N < P := hNN'.trans hN'P'
  have hNle : N ≤ (1 - p.ρ) * P := hNN'.le.trans hN'P
  obtain ⟨-, hpos⟩ := p.taxDeters_iff hN hNP hP hδ
  obtain ⟨hm, hleast, -⟩ := p.lem_od_floor hN hNP hP hδ (hpos.1 hpeace)
  have hτ'0 : 0 < τ' := ((p.taxDeters_props hN'0 hN'P' hP hδ).1 τ' hτ' hdet).2.2
  have hdet' : p.TaxDeters δ N P P τ' :=
    (p.lem_od_statics_breadth hPOP hP hδ).2.1 τ' ⟨hτ'0, hτ'.2⟩ N N' hN hNN'.le hN'P' hdet
  have hle : p.τlowD δ N P P ≤ τ' := hleast.2 ⟨hτ', hdet'⟩
  have hlow1 : p.τlowD δ N P P ∈ Ico (0 : ℝ) 1 := ⟨hm.1.le, hm.2.trans_lt hδ.2⟩
  constructor
  · calc p.barrierProfit τ' N' P
        ≤ p.barrierProfit (p.τlowD δ N P P) N' P :=
          (p.lem_optimal_firms_step1_3.2.2 N' P hN'0 hN'P').antitoneOn hlow1
            ⟨hτ'0.le, hτ'.2.trans_lt hδ.2⟩ hle
      _ < p.barrierProfit (p.τlowD δ N P P) N P :=
          p.barrierProfit_lt_of_firms hlow1 hN hNN' hN'P'
  · intro s₂ hs₂
    have hδ0 : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
    have hI1 := (p.oligDem_full_mobilisation hN hNP hP hδ ⟨le_rfl, one_pos⟩
      (p.freeExit_zero_of_le hN hNP hNle)).2.2.1
    exact p.lem_no_entrants hPOP hδ hP hP hs₂ ⟨(p.demIncomeZero_pos hδ0).le, hI1⟩ ⟨hN, hNle⟩
      ⟨hN'0, hN'P⟩ hNN'

/-- **RES-54** (Appendix B.6, `appendix:symmetric_peace`, Lemma B.15, `lem:no_entry`). Assume (POP)
and let `τ ∈ (0,1)` with `π(τ) ≥ 2^(ρ−1)`. Then `ε_τ(τ) ≤ 0.16 < ρ < ε_N(ν)` for every `ν ∈ (0,1)`,
and for `0 < N < P` the elite's income falls strictly in `N`, both when the tax adjusts to hold the
budget `B(τ,N)` fixed and when it adjusts to hold the strength `s(τ,N)` fixed. That an elite at
peace at such a tax gains nothing from admitting entrants is meant in the sense of STEP-39
(`lem_no_entry_step2_1`, `lem_no_entry_step2_2`). -/
theorem lem_no_entry (hPOP : p.POP) {τ : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hπ : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ) :
    p.ετ τ ≤ 0.16 ∧ 0.16 < p.ρ ∧ (∀ ν ∈ Ioo (0 : ℝ) 1, p.ρ < p.εN ν) ∧
    ∀ N P : ℝ, 0 < N → N < P →
      (∃ t : ℝ → ℝ, t (Real.log N) = τ ∧ ContinuousAt t (Real.log N) ∧
        (∀ᶠ u in 𝓝 (Real.log N), p.budget (t u) (Real.exp u) P = p.budget τ N P) ∧
        ∃ d < 0, HasDerivAt (fun u ↦ Real.log (p.barrierProfit (t u) (Real.exp u) P)) d
          (Real.log N)) ∧
      ∃ t : ℝ → ℝ, t (Real.log N) = τ ∧ ContinuousAt t (Real.log N) ∧
        (∀ᶠ u in 𝓝 (Real.log N),
          p.barrierStrength (t u) (Real.exp u) P = p.barrierStrength τ N P) ∧
        ∃ d < 0, HasDerivAt (fun u ↦ Real.log (p.barrierProfit (t u) (Real.exp u) P)) d
          (Real.log N) := by
  obtain ⟨-, h1, h2, h3, -⟩ := p.lem_no_entry_step1_1 hPOP hτ hπ
  refine ⟨h1, h2, h3, fun N P hN hNP ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨t, a, b, c, d, e⟩ := p.lem_no_entry_step1_2 hPOP hτ hπ hN hNP
    exact ⟨t, a, b, c, _, e, d⟩
  · obtain ⟨t, a, b, c, d, e⟩ := p.lem_no_entry_step1_3 hPOP hτ hπ hN hNP
    exact ⟨t, a, b, c, _, e, d⟩

end Params

end DemOlig
