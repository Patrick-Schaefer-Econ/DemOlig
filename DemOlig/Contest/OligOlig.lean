/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.Setup
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Oligarchy versus oligarchy

Section 4.3 (`subsec:olig_olig`) of the paper and its proofs in Appendix B.6
(`appendix:symmetric_peace`): the normalised payoffs of two identical oligarchies, the
deterrence condition in terms of the critical mobilisation share, and the steps of part 1 of
Proposition 3 (`prop:symmetric_peace`), armed peace between identical oligarchies (the
proposition itself is in `Contest/OligOligCompStat.lean`, with its parts 2 and 3); also, from
the preliminary results of Appendix B.1 (`appendix:preliminaries`), the decline of the peace
income, the elasticities in the tax, equation (B.6) `eq:T_notation`, and Lemma B.1
(`lem:low_taxes`).

The normalised peace income `π`, the prize `ω`, the payoff from defeat `λ` (`lam`) and the
peacetime share `σ` are ratios in the paper (DEF-21, DEF-22). They are defined here by their
closed forms (RES-19, RES-20, RES-22), which do not involve `N` or `P` and, for `π`, extend to
`τ = 1`; that they equal the paper's ratios is a theorem.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

/-- **DEF-21** (Section 4.3, `subsec:olig_olig`). Two identical oligarchies (A8): equal
populations `P`, equal firm numbers `N` and the same capacity `δ`. -/
def identicalOligarchies (N P δ : ℝ) : Fin 2 → Nation := fun _ ↦ ⟨.olig N, P, δ⟩

namespace Params

variable (p : Params)

/-! ### Normalised payoffs -/

/-- **DEF-21** (Section 4.3, `subsec:olig_olig`). The normalised peace income
`π(τ) = Π(τ,N;P)/Π(0,N;P)`, defined by its closed form (B.1) `eq:normalised-income`,
`π(τ) = (1−τ)^(1/(1−αη)) [(1−α)η(1−τ)/ψ(τ)]^ρ` on `[0,1]` (RES-20). AUD-21: the paper defines
`π`, `ω`, `λ` and `σ` as ratios; here the closed forms are the definitions and the ratios are
theorems. -/
noncomputable def π (τ : ℝ) : ℝ :=
  (1 - τ) ^ (1 / (1 - p.α * p.η)) * ((1 - p.α) * p.η * (1 - τ) / p.ψ τ) ^ p.ρ

/-- **DEF-21**. The prize `ω = Π(0,N;2P)/Π(0,N;P)`, defined by its closed form (8)
`eq:omega-lambda` in the elite share `ν`, `ω = [(2−ν)/(1−ν)]^ρ` (RES-19). -/
noncomputable def ω (ν : ℝ) : ℝ := ((2 - ν) / (1 - ν)) ^ p.ρ

/-- **DEF-21**. The payoff from defeat `λ = w(0,N;2P)/Π(0,N;P)`, defined by its closed form (8)
(`eq:omega-lambda`), `λ = ρ/(1−ρ) · ν/(2−ν) · ω` (RES-19). -/
noncomputable def lam (ν : ℝ) : ℝ := p.ρ / (1 - p.ρ) * (ν / (2 - ν)) * p.ω ν

/-- **RES-19** (Section 4.3, `subsec:olig_olig`, equation (8), `eq:omega-lambda`). For `0 < N < P`,
with `ν = N/P`: `Π(0,N;2P)/Π(0,N;P) = ω`, `w(0,N;2P)/Π(0,N;P) = λ`, `Π(0,N;2P) = (λ/ω)^(−ρ)` and
`w(0,N;2P) = (λ/ω)^(1−ρ)`. -/
theorem ω_lam_eq {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    p.barrierProfit 0 N (2 * P) / p.barrierProfit 0 N P = p.ω (N / P) ∧
      p.wage 0 N (2 * P) / p.barrierProfit 0 N P = p.lam (N / P) ∧
      p.barrierProfit 0 N (2 * P) = (p.lam (N / P) / p.ω (N / P)) ^ (-p.ρ) ∧
      p.wage 0 N (2 * P) = (p.lam (N / P) / p.ω (N / P)) ^ (1 - p.ρ) := by
  have hP : 0 < P := hN.trans hNP
  have h2P : N < 2 * P := by linarith
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hν2 : 0 < 2 - N / P := by linarith
  -- the war payoffs (RES-14) in terms of `a = λ/ω = ρ/(1−ρ) · ν/(2−ν)` and `r = (2−ν)/(1−ν)`
  obtain ⟨a, ha⟩ : ∃ a, a = p.ρ / (1 - p.ρ) * ((N / P) / (2 - N / P)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (2 - N / P) / (1 - N / P) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨W1, -, -⟩ := p.warPayoff_eq hN hNP
  obtain ⟨W2, L2, -⟩ := p.warPayoff_eq hN h2P
  simp only [oligWinPayoff, oligDefeatPayoff] at W1 W2 L2
  have hPN : P - N ≠ 0 := (sub_pos.2 hNP).ne'
  have h2PN : 2 * P - N ≠ 0 := (sub_pos.2 h2P).ne'
  have h2PN' : P * 2 - N ≠ 0 := by rw [mul_comm]; exact h2PN
  have e1 : (1 - p.ρ) / p.ρ * ((P - N) / N) = (a * r)⁻¹ := by
    rw [ha, hr]; field_simp
  have e2 : (1 - p.ρ) / p.ρ * ((2 * P - N) / N) = a⁻¹ := by
    rw [ha]; field_simp
  have e3 : p.ρ / (1 - p.ρ) * (N / (2 * P - N)) = a := by
    rw [ha, div_div, mul_sub, mul_div_cancel₀ N hP.ne', mul_comm P 2]
  rw [e1, Real.inv_rpow (by positivity), Real.mul_rpow ha0.le hr0.le] at W1
  rw [e2, Real.inv_rpow ha0.le] at W2
  rw [e3] at L2
  have hω : p.ω (N / P) = r ^ p.ρ := by rw [ω, hr]
  have hlam : p.lam (N / P) = a * r ^ p.ρ := by rw [lam, hω, ha]
  have hlo : p.lam (N / P) / p.ω (N / P) = a := by
    rw [hlam, hω, mul_div_assoc, div_self (by positivity), mul_one]
  have haρ : 0 < a ^ p.ρ := by positivity
  have hrρ : 0 < r ^ p.ρ := by positivity
  have haa : a ^ (1 - p.ρ) * a ^ p.ρ = a := by
    rw [← Real.rpow_add ha0, sub_add_cancel, Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [W1, W2, hω]; field_simp
  · rw [W1, L2, hlam, div_inv_eq_mul, ← mul_assoc, haa]
  · rw [W2, hlo, Real.rpow_neg ha0.le]
  · rw [L2, hlo]

/-- **RES-19**. `ω` and `λ` are strictly increasing in `ν` on `(0,1)`; `ω → 2^ρ` and `λ → 0`
as `ν → 0`; and `ω > 2^ρ > 1`, `λ > 0` on `(0,1)`. -/
theorem ω_lam_props :
    StrictMonoOn p.ω (Ioo 0 1) ∧ StrictMonoOn p.lam (Ioo 0 1) ∧
      Tendsto p.ω (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ p.ρ)) ∧ Tendsto p.lam (𝓝[>] 0) (𝓝 0) ∧
      1 < (2 : ℝ) ^ p.ρ ∧ ∀ ν ∈ Ioo (0 : ℝ) 1, (2 : ℝ) ^ p.ρ < p.ω ν ∧ 0 < p.lam ν := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  -- the base `(2−ν)/(1−ν)` of `ω` rises from 2
  have hbase : StrictMonoOn (fun ν : ℝ ↦ (2 - ν) / (1 - ν)) (Iio 1) := by
    intro x hx y hy hxy
    have hx1 : 0 < 1 - x := sub_pos.2 hx
    have hy1 : 0 < 1 - y := sub_pos.2 hy
    simp only
    rw [div_lt_div_iff₀ hx1 hy1]
    nlinarith
  have hωmono : StrictMonoOn p.ω (Ioo 0 1) := by
    intro x hx y hy hxy
    have hx1 : 0 < 1 - x := sub_pos.2 hx.2
    have hx2 : 0 < 2 - x := by linarith [hx.2]
    exact Real.rpow_lt_rpow (by positivity) (hbase hx.2 hy.2 hxy) hρ
  have hωpos : ∀ ν ∈ Ioo (0 : ℝ) 1, 0 < p.ω ν := by
    intro ν hν
    have : 0 < 1 - ν := sub_pos.2 hν.2
    have : 0 < 2 - ν := by linarith [hν.2]
    rw [ω]; positivity
  -- `ν/(2−ν)` rises
  have hfrac : StrictMonoOn (fun ν : ℝ ↦ ν / (2 - ν)) (Ioo 0 1) := by
    intro x hx y hy hxy
    have hx2 : 0 < 2 - x := by linarith [hx.2]
    have hy2 : 0 < 2 - y := by linarith [hy.2]
    simp only
    rw [div_lt_div_iff₀ hx2 hy2]
    nlinarith
  have hc : 0 < p.ρ / (1 - p.ρ) := div_pos hρ hρ1
  -- continuity at `ν = 0`
  have hcω : ContinuousAt p.ω 0 := by
    have h : ContinuousAt (fun ν : ℝ ↦ (2 - ν) / (1 - ν)) 0 :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)
    exact h.rpow_const (Or.inr hρ.le)
  have hω0 : p.ω 0 = (2 : ℝ) ^ p.ρ := by simp [ω]
  have hcl : ContinuousAt p.lam 0 := by
    have h : ContinuousAt (fun ν : ℝ ↦ ν / (2 - ν)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    exact (continuousAt_const.mul h).mul hcω
  have hl0 : p.lam 0 = 0 := by simp [lam]
  refine ⟨hωmono, ?_, ?_, ?_, Real.one_lt_rpow (by norm_num) hρ, fun ν hν ↦ ⟨?_, ?_⟩⟩
  · intro x hx y hy hxy
    have hx2 : 0 < 2 - x := by linarith [hx.2]
    have h1 : p.ρ / (1 - p.ρ) * (x / (2 - x)) < p.ρ / (1 - p.ρ) * (y / (2 - y)) :=
      mul_lt_mul_of_pos_left (hfrac hx hy hxy) hc
    have h0 : 0 < p.ρ / (1 - p.ρ) * (x / (2 - x)) := mul_pos hc (div_pos hx.1 hx2)
    exact mul_lt_mul'' h1 (hωmono hx hy hxy) h0.le (hωpos x hx).le
  · have h := hcω.tendsto
    rw [hω0] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h := hcl.tendsto
    rw [hl0] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h1 : 0 < 1 - ν := sub_pos.2 hν.2
    have h2 : (2 : ℝ) < (2 - ν) / (1 - ν) := by
      rw [lt_div_iff₀ h1]; linarith [hν.1]
    exact Real.rpow_lt_rpow (by norm_num) h2 hρ
  · have : 0 < 2 - ν := by linarith [hν.2]
    have := hωpos ν hν
    have := hν.1
    rw [lam]; positivity

/-- **RES-20** (Section 4.3, `subsec:olig_olig`, equation (B.1), `eq:normalised-income`). For
`τ ∈ [0,1)` and `0 < N < P`, `Π(τ,N;P)/Π(0,N;P) = π(τ)`: the normalised peace income does not depend
on `N`, `P` or `ν`. -/
theorem barrierProfit_div_eq_π {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    p.barrierProfit τ N P / p.barrierProfit 0 N P = p.π τ := by
  have hP : 0 < P := hN.trans hNP
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have hψ0 : p.ψ 0 = (1 - p.α) * p.η := (p.ψ_identities 0).1
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  rw [p.barrierProfit_eq hτ hN hNP, p.barrierProfit_eq ⟨le_rfl, one_pos⟩ hN hNP, π]
  simp only [sub_zero, Real.one_rpow, one_mul, mul_one, hψ0]
  rw [mul_div_assoc, ← Real.div_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

/-- **RES-20** (auxiliary). Wherever `1 − τ > 0` and `ψ(τ) > 0` (an open set containing
`[0,1)`), `−ln π(τ) = −c₁ ln(1−τ) + ρ (ln ψ(τ) − ln((1−α)η))`. -/
theorem neg_log_π_eq_of {τ : ℝ} (h1τ : 0 < 1 - τ) (hψ : 0 < p.ψ τ) :
    -Real.log (p.π τ) =
      -(p.c1 * Real.log (1 - τ)) + p.ρ * (Real.log (p.ψ τ) - Real.log ((1 - p.α) * p.η)) := by
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  rw [π, Real.log_mul (by positivity) (by positivity), Real.log_rpow h1τ,
    Real.log_rpow (by positivity), Real.log_div (by positivity) hψ.ne',
    Real.log_mul ha.ne' h1τ.ne', c1]
  ring

/-- **RES-20**. For `τ ∈ [0,1)`,
`−ln π(τ) = (1/(1−αη) + ρ) ln(1/(1−τ)) + ρ ln(ψ(τ)/((1−α)η))`. -/
theorem neg_log_π_eq {τ : ℝ} (hτ : τ ∈ Ico 0 1) :
    -Real.log (p.π τ) =
      p.c1 * Real.log (1 / (1 - τ)) + p.ρ * Real.log (p.ψ τ / ((1 - p.α) * p.η)) := by
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  rw [p.neg_log_π_eq_of (sub_pos.2 hτ.2) hψ, one_div (1 - τ), Real.log_inv,
    Real.log_div hψ.ne' ha.ne']
  ring

/-- **RES-20**. `π` is continuous and strictly decreasing on `[0,1]`, from `π(0) = 1` to
`π(1) = 0`. -/
theorem π_props :
    ContinuousOn p.π (Icc 0 1) ∧ StrictAntiOn p.π (Icc 0 1) ∧ p.π 0 = 1 ∧ p.π 1 = 0 := by
  have hρ := p.ρ_pos
  have hc : 0 < 1 / (1 - p.α * p.η) := one_div_pos.2 p.one_sub_αη_pos
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hψ0 : p.ψ 0 = (1 - p.α) * p.η := (p.ψ_identities 0).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun τ : ℝ ↦ (1 - τ) ^ (1 / (1 - p.α * p.η))) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hc.le
    have h2 : ContinuousOn (fun τ ↦ (1 - p.α) * p.η * (1 - τ) / p.ψ τ) (Icc 0 1) :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
        (fun t _ ↦ (p.hasDerivAt_ψ t).continuousAt.continuousWithinAt)
        fun t ht ↦ (p.ψ_bounds ht).1.ne'
    exact h1.mul (h2.rpow_const fun _ _ ↦ Or.inr hρ.le)
  · intro x hx y hy hxy
    have hψx := (p.ψ_bounds hx).1
    have hψy := (p.ψ_bounds hy).1
    have h1y : 0 ≤ 1 - y := by linarith [hy.2]
    have h1x : 0 < 1 - x := by linarith [hy.2]
    -- the first factor falls strictly, the second weakly and stays positive at `x < 1`
    have hf1 : (1 - y) ^ (1 / (1 - p.α * p.η)) < (1 - x) ^ (1 / (1 - p.α * p.η)) :=
      Real.rpow_lt_rpow h1y (by linarith) hc
    have hg2 : (1 - p.α) * p.η * (1 - y) / p.ψ y ≤ (1 - p.α) * p.η * (1 - x) / p.ψ x := by
      rw [div_le_div_iff₀ hψy hψx]
      simp only [ψ]
      nlinarith [mul_nonneg ha.le (mul_nonneg hg.le (by linarith : (0 : ℝ) ≤ y - x))]
    have hf2 : ((1 - p.α) * p.η * (1 - y) / p.ψ y) ^ p.ρ ≤
        ((1 - p.α) * p.η * (1 - x) / p.ψ x) ^ p.ρ :=
      Real.rpow_le_rpow (by positivity) hg2 hρ.le
    have hf2x : 0 < ((1 - p.α) * p.η * (1 - x) / p.ψ x) ^ p.ρ := by positivity
    calc p.π y ≤ (1 - y) ^ (1 / (1 - p.α * p.η)) * ((1 - p.α) * p.η * (1 - x) / p.ψ x) ^ p.ρ :=
          mul_le_mul_of_nonneg_left hf2 (by positivity)
      _ < p.π x := mul_lt_mul_of_pos_right hf1 hf2x
  · simp [π, hψ0, div_self ha.ne']
  · simp only [π, sub_self]
    rw [Real.zero_rpow hc.ne', zero_mul]

/-- **RES-20** (auxiliary). `π(τ) > 0` for `τ ∈ [0,1)`. -/
theorem π_pos {τ : ℝ} (hτ : τ ∈ Ico 0 1) : 0 < p.π τ := by
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  rw [π]; positivity

/-- **RES-20** (auxiliary). `π(τ) ≤ 1` for `τ ∈ [0,1]`, as `π` falls from `π(0) = 1`. -/
theorem π_le_one {τ : ℝ} (hτ : τ ∈ Icc 0 1) : p.π τ ≤ 1 := by
  obtain ⟨-, hanti, h0, -⟩ := p.π_props
  rcases hτ.1.eq_or_lt with h | h
  · rw [← h, h0]
  · rw [← h0]; exact (hanti ⟨le_rfl, zero_le_one⟩ hτ h).le

/-- **DEF-22** (Section 4.3, `subsec:olig_olig`, equation (B.2), `eq:strength-ratio`). The peacetime
share of full strength `σ(τ) = s(τ,N)/s̄^O(N)` at the capacity `δ`, defined by its closed form (B.2)
(`eq:strength-ratio`), `σ(τ) = (τ/δ) ((1−τ)/(1−δ))^(γη/(1−αη)) [ψ(δ)/ψ(τ)]^(1−ν^s)` (RES-22).
AUD-21: the ratio is the theorem RES-22. -/
noncomputable def σ (δ τ : ℝ) : ℝ :=
  τ / δ * ((1 - τ) / (1 - δ)) ^ (p.γ * p.η / (1 - p.α * p.η)) *
    (p.ψ δ / p.ψ τ) ^ (1 - p.νbar)

/-- **RES-22** (Section 4.3, `subsec:olig_olig`, equation (B.2), `eq:strength-ratio`). For
`δ ∈ (0,1)`, `τ ∈ [0,1)` and `0 < N < P`, `s(τ,N)/s̄^O(N) = σ(τ)`, which does not depend on `N` or
`P`. -/
theorem barrierStrength_div_eq_σ {δ τ N P : ℝ} (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Ico 0 1)
    (hN : 0 < N) (hNP : N < P) :
    p.barrierStrength τ N P / p.oligFullStrength δ N P = p.σ δ τ := by
  have hP : 0 < P := hN.trans hNP
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hψτ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hκ := p.κ_pos
  have hδ0 := hδ.1
  rw [oligFullStrength, p.barrierStrength_eq hτ hN hNP,
    p.barrierStrength_eq ⟨hδ.1.le, hδ.2⟩ hN hNP, σ, Real.div_rpow h1τ.le h1δ.le,
    Real.div_rpow hψδ.le hψτ.le, Real.rpow_neg hψτ.le, Real.rpow_neg hψδ.le]
  have : 0 < (N / P) ^ p.νbar := by positivity
  have : 0 < (1 - N / P) ^ (1 - p.νbar) := by positivity
  have : 0 < (1 - δ) ^ (p.γ * p.η / (1 - p.α * p.η)) := by positivity
  have : 0 < p.ψ τ ^ (1 - p.νbar) := by positivity
  have : 0 < p.ψ δ ^ (1 - p.νbar) := by positivity
  field_simp

/-- **RES-22**. For `τ ∈ (0,1)`, `d/dτ ln σ(τ) = 1/τ − b(τ) = d/dτ ln s(τ,N)` (RES-07). -/
theorem hasDerivAt_log_σ {δ τ : ℝ} (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ Real.log (p.σ δ t)) (1 / τ - p.strengthBracket τ) τ := by
  -- `ln σ(t) = ln s(t,1;2) − ln s̄^O(1)` near `τ`, at the population `2` with one firm
  have hs : 0 < p.oligFullStrength δ 1 2 := p.barrierStrength_pos hδ one_pos one_lt_two
  refine ((p.hasDerivAt_log_barrierStrength hτ one_pos one_lt_two).sub_const
    (Real.log (p.oligFullStrength δ 1 2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
  rw [← p.barrierStrength_div_eq_σ hδ ⟨ht.1.le, ht.2⟩ one_pos one_lt_two,
    Real.log_div (p.barrierStrength_pos ht one_pos one_lt_two).ne' hs.ne']

/-- **RES-22**. `σ(δ) = 1` at every capacity `δ ∈ (0,1)`, without A3. -/
theorem σ_self {δ : ℝ} (hδ : δ ∈ Ioo 0 1) : p.σ δ δ = 1 := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  simp [σ, div_self hδ.1.ne', div_self h1δ.ne', div_self hψδ.ne']

/-- **RES-22**. Under A3 (`0 < δ ≤ τ^s`), `σ` is continuous and strictly increasing on `[0, δ]`
with `σ(0) = 0` and `σ(δ) = 1`; hence `1/(1+σ(τ))` falls strictly from `1` to `1/2`. -/
theorem σ_props {δ : ℝ} (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) :
    ContinuousOn (p.σ δ) (Icc 0 δ) ∧ StrictMonoOn (p.σ δ) (Icc 0 δ) ∧ p.σ δ 0 = 0 ∧
      p.σ δ δ = 1 ∧ StrictAntiOn (fun τ ↦ 1 / (1 + p.σ δ τ)) (Icc 0 δ) := by
  -- `σ = s(·,1;2)/s̄^O(1)` on `[0, δ]`, and `s(·,1;2)` rises on `[0, τ^s]` (RES-08)
  have hs := p.barrierStrength_pos hδ one_pos one_lt_two
  obtain ⟨hcont, h0, hmono, -⟩ := p.barrierStrength_peak one_pos one_lt_two
  have hsub : Icc 0 δ ⊆ Ico 0 1 := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hδ.2⟩
  have heq : ∀ t ∈ Icc 0 δ, p.σ δ t = p.barrierStrength t 1 2 / p.oligFullStrength δ 1 2 :=
    fun t ht ↦ (p.barrierStrength_div_eq_σ hδ (hsub ht) one_pos one_lt_two).symm
  have hσmono : StrictMonoOn (p.σ δ) (Icc 0 δ) := by
    intro x hx y hy hxy
    rw [heq x hx, heq y hy]
    exact div_lt_div_of_pos_right (hmono ⟨hx.1, hx.2.trans hδs⟩ ⟨hy.1, hy.2.trans hδs⟩ hxy) hs
  have hσ0 : p.σ δ 0 = 0 := by simp [σ]
  refine ⟨(hcont.mono hsub).div_const _ |>.congr heq, hσmono, hσ0, p.σ_self hδ, ?_⟩
  intro x hx y hy hxy
  have hσx : 0 ≤ p.σ δ x := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, hσ0]
    · rw [← hσ0]; exact (hσmono ⟨le_rfl, hδ.1.le⟩ hx h).le
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith [hσmono hx hy hxy])

/-- **RES-22** (auxiliary). `σ(τ) ≥ 0` for `τ ∈ [0, δ]`, at every capacity `δ ∈ (0,1)`, without
A3. -/
theorem σ_nonneg {δ τ : ℝ} (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Icc 0 δ) : 0 ≤ p.σ δ τ := by
  have h1 : 0 < 1 - τ := by linarith [hτ.2, hδ.2]
  have hψ := (p.ψ_bounds ⟨hτ.1, by linarith [hτ.2, hδ.2]⟩).1
  have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have := hτ.1
  have := hδ.1
  rw [σ]; positivity

/-- **RES-21** (Section 4.3, `subsec:olig_olig`, equation (7), `deterrence_condition`). For
identical oligarchies with `0 < N < P` and `δ ∈ (0,1)`, and armaments in `[0, δ]`: nation `i` wins
an attack with probability `p = 1/(1+σ(τ_j))`, and it is deterred iff `π(τ_i) ≥ pω + (1−p)λ`. -/
theorem deterred_identical_iff {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    {a : Fin 2 → ℝ} (ha : ∀ k, a k ∈ Icc 0 δ) (i : Fin 2) :
    (p.contest (identicalOligarchies N P δ)).winProb i (a i.rev) = 1 / (1 + p.σ δ (a i.rev)) ∧
      ((p.contest (identicalOligarchies N P δ)).Deterred i a ↔
        1 / (1 + p.σ δ (a i.rev)) * p.ω (N / P) +
          (1 - 1 / (1 + p.σ δ (a i.rev))) * p.lam (N / P) ≤ p.π (a i)) := by
  have hmem : ∀ k, a k ∈ Ico 0 1 := fun k ↦ ⟨(ha k).1, (ha k).2.trans_lt hδ.2⟩
  have hs := p.barrierStrength_pos hδ hN hNP
  have hσ := p.barrierStrength_div_eq_σ hδ (hmem i.rev) hN hNP
  have hPi := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  obtain ⟨hW, hL, -, -⟩ := p.ω_lam_eq hN hNP
  have hI := p.barrierProfit_div_eq_π (hmem i) hN hNP
  -- the winning probability `s̄/(s̄ + s) = 1/(1 + s/s̄)`
  have hwin : (p.contest (identicalOligarchies N P δ)).winProb i (a i.rev) =
      1 / (1 + p.σ δ (a i.rev)) := by
    change p.oligFullStrength δ N P / (p.oligFullStrength δ N P +
      p.barrierStrength (a i.rev) N P) = _
    rw [← hσ, oligFullStrength]
    field_simp
  refine ⟨hwin, ?_⟩
  -- divide the condition by `Π(0,N;P) > 0`
  change (p.contest (identicalOligarchies N P δ)).winProb i (a i.rev) *
      p.barrierProfit 0 N (P + P) +
      (1 - (p.contest (identicalOligarchies N P δ)).winProb i (a i.rev)) * p.wage 0 N (P + P) ≤
      p.barrierProfit (a i) N P ↔ _
  rw [div_eq_iff hPi.ne'] at hW hL hI
  rw [hwin, ← two_mul, hW, hL, hI, show ∀ x y z w : ℝ, x * (y * z) + (1 - x) * (w * z) =
    (x * y + (1 - x) * w) * z from fun _ _ _ _ ↦ by ring, mul_le_mul_iff_of_pos_right hPi]

/-- **DEF-23** (Section 4.3, `subsec:olig_olig`, equation (9), `eq:deterrence_ratio`). The critical
mobilisation share `σ^*(τ) = (ω − π(τ))/(π(τ) − λ)`, for a prize `ω` and a payoff from defeat `λ`
given as arguments (`o`, `l`); it is meant where `π(τ) > λ`. -/
noncomputable def σstar (o l τ : ℝ) : ℝ := (o - p.π τ) / (p.π τ - l)

/-- **RES-23** (Section 4.3, `subsec:olig_olig`, equation (9), `eq:deterrence_ratio`). For
identical oligarchies with `0 < N < P`, `δ ∈ (0,1)` and armaments in `[0, δ]`, nation `i` is
deterred iff `π(τ_i) > λ` and `σ(τ_j) ≥ σ^*(τ_i)`. -/
theorem deterred_identical_iff_σstar {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    {a : Fin 2 → ℝ} (ha : ∀ k, a k ∈ Icc 0 δ) (i : Fin 2) :
    (p.contest (identicalOligarchies N P δ)).Deterred i a ↔
      p.lam (N / P) < p.π (a i) ∧
        p.σstar (p.ω (N / P)) (p.lam (N / P)) (a i) ≤ p.σ δ (a i.rev) := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  have hω1 : 1 < p.ω (N / P) := h1.trans (hωl _ hν).1
  have hπ1 : p.π (a i) ≤ 1 := p.π_le_one ⟨(ha i).1, (ha i).2.trans hδ.2.le⟩
  -- `σ(τⱼ) ≥ 0`
  have hσ0 : 0 ≤ p.σ δ (a i.rev) := by
    have h1 : 0 < 1 - a i.rev := by linarith [(ha i.rev).2, hδ.2]
    have hψ := (p.ψ_bounds ⟨(ha i.rev).1, by linarith [(ha i.rev).2, hδ.2]⟩).1
    have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have := (ha i.rev).1
    have := hδ.1
    rw [σ]; positivity
  rw [(p.deterred_identical_iff hN hNP hδ ha i).2, σstar]
  -- the condition is `σⱼ(πᵢ − λ) ≥ ω − πᵢ`, with `ω − πᵢ > 0`
  obtain ⟨s, hs⟩ : ∃ s, s = p.σ δ (a i.rev) := ⟨_, rfl⟩
  rw [← hs] at hσ0 ⊢
  have hkey : 1 / (1 + s) * p.ω (N / P) + (1 - 1 / (1 + s)) * p.lam (N / P) ≤ p.π (a i) ↔
      p.ω (N / P) - p.π (a i) ≤ s * (p.π (a i) - p.lam (N / P)) := by
    have h1s : 0 < 1 + s := by linarith
    have e : 1 / (1 + s) * p.ω (N / P) + (1 - 1 / (1 + s)) * p.lam (N / P) =
        (p.ω (N / P) + s * p.lam (N / P)) / (1 + s) := by field_simp; ring
    rw [e, div_le_iff₀ h1s]
    constructor <;> intro h <;> linarith
  rw [hkey]
  constructor
  · intro h
    have hpos : p.lam (N / P) < p.π (a i) := by
      by_contra! hle
      nlinarith
    exact ⟨hpos, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  · rintro ⟨hpos, h⟩
    rw [div_le_iff₀ (by linarith)] at h
    linarith

/-- **RES-23**. For `ω > 1`, on `{τ ∈ [0,1] : π(τ) > λ}`, `σ^*` is positive and strictly
increasing in `τ`; at such `τ` it is strictly increasing in `ω` and, for `λ < π(τ)`, in `λ`. -/
theorem σstar_props {o l : ℝ} (ho : 1 < o) :
    (∀ τ ∈ Icc (0 : ℝ) 1, l < p.π τ → 0 < p.σstar o l τ) ∧
      StrictMonoOn (p.σstar o l) {τ | τ ∈ Icc 0 1 ∧ l < p.π τ} ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, l < p.π τ → StrictMono fun o' ↦ p.σstar o' l τ) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun l' ↦ p.σstar o l' τ) (Iio (p.π τ)) := by
  have hnum : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < o - p.π τ := fun τ hτ ↦ by
    linarith [p.π_le_one hτ]
  refine ⟨fun τ hτ hl ↦ div_pos (hnum τ hτ) (sub_pos.2 hl), ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxl⟩ y ⟨hy, hyl⟩ hxy
    have hπ := p.π_props.2.1 hx hy hxy
    simp only [σstar]
    rw [div_lt_div_iff₀ (sub_pos.2 hxl) (sub_pos.2 hyl)]
    -- the difference of the cross products is `(o − l)(π(x) − π(y)) > 0`
    have hol : 0 < o - l := by linarith [p.π_le_one hx]
    nlinarith [mul_pos hol (sub_pos.2 hπ)]
  · intro τ _ hl o₁ o₂ ho
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.2 hl)
  · intro τ hτ l₁ hl₁ l₂ hl₂ hl
    exact div_lt_div_of_pos_left (hnum τ hτ) (sub_pos.2 hl₂) (by linarith)

/-- **RES-24** (Appendix B.6, `appendix:symmetric_peace`, Lemma B.6, `lem:symmetrisation`). For
identical oligarchies with `0 < N < P` and `δ ∈ (0,1)`: if `(τ₁, τ₂)` is mutually deterring, so
is `(m, m)` with `m = min{τ₁, τ₂}`. -/
theorem lem_symmetrisation {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    {a : Fin 2 → ℝ} (ha : (p.contest (identicalOligarchies N P δ)).MutuallyDeterring a) :
    (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ min (a 0) (a 1) := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  have hω1 : 1 < p.ω (N / P) := h1.trans (hωl _ hν).1
  have hσmono := (p.σstar_props (l := p.lam (N / P)) hω1).2.1
  obtain ⟨harms, hdet⟩ := ha
  have hmem : ∀ k, a k ∈ Icc 0 δ := harms
  have hδ1 : ∀ k, a k ∈ Icc (0 : ℝ) 1 := fun k ↦ ⟨(hmem k).1, (hmem k).2.trans hδ.2.le⟩
  -- the nation `l` with the larger tax is deterred, and the smaller tax `m = a l.rev` serves both
  obtain ⟨l, hl, hm⟩ : ∃ l : Fin 2, a l.rev ≤ a l ∧ min (a 0) (a 1) = a l.rev := by
    rcases le_total (a 0) (a 1) with h | h
    · exact ⟨1, h, min_eq_left h⟩
    · exact ⟨0, h, min_eq_right h⟩
  rw [hm]
  have hc : ∀ k, (fun _ : Fin 2 ↦ a l.rev) k ∈ Icc 0 δ := fun _ ↦ hmem l.rev
  obtain ⟨hπl, hσl⟩ := (p.deterred_identical_iff_σstar hN hNP hδ hmem l).1 (hdet l)
  have hπm : p.lam (N / P) < p.π (a l.rev) := by
    rcases hl.eq_or_lt with h | h
    · rwa [h]
    · exact hπl.trans (p.π_props.2.1 (hδ1 l.rev) (hδ1 l) h)
  have hσm : p.σstar (p.ω (N / P)) (p.lam (N / P)) (a l.rev) ≤ p.σ δ (a l.rev) := by
    refine le_trans ?_ hσl
    rcases hl.eq_or_lt with h | h
    · rw [h]
    · exact (hσmono ⟨hδ1 l.rev, hπm⟩ ⟨hδ1 l, hπl⟩ h).le
  refine ⟨fun k ↦ hmem l.rev, fun k ↦ ?_⟩
  exact (p.deterred_identical_iff_σstar hN hNP hδ hc k).2 ⟨hπm, hσm⟩

/-- **RES-25** (Appendix B.6, `appendix:symmetric_peace`). Under free exit at some tax
`τ ∈ [0,1)` (A5), `ω > λ`. -/
theorem lam_lt_ω {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P)
    (hA5 : p.wage τ N P ≤ p.barrierProfit τ N P) : p.lam (N / P) < p.ω (N / P) := by
  obtain ⟨hle, -, -, hW, hL⟩ := p.freeExit_bounds hτ hN hNP hA5
  obtain ⟨hω, hlm, -, -⟩ := p.ω_lam_eq hN hNP
  have hPi := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hP : 0 < P := hN.trans hNP
  -- `w(0,N;2P) < 1 < Π(0,N;2P)`, divided by `Π(0,N;P)`
  have h1 := hW P hP
  have h2 := hL P N hN hle
  rw [← two_mul] at h1 h2
  rw [← hω, ← hlm]
  exact div_lt_div_of_pos_right (h2.trans h1) hPi

/-- **RES-26** (Appendix B.6, `appendix:symmetric_peace`, Lemma B.7, `lem:symmetric1`). For
identical oligarchies with `0 < N < P`, under A3 (`0 < δ ≤ τ^s`) and free exit at some tax
`τ₀ ∈ [0,1)` (A5): if nation `i` is deterred at `(τ, τ)` with `τ ∈ [0, δ]`, then `π(τ) ≥ (ω+λ)/2`;
and `π(τ) ≥ (ω+λ)/2` iff `π(τ) > λ` and `σ^*(τ) ≤ 1`. -/
theorem lem_symmetric1 {N P δ τ₀ τ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hτ : τ ∈ Icc 0 δ) (i : Fin 2)
    (hdet : (p.contest (identicalOligarchies N P δ)).Deterred i fun _ ↦ τ) :
    (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π τ ∧
      ((p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π τ ↔
        p.lam (N / P) < p.π τ ∧ p.σstar (p.ω (N / P)) (p.lam (N / P)) τ ≤ 1) := by
  have hωl := p.lam_lt_ω hτ₀ hN hNP hA5
  have hc : ∀ k, (fun _ : Fin 2 ↦ τ) k ∈ Icc 0 δ := fun _ ↦ hτ
  have hdet' := (p.deterred_identical_iff hN hNP hδ hc i).2.1 hdet
  -- `σ(τ) ∈ [0,1]` (A3), so the odds `q = 1/(1+σ(τ))` are at least even
  obtain ⟨-, hmono, h0, h1, -⟩ := p.σ_props hδ hδs
  have hσ0 : 0 ≤ p.σ δ τ := by
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h, h0]
    · rw [← h0]; exact (hmono ⟨le_rfl, hδ.1.le⟩ hτ h).le
  have hσ1 : p.σ δ τ ≤ 1 := by
    rcases hτ.2.eq_or_lt with h | h
    · rw [h, h1]
    · rw [← h1]; exact (hmono hτ ⟨hδ.1.le, le_rfl⟩ h).le
  have hq : 1 / 2 ≤ 1 / (1 + p.σ δ τ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hfirst : (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π τ := by
    have : (p.ω (N / P) + p.lam (N / P)) / 2 ≤
        1 / (1 + p.σ δ τ) * p.ω (N / P) + (1 - 1 / (1 + p.σ δ τ)) * p.lam (N / P) := by
      nlinarith
    linarith
  refine ⟨hfirst, ⟨fun h ↦ ⟨by linarith, ?_⟩, fun ⟨hl, h⟩ ↦ ?_⟩⟩
  · rw [σstar, div_le_one (by linarith)]
    linarith
  · rw [σstar, div_le_one (by linarith)] at h
    linarith

/-- **RES-27** (Appendix B.1, `appendix:preliminaries`, equations (B.3), `eq:dlogincome`, and
(B.3), `eq:dlogincome_bound`). The decline of the peace income,
`−d/dτ ln π(τ) = A(τ) + D(τ)` with `A(τ) = (1/(1−αη) + ρ)/(1−τ)` and `D(τ) = ρψ'/ψ(τ)`. -/
noncomputable def negLogDerivπ (τ : ℝ) : ℝ := p.c1 / (1 - τ) + p.ρ * (p.ψ' / p.ψ τ)

/-- **RES-27**. For `τ ∈ [0,1)`: `−d/dτ ln π(τ) = A(τ) + D(τ) > 1/((1−αη)(1−τ)) > 0`, and
`π(τ) ≤ (1−τ)^(1/(1−αη)) ≤ e^(−τ/(1−αη))`, strictly for `τ > 0`; the middle term is `w^D` at
the capacity `τ`. The paper states the first bound weakly, in (B.5), `eq:dlogincome_bound`; it
holds strictly. -/
theorem π_decline {τ : ℝ} (hτ : τ ∈ Ico 0 1) :
    HasDerivAt (fun t ↦ -Real.log (p.π t)) (p.negLogDerivπ τ) τ ∧
      1 / ((1 - p.α * p.η) * (1 - τ)) < p.negLogDerivπ τ ∧
      0 < 1 / ((1 - p.α * p.η) * (1 - τ)) ∧
      p.π τ ≤ p.demWage τ ∧ p.demWage τ ≤ Real.exp (-(τ / (1 - p.α * p.η))) ∧
      (0 < τ → p.π τ < p.demWage τ ∧ p.demWage τ < Real.exp (-(τ / (1 - p.α * p.η)))) := by
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  have hd := p.one_sub_αη_pos
  have hρ := p.ρ_pos
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  obtain ⟨hψ, hψlow, hψeq, -⟩ := p.ψ_bounds ⟨hτ.1, hτ.2.le⟩
  have hψid := (p.ψ_identities τ).2.2.2
  -- the derivative: `−ln π = −c₁ ln(1−t) + ρ(ln ψ(t) − ln((1−α)η))` near `τ`
  have hderiv : HasDerivAt (fun t ↦ -Real.log (p.π t)) (p.negLogDerivπ τ) τ := by
    have h := ((((hasDerivAt_id τ).const_sub 1).log h1τ.ne').const_mul p.c1).neg.add
      ((((p.hasDerivAt_ψ τ).log hψ.ne').sub_const (Real.log ((1 - p.α) * p.η))).const_mul p.ρ)
    have hev : ∀ᶠ t in 𝓝 τ, 0 < 1 - t ∧ 0 < p.ψ t :=
      ((eventually_lt_nhds hτ.2).mono fun t ht ↦ sub_pos.2 ht).and
        (Filter.Tendsto.eventually_const_lt hψ (p.hasDerivAt_ψ τ).continuousAt)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with t ht
      rw [p.neg_log_π_eq_of ht.1 ht.2]
      rfl
    · simp only [id, negLogDerivπ]
      field_simp
  -- the bound: `A + D − 1/((1−αη)(1−τ)) = ρ(1−γ)/(ψ(τ)(1−τ)) > 0`
  have hbound : 1 / ((1 - p.α * p.η) * (1 - τ)) < p.negLogDerivπ τ := by
    have e : p.negLogDerivπ τ - 1 / ((1 - p.α * p.η) * (1 - τ)) =
        p.ρ * (1 - p.γ) / (p.ψ τ * (1 - τ)) := by
      rw [negLogDerivπ, c1, ← hψid]
      field_simp
      ring
    have : 0 < p.ρ * (1 - p.γ) / (p.ψ τ * (1 - τ)) := by positivity
    linarith
  -- `π = w^D · bracket^ρ` with the bracket in `[0,1]`, below one for `τ > 0`
  have hbr0 : 0 ≤ (1 - p.α) * p.η * (1 - τ) / p.ψ τ := by positivity
  have hbr1 : (1 - p.α) * p.η * (1 - τ) / p.ψ τ ≤ 1 := (div_le_one hψ).2 hψlow
  have hw : 0 < p.demWage τ := p.demWage_pos hτ.2
  have hπw : p.π τ = p.demWage τ * ((1 - p.α) * p.η * (1 - τ) / p.ψ τ) ^ p.ρ := rfl
  -- `(1−τ)^(1/(1−αη)) = exp(ln(1−τ)/(1−αη))` and `ln(1−τ) ≤ −τ`
  have hwexp : p.demWage τ = Real.exp (Real.log (1 - τ) * (1 / (1 - p.α * p.η))) := by
    rw [demWage, Real.rpow_def_of_pos h1τ]
  have hexp_le : ∀ x : ℝ, x ≤ -τ →
      Real.exp (x * (1 / (1 - p.α * p.η))) ≤ Real.exp (-(τ / (1 - p.α * p.η))) := by
    intro x hx
    refine Real.exp_le_exp.2 ?_
    rw [mul_one_div, ← neg_div]
    exact div_le_div_of_nonneg_right hx hd.le
  refine ⟨hderiv, hbound, by positivity, ?_, ?_, fun hτ0 ↦ ⟨?_, ?_⟩⟩
  · rw [hπw]
    exact mul_le_of_le_one_right hw.le (Real.rpow_le_one hbr0 hbr1 hρ.le)
  · rw [hwexp]
    exact hexp_le _ (by linarith [Real.log_le_sub_one_of_pos h1τ])
  · rw [hπw]
    have hlt : (1 - p.α) * p.η * (1 - τ) / p.ψ τ < 1 := by
      refine lt_of_le_of_ne hbr1 fun h ↦ hτ0.ne' (hψeq ?_)
      rwa [div_eq_one_iff_eq hψ.ne'] at h
    exact mul_lt_of_lt_one_right hw (Real.rpow_lt_one hbr0 hlt hρ)
  · rw [hwexp]
    refine Real.exp_lt_exp.2 ?_
    have hl := Real.log_lt_sub_one_of_pos h1τ (by linarith)
    rw [mul_one_div, ← neg_div]
    exact div_lt_div_of_pos_right (by linarith) hd

/-- **RES-27** (auxiliary). For `τ ∈ [0,1)`, `π'(τ) = −(A(τ) + D(τ)) π(τ)`: `π = exp(−(−ln π))`
near `τ`. -/
theorem hasDerivAt_π {τ : ℝ} (hτ : τ ∈ Ico 0 1) :
    HasDerivAt p.π (-(p.negLogDerivπ τ) * p.π τ) τ := by
  have h : HasDerivAt (fun t ↦ Real.exp (-(-Real.log (p.π t))))
      (Real.exp (-(-Real.log (p.π τ))) * -(p.negLogDerivπ τ)) τ :=
    (p.π_decline hτ).1.neg.exp
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hev : ∀ᶠ t in 𝓝 τ, 0 < 1 - t ∧ 0 < p.ψ t :=
    ((eventually_lt_nhds hτ.2).mono fun t ht ↦ sub_pos.2 ht).and
      (Filter.Tendsto.eventually_const_lt hψ (p.hasDerivAt_ψ τ).continuousAt)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev] with t ht
    have : 0 < p.π t := by
      have := ht.1; have := ht.2; rw [π]; positivity
    simp only [neg_neg, Real.exp_log this]
  · rw [neg_neg, Real.exp_log (p.π_pos hτ)]
    ring

end Params

/-- **STEP-05** (Lemma B.1, step `step:lem:low_taxes:income`). The bound `2^(1/5) < 1.14870`,
from `1.1487^5 > 2`, used for (B.10), `eq:thetacap`, and for `f_B(4/5)` in step
`step:lem:symmetric2:final` of Lemma B.8. -/
theorem two_rpow_one_fifth_lt : (2 : ℝ) ^ (1 / 5 : ℝ) < 1.1487 := by
  have h5 : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 5
  rw [h5] at this; norm_num at this

/-- **STEP-08** (Lemma B.8, step `step:lem:symmetric2:final`). The bound `2^(−1/5) > 0.87055` used
for `f_B(4/5)`, from `0.87055^5 < 1/2`. -/
theorem two_rpow_neg_one_fifth_gt : 0.87055 < (2 : ℝ) ^ (-1 / 5 : ℝ) := by
  have h5 : ((2 : ℝ) ^ (-1 / 5 : ℝ)) ^ 5 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
  by_contra h
  have := pow_le_pow_left₀ (by positivity) (not_lt.1 h) 5
  rw [h5] at this; norm_num at this

/-- **STEP-08** (proof of Lemma B.8, `lem:symmetric2`, step 2; equation (B.16), `eq:final_ineq`).
For `r ∈ [4/5, 1)`, `f_A(r) f_B(r) < 1`, where `f_A(r) = 1.075 + 0.075r` and
`f_B(r) = ((1−r)/r) ln 2 + 2^(1−r) − 2^(r−1)`. A statement about real numbers only; it is
applied at `r = ρ`. AUD-24: each term of `f_B` is bounded at `r = 4/5`, instead of the paper's
monotonicity of the product. -/
theorem lem_symmetric2_step2 {r : ℝ} (hr : r ∈ Ico (4 / 5 : ℝ) 1) :
    (1.075 + 0.075 * r) *
      ((1 - r) / r * Real.log 2 + (2 : ℝ) ^ (1 - r) - (2 : ℝ) ^ (r - 1)) < 1 := by
  obtain ⟨h1, h2⟩ := hr
  -- each term of `f_B` is at most its value at `r = 4/5`
  have hq : (1 - r) / r ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hu : (2 : ℝ) ^ (1 - r) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hl : (2 : ℝ) ^ (-1 / 5 : ℝ) ≤ (2 : ℝ) ^ (r - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog : (1 - r) / r * Real.log 2 ≤ 1 / 4 * Real.log 2 :=
    mul_le_mul_of_nonneg_right hq (Real.log_pos (by norm_num)).le
  have hB : (1 - r) / r * Real.log 2 + (2 : ℝ) ^ (1 - r) - (2 : ℝ) ^ (r - 1) < 0.4515 := by
    linarith [Real.log_two_lt_d9, two_rpow_one_fifth_lt, two_rpow_neg_one_fifth_gt]
  calc _ ≤ (1.075 + 0.075 * r) * 0.4515 := mul_le_mul_of_nonneg_left hB.le (by linarith)
    _ < 1 := by linarith

/-- **STEP-05** (Lemma B.1, step `step:lem:low_taxes:income`;
equation (B.10), `eq:thetacap`). `(2^(1/5) − 1)/((ln 2)/5) < 1.075`, from `2^(1/5) < 1.1487` and
`ln 2 > 0.6931471803` (the value is about `1.0726`). -/
theorem lem_low_taxes_step1_const :
    ((2 : ℝ) ^ ((1 : ℝ) / 5) - 1) / (Real.log 2 / 5) < 1.075 := by
  have h2 := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  linarith [two_rpow_one_fifth_lt]

/-- **STEP-05** (Lemma B.1, step `step:lem:low_taxes:income`). For `ρ ∈ [4/5, 1)`:
`(1.075 + 0.075ρ)(1−ρ) ln 2 < 0.16`, the bound on `ε_π`; here from `1.075 + 0.075ρ ≤ 1.15`,
`1 − ρ ≤ 1/5` and `ln 2 < 0.6931471808` (the paper evaluates the decreasing left-hand side at
`4/5`). -/
theorem lem_low_taxes_step1_bound {ρ : ℝ} (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1) :
    (1.075 + 0.075 * ρ) * (1 - ρ) * Real.log 2 < 0.16 := by
  obtain ⟨h1, h2⟩ := hρ
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : (1.075 + 0.075 * ρ) * (1 - ρ) ≤ 1.15 * (1 / 5) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  nlinarith

/-- **STEP-05** (Lemma B.1, step `step:lem:low_taxes:income`; equation (B.10), `eq:thetacap`). For
`τ ∈ (0,1)` with `x = ln(1/(1−τ)) ≤ (ln 2)/5`: `τ/((1−τ)x) ≤ (2^(1/5) − 1)/((ln 2)/5)`. As
`τ/(1−τ) = e^x − 1`, this is `(e^x − 1)/x` at most its value at `(ln 2)/5`; here from the chord of
the convex `exp` over `[0, (ln 2)/5]` (ML-07) instead of the paper's monotonicity of `(e^x − 1)/x`.
-/
theorem lem_low_taxes_step1_θcap {τ : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hlog : Real.log (1 / (1 - τ)) ≤ Real.log 2 / 5) :
    τ / ((1 - τ) * Real.log (1 / (1 - τ))) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 5) - 1) / (Real.log 2 / 5) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  have h1τ : 0 < 1 - τ := by linarith
  set x := Real.log (1 / (1 - τ)) with hx
  have hx0 : 0 < x := Real.log_pos (by rw [lt_div_iff₀ h1τ]; linarith)
  have hexp : Real.exp x = 1 / (1 - τ) := Real.exp_log (by positivity)
  set X := Real.log 2 / 5 with hX
  have hX0 : 0 < X := by rw [hX]; have := Real.log_two_gt_d9; linarith
  have h2X : Real.exp X = (2 : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [Real.rpow_def_of_pos (by norm_num), hX]; ring_nf
  -- the chord of the convex `exp` over `[0, X]`
  have hc := convexOn_exp.2 (mem_univ 0) (mem_univ X) (by
      have : x / X ≤ 1 := by rw [div_le_one hX0]; exact hlog
      linarith : (0 : ℝ) ≤ 1 - x / X) (by positivity : (0 : ℝ) ≤ x / X) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have he : x / X * X = x := by field_simp
  rw [he, hexp, h2X] at hc
  have key : τ / (1 - τ) ≤ x * (((2 : ℝ) ^ ((1 : ℝ) / 5) - 1) / X) := by
    have : τ / (1 - τ) = 1 / (1 - τ) - 1 := by field_simp; ring
    rw [this]
    have : x * (((2 : ℝ) ^ ((1 : ℝ) / 5) - 1) / X) =
        x / X * (2 : ℝ) ^ ((1 : ℝ) / 5) - x / X := by ring
    linarith
  rw [← div_div, div_le_iff₀ hx0]
  linarith

/-- **STEP-06** (Lemma B.8, step `step:lem:symmetric2:requirement`). For
`x ∈ (0, 1]`, `ln(1/x) ≤ (1/x − x)/2`: with `y = ln(1/x) ≥ 0` this is `y ≤ sinh y`. -/
theorem neg_log_le_half_inv_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -Real.log x ≤ (1 / x - x) / 2 := by
  have h := Real.self_le_sinh_iff.2 (neg_nonneg.2 (Real.log_nonpos hx0.le hx1))
  rw [Real.sinh_neg, Real.sinh_log hx0] at h
  have : -((x - x⁻¹) / 2) = (1 / x - x) / 2 := by ring
  linarith

/-- **STEP-06** (Lemma B.8, step `step:lem:symmetric2:requirement`; equation (B.15),
`eq:pointwise`). For `ρ ≥ 4/5`, `ω > 2^ρ`, `λ ≥ 0` and `x ∈ [(ω+λ)/2, 1]`:
`(−ln x) x [1/(x−λ) + 1/(ω−x)] < 2^(1−ρ) − 2^(ρ−1)`. By `ln(1/x) ≤ (1/x − x)/2` the left-hand side
is at most `S₁ + S₂`, `S₁ = (1−x²)/(2(x−λ))`, `S₂ = (1−x²)/(2(ω−x))`, both largest at `x = (ω+λ)/2`
(for `S₂` as `x² − 2ωx + 1 < 0` on `[ω/2, 1]`, since `ω² > 4/3`); there the sum is
`(4 − (ω+λ)²)/(2(ω−λ)) ≤ 2/ω − ω/2 < 2^(1−ρ) − 2^(ρ−1)`. The bound is sharp as `ω → 2^ρ`,
`λ → 0`; the strict inequality comes from `ω > 2^ρ`. The paper's `λ > 0` is weakened to `λ ≥ 0`. -/
theorem lem_symmetric2_step1_pointwise {ρ ω lam x : ℝ} (hρ : 4 / 5 ≤ ρ)
    (hω : (2 : ℝ) ^ ρ < ω) (hlam : 0 ≤ lam) (hx : x ∈ Icc ((ω + lam) / 2) 1) :
    (-Real.log x) * x * (1 / (x - lam) + 1 / (ω - x)) <
      (2 : ℝ) ^ (1 - ρ) - (2 : ℝ) ^ (ρ - 1) := by
  obtain ⟨hx1, hx2⟩ := hx
  -- `ω > 2^ρ ≥ 1 + ρ ln 2 > 1.55`
  have h2ρ : 1.55 < (2 : ℝ) ^ ρ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * ρ)
    have := Real.log_two_gt_d9
    nlinarith
  have hω1 : 1.55 < ω := by linarith
  set p0 := (ω + lam) / 2 with hp0
  have hlamω : lam < ω := by linarith
  have hp0x : p0 ≤ x := hx1
  have hp0pos : 0 < p0 := by rw [hp0]; linarith
  have hx0 : 0 < x := by linarith
  have hp0l : 0 < p0 - lam := by rw [hp0]; linarith
  have hωx : 0 < ω - x := by linarith
  have hωp0 : 0 < ω - p0 := by linarith
  -- `ln(1/x) ≤ (1/x − x)/2`
  have hlog := neg_log_le_half_inv_sub hx0 hx2
  have hbr : 0 ≤ x * (1 / (x - lam) + 1 / (ω - x)) := by
    have : 0 < x - lam := by linarith
    positivity
  have step1 : (-Real.log x) * x * (1 / (x - lam) + 1 / (ω - x)) ≤
      ((1 - x ^ 2) / (x - lam) + (1 - x ^ 2) / (ω - x)) / 2 := by
    calc (-Real.log x) * x * (1 / (x - lam) + 1 / (ω - x))
        = (-Real.log x) * (x * (1 / (x - lam) + 1 / (ω - x))) := by ring
      _ ≤ (1 / x - x) / 2 * (x * (1 / (x - lam) + 1 / (ω - x))) :=
          mul_le_mul_of_nonneg_right hlog hbr
      _ = _ := by
          have : x - lam ≠ 0 := by linarith
          field_simp
  -- `S₁` decreases in `x`
  have hS1 : (1 - x ^ 2) / (x - lam) ≤ (1 - p0 ^ 2) / (p0 - lam) := by
    rw [div_le_div_iff₀ (by linarith) hp0l]
    exact mul_le_mul (by nlinarith) (by linarith) hp0l.le (by nlinarith)
  -- `S₂` decreases in `x`: `p0² − 2ωp0 + 1 < 0` on `[ω/2, 1]`
  have hS2 : (1 - x ^ 2) / (ω - x) ≤ (1 - p0 ^ 2) / (ω - p0) := by
    rw [div_le_div_iff₀ hωx hωp0]
    have hq : p0 ^ 2 - 2 * ω * p0 + 1 < 0 := by
      have : (ω - p0) ^ 2 ≤ ω ^ 2 / 4 := by
        have : ω - p0 ≤ ω / 2 := by rw [hp0]; linarith
        nlinarith
      nlinarith
    have key : 1 - p0 ^ 2 ≤ (ω - p0) * (x + p0) := by nlinarith
    have e : (1 - p0 ^ 2) * (ω - x) - (1 - x ^ 2) * (ω - p0) =
        (x - p0) * ((ω - p0) * (x + p0) - (1 - p0 ^ 2)) := by ring
    have : 0 ≤ (x - p0) * ((ω - p0) * (x + p0) - (1 - p0 ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  -- at `p0`: `F(λ) = (4 − (ω+λ)²)/(2(ω−λ)) ≤ F(0) = 2/ω − ω/2`
  have hF : ((1 - p0 ^ 2) / (p0 - lam) + (1 - p0 ^ 2) / (ω - p0)) / 2 ≤ (4 - ω ^ 2) / (2 * ω) := by
    have e1 : p0 - lam = (ω - lam) / 2 := by rw [hp0]; ring
    have e2 : ω - p0 = (ω - lam) / 2 := by rw [hp0]; ring
    rw [e1, e2]
    have hωl : 0 < ω - lam := by linarith
    have e3 : ((1 - p0 ^ 2) / ((ω - lam) / 2) + (1 - p0 ^ 2) / ((ω - lam) / 2)) / 2 =
        (4 - (ω + lam) ^ 2) / (2 * (ω - lam)) := by
      rw [hp0]; field_simp; ring
    rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ lam * (3 * ω ^ 2 - 4 + lam * ω) := mul_nonneg hlam (by nlinarith)
    nlinarith
  -- `2/ω − ω/2 < 2/2^ρ − 2^ρ/2`
  have hlast : (4 - ω ^ 2) / (2 * ω) < (2 : ℝ) ^ (1 - ρ) - (2 : ℝ) ^ (ρ - 1) := by
    have e1 : (2 : ℝ) ^ (1 - ρ) = 2 / (2 : ℝ) ^ ρ := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    have e2 : (2 : ℝ) ^ (ρ - 1) = (2 : ℝ) ^ ρ / 2 := Real.rpow_sub_one (by norm_num) _
    have e3 : (4 - ω ^ 2) / (2 * ω) = 2 / ω - ω / 2 := by field_simp; ring
    rw [e1, e2, e3]
    have : 2 / ω < 2 / (2 : ℝ) ^ ρ := div_lt_div_of_pos_left (by norm_num) (by linarith) hω
    linarith
  linarith

namespace Params

variable (p : Params)

/-! ### Peace between identical oligarchies (Appendix B.6, `appendix:symmetric_peace`)

Throughout, the oligarchies are identical (A8) with `0 < N < P`, free exit at some tax
`τ₀ ∈ [0,1)` (A5) and `0 < δ ≤ τ^s` (A3); a deterring common tax is a `τ ∈ [0, δ]` at which
`(τ, τ)` is mutually deterring. The proofs use free exit only through `N ≤ (1−ρ)P` (RES-15),
which free exit at any one tax gives. -/

/-- **STEP-04** (Appendix B.6, `appendix:symmetric_peace`, paragraph "The tax τ̄",
`par:preliminaries`). The tax `τ̄` with
`π(τ̄) = (ω+λ)/2`, unique in `(0,1)` when `ω + λ < 2`. -/
noncomputable def tbar (ν : ℝ) : ℝ :=
  theUnique fun t ↦ t ∈ Ioo 0 1 ∧ p.π t = (p.ω ν + p.lam ν) / 2

/-- **STEP-04**. With `ν = N/P`: (1) if `ω + λ ≥ 2`, no tax in `[0, δ]` is a deterring common
tax, and `π(δ) < (ω+λ)/2`; (2) if `ω + λ < 2`, then `λ < 1`, `τ̄ ∈ (0,1)` is unique, `π > λ` on
`[0, τ̄]`, `σ^*` is continuous and strictly increasing there with
`σ^*(0) = (ω−1)/(1−λ) ∈ (0,1)` and `σ^*(τ̄) = 1`, `σ^*(τ) ≤ 1` iff `τ ≤ τ̄` (where `π(τ) > λ`),
and every deterring common tax lies in `(0, τ̄]`. -/
theorem deterring_common_taxes {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    (2 ≤ p.ω (N / P) + p.lam (N / P) →
      (∀ τ ∈ Icc 0 δ,
        ¬ (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ) ∧
      p.π δ < (p.ω (N / P) + p.lam (N / P)) / 2) ∧
    (p.ω (N / P) + p.lam (N / P) < 2 →
      p.lam (N / P) < 1 ∧
      (∃! t, t ∈ Ioo 0 1 ∧ p.π t = (p.ω (N / P) + p.lam (N / P)) / 2) ∧
      (∀ τ ∈ Icc 0 (p.tbar (N / P)), p.lam (N / P) < p.π τ) ∧
      ContinuousOn (p.σstar (p.ω (N / P)) (p.lam (N / P))) (Icc 0 (p.tbar (N / P))) ∧
      StrictMonoOn (p.σstar (p.ω (N / P)) (p.lam (N / P))) (Icc 0 (p.tbar (N / P))) ∧
      p.σstar (p.ω (N / P)) (p.lam (N / P)) 0 = (p.ω (N / P) - 1) / (1 - p.lam (N / P)) ∧
      (p.ω (N / P) - 1) / (1 - p.lam (N / P)) ∈ Ioo 0 1 ∧
      p.σstar (p.ω (N / P)) (p.lam (N / P)) (p.tbar (N / P)) = 1 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, p.lam (N / P) < p.π τ →
        (p.σstar (p.ω (N / P)) (p.lam (N / P)) τ ≤ 1 ↔ τ ≤ p.tbar (N / P))) ∧
      ∀ τ ∈ Icc 0 δ, (p.contest (identicalOligarchies N P δ)).MutuallyDeterring (fun _ ↦ τ) →
        τ ∈ Ioc 0 (p.tbar (N / P))) := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨hπc, hπa, hπ0, hπ1⟩ := p.π_props
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  obtain ⟨hω2, hl0⟩ := hωl _ hν
  have hω1 : 1 < p.ω (N / P) := h1.trans hω2
  have hlω := p.lam_lt_ω hτ₀ hN hNP hA5
  obtain ⟨hσpos, hσmono, -, -⟩ := p.σstar_props (l := p.lam (N / P)) hω1
  have hσ0 : p.σ δ 0 = 0 := by simp [σ]
  have hδ01 : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.le⟩
  -- the zero tax never deters: `σ^*(0) > 0 = σ(0)`
  have hzero : ¬ (p.contest (identicalOligarchies N P δ)).Deterred 0 fun _ ↦ 0 := by
    intro h
    have hc : ∀ k, (fun _ : Fin 2 ↦ (0 : ℝ)) k ∈ Icc 0 δ := fun _ ↦ ⟨le_rfl, hδ.1.le⟩
    obtain ⟨hl, hs⟩ := (p.deterred_identical_iff_σstar hN hNP hδ hc 0).1 h
    have := hσpos 0 ⟨le_rfl, zero_le_one⟩ hl
    simp only [hσ0] at hs
    linarith
  -- a deterring common tax has `π(τ) ≥ (ω+λ)/2` (RES-26)
  have heven : ∀ τ ∈ Icc 0 δ, (p.contest (identicalOligarchies N P δ)).MutuallyDeterring
      (fun _ ↦ τ) → (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π τ ∧ 0 < τ := by
    intro τ hτ hmd
    refine ⟨(p.lem_symmetric1 hN hNP hδ hδs hτ₀ hA5 hτ 0 (hmd.2 0)).1, ?_⟩
    rcases hτ.1.eq_or_lt with h | h
    · exact absurd (h ▸ hmd.2 0) hzero
    · exact h
  have hπδ : p.π δ < 1 := hπ0 ▸ hπa ⟨le_rfl, zero_le_one⟩ hδ01 hδ.1
  refine ⟨fun hge ↦ ⟨fun τ hτ hmd ↦ ?_, by linarith⟩, fun hlt ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := heven τ hτ hmd
    have : p.π τ < 1 := hπ0 ▸ hπa ⟨le_rfl, zero_le_one⟩ ⟨hτ.1, hτ.2.trans hδ.2.le⟩ h2
    linarith
  -- `ω + λ < 2`
  have hl1 : p.lam (N / P) < 1 := by linarith
  set m := (p.ω (N / P) + p.lam (N / P)) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hm1 : m < 1 := by rw [hm]; linarith
  have hlm : p.lam (N / P) < m := by rw [hm]; linarith
  -- `τ̄` by the intermediate value theorem
  have hex : ∃! t, t ∈ Ioo 0 1 ∧ p.π t = m := by
    obtain ⟨t, ht, hπt⟩ := intermediate_value_Icc' zero_le_one hπc
      (⟨by rw [hπ1]; exact hm0.le, by rw [hπ0]; exact hm1.le⟩ : m ∈ Icc (p.π 1) (p.π 0))
    have ht0 : t ≠ 0 := by rintro rfl; rw [hπ0] at hπt; linarith
    have ht1 : t ≠ 1 := by rintro rfl; rw [hπ1] at hπt; linarith
    refine ⟨t, ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, hπt⟩, ?_⟩
    rintro s ⟨hs, hπs⟩
    exact hπa.injOn ⟨hs.1.le, hs.2.le⟩ ht (hπs.trans hπt.symm)
  obtain ⟨htb, hπtb⟩ : p.tbar (N / P) ∈ Ioo 0 1 ∧ p.π (p.tbar (N / P)) = m :=
    theUnique_spec hex
  have htb01 : p.tbar (N / P) ∈ Icc (0 : ℝ) 1 := ⟨htb.1.le, htb.2.le⟩
  have hsub : Icc 0 (p.tbar (N / P)) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl htb.2.le
  -- `π(τ) ≥ m` iff `τ ≤ τ̄` on `[0,1]`
  have hle_iff : ∀ τ ∈ Icc (0 : ℝ) 1, m ≤ p.π τ ↔ τ ≤ p.tbar (N / P) := fun τ hτ ↦ by
    rw [← hπtb]; exact hπa.le_iff_ge htb01 hτ
  have hπgt : ∀ τ ∈ Icc 0 (p.tbar (N / P)), p.lam (N / P) < p.π τ := fun τ hτ ↦
    hlm.trans_le ((hle_iff τ (hsub hτ)).2 hτ.2)
  -- `σ^* ≤ 1` iff `π ≥ m`, where `π > λ`
  have hσ1 : ∀ τ ∈ Icc (0 : ℝ) 1, p.lam (N / P) < p.π τ →
      (p.σstar (p.ω (N / P)) (p.lam (N / P)) τ ≤ 1 ↔ m ≤ p.π τ) := by
    intro τ _ hl
    rw [σstar, div_le_one (sub_pos.2 hl), hm]
    constructor <;> intro h <;> linarith
  refine ⟨hl1, hex, hπgt, ?_, hσmono.mono fun τ hτ ↦ ⟨hsub hτ, hπgt τ hτ⟩, ?_, ?_, ?_,
    fun τ hτ hl ↦ (hσ1 τ hτ hl).trans (hle_iff τ hτ), fun τ hτ hmd ↦ ?_⟩
  · intro τ hτ
    have hc : ContinuousWithinAt p.π (Icc 0 (p.tbar (N / P))) τ :=
      (hπc τ (hsub hτ)).mono hsub
    exact (continuousWithinAt_const.sub hc).div (hc.sub continuousWithinAt_const)
      (sub_pos.2 (hπgt τ hτ)).ne'
  · simp [σstar, hπ0]
  · constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  · rw [σstar, hπtb, hm, div_eq_one_iff_eq (by linarith)]; ring
  · obtain ⟨h1, h2⟩ := heven τ hτ hmd
    exact ⟨h2, (hle_iff τ ⟨hτ.1, hτ.2.trans hδ.2.le⟩).1 h1⟩

/-- **STEP-04** (auxiliary). Under free exit and `ω + λ < 2`, with `ν = N/P`: `τ̄ ∈ (0,1)`,
`π(τ̄) = (ω+λ)/2`, and every `τ ∈ (0, τ̄]` lies in `(0,1)` with
`π(τ) ≥ (ω+λ)/2 > 2^(ρ−1)` and `λ < π(τ) < ω`. -/
theorem tbar_facts {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) (hsum : p.ω (N / P) + p.lam (N / P) < 2) :
    p.tbar (N / P) ∈ Ioo 0 1 ∧ p.π (p.tbar (N / P)) = (p.ω (N / P) + p.lam (N / P)) / 2 ∧
      ∀ τ ∈ Ioc 0 (p.tbar (N / P)), τ ∈ Ioo 0 1 ∧
        (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π τ ∧ (2 : ℝ) ^ (p.ρ - 1) < p.π τ ∧
        p.lam (N / P) < p.π τ ∧ p.π τ < p.ω (N / P) := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  obtain ⟨hω2, hl0⟩ := hωl _ hν
  have hlω := p.lam_lt_ω hτ₀ hN hNP hA5
  obtain ⟨-, hex, -⟩ :=
    (p.deterring_common_taxes hN hNP p.τs_spec.1 le_rfl hτ₀ hA5).2 hsum
  obtain ⟨htb, hπtb⟩ := theUnique_spec hex
  refine ⟨htb, hπtb, fun τ hτ ↦ ?_⟩
  have hτ1 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans_lt htb.2⟩
  have hπτ : (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π τ := by
    rw [← hπtb]
    exact p.π_props.2.1.antitoneOn ⟨hτ1.1.le, hτ1.2.le⟩ ⟨htb.1.le, htb.2.le⟩ hτ.2
  have hπ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ1.1.le, hτ1.2.le⟩
  have h2 : (2 : ℝ) ^ (p.ρ - 1) = (2 : ℝ) ^ p.ρ / 2 := Real.rpow_sub_one two_ne_zero _
  refine ⟨hτ1, hπτ, by rw [h2]; linarith, by linarith, by linarith⟩

/-- **STEP-05** (Appendix B.1, `appendix:preliminaries`, proof of Lemma B.1, `lem:low_taxes`,
step 1; equations (B.8) `eq:incomecap`, (B.9) `eq:taucap`, (B.8) `eq:thetacap`, (B.9)
`eq:incomeelasticity`). Assume (POP). For `τ ∈ (0,1)` with `π(τ) ≥ 2^(ρ−1)`:
`0 < −ln π(τ) ≤ (1−ρ) ln 2 ≤ (ln 2)/5`;
`ln(1/(1−τ)) ≤ (1−αη)(−ln π(τ)) ≤ (ln 2)/5`;
`τ/((1−τ) ln(1/(1−τ))) ≤ (2^(1/5) − 1)/((ln 2)/5) < 1.075`;
`τ (−d/dτ ln π(τ)) ≤ (1.075 + 0.075ρ)(−ln π(τ))`; and so `τ (−d/dτ ln π(τ)) < 0.16`, as
`(1.075 + 0.075ρ)(1−ρ) ln 2 < 0.16`. -/
theorem lem_low_taxes_step1 (hPOP : p.POP) {τ : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hπ : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ) :
    (0 < -Real.log (p.π τ) ∧ -Real.log (p.π τ) ≤ (1 - p.ρ) * Real.log 2 ∧
      (1 - p.ρ) * Real.log 2 ≤ Real.log 2 / 5) ∧
    (Real.log (1 / (1 - τ)) ≤ (1 - p.α * p.η) * (-Real.log (p.π τ)) ∧
      (1 - p.α * p.η) * (-Real.log (p.π τ)) ≤ Real.log 2 / 5) ∧
    (τ / ((1 - τ) * Real.log (1 / (1 - τ))) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 5) - 1) / (Real.log 2 / 5) ∧
      ((2 : ℝ) ^ ((1 : ℝ) / 5) - 1) / (Real.log 2 / 5) < 1.075) ∧
    τ * p.negLogDerivπ τ ≤ (1.075 + 0.075 * p.ρ) * (-Real.log (p.π τ)) ∧
    τ * p.negLogDerivπ τ < 0.16 := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  have hρ := p.ρ_pos
  have hd := p.one_sub_αη_pos
  have hd1 : 1 - p.α * p.η < 1 := by have := mul_pos p.α_pos p.η_pos; linarith
  have hc1 : 0 < p.c1 := by rw [c1]; positivity
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  obtain ⟨hψ, hψlow, -, -⟩ := p.ψ_bounds ⟨hτ0.le, hτ1.le⟩
  have hψ0 : p.ψ 0 = (1 - p.α) * p.η := (p.ψ_identities 0).1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hπpos := p.π_pos ⟨hτ0.le, hτ1⟩
  have hπ1 : p.π τ < 1 := by
    have := p.π_props.2.1 ⟨le_rfl, zero_le_one⟩ ⟨hτ0.le, hτ1.le⟩ hτ0
    rwa [p.π_props.2.2.1] at this
  -- `−ln π = π_A + π_B` with `π_A = c₁ L`, `L = ln(1/(1−τ)) > 0`, `π_B = ρ ln(ψ/((1−α)η))`
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / (1 - τ)) := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; exact Real.log_pos (by rw [lt_div_iff₀ h1τ]; linarith)
  have hsplit := p.neg_log_π_eq ⟨hτ0.le, hτ1⟩
  rw [← hL] at hsplit
  -- `π_B ≥ −ρL`, as `ψ(τ)/((1−α)η) ≥ 1 − τ`
  have hB : -(p.ρ * L) ≤ p.ρ * Real.log (p.ψ τ / ((1 - p.α) * p.η)) := by
    have : Real.log (1 - τ) ≤ Real.log (p.ψ τ / ((1 - p.α) * p.η)) :=
      Real.log_le_log h1τ (by rw [le_div_iff₀ ha]; linarith)
    have hL' : L = -Real.log (1 - τ) := by rw [hL, one_div, Real.log_inv]
    have := mul_le_mul_of_nonneg_left this hρ.le
    rw [hL']
    linarith
  -- (B.8) (`eq:incomecap`)
  have hneg0 : 0 < -Real.log (p.π τ) := neg_pos.2 (Real.log_neg hπpos hπ1)
  have hcap : -Real.log (p.π τ) ≤ (1 - p.ρ) * Real.log 2 := by
    have h := Real.log_le_log (by positivity) hπ
    rw [Real.log_rpow (by norm_num)] at h
    linarith
  have hPOP' : (1 - p.ρ) * Real.log 2 ≤ Real.log 2 / 5 := by
    have : (1 : ℝ) - p.ρ ≤ 1 / 5 := by unfold POP at hPOP; linarith
    have := mul_le_mul_of_nonneg_right this hl2.le
    linarith
  -- (B.10): `−ln π ≥ c₁L − ρL = L/(1−αη)`
  have htau : L ≤ (1 - p.α * p.η) * (-Real.log (p.π τ)) := by
    have hc : p.c1 * L - p.ρ * L = L / (1 - p.α * p.η) := by rw [c1]; field_simp; ring
    have : L / (1 - p.α * p.η) ≤ -Real.log (p.π τ) := by linarith
    rwa [div_le_iff₀ hd, mul_comm] at this
  have hdx : (1 - p.α * p.η) * (-Real.log (p.π τ)) ≤ -Real.log (p.π τ) :=
    mul_le_of_le_one_left hneg0.le hd1.le
  have htau2 : (1 - p.α * p.η) * (-Real.log (p.π τ)) ≤ Real.log 2 / 5 := by linarith
  -- (B.10) (`eq:thetacap`)
  have hθ := lem_low_taxes_step1_θcap ⟨hτ0, hτ1⟩ (by rw [← hL]; linarith)
  have hconst := lem_low_taxes_step1_const
  suffices hfin : τ * p.negLogDerivπ τ ≤ (1.075 + 0.075 * p.ρ) * (-Real.log (p.π τ)) by
    refine ⟨⟨hneg0, hcap, hPOP'⟩, ⟨by rw [← hL]; exact htau, htau2⟩, ⟨hθ, hconst⟩, hfin, ?_⟩
    -- `ε_π < 0.16`, as `(1.075 + 0.075ρ)(1−ρ) ln 2 < 0.16`
    have hb := lem_low_taxes_step1_bound ⟨hPOP, p.ρ_lt_one⟩
    have hc := mul_le_mul_of_nonneg_left hcap (by linarith : (0 : ℝ) ≤ 1.075 + 0.075 * p.ρ)
    have e : (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) * Real.log 2) =
        (1.075 + 0.075 * p.ρ) * (1 - p.ρ) * Real.log 2 := by ring
    linarith
  -- (B.12): `τA ≤ 1.075 π_A` and `τD ≤ π_B` (from `ln x ≤ x − 1` at `x = ψ(0)/ψ(τ)`)
  rw [← hL] at hθ
  have hA : τ * (p.c1 / (1 - τ)) ≤ 1.075 * (p.c1 * L) := by
    have hθ' : τ / ((1 - τ) * L) ≤ 1.075 := hθ.trans hconst.le
    have e : τ * (p.c1 / (1 - τ)) = p.c1 * L * (τ / ((1 - τ) * L)) := by field_simp
    rw [e, mul_comm (1.075 : ℝ)]
    exact mul_le_mul_of_nonneg_left hθ' (mul_pos hc1 hL0).le
  have hD : τ * (p.ρ * (p.ψ' / p.ψ τ)) ≤ p.ρ * Real.log (p.ψ τ / ((1 - p.α) * p.η)) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hψ : 0 < (1 - p.α) * p.η / p.ψ τ)
    rw [Real.log_div ha.ne' hψ.ne'] at hlog
    rw [Real.log_div hψ.ne' ha.ne']
    have e : (1 - p.α) * p.η / p.ψ τ - 1 = -(τ * (p.ψ' / p.ψ τ)) := by
      have := (p.ψ_identities τ).2.2.1
      field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_left (by linarith : τ * (p.ψ' / p.ψ τ) ≤
      Real.log (p.ψ τ) - Real.log ((1 - p.α) * p.η)) hρ.le
    linarith [show τ * (p.ρ * (p.ψ' / p.ψ τ)) = p.ρ * (τ * (p.ψ' / p.ψ τ)) by ring]
  have hsum : τ * p.negLogDerivπ τ = τ * (p.c1 / (1 - τ)) + τ * (p.ρ * (p.ψ' / p.ψ τ)) := by
    rw [negLogDerivπ]; ring
  rw [hsum]
  have hρL : p.ρ * L ≤ p.ρ * (-Real.log (p.π τ)) := by
    have : L ≤ -Real.log (p.π τ) := by linarith
    exact mul_le_mul_of_nonneg_left this hρ.le
  linarith

/-- **STEP-06** (proof of Lemma B.8, `lem:symmetric2`, step 1; equation (B.15), `eq:pointwise`).
Assume (POP), free exit and `ω + λ < 2`, with `ν = N/P`. Then
`(−ln x) x [1/(x−λ) + 1/(ω−x)] < 2^(1−ρ) − 2^(ρ−1)` for `x ∈ [(ω+λ)/2, 1]`, and for
`τ ∈ (0, τ̄]`, `ln σ^*` is differentiable at `τ` with
`τ d/dτ ln σ^*(τ) ≤ (1.075 + 0.075ρ)(2^(1−ρ) − 2^(ρ−1))`. -/
theorem lem_symmetric2_step1 (hPOP : p.POP) {N P τ₀ τ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hsum : p.ω (N / P) + p.lam (N / P) < 2) (hτ : τ ∈ Ioc 0 (p.tbar (N / P))) :
    (∀ x ∈ Icc ((p.ω (N / P) + p.lam (N / P)) / 2) 1,
      (-Real.log x) * x * (1 / (x - p.lam (N / P)) + 1 / (p.ω (N / P) - x)) <
        (2 : ℝ) ^ (1 - p.ρ) - (2 : ℝ) ^ (p.ρ - 1)) ∧
    ∃ d, HasDerivAt (fun t ↦ Real.log (p.σstar (p.ω (N / P)) (p.lam (N / P)) t)) d τ ∧
      τ * d ≤ (1.075 + 0.075 * p.ρ) * ((2 : ℝ) ^ (1 - p.ρ) - (2 : ℝ) ^ (p.ρ - 1)) := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨-, -, -, -, -, hωl⟩ := p.ω_lam_props
  obtain ⟨hω2, hl0⟩ := hωl _ hν
  have hlω := p.lam_lt_ω hτ₀ hN hNP hA5
  have hρ := p.ρ_pos
  -- the facts on `τ̄` (STEP-04, at the capacity `τ^s`, which they do not involve)
  obtain ⟨-, hex, hπgt, -⟩ :=
    (p.deterring_common_taxes hN hNP p.τs_spec.1 le_rfl hτ₀ hA5).2 hsum
  obtain ⟨htb, hπtb⟩ := theUnique_spec hex
  have hτ1 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans_lt htb.2⟩
  have hπτ : (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π τ := by
    rw [← hπtb]
    exact p.π_props.2.1.antitoneOn ⟨hτ1.1.le, hτ1.2.le⟩ ⟨htb.1.le, htb.2.le⟩ hτ.2
  have hπ1 : p.π τ < 1 := by
    have := p.π_props.2.1 ⟨le_rfl, zero_le_one⟩ ⟨hτ1.1.le, hτ1.2.le⟩ hτ1.1
    rwa [p.π_props.2.2.1] at this
  have hπl : p.lam (N / P) < p.π τ := hπgt τ ⟨hτ.1.le, hτ.2⟩
  have hπω : p.π τ < p.ω (N / P) := by linarith [p.ω_lam_props.2.2.2.2.1]
  have hpw : ∀ x ∈ Icc ((p.ω (N / P) + p.lam (N / P)) / 2) 1,
      (-Real.log x) * x * (1 / (x - p.lam (N / P)) + 1 / (p.ω (N / P) - x)) <
        (2 : ℝ) ^ (1 - p.ρ) - (2 : ℝ) ^ (p.ρ - 1) :=
    fun x hx ↦ lem_symmetric2_step1_pointwise hPOP hω2 hl0.le hx
  refine ⟨hpw, ?_⟩
  -- `ln σ^* = ln(ω − π) − ln(π − λ)` near `τ`
  have hπd := p.hasDerivAt_π ⟨hτ1.1.le, hτ1.2⟩
  have h := ((hπd.const_sub (p.ω (N / P))).log (sub_pos.2 hπω).ne').sub
    ((hπd.sub_const (p.lam (N / P))).log (sub_pos.2 hπl).ne')
  have hev : ∀ᶠ t in 𝓝 τ, p.π t < p.ω (N / P) ∧ p.lam (N / P) < p.π t :=
    (Filter.Tendsto.eventually_lt_const hπω hπd.continuousAt).and
      (Filter.Tendsto.eventually_const_lt hπl hπd.continuousAt)
  refine ⟨_, h.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hev] with t ht
    rw [σstar, Real.log_div (sub_pos.2 ht.1).ne' (sub_pos.2 ht.2).ne']
    rfl
  -- `τ d = (τ(A+D)) · π[1/(π−λ) + 1/(ω−π)]`, bounded by STEP-05 and (B.15), `eq:pointwise`
  obtain ⟨D, hD⟩ : ∃ D, D = p.negLogDerivπ τ := ⟨_, rfl⟩
  rw [← hD]
  obtain ⟨x, hx⟩ : ∃ x, x = p.π τ := ⟨_, rfl⟩
  rw [← hx] at hπτ hπ1 hπl hπω ⊢
  have hxl : 0 < x - p.lam (N / P) := sub_pos.2 hπl
  have hωx : 0 < p.ω (N / P) - x := sub_pos.2 hπω
  have e : τ * (-(-D * x) / (p.ω (N / P) - x) - -D * x / (x - p.lam (N / P))) =
      (τ * D) * (x * (1 / (x - p.lam (N / P)) + 1 / (p.ω (N / P) - x))) := by
    field_simp
    ring
  rw [e]
  -- `π(τ) ≥ (ω+λ)/2 > ω/2 > 2^(ρ−1)`
  have h2 : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ := by
    rw [Real.rpow_sub_one two_ne_zero, ← hx]
    linarith
  have hs1 := (p.lem_low_taxes_step1 hPOP hτ1 h2).2.2.2.1
  rw [← hD, ← hx] at hs1
  have hB : 0 ≤ x * (1 / (x - p.lam (N / P)) + 1 / (p.ω (N / P) - x)) :=
    mul_nonneg (by linarith) (add_nonneg (one_div_nonneg.2 hxl.le) (one_div_nonneg.2 hωx.le))
  have hpt := hpw x ⟨hπτ, hπ1.le⟩
  have hc : 0 ≤ 1.075 + 0.075 * p.ρ := by linarith
  calc (τ * D) * (x * (1 / (x - p.lam (N / P)) + 1 / (p.ω (N / P) - x)))
      ≤ (1.075 + 0.075 * p.ρ) * (-Real.log x) *
          (x * (1 / (x - p.lam (N / P)) + 1 / (p.ω (N / P) - x))) :=
        mul_le_mul_of_nonneg_right hs1 hB
    _ = (1.075 + 0.075 * p.ρ) * ((-Real.log x) * x *
          (1 / (x - p.lam (N / P)) + 1 / (p.ω (N / P) - x))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpt.le hc

/-- **STEP-07** (Appendix B.1, `appendix:preliminaries`, proof of Lemma B.1, `lem:low_taxes`,
step 2). For `τ ∈ (0,1)`, `b(τ) ≤ (1/ρ)(−d/dτ ln π(τ))`, so
`ε_σ(τ) = τ d/dτ ln σ(τ) = 1 − h(τ) ≥ 1 − (τ/ρ)(−d/dτ ln π(τ)) = 1 − ε_π(τ)/ρ`; if moreover
(POP) holds and `π(τ) ≥ 2^(ρ−1)`, then
`τ d/dτ ln σ(τ) ≥ 1 − (1.075 + 0.075ρ)((1−ρ)/ρ) ln 2` and `τ d/dτ ln σ(τ) > 0.8`. -/
theorem lem_low_taxes_step2 {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    p.strengthBracket τ ≤ p.negLogDerivπ τ / p.ρ ∧
      1 - τ / p.ρ * p.negLogDerivπ τ ≤ 1 - p.scaledBracket τ ∧
      (p.POP → (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ →
        1 - (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) / p.ρ * Real.log 2) ≤ 1 - p.scaledBracket τ ∧
          0.8 < 1 - p.scaledBracket τ) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  have hρ := p.ρ_pos
  have hρ1 := p.ρ_lt_one
  have hd := p.one_sub_αη_pos
  have hψ := (p.ψ_bounds ⟨hτ0.le, hτ1.le⟩).1
  obtain ⟨hν0, hν1⟩ := p.νbar_mem
  have hF0 : 0 < 1 / ((1 - p.α * p.η) * (1 - τ)) := by positivity
  have hF := (p.π_decline ⟨hτ0.le, hτ1⟩).2.1
  -- `ρ · γη/(1−αη) · 1/(1−τ) ≤ 1/((1−αη)(1−τ))`, as `γηρ < 1`
  have hγη : p.γ * p.η * p.ρ ≤ 1 := by
    have := mul_lt_mul'' p.γ_lt_one p.η_lt_one p.γ_pos.le p.η_pos.le
    have := mul_lt_mul'' this hρ1 (mul_pos p.γ_pos p.η_pos).le hρ.le
    linarith
  have hE : p.ρ * (p.γ * p.η / (1 - p.α * p.η) * (1 / (1 - τ))) ≤
      1 / ((1 - p.α * p.η) * (1 - τ)) := by
    have e : p.ρ * (p.γ * p.η / (1 - p.α * p.η) * (1 / (1 - τ))) =
        p.γ * p.η * p.ρ * (1 / ((1 - p.α * p.η) * (1 - τ))) := by field_simp
    rw [e]
    exact mul_le_of_le_one_left hF0.le hγη
  have hFc : 1 / ((1 - p.α * p.η) * (1 - τ)) ≤ p.c1 / (1 - τ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by rw [c1]; linarith) h1τ.le
  have hb : p.strengthBracket τ ≤ p.negLogDerivπ τ / p.ρ := by
    rw [le_div_iff₀ hρ, mul_comm, strengthBracket, mul_add]
    rcases le_or_gt 0 p.ψ' with hs | hs
    · -- `ψ' ≥ 0`: `(1−ν^s)ψ'/ψ ≤ ψ'/ψ`
      have hq : 0 ≤ p.ψ' / p.ψ τ := div_nonneg hs hψ.le
      have : p.ρ * ((1 - p.νbar) * (p.ψ' / p.ψ τ)) ≤ p.ρ * (p.ψ' / p.ψ τ) :=
        mul_le_mul_of_nonneg_left (by have := mul_nonneg hν0.le hq; linarith) hρ.le
      rw [negLogDerivπ]
      linarith
    · -- `ψ' < 0`: the second term is negative, and `1/((1−αη)(1−τ)) < A + D`
      have hq : p.ψ' / p.ψ τ < 0 := div_neg_of_neg_of_pos hs hψ
      have : p.ρ * ((1 - p.νbar) * (p.ψ' / p.ψ τ)) < 0 :=
        mul_neg_of_pos_of_neg hρ (mul_neg_of_pos_of_neg (by linarith) hq)
      linarith
  have hh : 1 - τ / p.ρ * p.negLogDerivπ τ ≤ 1 - p.scaledBracket τ := by
    have := mul_le_mul_of_nonneg_left hb hτ0.le
    rw [scaledBracket]
    have e : τ / p.ρ * p.negLogDerivπ τ = τ * (p.negLogDerivπ τ / p.ρ) := by ring
    linarith
  refine ⟨hb, hh, fun hPOP hπ ↦ ?_⟩
  obtain ⟨⟨-, hcap, -⟩, -, -, hs1, hlt⟩ := p.lem_low_taxes_step1 hPOP ⟨hτ0, hτ1⟩ hπ
  have hc : 0 ≤ 1.075 + 0.075 * p.ρ := by linarith
  have h1 : τ * p.negLogDerivπ τ ≤ (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) * Real.log 2) :=
    hs1.trans (mul_le_mul_of_nonneg_left hcap hc)
  have h2 : τ / p.ρ * p.negLogDerivπ τ ≤
      (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) / p.ρ * Real.log 2) := by
    have e1 : τ / p.ρ * p.negLogDerivπ τ = τ * p.negLogDerivπ τ / p.ρ := by ring
    have e2 : (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) / p.ρ * Real.log 2) =
        (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) * Real.log 2) / p.ρ := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h1 hρ.le
  -- `> 0.8`: `ε_π/ρ < 0.16/ρ ≤ 0.2`, as `ρ ≥ 4/5`
  have hρ45 : 4 / 5 ≤ p.ρ := hPOP
  have h3 : τ / p.ρ * p.negLogDerivπ τ < 0.2 := by
    rw [show τ / p.ρ * p.negLogDerivπ τ = τ * p.negLogDerivπ τ / p.ρ by ring, div_lt_iff₀ hρ]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- **RES-28** (Appendix B.6, `appendix:symmetric_peace`, Lemma B.8, `lem:symmetric2`). Assume
(POP), free exit and `ω + λ < 2`, with `ν = N/P`. For every `τ ∈ (0, τ̄]` and every capacity
`δ ∈ (0,1)`, `ln σ(τ) − ln σ^*(τ)` is differentiable at `τ` with a positive derivative: the
peacetime army outgrows the requirement. -/
theorem lem_symmetric2 (hPOP : p.POP) {N P δ τ₀ τ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hsum : p.ω (N / P) + p.lam (N / P) < 2) (hτ : τ ∈ Ioc 0 (p.tbar (N / P))) :
    ∃ d, HasDerivAt (fun t ↦ Real.log (p.σ δ t) -
      Real.log (p.σstar (p.ω (N / P)) (p.lam (N / P)) t)) d τ ∧ 0 < d := by
  obtain ⟨-, -, hfac⟩ := p.tbar_facts hN hNP hτ₀ hA5 hsum
  obtain ⟨hτ1, -, h2, -, -⟩ := hfac τ hτ
  obtain ⟨-, d2, hd2, hb2⟩ := p.lem_symmetric2_step1 hPOP hN hNP hτ₀ hA5 hsum hτ
  have hd1 := p.hasDerivAt_log_σ hδ hτ1
  have h3 := ((p.lem_low_taxes_step2 hτ1).2.2 hPOP h2.le).1
  have h4 := lem_symmetric2_step2 (r := p.ρ) ⟨hPOP, p.ρ_lt_one⟩
  refine ⟨_, hd1.sub hd2, ?_⟩
  -- `τ(d ln σ − d ln σ^*) ≥ 1 − f_A f_B > 0` (STEP-06, STEP-07, STEP-08)
  have e : τ * (1 / τ - p.strengthBracket τ) = 1 - p.scaledBracket τ := by
    rw [scaledBracket, mul_sub, mul_one_div_cancel hτ1.1.ne']
  have h4' : (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) / p.ρ * Real.log 2) +
      (1.075 + 0.075 * p.ρ) * ((2 : ℝ) ^ (1 - p.ρ) - (2 : ℝ) ^ (p.ρ - 1)) < 1 := by
    have : (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) / p.ρ * Real.log 2 + (2 : ℝ) ^ (1 - p.ρ) -
        (2 : ℝ) ^ (p.ρ - 1)) = (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) / p.ρ * Real.log 2) +
        (1.075 + 0.075 * p.ρ) * ((2 : ℝ) ^ (1 - p.ρ) - (2 : ℝ) ^ (p.ρ - 1)) := by ring
    linarith
  have hpos : 0 < τ * (1 / τ - p.strengthBracket τ - d2) := by
    rw [mul_sub, e]
    linarith
  exact pos_of_mul_pos_right hpos hτ1.1.le

/-- **STEP-09** (proof of Proposition 3, `prop:symmetric_peace`, part 1). Assume (POP),
A3, free exit and A8, with `ν = N/P`. (1) There is peace iff `π(δ) ≥ (ω+λ)/2`. (2) If there is
peace, the deterring common taxes form an interval `[τ̲, δ]` with `τ̲ ∈ (0, δ]`,
`σ(τ̲) = σ^*(τ̲)`, and `(τ̲, τ̲)` is the equilibrium armament. -/
theorem symmetric_peace_condition (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    ((p.contest (identicalOligarchies N P δ)).Peace ↔
      (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π δ) ∧
    ((p.contest (identicalOligarchies N P δ)).Peace → ∃ τl ∈ Ioc 0 δ,
      {τ | τ ∈ Icc 0 δ ∧
          (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} = Icc τl δ ∧
        p.σ δ τl = p.σstar (p.ω (N / P)) (p.lam (N / P)) τl ∧
        (p.contest (identicalOligarchies N P δ)).IsEquilibriumArmament fun _ ↦ τl) := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  obtain ⟨hω2, hl0⟩ := hωl _ hν
  have hω1 : 1 < p.ω (N / P) := h1.trans hω2
  have hlω := p.lam_lt_ω hτ₀ hN hNP hA5
  obtain ⟨hσc, hσm, hσ0, hσ1, -⟩ := p.σ_props hδ hδs
  have hδ01 : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.le⟩
  have hδδ : δ ∈ Icc 0 δ := ⟨hδ.1.le, le_rfl⟩
  obtain ⟨hstep1, hstep2⟩ := p.deterring_common_taxes hN hNP hδ hδs hτ₀ hA5
  have hσstar_pos := (p.σstar_props (l := p.lam (N / P)) hω1).1
  -- `σ > 0` on `(0, δ]`
  have hσpos : ∀ τ ∈ Ioc 0 δ, 0 < p.σ δ τ := fun τ hτ ↦ by
    rw [← hσ0]; exact hσm ⟨le_rfl, hδ.1.le⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
  -- deterrence at a common tax, by the critical share (RES-23)
  have hdet : ∀ τ ∈ Icc 0 δ, (p.contest (identicalOligarchies N P δ)).MutuallyDeterring
      (fun _ ↦ τ) ↔ p.lam (N / P) < p.π τ ∧
        p.σstar (p.ω (N / P)) (p.lam (N / P)) τ ≤ p.σ δ τ := by
    intro τ hτ
    have hc : ∀ k, (fun _ : Fin 2 ↦ τ) k ∈ Icc 0 δ := fun _ ↦ hτ
    exact ⟨fun h ↦ (p.deterred_identical_iff_σstar hN hNP hδ hc 0).1 (h.2 0),
      fun h ↦ ⟨hc, fun i ↦ (p.deterred_identical_iff_σstar hN hNP hδ hc i).2 h⟩⟩
  -- peace gives a deterring common tax (RES-24)
  have hcommon : (p.contest (identicalOligarchies N P δ)).Peace → ∃ τ ∈ Icc 0 δ,
      (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ := by
    rintro ⟨a, ha⟩
    have hmem : ∀ k, a k ∈ Icc 0 δ := ha.1
    exact ⟨min (a 0) (a 1), ⟨le_min (hmem 0).1 (hmem 1).1, (min_le_left _ _).trans (hmem 0).2⟩,
      p.lem_symmetrisation hN hNP hδ ha⟩
  -- `Δ = ln σ − ln σ^*` rises on `(0, τ̄]` (RES-28)
  have hΔ : p.ω (N / P) + p.lam (N / P) < 2 → StrictMonoOn (fun t ↦ Real.log (p.σ δ t) -
      Real.log (p.σstar (p.ω (N / P)) (p.lam (N / P)) t)) (Ioc 0 (p.tbar (N / P))) := by
    intro hsum
    have hd := fun t (ht : t ∈ Ioc 0 (p.tbar (N / P))) ↦
      p.lem_symmetric2 hPOP hN hNP hδ hτ₀ hA5 hsum ht
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
    · intro t ht
      obtain ⟨d, hd', -⟩ := hd t ht
      exact hd'.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      obtain ⟨d, hd', hpos⟩ := hd t ⟨ht.1, ht.2.le⟩
      rw [hd'.deriv]
      exact hpos
  -- `Δ ≥ 0` iff `σ^* ≤ σ`, where both are positive
  have hΔiff : ∀ τ ∈ Ioc 0 δ, p.lam (N / P) < p.π τ →
      (0 ≤ Real.log (p.σ δ τ) - Real.log (p.σstar (p.ω (N / P)) (p.lam (N / P)) τ) ↔
        p.σstar (p.ω (N / P)) (p.lam (N / P)) τ ≤ p.σ δ τ) := by
    intro τ hτ hl
    have h1 := hσstar_pos τ ⟨hτ.1.le, hτ.2.trans hδ.2.le⟩ hl
    rw [sub_nonneg, Real.log_le_log_iff h1 (hσpos τ hτ)]
  -- with peace, `ω + λ < 2` and `δ ≤ τ̄`
  have hpeace : (p.contest (identicalOligarchies N P δ)).Peace →
      p.ω (N / P) + p.lam (N / P) < 2 ∧ δ ≤ p.tbar (N / P) := by
    intro hp
    obtain ⟨τ0, hτ0, hmd⟩ := hcommon hp
    have hsum : p.ω (N / P) + p.lam (N / P) < 2 := by
      by_contra! h
      exact (hstep1 h).1 τ0 hτ0 hmd
    refine ⟨hsum, ?_⟩
    obtain ⟨-, -, -, -, -, -, -, hσt, -, hin⟩ := hstep2 hsum
    obtain ⟨htb, -, -⟩ := p.tbar_facts hN hNP hτ₀ hA5 hsum
    have hτ0' := hin τ0 hτ0 hmd
    by_contra! hlt
    -- `Δ(τ̄) = ln σ(τ̄) < 0 ≤ Δ(τ₀)`
    have hσtb : p.σ δ (p.tbar (N / P)) < 1 := by
      rw [← hσ1]; exact hσm ⟨htb.1.le, hlt.le⟩ hδδ hlt
    have hΔtb : Real.log (p.σ δ (p.tbar (N / P))) -
        Real.log (p.σstar (p.ω (N / P)) (p.lam (N / P)) (p.tbar (N / P))) < 0 := by
      rw [hσt, Real.log_one, sub_zero]
      exact Real.log_neg (hσpos _ ⟨htb.1, hlt.le⟩) hσtb
    have hd0 := (hdet τ0 hτ0).1 hmd
    have hΔ0 := (hΔiff τ0 ⟨hτ0'.1, hτ0.2⟩ hd0.1).2 hd0.2
    have := (hΔ hsum).monotoneOn hτ0' ⟨htb.1, le_rfl⟩ hτ0'.2
    linarith
  -- (1)
  have hcond : (p.contest (identicalOligarchies N P δ)).Peace ↔
      (p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π δ := by
    constructor
    · intro hp
      obtain ⟨hsum, hδt⟩ := hpeace hp
      obtain ⟨htb, hπtb, -⟩ := p.tbar_facts hN hNP hτ₀ hA5 hsum
      rw [← hπtb]
      exact p.π_props.2.1.antitoneOn hδ01 ⟨htb.1.le, htb.2.le⟩ hδt
    · intro h
      have hl : p.lam (N / P) < p.π δ := by linarith
      refine ⟨fun _ ↦ δ, (hdet δ hδδ).2 ⟨hl, ?_⟩⟩
      rw [hσ1, σstar, div_le_one (sub_pos.2 hl)]
      linarith
  refine ⟨hcond, fun hp ↦ ?_⟩
  -- (2): the first zero of `g = σ − σ^*` on `[0, δ]` (RES-38)
  obtain ⟨hsum, hδt⟩ := hpeace hp
  obtain ⟨-, -, hπgt, hσsc, -, hσs0, hσs0m, -, -, -⟩ := hstep2 hsum
  have hsubδ : Icc 0 δ ⊆ Icc 0 (p.tbar (N / P)) := Icc_subset_Icc le_rfl hδt
  have hgc : ContinuousOn (fun t ↦ p.σ δ t - p.σstar (p.ω (N / P)) (p.lam (N / P)) t)
      (Icc 0 δ) := hσc.sub (hσsc.mono hsubδ)
  have hg0 : p.σ δ 0 - p.σstar (p.ω (N / P)) (p.lam (N / P)) 0 < 0 := by
    rw [hσ0, hσs0]; linarith [hσs0m.1]
  have hlδ : p.lam (N / P) < p.π δ := by linarith [hcond.1 hp]
  have hgδ : 0 ≤ p.σ δ δ - p.σstar (p.ω (N / P)) (p.lam (N / P)) δ := by
    have : p.σstar (p.ω (N / P)) (p.lam (N / P)) δ ≤ 1 := by
      rw [σstar, div_le_one (sub_pos.2 hlδ)]; linarith [hcond.1 hp]
    rw [hσ1]; linarith
  obtain ⟨τl, hτl, hgl, hneg, -⟩ := exists_first_zero hδ.1 hgc hg0 hgδ
  have hτlδ : Ioc 0 δ ⊆ Ioc 0 (p.tbar (N / P)) := fun t ht ↦ ⟨ht.1, ht.2.trans hδt⟩
  have hσl : p.σ δ τl = p.σstar (p.ω (N / P)) (p.lam (N / P)) τl := by linarith
  -- the deterring common taxes are `[τ̲, δ]`
  have hS : {τ | τ ∈ Icc 0 δ ∧
      (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} = Icc τl δ := by
    ext τ
    constructor
    · rintro ⟨hτ, hmd⟩
      have hd := (hdet τ hτ).1 hmd
      refine ⟨not_lt.1 fun h ↦ ?_, hτ.2⟩
      have := hneg τ ⟨hτ.1, h⟩
      linarith [hd.2]
    · intro hτ
      have hτ' : τ ∈ Ioc 0 δ := ⟨hτl.1.trans_le hτ.1, hτ.2⟩
      have hτ0 : τ ∈ Icc 0 δ := ⟨hτ'.1.le, hτ'.2⟩
      have hl := hπgt τ (hsubδ hτ0)
      refine ⟨hτ0, (hdet τ hτ0).2 ⟨hl, ?_⟩⟩
      have hΔl : Real.log (p.σ δ τl) -
          Real.log (p.σstar (p.ω (N / P)) (p.lam (N / P)) τl) = 0 := by rw [hσl, sub_self]
      have := (hΔ hsum).monotoneOn (hτlδ hτl) (hτlδ hτ') hτ.1
      exact (hΔiff τ hτ' hl).1 (by linarith)
  have hmemS : τl ∈ {τ | τ ∈ Icc 0 δ ∧
      (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} := by
    rw [hS]; exact ⟨le_rfl, hτl.2⟩
  refine ⟨τl, hτl, hS, hσl, hmemS.2, fun b hb i ↦ ?_⟩
  -- any mutually deterring pair: its smaller tax is a deterring common tax (RES-24)
  have hmem : ∀ k, b k ∈ Icc 0 δ := hb.1
  have hmin : min (b 0) (b 1) ∈ {τ | τ ∈ Icc 0 δ ∧
      (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} :=
    ⟨⟨le_min (hmem 0).1 (hmem 1).1, (min_le_left _ _).trans (hmem 0).2⟩,
      p.lem_symmetrisation hN hNP hδ hb⟩
  rw [hS] at hmin
  have hi : min (b 0) (b 1) ≤ b i := by
    fin_cases i
    exacts [min_le_left _ _, min_le_right _ _]
  exact hmin.1.trans hi

/-- **STEP-10** (proof of Proposition 3, `prop:symmetric_peace`, part 1, the workers). Under
the hypotheses of STEP-09, if there is peace, then `w(0,N;2P) < w(τ,N;P)` for every `τ ∈ [0, δ]`. -/
theorem symmetric_peace_workers (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeace : (p.contest (identicalOligarchies N P δ)).Peace) :
    ∀ τ ∈ Icc 0 δ, p.wage 0 N (2 * P) < p.wage τ N P := by
  intro τ hτ
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have h0 : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, one_pos⟩
  have hτ1 : τ ∈ Ico 0 1 := ⟨hτ.1, hτ.2.trans_lt hδ.2⟩
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1.2
  have hc : 0 < 1 / (1 - p.α * p.η) := one_div_pos.2 p.one_sub_αη_pos
  obtain ⟨-, -, -, -, -, hωl⟩ := p.ω_lam_props
  obtain ⟨hω2, hl0⟩ := hωl _ hν
  have hw0 := (p.wage_spec h0 hN hNP).2.2.1
  -- `w(τ,N;P) ≥ (1−τ)^(1/(1−αη)) w(0,N;P)`, as `ψ(τ)/(1−τ) ≥ ψ(0)`
  have hψτ := (p.ψ_bounds ⟨hτ1.1, hτ1.2.le⟩).1
  have hψ0 := (p.ψ_bounds ⟨le_rfl, zero_le_one⟩).1
  have hψle := (p.ψ_bounds ⟨hτ1.1, hτ1.2.le⟩).2.2.2
  have hX : 0 < N / P / (1 - N / P) := div_pos hν.1 (sub_pos.2 hν.2)
  have hwτ : (1 - τ) ^ (1 / (1 - p.α * p.η)) * p.wage 0 N P ≤ p.wage τ N P := by
    rw [p.wage_eq hτ1 hN hNP, p.wage_eq h0 hN hNP, sub_zero, Real.one_rpow, one_mul, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hρ1.le)
      (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ hX.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hψle hη1.le]
  -- `(1−τ)^(1/(1−αη)) ≥ w^D(δ) ≥ π(δ) ≥ (ω+λ)/2 > 2^(ρ−1)` (RES-27, STEP-09)
  have hwD : p.demWage δ ≤ (1 - τ) ^ (1 / (1 - p.α * p.η)) :=
    Real.rpow_le_rpow (by linarith [hδ.2]) (by linarith [hτ.2]) hc.le
  have hπδ := (p.π_decline ⟨hδ.1.le, hδ.2⟩).2.2.2.1
  have hcond := ((p.symmetric_peace_condition hPOP hN hNP hδ hδs hτ₀ hA5).1).1 hpeace
  have h2 : (2 : ℝ) ^ (p.ρ - 1) = (2 : ℝ) ^ p.ρ / 2 := Real.rpow_sub_one two_ne_zero _
  have hbig : (2 : ℝ) ^ (p.ρ - 1) < (1 - τ) ^ (1 / (1 - p.α * p.η)) := by
    rw [h2]; linarith
  -- `w(0,N;2P) = ((P−N)/(2P−N))^(1−ρ) w(0,N;P) < 2^(ρ−1) w(0,N;P)` (RES-14)
  have h2P : N < 2 * P := by linarith
  have hPN : 0 < P - N := sub_pos.2 hNP
  have h2PN : 0 < 2 * P - N := sub_pos.2 h2P
  have hW1 := (p.warPayoff_eq hN hNP).2.1
  have hW2 := (p.warPayoff_eq hN h2P).2.1
  simp only [oligDefeatPayoff] at hW1 hW2
  have hratio : p.wage 0 N (2 * P) = ((P - N) / (2 * P - N)) ^ (1 - p.ρ) * p.wage 0 N P := by
    rw [hW1, hW2, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have hhalf : ((P - N) / (2 * P - N)) ^ (1 - p.ρ) < (2 : ℝ) ^ (p.ρ - 1) := by
    have hlt : (P - N) / (2 * P - N) < 2⁻¹ := by
      rw [div_lt_iff₀ h2PN]; linarith
    calc ((P - N) / (2 * P - N)) ^ (1 - p.ρ) < (2⁻¹ : ℝ) ^ (1 - p.ρ) :=
          Real.rpow_lt_rpow (by positivity) hlt hρ1
      _ = (2 : ℝ) ^ (p.ρ - 1) := by
          rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
  calc p.wage 0 N (2 * P) = ((P - N) / (2 * P - N)) ^ (1 - p.ρ) * p.wage 0 N P := hratio
    _ < (1 - τ) ^ (1 / (1 - p.α * p.η)) * p.wage 0 N P :=
        mul_lt_mul_of_pos_right (hhalf.trans hbig) hw0
    _ ≤ p.wage τ N P := hwτ

/-- **STEP-09**. The smallest deterring common tax `τ̲` of two identical oligarchies, where there
is peace (`τlow_spec`). -/
noncomputable def τlow (N P δ : ℝ) : ℝ :=
  theUnique (IsLeast {τ | τ ∈ Icc 0 δ ∧
    (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ})

/-- **STEP-09**. Under the hypotheses of STEP-09, if there is peace, `τ̲` is the least
deterring common tax, it lies in `(0, δ]`, and `(τ̲, τ̲)` is the equilibrium armament. -/
theorem τlow_spec (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeace : (p.contest (identicalOligarchies N P δ)).Peace) :
    IsLeast {τ | τ ∈ Icc 0 δ ∧
        (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} (p.τlow N P δ) ∧
      p.τlow N P δ ∈ Ioc 0 δ ∧
      (p.contest (identicalOligarchies N P δ)).IsEquilibriumArmament fun _ ↦ p.τlow N P δ := by
  obtain ⟨τl, hτl, hS, -, heq⟩ :=
    (p.symmetric_peace_condition hPOP hN hNP hδ hδs hτ₀ hA5).2 hpeace
  have hleast : IsLeast {τ | τ ∈ Icc 0 δ ∧
      (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} τl := by
    rw [hS]; exact isLeast_Icc hτl.2
  have hlow : p.τlow N P δ = τl := theUnique_eq ⟨τl, hleast, fun y hy ↦ hy.unique hleast⟩ hleast
  rw [hlow]
  exact ⟨hleast, hτl, heq⟩

/-! ### Elasticities in the tax (Appendix B.1, `appendix:preliminaries`) -/

/-- **RES-30** (Appendix B.1, `appendix:preliminaries`, paragraph "Elasticities in the tax",
equation (B.6), `eq:T_notation`). `𝒯(τ) = τ/((1−αη)(1−τ))`. -/
noncomputable def taxRatio (τ : ℝ) : ℝ := τ / ((1 - p.α * p.η) * (1 - τ))

/-- **RES-30**. The elasticity of the peace income, `ε_π(τ) = −τ d/dτ ln π(τ)` (RES-27). -/
noncomputable def επ (τ : ℝ) : ℝ := τ * p.negLogDerivπ τ

/-- **RES-30**. The elasticity of the peacetime share, `ε_σ(τ) = τ d/dτ ln σ(τ) = 1 − h(τ)`
(RES-22, RES-08). -/
noncomputable def εσ (τ : ℝ) : ℝ := 1 - p.scaledBracket τ

/-- **RES-30** (auxiliary). The identity behind `ε_π`, over abstract reals: with `d = 1−αη`,
`g = 1−γ`, `ψ = ρd(1−τ) + gτ` and `ψ' = g − ρd`, and `𝒯 = τ/(d(1−τ))`,
`τ(c₁/(1−τ) + ρψ'/ψ) = T + ρ gT(1+dT)/(ρ + gT)`. -/
theorem επ_identity {ρ d g τ : ℝ} (hd : d ≠ 0) (h1 : 1 - τ ≠ 0)
    (hψ : ρ * d * (1 - τ) + g * τ ≠ 0) :
    τ * ((1 / d + ρ) / (1 - τ) + ρ * ((g - ρ * d) / (ρ * d * (1 - τ) + g * τ))) =
      τ / (d * (1 - τ)) + ρ * (g * (τ / (d * (1 - τ))) * (1 + d * (τ / (d * (1 - τ)))) /
        (ρ + g * (τ / (d * (1 - τ))))) := by
  have e : ρ + g * (τ / (d * (1 - τ))) = (ρ * d * (1 - τ) + g * τ) / (d * (1 - τ)) := by
    field_simp
  obtain ⟨s, hs⟩ : ∃ s, s = ρ * d * (1 - τ) + g * τ := ⟨_, rfl⟩
  rw [e, ← hs]
  rw [← hs] at hψ
  field_simp
  rw [hs]
  ring

/-- **RES-30** (auxiliary). The identity behind `ε_σ`, over abstract reals: with `d = 1−αη`,
`γη = γ − ν^sd` and `𝒯 = τ/(d(1−τ))`, `1 − τb(τ) = 1 + (d−γ)𝒯 − ((1−ν^s)/ρ)(ε_π − 𝒯)`, for any
values `s`, `s'` of `ψ(τ)`, `ψ'`. -/
theorem εσ_identity {ρ d γ η ν τ s s' : ℝ} (hd : d ≠ 0) (h1 : 1 - τ ≠ 0) (hs : s ≠ 0)
    (hρ : ρ ≠ 0) (hγη : γ * η = γ - ν * d) :
    1 - τ * (γ * η / d * (1 / (1 - τ)) + (1 - ν) * (s' / s)) =
      1 + (d - γ) * (τ / (d * (1 - τ))) -
        (1 - ν) / ρ * (τ * ((1 / d + ρ) / (1 - τ) + ρ * (s' / s)) - τ / (d * (1 - τ))) := by
  rw [hγη]
  field_simp
  ring

/-- **RES-30**. For `τ ∈ (0,1)`, with `𝒯 = 𝒯(τ)`: `1/(1−τ) = 1 + (1−αη)𝒯`,
`ψ(τ) = (1−α)η(1−τ)(1 + (1−γ)𝒯/ρ)`,
`π = (1+(1−αη)𝒯)^(−1/(1−αη)) (1 + (1−γ)𝒯/ρ)^(−ρ)`,
`ε_π = 𝒯 + ρ(1−γ)𝒯(1+(1−αη)𝒯)/(ρ + (1−γ)𝒯)`,
`ε_σ = 1 + (1−αη−γ)𝒯 − ((1−ν^s)/ρ)(ε_π − 𝒯)`, `ε_τ(τ) = (1−τ)ε_π(τ)`, and `𝒯 ≤ ε_π ≤ 2𝒯`. -/
theorem elasticities_eq {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    1 / (1 - τ) = 1 + (1 - p.α * p.η) * p.taxRatio τ ∧
    p.ψ τ = (1 - p.α) * p.η * (1 - τ) * (1 + (1 - p.γ) / p.ρ * p.taxRatio τ) ∧
    p.π τ = (1 + (1 - p.α * p.η) * p.taxRatio τ) ^ (-(1 / (1 - p.α * p.η))) *
      (1 + (1 - p.γ) / p.ρ * p.taxRatio τ) ^ (-p.ρ) ∧
    p.επ τ = p.taxRatio τ + p.ρ * ((1 - p.γ) * p.taxRatio τ *
      (1 + (1 - p.α * p.η) * p.taxRatio τ) / (p.ρ + (1 - p.γ) * p.taxRatio τ)) ∧
    p.εσ τ = 1 + (1 - p.α * p.η - p.γ) * p.taxRatio τ -
      (1 - p.νbar) / p.ρ * (p.επ τ - p.taxRatio τ) ∧
    p.ετ τ = (1 - τ) * p.επ τ ∧
    p.taxRatio τ ≤ p.επ τ ∧ p.επ τ ≤ 2 * p.taxRatio τ := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  have hd := p.one_sub_αη_pos
  have hρ := p.ρ_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hψ := (p.ψ_bounds ⟨hτ0.le, hτ1.le⟩).1
  have hA := p.ρ_identities.2.1
  -- `ψ(τ) = ρd(1−τ) + (1−γ)τ` and `ψ' = (1−γ) − ρd`, with `d = 1−αη`
  have hψτ : p.ψ τ = p.ρ * (1 - p.α * p.η) * (1 - τ) + (1 - p.γ) * τ := by rw [ψ, hA]
  have hψ' : p.ψ' = (1 - p.γ) - p.ρ * (1 - p.α * p.η) := by rw [ψ', hA]
  have hT : 0 < p.taxRatio τ := by rw [taxRatio]; positivity
  have hepi : p.επ τ = p.taxRatio τ + p.ρ * ((1 - p.γ) * p.taxRatio τ *
      (1 + (1 - p.α * p.η) * p.taxRatio τ) / (p.ρ + (1 - p.γ) * p.taxRatio τ)) := by
    rw [επ, negLogDerivπ, c1, taxRatio, hψτ, hψ']
    exact επ_identity hd.ne' h1τ.ne' (by rw [← hψτ]; exact hψ.ne')
  -- `γη = γ − ν^s(1−αη)`, from `(1−ρ)(1−αη) = 1−η`
  have hγη : p.γ * p.η = p.γ - p.νbar * (1 - p.α * p.η) := by
    rw [νbar, mul_assoc, p.ρ_identities.2.2.1]; ring
  refine ⟨?_, ?_, ?_, hepi, ?_, ?_, ?_, ?_⟩
  · rw [taxRatio]; field_simp; ring
  · rw [hψτ, taxRatio, hA]; field_simp
  · -- `1 − τ = (1 + d𝒯)⁻¹` and the bracket `(1−α)η(1−τ)/ψ(τ) = (1 + (1−γ)𝒯/ρ)⁻¹`
    have e1 : 1 - τ = (1 + (1 - p.α * p.η) * p.taxRatio τ)⁻¹ := by
      rw [taxRatio]; field_simp; ring
    have e2 : (1 - p.α) * p.η * (1 - τ) / p.ψ τ = (1 + (1 - p.γ) / p.ρ * p.taxRatio τ)⁻¹ := by
      rw [hψτ, taxRatio, hA]; field_simp
    have h1 : 0 ≤ 1 + (1 - p.α * p.η) * p.taxRatio τ := by positivity
    have h2 : 0 ≤ 1 + (1 - p.γ) / p.ρ * p.taxRatio τ := by positivity
    rw [π, e2, Real.rpow_neg h1, Real.rpow_neg h2, ← Real.inv_rpow h1, ← Real.inv_rpow h2, ← e1]
  · rw [εσ, scaledBracket, strengthBracket, επ, negLogDerivπ, c1, taxRatio]
    exact εσ_identity hd.ne' h1τ.ne' hψ.ne' hρ.ne' hγη
  · rw [ετ, επ, negLogDerivπ]; field_simp
  · rw [hepi]
    have : 0 ≤ p.ρ * ((1 - p.γ) * p.taxRatio τ * (1 + (1 - p.α * p.η) * p.taxRatio τ) /
        (p.ρ + (1 - p.γ) * p.taxRatio τ)) := by positivity
    linarith
  · -- the second term is at most `𝒯`: `ρ(1−γ) ≤ ρ` and `ρ(1−αη) = (1−α)η < 1`
    rw [hepi]
    have hρd : p.ρ * (1 - p.α * p.η) < 1 := by
      rw [← hA]; nlinarith [p.α_pos, p.η_lt_one, p.η_pos, p.α_lt_one]
    have hden : 0 < p.ρ + (1 - p.γ) * p.taxRatio τ := by positivity
    have : p.ρ * ((1 - p.γ) * p.taxRatio τ * (1 + (1 - p.α * p.η) * p.taxRatio τ) /
        (p.ρ + (1 - p.γ) * p.taxRatio τ)) ≤ p.taxRatio τ := by
      rw [mul_div_assoc', div_le_iff₀ hden]
      have h1 : p.ρ * (1 - p.γ) ≤ p.ρ := by nlinarith [p.γ_pos]
      have h2 : p.ρ * (1 - p.α * p.η) * ((1 - p.γ) * p.taxRatio τ) ≤
          (1 - p.γ) * p.taxRatio τ := by
        have := mul_pos hg hT
        nlinarith
      nlinarith
    linarith

/-- **RES-30**. `ε_σ ≤ 1` on `(0,1)`, `ε_σ > 0` on `(0, τ^s)`, `ε_σ(τ^s) = 0`, and `ε_σ` is
strictly decreasing on `(0,1)`. -/
theorem εσ_props :
    (∀ τ ∈ Ioo (0 : ℝ) 1, p.εσ τ ≤ 1) ∧ (∀ τ ∈ Ioo 0 p.τs, 0 < p.εσ τ) ∧ p.εσ p.τs = 0 ∧
      StrictAntiOn p.εσ (Ioo 0 1) := by
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ p.one_sub_scaledBracket_pos hτ, ?_, ?_⟩
  · have := mul_nonneg hτ.1.le (p.strengthBracket_nonneg ⟨hτ.1.le, hτ.2⟩)
    rw [εσ, scaledBracket]
    linarith
  · rw [εσ, p.τs_spec.2, sub_self]
  · intro x hx y hy hxy
    have := p.scaledBracket_props.2.2.1 ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
    rw [εσ, εσ]
    linarith

/-! ### Low taxes (Appendix B.1, `appendix:preliminaries`, Lemma B.1, `lem:low_taxes`) -/

/-- **RES-69** (Appendix B.1, `appendix:preliminaries`, Lemma B.1, `lem:low_taxes`). For every
`τ ∈ (0,1)`, `ε_σ(τ) ≥ 1 − ε_π(τ)/ρ`. Under (POP), every `τ ∈ (0,1)` with `π(τ) ≥ 2^(ρ−1)`
satisfies `ε_π(τ) ≤ (1.075 + 0.075ρ)(−ln π(τ)) ≤ (1.075 + 0.075ρ)(1−ρ) ln 2 < 0.16` and hence
`ε_σ(τ) > 0.8`. -/
theorem lem_low_taxes {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    1 - p.επ τ / p.ρ ≤ p.εσ τ ∧
      (p.POP → (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ →
        p.επ τ ≤ (1.075 + 0.075 * p.ρ) * (-Real.log (p.π τ)) ∧
        (1.075 + 0.075 * p.ρ) * (-Real.log (p.π τ)) ≤
          (1.075 + 0.075 * p.ρ) * (1 - p.ρ) * Real.log 2 ∧
        (1.075 + 0.075 * p.ρ) * (1 - p.ρ) * Real.log 2 < 0.16 ∧
        0.8 < p.εσ τ) := by
  obtain ⟨-, h2, h3⟩ := p.lem_low_taxes_step2 hτ
  have e : 1 - p.επ τ / p.ρ = 1 - τ / p.ρ * p.negLogDerivπ τ := by rw [επ]; ring
  refine ⟨by rw [e, εσ]; exact h2, fun hPOP hπ ↦ ?_⟩
  obtain ⟨⟨-, hcap, -⟩, -, -, hs, -⟩ := p.lem_low_taxes_step1 hPOP hτ hπ
  have hc := mul_le_mul_of_nonneg_left hcap
    (by linarith [p.ρ_pos] : (0 : ℝ) ≤ 1.075 + 0.075 * p.ρ)
  have e2 : (1.075 + 0.075 * p.ρ) * ((1 - p.ρ) * Real.log 2) =
      (1.075 + 0.075 * p.ρ) * (1 - p.ρ) * Real.log 2 := by ring
  refine ⟨hs, by linarith, lem_low_taxes_step1_bound ⟨hPOP, p.ρ_lt_one⟩, ?_⟩
  rw [εσ]
  exact (h3 hPOP hπ).2

end Params

end DemOlig
