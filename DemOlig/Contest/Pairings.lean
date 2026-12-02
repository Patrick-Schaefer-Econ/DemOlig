/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.NoEntry
public import DemOlig.Contest.OligDem
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The pairings compared

Section 4.5 (`subsec:dyads_compared`) of the paper and Appendix B.11 (`appendix:dyads_compared`),
Proposition 5 (`prop:od_vs_oo`): whether a democratic or an oligarchic neighbour pacifies an
oligarchy. The oligarchic neighbour is identical to the given oligarchy and the democracy has
the same population (A7), so `ω_O = ω`. The elite share `ν` varies over `(0, 1−ρ]` at a fixed
population `P` (which is free exit at a zero tax), and the capacity over `(0, τ^s]` (A3).

On the boundary of peace between oligarchies, `π(δ) = (ω+λ)/2`; the bounds of step 2 are
functions of `ν` alone (`qRatio`, `πBound`, `θLow`, `RLow`, `σBar`, `TBar`, `εσLow`).
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

namespace Params

variable (p : Params)

/-! ### Part 1: full army -/

/-- **RES-45** (proof of Proposition 5, `prop:od_vs_oo`, part 1; equation
(B.27), `eq:od_three_conditions`). For `δ ∈ (0,1)` and `0 < N < P`, with `π = π(δ)` and
`ν = N/P`: `M_O(δ) ≥ 0`, `M_D(δ) ≥ 0` (where `θ > 0`) and the condition of Proposition 3
(`prop:symmetric_peace`) read `π ≥ ω − (ω − λ_O)/(1+R)`, `π ≥ ω − θ(ω − λ_O)/(1+R+θ)` and
`π ≥ ω − (ω − λ)/2`. -/
theorem three_conditions {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1) :
    (0 ≤ p.oligSlack δ N P P δ ↔
      p.ω (N / P) - (p.ω (N / P) - p.lamO δ N P) / (1 + p.relStrengthOD δ N P P) ≤ p.π δ) ∧
    (0 < p.θ δ N P P → (0 ≤ p.demSlack δ N P P δ ↔
      p.ω (N / P) - p.θ δ N P P * (p.ω (N / P) - p.lamO δ N P) /
        (1 + p.relStrengthOD δ N P P + p.θ δ N P P) ≤ p.π δ)) ∧
    ((p.ω (N / P) + p.lam (N / P)) / 2 ≤ p.π δ ↔
      p.ω (N / P) - (p.ω (N / P) - p.lam (N / P)) / 2 ≤ p.π δ) := by
  have hP : 0 < P := hN.trans hNP
  obtain ⟨hω, -, -⟩ := p.oligDem_objects_eq hN hNP hδ
  have hR := p.relStrengthOD_pos hδ hN hNP hP
  refine ⟨?_, fun hθ ↦ ?_, ?_⟩
  · have e : p.ω (N / P) - (p.ω (N / P) - p.lamO δ N P) / (1 + p.relStrengthOD δ N P P) =
        (p.relStrengthOD δ N P P * p.ω (N / P) + p.lamO δ N P) / (1 + p.relStrengthOD δ N P P) := by
      field_simp
      ring
    rw [oligSlack, hω, e, div_le_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  · have e : p.ω (N / P) - p.θ δ N P P * (p.ω (N / P) - p.lamO δ N P) /
          (1 + p.relStrengthOD δ N P P + p.θ δ N P P) =
        ((1 + p.relStrengthOD δ N P P) * p.ω (N / P) + p.θ δ N P P * p.lamO δ N P) /
          (1 + p.relStrengthOD δ N P P + p.θ δ N P P) := by
      field_simp
      ring
    rw [demSlack, p.σ_self hδ, hω, e, div_le_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- **STEP-23** (proof of Proposition 5, `prop:od_vs_oo`, part 1). Assume (POP), A3, free exit
and A7. If `R ≥ 1` or `θ ≤ 1 + R`, an oligarchy that taxes at capacity and is at peace with a
democracy is at peace with an identical oligarchy. -/
theorem prop_od_vs_oo_full_army (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hR : 1 ≤ p.relStrengthOD δ N P P ∨ p.θ δ N P P ≤ 1 + p.relStrengthOD δ N P P)
    (hpeace : p.CapacityPeace δ N P P) :
    (p.contest (identicalOligarchies N P δ)).Peace := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have hR0 := p.relStrengthOD_pos hδ hN hNP hP
  -- peace at the tax `δ` gives `θ > 0` and the first two conditions (RES-35, RES-45)
  have hdet := (p.capacityPeace_iff_taxDeters hN hNP hP hδ).1 hpeace
  obtain ⟨hθ, hlπ, -⟩ := (p.taxDeters_props hN hNP hP hδ).1 δ ⟨hδ.1.le, le_rfl⟩ hdet
  obtain ⟨h1, h2, -⟩ := p.three_conditions hN hNP hδ
  have hO := h1.1 hdet.1
  have hD := (h2 hθ).1 hdet.2
  -- defeat by a democracy is milder: `λ_O > λ` (RES-43)
  have hmild := p.lamO_sub_lam (N := N) (P := P) hP hδ
  obtain ⟨-, hlam, -, -⟩ := p.ω_lam_eq hN hNP
  rw [← two_mul, hlam] at hmild
  have hgap := (p.demIncome_eq hδ hP (p.demFullBudget_pos hδ hP).le le_rfl).2.2.1
  have hPi0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hlt : p.lam (N / P) < p.lamO δ N P := by
    have : 0 < p.θ δ N P P * (p.demIncomeZero δ - p.demWage δ) / p.barrierProfit 0 N P := by
      positivity
    linarith
  -- `ω − λ_O > 0`, as `λ_O < π ≤ 1 < ω`
  obtain ⟨-, -, -, -, h2ρ, hωl⟩ := p.ω_lam_props
  have hω1 : 1 < p.ω (N / P) := h2ρ.trans (hωl _ hν).1
  have hπ1 : p.π δ ≤ 1 := p.π_le_one ⟨hδ.1.le, hδ.2.le⟩
  have hx : 0 < p.ω (N / P) - p.lamO δ N P := by linarith
  rw [p.prop_symmetric_peace_part1_1 hPOP hN hNP hδ hδs hτ₀ hA5]
  -- either weight on `ω − λ_O` is at most one half
  have hhalf : p.ω (N / P) - (p.ω (N / P) - p.lamO δ N P) / 2 ≤ p.π δ := by
    rcases hR with h | h
    · have : (p.ω (N / P) - p.lamO δ N P) / (1 + p.relStrengthOD δ N P P) ≤
          (p.ω (N / P) - p.lamO δ N P) / 2 :=
        div_le_div_of_nonneg_left hx.le two_pos (by linarith)
      linarith
    · have : p.θ δ N P P * (p.ω (N / P) - p.lamO δ N P) /
          (1 + p.relStrengthOD δ N P P + p.θ δ N P P) ≤ (p.ω (N / P) - p.lamO δ N P) / 2 := by
        rw [div_le_div_iff₀ (by linarith) two_pos]
        nlinarith [mul_nonneg hx.le (sub_nonneg.2 h)]
      linarith
  linarith

/-! ### Part 2: the boundary of peace between oligarchies -/

/-- **STEP-24** (proof of Proposition 5, `prop:od_vs_oo`, part 2). A democratic neighbour pacifies
the elite share `ν` at the capacity `δ` if an oligarchy with `νP` firms that chooses its tax given
its firms is at peace with a democracy of population `P`. -/
def DemPacifies (δ P ν : ℝ) : Prop := (p.contest (oligDem (ν * P) P P δ)).Peace

/-- **STEP-24**. An oligarchic neighbour pacifies `ν` at `δ` if two identical oligarchies with
`νP` firms and population `P` are at peace. -/
def OligPacifies (δ P ν : ℝ) : Prop := (p.contest (identicalOligarchies (ν * P) P δ)).Peace

/-- **STEP-24**. `δ̂ ∈ (0,1)` with `π(δ̂) = 2^(ρ−1)`. -/
noncomputable def δhat : ℝ := theUnique fun d ↦ d ∈ Ioo 0 1 ∧ p.π d = (2 : ℝ) ^ (p.ρ - 1)

/-- **STEP-24**. `ν̂(δ) ∈ (0, 1−ρ)`, the solution of `ω + λ = 2π(δ)`: the boundary of peace
between oligarchies. -/
noncomputable def νhat (δ : ℝ) : ℝ :=
  theUnique fun ν ↦ ν ∈ Ioo 0 (1 - p.ρ) ∧ p.ω ν + p.lam ν = 2 * p.π δ

/-- **STEP-24**. `ν₀ ∈ (0, 1−ρ)`, the solution of `ω + λ = 2`. -/
noncomputable def ν0 : ℝ := theUnique fun ν ↦ ν ∈ Ioo 0 (1 - p.ρ) ∧ p.ω ν + p.lam ν = 2

/-- **STEP-25** (proof of Proposition 5, `prop:od_vs_oo`, step `step:prop:od_vs_oo:bounds`).
`q = λ/ω = ρ/(1−ρ) · ν/(2−ν)`. -/
noncomputable def qRatio (ν : ℝ) : ℝ := p.ρ / (1 - p.ρ) * (ν / (2 - ν))

/-- **STEP-25**. The peace income on the boundary, `π = (ω+λ)/2`, as a function of `ν`. -/
noncomputable def πBound (ν : ℝ) : ℝ := (p.ω ν + p.lam ν) / 2

/-- **STEP-25**. `θ⁻ = (1 − w₂)/(1 − π)` with `w₂ = q^(1−ρ)`. -/
noncomputable def θLow (ν : ℝ) : ℝ := (1 - p.qRatio ν ^ (1 - p.ρ)) / (1 - p.πBound ν)

/-- **STEP-25**. `R⁻ = (π − q^ρ ω)/(ω − π)`. -/
noncomputable def RLow (ν : ℝ) : ℝ :=
  (p.πBound ν - p.qRatio ν ^ p.ρ * p.ω ν) / (p.ω ν - p.πBound ν)

/-- **STEP-25**. `σ⁺ = 1/(R⁻(θ⁻−1))`. -/
noncomputable def σBar (ν : ℝ) : ℝ := 1 / (p.RLow ν * (p.θLow ν - 1))

/-- **STEP-25**. `𝒯⁺ = (1−π)/π`. -/
noncomputable def TBar (ν : ℝ) : ℝ := (1 - p.πBound ν) / p.πBound ν

/-- **STEP-25**. `ε_σ⁻ = 1 − 2𝒯⁺σ⁺/ρ`. -/
noncomputable def εσLow (ν : ℝ) : ℝ := 1 - 2 * p.TBar ν * p.σBar ν / p.ρ

end Params

/-- **STEP-26** (Proposition 5, step `step:prop:od_vs_oo:verify`). The bound
`2^(4/5) > 1.741` behind `ω − 1 > 0.741`, from `1.741^5 < 16`. -/
theorem two_rpow_four_fifths_gt : 1.741 < (2 : ℝ) ^ (4 / 5 : ℝ) := by
  have h5 : ((2 : ℝ) ^ (4 / 5 : ℝ)) ^ 5 = 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  have := pow_le_pow_left₀ (by positivity) (not_lt.1 h) 5
  rw [h5] at this; norm_num at this

/-- **STEP-26** (Proposition 5, step `step:prop:od_vs_oo:verify`, the bound on `R⁻`). For
`q ∈ (0, 3/20)` and `r ∈ [4/5, 1)`, `(1 + q − 2q^r)/(1 − q) > 0.837`. Through `q^r ≤ q^(4/5)` and
`x = q^(1/5)`: the polynomial `0.163 − 2x⁴ + 1.837x⁵` decreases on `[0, 0.6844]` and is positive at
`0.6844`, where `0.6844^5 > 3/20` (the paper's `0.15^4 < 0.21921^5`). -/
theorem prop_od_vs_oo_step6_RLow {q r : ℝ} (hq : q ∈ Ioo 0 (3 / 20)) (hr : r ∈ Ico (4 / 5 : ℝ) 1) :
    0.837 < (1 + q - 2 * q ^ r) / (1 - q) := by
  obtain ⟨hq0, hq1⟩ := hq
  -- `q^r ≤ q^(4/5) = x^4` with `x = q^(1/5)`, `x^5 = q`
  have hqr : q ^ r ≤ q ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) hr.1
  set x := q ^ (1 / 5 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hq0 _
  have hx5 : x ^ 5 = q := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have hx4 : x ^ 4 = q ^ (4 / 5 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  -- `x ≤ c := 0.6844`, as `c^5 > 3/20`
  have hxc : x ≤ 0.6844 := by
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_le.1 h).le 5
    norm_num at this; linarith
  -- `g(x) = 0.163 − 2x^4 + 1.837x^5` decreases on `[0, c]` and `g(c) > 0`
  have hg : 0 < 0.163 - 2 * x ^ 4 + 1.837 * x ^ 5 := by
    have hK : 0 ≤ 2 * (0.6844 ^ 3 + 0.6844 ^ 2 * x + 0.6844 * x ^ 2 + x ^ 3) -
        1.837 * (0.6844 ^ 4 + 0.6844 ^ 3 * x + 0.6844 ^ 2 * x ^ 2 + 0.6844 * x ^ 3 + x ^ 4) := by
      nlinarith [pow_pos hx0 2, pow_pos hx0 3, pow_pos hx0 4, mul_pos hx0 hx0]
    have hid : 0.163 - 2 * x ^ 4 + 1.837 * x ^ 5 =
        (0.163 - 2 * 0.6844 ^ 4 + 1.837 * 0.6844 ^ 5) + (0.6844 - x) *
        (2 * (0.6844 ^ 3 + 0.6844 ^ 2 * x + 0.6844 * x ^ 2 + x ^ 3) -
        1.837 * (0.6844 ^ 4 + 0.6844 ^ 3 * x + 0.6844 ^ 2 * x ^ 2 + 0.6844 * x ^ 3 + x ^ 4)) := by
      ring
    rw [hid]
    have : (0 : ℝ) < 0.163 - 2 * 0.6844 ^ 4 + 1.837 * 0.6844 ^ 5 := by norm_num
    nlinarith [mul_nonneg (sub_nonneg.2 hxc) hK]
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- **STEP-26** (Proposition 5, step `step:prop:od_vs_oo:verify`, the bound `θ⁻ − 1 > 3.7`). For
`q ∈ (0, 3/20)`, `u ∈ (0, 1/5]` with `1 + q < 2^u`: `E(u) = (2q)^u + 3.7·2^u < 4.7(1+q)`. `E` is
convex (ML-07), so on `[log₂(1+q), 1/5]` it is at most its larger end value; at the left end
`(2q)^u < 1`, at `1/5` the polynomial `4.7x⁵ − 1.1487x + 0.4498` in `x = q^(1/5)` is positive. -/
theorem prop_od_vs_oo_step6_E {q u : ℝ} (hq : q ∈ Ioo 0 (3 / 20)) (hu : u ∈ Ioc 0 (1 / 5))
    (hqu : 1 + q < 2 ^ u) :
    (2 * q) ^ u + 3.7 * (2 : ℝ) ^ u < 4.7 * (1 + q) := by
  obtain ⟨hq0, hq1⟩ := hq
  have h2q : 0 < 2 * q := by linarith
  -- `u₀ = log₂(1+q)`: `2^u₀ = 1 + q`, and `u₀ < u`
  set u₀ := Real.logb 2 (1 + q)
  have h2u₀ : (2 : ℝ) ^ u₀ = 1 + q := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hu₀ : 0 < u₀ := Real.logb_pos (by norm_num) (by linarith)
  have hu₀u : u₀ < u := by
    rw [← h2u₀] at hqu; exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 hqu
  -- `E` is convex, so on `[u₀, 1/5]` it is at most its larger end value
  have hconv : ConvexOn ℝ univ fun v : ℝ ↦ (2 * q) ^ v + 3.7 * (2 : ℝ) ^ v :=
    (convexOn_rpow_left h2q).add ((convexOn_rpow_left (by norm_num)).smul (by norm_num))
  have hle := hconv.le_on_segment (mem_univ u₀) (mem_univ (1 / 5))
    (by rw [segment_eq_Icc (hu₀u.le.trans hu.2)]; exact ⟨hu₀u.le, hu.2⟩)
  -- the end `u₀`: `(2q)^u₀ < 1`
  have hE₀ : (2 * q) ^ u₀ + 3.7 * (2 : ℝ) ^ u₀ < 4.7 * (1 + q) := by
    have := Real.rpow_lt_one h2q.le (by linarith) hu₀
    rw [h2u₀]; linarith
  -- the end `1/5`: with `a = 2^(1/5) < 1.1487`, `x = q^(1/5)`, `4.7x^5 − 1.1487x + 0.4498 ≥ 0`
  have hE₁ : (2 * q) ^ (1 / 5 : ℝ) + 3.7 * (2 : ℝ) ^ (1 / 5 : ℝ) < 4.7 * (1 + q) := by
    rw [Real.mul_rpow (by norm_num) hq0.le]
    set x := q ^ (1 / 5 : ℝ) with hx
    have hx0 : 0 < x := Real.rpow_pos_of_pos hq0 _
    have hx5 : x ^ 5 = q := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
    have ha := two_rpow_one_fifth_lt
    have ha0 : 0 < (2 : ℝ) ^ (1 / 5 : ℝ) := by positivity
    have hpoly : 0 < 4.7 * x ^ 5 - 1.1487 * x + 0.4498 := by
      nlinarith [sq_nonneg (x - 0.47), sq_nonneg (x ^ 2 - 0.2211),
        mul_nonneg hx0.le (sq_nonneg (x - 0.47)), mul_nonneg hx0.le (sq_nonneg (x ^ 2 - 0.2211))]
    nlinarith [mul_lt_mul_of_pos_right ha hx0]
  exact lt_of_le_of_lt hle (max_lt hE₀ hE₁)

/-- **STEP-60** (Proposition 5, step `step:prop:od_vs_oo:wage_bound`, `θ⁻ − 1 > 6.25 w₂`). One
interval of the case split in `x = q^(1/5)`: the quadratic lower bound
`(1+q)(1 + 0.16(1 + ku + (ku)²/2))` rises in `q` and in `k`, so a numerical check at `q = x₁⁵` and
at the smallest `k` of the interval suffices. -/
theorem prop_od_vs_oo_step6_5_piece {q k u x₁ K : ℝ} (hq : x₁ ^ 5 ≤ q) (hx₁ : 0 ≤ x₁)
    (hk : K ≤ k) (hK : 0 ≤ K) (hu : 0 ≤ u)
    (hnum : 1.16 * (1 + 0.7435 * u) ≤ (1 + x₁ ^ 5) * (1 + 0.16 * (1 + K * u + (K * u) ^ 2 / 2))) :
    1.16 * (1 + 0.7435 * u) ≤ (1 + q) * (1 + 0.16 * (1 + k * u + (k * u) ^ 2 / 2)) :=
  hnum.trans (by have := pow_nonneg hx₁ 5; gcongr; linarith)

/-- **STEP-26** (Proposition 5, step `step:prop:od_vs_oo:verify`). The chord of the convex `2^u`
over `[0, 1/5]` (ML-07): `2^u ≤ 1 + 5u(2^(1/5) − 1) ≤ 1 + 0.7435u`. Also used in step
`step:prop:od_vs_oo:crossing` (STEP-28), as `2^(1−ρ) − 1 < (3/4)(1−ρ)`. -/
theorem two_rpow_le_chord {u : ℝ} (hu : u ∈ Icc 0 (1 / 5)) : (2 : ℝ) ^ u ≤ 1 + 0.7435 * u := by
  have hc := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2 (mem_univ 0) (mem_univ (1 / 5))
    (by linarith [hu.2] : (0 : ℝ) ≤ 1 - 5 * u) (by linarith [hu.1] : (0 : ℝ) ≤ 5 * u) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.rpow_zero, mul_one] at hc
  have he : 5 * u * (1 / 5) = u := by ring
  rw [he] at hc
  nlinarith [two_rpow_one_fifth_lt, hu.1]

/-- **STEP-60** (Proposition 5, step `step:prop:od_vs_oo:wage_bound`, `θ⁻ − 1 > 6.25 w₂`;
AUD-14). For `q ∈ (0, 3/20)` and `u ∈ [0, 1/5]`, `1.16·2^u q^u ≤ (1+q)(q^u + 0.16)`, the paper's
`G(q,u) ≥ 0` multiplied out. With `k = ln(1/q)`: `q^(−u) = e^(ku) ≥ 1 + ku + (ku)²/2`,
`2^u ≤ 1 + 0.7435u` (the chord of the convex `2^u` on `[0, 1/5]`) and `k ≥ 5(ln 2 + 1 − 2x)`,
`x = q^(1/5)` (from `ln(2x) ≤ 2x − 1`); the resulting polynomial inequality is checked on twelve
intervals of `x ∈ (0, 0.6844]`. -/
theorem prop_od_vs_oo_step6_5_core {q u : ℝ} (hq : q ∈ Ioo 0 (3 / 20)) (hu : u ∈ Icc 0 (1 / 5)) :
    1.16 * (2 : ℝ) ^ u * q ^ u ≤ (1 + q) * (q ^ u + 0.16) := by
  obtain ⟨hq0, hq1⟩ := hq
  -- `x = q^(1/5) ∈ (0, 0.6844]`
  set x := q ^ (1 / 5 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hq0 _
  have hx5 : x ^ 5 = q := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have hxc : x ≤ 0.6844 := by
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_le.1 h).le 5
    norm_num at this; linarith
  -- `k = ln(1/q) = 5 ln(1/x) ≥ 5(ln 2 + 1 − 2x)`, from `ln(2x) ≤ 2x − 1`
  obtain ⟨k, hkdef⟩ : ∃ k, k = -Real.log q := ⟨_, rfl⟩
  have hk : 5 * (0.6931 + 1 - 2 * x) ≤ k := by
    have hlogq : Real.log q = 5 * Real.log x := by rw [← hx5, Real.log_pow]; norm_num
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * x)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have := Real.log_two_gt_d9
    rw [hkdef, hlogq]; linarith
  have hk0 : 0 ≤ k := by linarith
  -- the polynomial bound, interval by interval in `x`
  have piece : ∀ x₁ x₂ : ℝ, x₁ ≤ x → x ≤ x₂ → 0 ≤ x₁ → 0 ≤ 5 * (0.6931 + 1 - 2 * x₂) →
      1.16 * (1 + 0.7435 * u) ≤ (1 + x₁ ^ 5) * (1 + 0.16 * (1 + 5 * (0.6931 + 1 - 2 * x₂) * u +
        (5 * (0.6931 + 1 - 2 * x₂) * u) ^ 2 / 2)) →
      1.16 * (1 + 0.7435 * u) ≤ (1 + q) * (1 + 0.16 * (1 + k * u + (k * u) ^ 2 / 2)) := by
    intro x₁ x₂ h1 h2 h0 hK hnum
    exact prop_od_vs_oo_step6_5_piece (by rw [← hx5]; exact pow_le_pow_left₀ h0 h1 5) h0
      (by linarith) hK hu.1 hnum
  have hP : 1.16 * (1 + 0.7435 * u) ≤ (1 + q) * (1 + 0.16 * (1 + k * u + (k * u) ^ 2 / 2)) := by
    rcases le_or_gt x 0.3 with h' | h'
    · exact piece 0 0.3 hx0.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.0000), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.35 with h' | h'
    · exact piece 0.3 0.35 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.0167), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.4 with h' | h'
    · exact piece 0.35 0.4 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.0450), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.45 with h' | h'
    · exact piece 0.4 0.45 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.0872), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.475 with h' | h'
    · exact piece 0.45 0.475 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.1143), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.5 with h' | h'
    · exact piece 0.475 0.5 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.1497), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.525 with h' | h'
    · exact piece 0.5 0.525 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.1946), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.55 with h' | h'
    · exact piece 0.525 0.55 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.2000), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.575 with h' | h'
    · exact piece 0.55 0.575 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.2000), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.6 with h' | h'
    · exact piece 0.575 0.6 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.2000), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    rcases le_or_gt x 0.625 with h' | h'
    · exact piece 0.6 0.625 h.le h' (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.2000), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
    replace h := h'
    exact piece 0.625 0.6844 h.le hxc (by norm_num) (by norm_num)
        (by nlinarith [sq_nonneg (u - 0.2000), mul_nonneg hu.1 (sub_nonneg.2 hu.2)])
  -- `2^u ≤ 1 + 0.7435u`: the chord of the convex `2^u` on `[0, 1/5]`
  have hchord := two_rpow_le_chord hu
  -- `q^u = e^(−ku)` and `e^(ku) ≥ 1 + ku + (ku)²/2`
  have hqu : q ^ u = Real.exp (-(k * u)) := by
    rw [Real.rpow_def_of_pos hq0, hkdef]; ring_nf
  have he : 1 + k * u + (k * u) ^ 2 / 2 ≤ Real.exp (k * u) :=
    Real.quadratic_le_exp_of_nonneg (mul_nonneg hk0 hu.1)
  have he1 : q ^ u * Real.exp (k * u) = 1 := by rw [hqu, ← Real.exp_add]; simp
  have hmain : 1.16 * (2 : ℝ) ^ u ≤ (1 + q) * (1 + 0.16 * Real.exp (k * u)) := by
    nlinarith
  have hw : 0 ≤ q ^ u := Real.rpow_nonneg hq0.le u
  calc 1.16 * (2 : ℝ) ^ u * q ^ u ≤ (1 + q) * (1 + 0.16 * Real.exp (k * u)) * q ^ u :=
        mul_le_mul_of_nonneg_right hmain hw
    _ = (1 + q) * (q ^ u + 0.16) := by linear_combination (0.16 * (1 + q)) * he1

/-- **STEP-27** (Proposition 5, step `step:prop:od_vs_oo:decisive`, the final bound). For
`θ − 1 > 3.7`, `R > 0.837`, `T < 3/20` and `ε > 0.878`: `2Tθ(1+R)/(R²(θ−1)²ε) < 0.31`, because
`θ/(θ−1)²` and `(1+R)/R²` decrease, so the fraction is below
`2 · 0.15 · (4.7/3.7²)(1.837/0.837²)/0.878`. With `0.31 < 0.741 < ω − 1`, no tax below `τ̃`
deters. -/
theorem prop_od_vs_oo_step3_bound {T θ R ε : ℝ} (hT : T < 3 / 20) (hθ : 3.7 < θ - 1)
    (hR : 0.837 < R) (hε : 0.878 < ε) :
    2 * T * θ * (1 + R) / (R ^ 2 * (θ - 1) ^ 2 * ε) < 0.31 := by
  obtain ⟨s, rfl⟩ : ∃ s, θ = 1 + s := ⟨θ - 1, by ring⟩
  have hs : 1 + s - 1 = s := by ring
  rw [hs] at hθ ⊢
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have hε0 : 0 < ε := by linarith
  -- `(1+s)/s² < 4.7/3.7²` (as `4.7s² − 13.69s − 13.69 = (s − 3.7)(4.7s + 3.7)`), likewise in `R`
  have hA : (1 + s) / s ^ 2 < 4.7 / 3.7 ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hB : (1 + R) / R ^ 2 < 1.837 / 0.837 ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hA0 : 0 ≤ (1 + s) / s ^ 2 := by positivity
  have hB0 : 0 ≤ (1 + R) / R ^ 2 := by positivity
  have hid : 2 * T * (1 + s) * (1 + R) / (R ^ 2 * s ^ 2 * ε) =
      2 * T * ((1 + s) / s ^ 2) * ((1 + R) / R ^ 2) / ε := by
    field_simp
  have h1 : 2 * T * ((1 + s) / s ^ 2) * ((1 + R) / R ^ 2) ≤
      2 * (3 / 20) * (4.7 / 3.7 ^ 2) * (1.837 / 0.837 ^ 2) :=
    mul_le_mul (mul_le_mul (by linarith) hA.le hA0 (by norm_num)) hB.le hB0 (by norm_num)
  have h2 : 2 * (3 / 20 : ℝ) * (4.7 / 3.7 ^ 2) * (1.837 / 0.837 ^ 2) < 0.31 * 0.878 := by
    norm_num
  rw [hid, div_lt_iff₀ hε0]
  linarith

/-- **STEP-61** (Proposition 5, step `step:prop:od_vs_oo:factor`, the decisive tax). With
`r(T') = ε_π/𝒯 = 1 + ρ(1−γ)(1 + aT')/(ρ + (1−γ)T')` (RES-30, `a = 1 − αη`): for `0 ≤ T' ≤ T`,
`r(T') ≤ (1 + T/(2ρ)) r(T)`. If `1 − γ ≤ ρa`, `r` is weakly increasing; otherwise
`r(T') ≤ 2 − γ` and `(2−γ)(ρ + (1−γ)T) ≤ (1 + T/(2ρ))(ρ + (1−γ)T + ρ(1−γ))`,
as `(1−γ)(1/2−γ) ≤ 1/2`. -/
theorem prop_od_vs_oo_factor_ratio {ρ γ a T' T : ℝ} (hρ : 0 < ρ) (hγ : γ ∈ Icc 0 1)
    (ha : 0 ≤ a) (hT' : 0 ≤ T') (hTT : T' ≤ T) :
    1 + ρ * (1 - γ) * (1 + a * T') / (ρ + (1 - γ) * T') ≤
      (1 + T / (2 * ρ)) * (1 + ρ * (1 - γ) * (1 + a * T) / (ρ + (1 - γ) * T)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - γ := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 ≤ c := by rw [hc]; linarith [hγ.2]
  have hc1 : c ≤ 1 := by rw [hc]; linarith [hγ.1]
  have hT0 : 0 ≤ T := hT'.trans hTT
  have hD' : 0 < ρ + c * T' := by positivity
  have hD : 0 < ρ + c * T := by positivity
  have hr0 : 0 ≤ ρ * c * (1 + a * T) / (ρ + c * T) := by positivity
  have hq0 : 0 ≤ T / (2 * ρ) := by positivity
  rcases le_or_gt c (ρ * a) with h | h
  · -- `r` is weakly increasing: `r(T') ≤ r(T) ≤ (1 + T/(2ρ)) r(T)`
    have hmono : ρ * c * (1 + a * T') / (ρ + c * T') ≤ ρ * c * (1 + a * T) / (ρ + c * T) := by
      rw [div_le_div_iff₀ hD' hD]
      have : 0 ≤ ρ * c * ((T - T') * (ρ * a - c)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      nlinarith
    nlinarith
  · -- `r(T') ≤ 1 + c ≤ (1 + T/(2ρ))(1 + ρc/(ρ + cT)) ≤ (1 + T/(2ρ)) r(T)`
    have h1 : ρ * c * (1 + a * T') / (ρ + c * T') ≤ c := by
      rw [div_le_iff₀ hD']
      have : 0 ≤ c * T' * (c - ρ * a) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have h2 : ρ * c / (ρ + c * T) ≤ ρ * c * (1 + a * T) / (ρ + c * T) := by
      apply div_le_div_of_nonneg_right _ hD.le
      have : 0 ≤ ρ * c * (a * T) := by positivity
      nlinarith
    have h3 : 1 + c ≤ (1 + T / (2 * ρ)) * (1 + ρ * c / (ρ + c * T)) := by
      have e : (1 + T / (2 * ρ)) * (1 + ρ * c / (ρ + c * T)) =
          (1 + c) + T * ((1 - c) * (1 / 2 + c) + c * T / (2 * ρ)) / (ρ + c * T) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ T * ((1 - c) * (1 / 2 + c) + c * T / (2 * ρ)) / (ρ + c * T) := by
        apply div_nonneg _ hD.le
        apply mul_nonneg hT0
        have : 0 ≤ (1 - c) * (1 / 2 + c) := mul_nonneg (by linarith) (by linarith)
        positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + T / (2 * ρ))
    nlinarith

/-- **STEP-61** (Proposition 5, step `step:prop:od_vs_oo:factor`, the bound below `0.23π`). For
`ρ ≥ 4/5`, `0 ≤ T < 3/20`, `R > 0.837`, `θ − 1 > 3.7`, `ε > 0.878` and `0 ≤ e ≤ 2T`:
`(1 + T/(2ρ))(1+R) · 1/(R(θ−1)) · e/ε < 0.23`, from `1 + T/(2ρ) < 1.0938`,
`(1+R)/R < 1 + 1/0.837` and `e < 0.3`. With `T = 𝒯⁺`, `R = R⁻`, `θ = θ⁻`, `ε = ε_σ⁻`,
`e = ε_π(δ)`, the bound of the step is below `0.23π`. -/
theorem prop_od_vs_oo_factor_bound {ρ T R θ ε e : ℝ} (hρ : 4 / 5 ≤ ρ) (hT0 : 0 ≤ T)
    (hT : T < 3 / 20) (hR : 0.837 < R) (hθ : 3.7 < θ - 1) (hε : 0.878 < ε) (he0 : 0 ≤ e)
    (he : e ≤ 2 * T) :
    (1 + T / (2 * ρ)) * (1 + R) * (1 / (R * (θ - 1))) * e / ε < 0.23 := by
  have hρ0 : 0 < ρ := by linarith
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < θ - 1 := by linarith
  have hε0 : 0 < ε := by linarith
  have hF : 1 + T / (2 * ρ) < 1.09375 := by
    have : T / (2 * ρ) ≤ T / 1.6 := div_le_div_of_nonneg_left hT0 (by norm_num) (by linarith)
    have : T / 1.6 < 0.09375 := by rw [div_lt_iff₀ (by norm_num)]; linarith
    linarith
  have hF0 : 0 ≤ 1 + T / (2 * ρ) := by positivity
  have hG : (1 + R) * (1 / (R * (θ - 1))) = (1 + 1 / R) * (1 / (θ - 1)) := by
    field_simp; ring
  have hinvR : 1 / R < 1 / 0.837 := one_div_lt_one_div_of_lt (by norm_num) hR
  have hinvs : 1 / (θ - 1) < 1 / 3.7 := one_div_lt_one_div_of_lt (by norm_num) hθ
  have hG' : (1 + 1 / R) * (1 / (θ - 1)) < (1 + 1 / 0.837) * (1 / 3.7) :=
    mul_lt_mul'' (by linarith) hinvs (by positivity) (by positivity)
  have hG0 : 0 ≤ (1 + 1 / R) * (1 / (θ - 1)) := by positivity
  have h1 : (1 + T / (2 * ρ)) * ((1 + 1 / R) * (1 / (θ - 1))) * e ≤
      1.09375 * ((1 + 1 / 0.837) * (1 / 3.7)) * 0.3 :=
    mul_le_mul (mul_le_mul hF.le hG'.le hG0 (by norm_num)) (by linarith) he0 (by norm_num)
  have h2 : (1.09375 : ℝ) * ((1 + 1 / 0.837) * (1 / 3.7)) * 0.3 < 0.23 * 0.878 := by norm_num
  rw [mul_assoc (1 + T / (2 * ρ)), hG, div_lt_iff₀ hε0]
  linarith

/-- **STEP-61** (Proposition 5, step `step:prop:od_vs_oo:factor`). For `q ∈ (0, 3/20)` and
`r ∈ [4/5, 1)`: `2q^r/(1+q) < 0.39`, so `π − q^ρ ω = π(1 − 2q^ρ/(1+q)) > 0.61π`. From the bound
on `R⁻` (`prop_od_vs_oo_step6_RLow`: `2q^r < 0.163 + 1.837q`) and `q < 3/20`. -/
theorem prop_od_vs_oo_factor_q {q r : ℝ} (hq : q ∈ Ioo 0 (3 / 20)) (hr : r ∈ Ico (4 / 5 : ℝ) 1) :
    2 * q ^ r / (1 + q) < 0.39 := by
  have h := prop_od_vs_oo_step6_RLow hq hr
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  rw [lt_div_iff₀ hq1] at h
  rw [div_lt_iff₀ (by linarith [hq.1])]
  linarith [hq.2]

/-- **STEP-63** (Proposition 5, step `step:prop:od_vs_oo:effects`, the constant). For
`ρ ∈ [4/5, 1)`, `π > 0.87` and `ω − 1 > 0.741`: `(2/1.23)(ρπ − (1−ρ)²/(ρ(ω−1))) > 1.02`, as
`ρπ > 0.696` and `(1−ρ)²/ρ ≤ 1/20`. -/
theorem prop_od_vs_oo_effects_first {ρ π ω : ℝ} (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1)
    (hπ : 0.87 < π) (hω : 0.741 < ω - 1) :
    1.02 < 2 / 1.23 * (ρ * π - (1 - ρ) ^ 2 / (ρ * (ω - 1))) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hρpos : 0 < ρ := by linarith
  have hω0 : 0 < ω - 1 := by linarith
  have hρπ : 0.696 < ρ * π := by nlinarith
  have hsq : (1 - ρ) ^ 2 / (ρ * (ω - 1)) ≤ 1 / (20 * (ω - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 - ρ) ^ 2 * 20 ≤ ρ := by nlinarith
    nlinarith
  have hω' : 1 / (20 * (ω - 1)) < 1 / (20 * 0.741) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have : (1.02 : ℝ) < 2 / 1.23 * (0.696 - 1 / (20 * 0.741)) := by norm_num
  nlinarith

/-- **STEP-28** (Proposition 5, step `step:prop:od_vs_oo:crossing`, the bracket). For
`ρ ∈ [4/5, 1)`, `0 ≤ T < 3/20`, `R > 0.837`, `0 ≤ w`, `θ − 1 > 6.25w`, `ε > 0.878` and
`Y > 1.02` (STEP-63): `Y − (2+T)(1 + T/(2ρ))(1+R)w · 1/(R(θ−1))/ε > 1.02 − 0.95`, as
`(1+R)w/(R(θ−1)) < 2.2/6.25`. Applied with `T = 𝒯⁺`, `R = R⁻`, `θ = θ⁻`, `w = w(0,N;2P)`,
`ε = ε_σ⁻`. -/
theorem prop_od_vs_oo_step4_bracket {ρ T R θ w ε Y : ℝ} (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1)
    (hT0 : 0 ≤ T) (hT : T < 3 / 20) (hR : 0.837 < R)
    (hw : 0 ≤ w) (hθw : 6.25 * w < θ - 1) (hε : 0.878 < ε) (hfirst : 1.02 < Y) :
    0 < Y - (2 + T) * (1 + T / (2 * ρ)) * (1 + R) * w * (1 / (R * (θ - 1))) / ε := by
  obtain ⟨hρ0, -⟩ := hρ
  have hρpos : 0 < ρ := by linarith
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < θ - 1 := by linarith
  have hε0 : 0 < ε := by linarith
  -- the second term is below `0.95`
  have hF : 1 + T / (2 * ρ) < 1.09375 := by
    have : T / (2 * ρ) ≤ T / 1.6 := div_le_div_of_nonneg_left hT0 (by norm_num) (by linarith)
    have : T / 1.6 < 0.09375 := by rw [div_lt_iff₀ (by norm_num)]; linarith
    linarith
  have hG : (1 + R) * w * (1 / (R * (θ - 1))) = (1 + 1 / R) * (w / (θ - 1)) := by
    field_simp; ring
  have hinvR : 1 / R < 1 / 0.837 := one_div_lt_one_div_of_lt (by norm_num) hR
  have hwθ : w / (θ - 1) < 0.16 := by rw [div_lt_iff₀ hs0]; linarith
  have hG' : (1 + 1 / R) * (w / (θ - 1)) ≤ (1 + 1 / 0.837) * 0.16 :=
    mul_le_mul (by linarith) hwθ.le (by positivity) (by positivity)
  have h1 : (2 + T) * (1 + T / (2 * ρ)) * ((1 + 1 / R) * (w / (θ - 1))) ≤
      2.15 * 1.09375 * ((1 + 1 / 0.837) * 0.16) :=
    mul_le_mul (mul_le_mul (by linarith) hF.le (by positivity) (by norm_num)) hG'
      (by positivity) (by norm_num)
  have h2 : (2.15 : ℝ) * 1.09375 * ((1 + 1 / 0.837) * 0.16) < 0.95 * 0.878 := by norm_num
  have hsecond : (2 + T) * (1 + T / (2 * ρ)) * (1 + R) * w * (1 / (R * (θ - 1))) / ε < 0.95 := by
    rw [div_lt_iff₀ hε0, mul_assoc ((2 + T) * (1 + T / (2 * ρ)) * (1 + R)), mul_assoc
      ((2 + T) * (1 + T / (2 * ρ))), ← mul_assoc (1 + R), hG]
    linarith
  linarith

/-- **STEP-61** (Proposition 5, step `step:prop:od_vs_oo:factor`, the bound on the factor
`Φ`). If `R(ω−π̃) = π̃ − λ_O`, `π ≤ π̃`, `0 ≤ λ_O ≤ X < π` and `θ⁻ − 1 ≤ θ − 1`, and
`ε_t ≤ (1+𝒯⁺/(2ρ))ε/(R(θ−1))`, then with `R⁻ = (π−X)/(ω−π)`:
`(1+R)π̃ ε_t/ε_s ≤ (1+𝒯⁺/(2ρ))(1+R⁻)/(R⁻(θ⁻−1)) · πε/ε_σ⁻`. The ratio
`(1+R)π̃/R = π̃(ω−λ_O)/(π̃−λ_O)` falls in `π̃` and rises in `λ_O`. -/
theorem prop_od_vs_oo_factor_le {ρ π πt W R l X θ θl Tb ε εt es εl : ℝ} (hρ : 0 < ρ)
    (hπ0 : 0 < π) (hπt : π ≤ πt) (hl0 : 0 ≤ l) (hlX : l ≤ X) (hXπ : X < π) (hπW : πt < W)
    (hR0 : 0 < R) (hzero : R * (W - πt) = πt - l) (hθ : θl - 1 ≤ θ - 1) (hθ0 : 0 < θl - 1)
    (hTb : 0 ≤ Tb) (hε : 0 ≤ ε) (hεt : 0 ≤ εt) (hεl : 0 < εl) (hes : εl ≤ es)
    (hbound : εt ≤ (1 + Tb / (2 * ρ)) * ε / (R * (θ - 1))) :
    (1 + R) * πt * εt / es ≤ (1 + Tb / (2 * ρ)) * (1 + (π - X) / (W - π)) *
      (1 / ((π - X) / (W - π) * (θl - 1))) * (π * ε / εl) := by
  have hWπ : 0 < W - π := by linarith
  have hXπ' : 0 < π - X := by linarith
  have hπl : 0 < πt - l := by linarith
  have hπl2 : 0 < π - l := by linarith
  have hs1 : 0 < θ - 1 := by linarith
  have hπt0 : 0 < πt := by linarith
  have hWl : 0 < W - l := by linarith
  have hWX : 0 < W - X := by linarith
  have hC : 0 ≤ 1 + Tb / (2 * ρ) := by positivity
  obtain ⟨C, hCd⟩ : ∃ C, C = 1 + Tb / (2 * ρ) := ⟨_, rfl⟩
  rw [← hCd] at hC hbound ⊢
  -- the ratio
  have hzero2 : R * (W - l) = (πt - l) * (1 + R) := by linear_combination hzero
  have a1 : πt * (π - l) ≤ π * (πt - l) := by nlinarith
  have a2 : (W - l) * (π - X) ≤ (W - X) * (π - l) := by nlinarith
  have a3 : πt * (W - l) * (π - X) ≤ π * (W - X) * (πt - l) := by
    refine le_of_mul_le_mul_right ?_ hπl2
    calc πt * (W - l) * (π - X) * (π - l) = πt * (π - l) * ((W - l) * (π - X)) := by ring
      _ ≤ π * (πt - l) * ((W - l) * (π - X)) := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ ≤ π * (πt - l) * ((W - X) * (π - l)) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = π * (W - X) * (πt - l) * (π - l) := by ring
  have hY : (1 + R) * πt / R ≤ π * (W - X) / (π - X) := by
    have e : (1 + R) * πt / R = πt * (W - l) / (πt - l) := by
      rw [div_eq_div_iff hR0.ne' hπl.ne']
      linear_combination (-πt) * hzero2
    rw [e, div_le_div_iff₀ hπl hXπ']
    exact a3
  have hY0 : 0 ≤ (1 + R) * πt / R := by positivity
  -- the chain
  have h1 : (1 + R) * πt * εt / es ≤ (1 + R) * πt * εt / εl :=
    div_le_div_of_nonneg_left (by positivity) hεl hes
  have h2 : (1 + R) * πt * εt / εl ≤ (1 + R) * πt * (C * ε / (R * (θ - 1))) / εl :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) hεl.le
  have h3 : (1 + R) * πt * (C * ε / (R * (θ - 1))) / εl =
      (1 + R) * πt / R * (C * ε / ((θ - 1) * εl)) := by
    field_simp
  have hG : C * ε / ((θ - 1) * εl) ≤ C * ε / ((θl - 1) * εl) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hθ hεl.le)
  have h4 : (1 + R) * πt / R * (C * ε / ((θ - 1) * εl)) ≤
      π * (W - X) / (π - X) * (C * ε / ((θl - 1) * εl)) :=
    mul_le_mul hY hG (by positivity) (by positivity)
  have h5 : π * (W - X) / (π - X) * (C * ε / ((θl - 1) * εl)) =
      C * (1 + (π - X) / (W - π)) * (1 / ((π - X) / (W - π) * (θl - 1))) * (π * ε / εl) := by
    field_simp
    ring
  calc (1 + R) * πt * εt / es ≤ (1 + R) * πt * (C * ε / (R * (θ - 1))) / εl := h1.trans h2
    _ = (1 + R) * πt / R * (C * ε / ((θ - 1) * εl)) := h3
    _ ≤ _ := h4
    _ = _ := h5

/-- **STEP-63** (Proposition 5, step `step:prop:od_vs_oo:effects`, in abstract reals). From the
zero `R(ω−π̃) = π̃ − λ_O`, `0 ≤ Φ ≤ π̃ − λ_O` (STEP-61), the logarithmic derivatives along the
boundary (`DR ≤ (ν−ν^s)/(1−ν) ε_ν`, as `R` falls in `δ` at a fixed elite share, AUD-11;
`Dω = −ρν/((2−ν)(1−ν)) ε_ν`; `Dλ ≤ −ρ/(1−ν) ε_ν`, as `λ_O` falls in `δ`), `λ_O ≥ π q^ρ ω`,
`ν ≤ 2(1−ρ)q/ρ`, `π̃ ≤ 1` and `ε_ν/(1−ν) = 2πε/(λβ)` with `β < 1.23`:
`−(π̃ − λ_O − Φ)DR − RωDω − λ_ODλ > (πε/w)(2/1.23)Z` with `Z = ρπ − (1−ρ)²/(ρ(ω−1))`,
where `w = q^(1−ρ)`. -/
theorem prop_od_vs_oo_effects_bound {ρ ν νb q Q w W lam π πt R l ε Φ DR Dω Dl E β : ℝ}
    (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1) (hν0 : 0 < ν) (hν1 : ν < 1) (hνb : 0 ≤ νb) (hE : 0 ≤ E)
    (hq0 : 0 < q) (hQ : 0 < Q) (hw0 : 0 < w) (hw1 : w ≤ 1) (hqQ : q = Q * w)
    (hlam : lam = q * W) (hW : 0.741 < W - 1) (hπ : 0.87 < π) (hπe : 2 * π = W + lam)
    (hπt : π ≤ πt) (hπt1 : πt ≤ 1) (hR0 : 0 < R) (hl0 : 0 ≤ l) (hlQ : π * (Q * W) ≤ l)
    (hzero : R * (W - πt) = πt - l) (hνq : ν ≤ 2 * (1 - ρ) / ρ * q) (hβ0 : 0 < β)
    (hβ : β < 1.23) (hε : 0 < ε) (hΦ0 : 0 ≤ Φ) (hgap : Φ ≤ πt - l)
    (hDR : DR ≤ (ν - νb) / (1 - ν) * E)
    (hDω : Dω = -(ρ * ν / ((2 - ν) * (1 - ν)) * E)) (hDl : Dl ≤ -(ρ / (1 - ν) * E))
    (he : E / (1 - ν) = 2 * π * ε / (lam * β)) :
    π * ε / w * (2 / 1.23 * (ρ * π - (1 - ρ) ^ 2 / (ρ * (W - 1)))) <
      -(πt - l - Φ) * DR - R * W * Dω - l * Dl := by
  obtain ⟨hρ4, hρ1⟩ := hρ
  have hρ0 : 0 < ρ := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have h2ν : 0 < 2 - ν := by linarith
  have hW1 : 0 < W - 1 := by linarith
  have hW0 : 0 < W := by linarith
  have hπ0 : 0 < π := by linarith
  have hlamp : 0 < lam := by rw [hlam]; positivity
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = E / (1 - ν) := ⟨_, rfl⟩
  have he10 : 0 ≤ e1 := by rw [he1]; positivity
  -- the second term
  have hgapc : 0 ≤ πt - l - Φ := by linarith
  have hDR' : DR ≤ ν * e1 := by
    have e : (ν - νb) / (1 - ν) * E = (ν - νb) * e1 := by rw [he1]; ring
    rw [e] at hDR
    linarith [mul_nonneg hνb he10]
  have t2 : -((πt - l) * (ν * e1)) ≤ -(πt - l - Φ) * DR := by
    have h1 := mul_le_mul_of_nonneg_left hDR' hgapc
    have h2 : 0 ≤ Φ * (ν * e1) := by positivity
    linarith
  -- the third and fourth terms
  have t3 : -(R * W * Dω) = R * W * (ρ * ν / (2 - ν)) * e1 := by
    rw [hDω, he1]
    field_simp
  have t4 : l * (ρ * e1) ≤ -(l * Dl) := by
    have e : ρ / (1 - ν) * E = ρ * e1 := by rw [he1]; ring
    rw [e] at hDl
    linarith [mul_le_mul_of_nonneg_left hDl hl0]
  -- the bracket `−(π̃−λ_O)ν + Rωρν/(2−ν) + λ_Oρ ≥ Q ω Z`
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = ρ * π - (1 - ρ) ^ 2 / (ρ * (W - 1)) := ⟨_, rfl⟩
  have hπl1 : πt - l ≤ R * (W / 2) := by
    have h1 : R * (W - πt) ≤ R * (W - π) := mul_le_mul_of_nonneg_left (by linarith) hR0.le
    have h2 : R * (W - π) ≤ R * (W / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hR0.le
    linarith
  have hρν : ρ / 2 ≤ ρ / (2 - ν) := div_le_div_of_nonneg_left hρ0.le h2ν (by linarith)
  have hb1 : -(ν * (R * (W / 2))) * (1 - ρ) ≤ -((πt - l) * ν) + R * W * (ρ * ν / (2 - ν)) := by
    have h1 : (πt - l) * ν ≤ R * (W / 2) * ν := mul_le_mul_of_nonneg_right hπl1 hν0.le
    have h2 : R * W * ν * (ρ / 2) ≤ R * W * ν * (ρ / (2 - ν)) :=
      mul_le_mul_of_nonneg_left hρν (by positivity)
    have e : R * W * (ρ * ν / (2 - ν)) = R * W * ν * (ρ / (2 - ν)) := by ring
    rw [e]
    linarith
  have hRW : R * (W - 1) ≤ 1 := by
    have : R * (W - 1) ≤ R * (W - πt) := mul_le_mul_of_nonneg_left (by linarith) hR0.le
    linarith
  have hqle : q ≤ Q := by rw [hqQ]; exact mul_le_of_le_one_right hQ.le hw1
  have hνR : ν * R ≤ 2 * (1 - ρ) / ρ * Q * (1 / (W - 1)) := by
    have h1 : ν ≤ 2 * (1 - ρ) / ρ * Q :=
      hνq.trans (mul_le_mul_of_nonneg_left hqle (by positivity))
    have h2 : R ≤ 1 / (W - 1) := by rw [le_div_iff₀ hW1]; exact hRW
    exact mul_le_mul h1 h2 hR0.le (by positivity)
  have hb2 : ν * (R * (W / 2)) * (1 - ρ) ≤ (1 - ρ) ^ 2 / (ρ * (W - 1)) * (Q * W) := by
    have h1 := mul_le_mul_of_nonneg_right hνR
      (by positivity : (0 : ℝ) ≤ W / 2 * (1 - ρ))
    have e : 2 * (1 - ρ) / ρ * Q * (1 / (W - 1)) * (W / 2 * (1 - ρ)) =
        (1 - ρ) ^ 2 / (ρ * (W - 1)) * (Q * W) := by
      field_simp
    rw [e] at h1
    linarith
  have hb3 : ρ * (π * (Q * W)) ≤ l * ρ := by linarith [mul_le_mul_of_nonneg_left hlQ hρ0.le]
  have hbr : Q * W * Z ≤ -((πt - l) * ν) + R * W * (ρ * ν / (2 - ν)) + l * ρ := by
    have e : Q * W * Z = ρ * (π * (Q * W)) - (1 - ρ) ^ 2 / (ρ * (W - 1)) * (Q * W) := by
      rw [hZd]
      ring
    rw [e]
    linarith
  -- `Z > 0`
  have hZ0 : 0 < Z := by
    have := prop_od_vs_oo_effects_first ⟨hρ4, hρ1⟩ hπ hW
    rw [← hZd] at this
    linarith
  -- `e₁ Q ω = 2πε/(wβ)`
  have he2 : e1 * (Q * W) = 2 * π * ε / (w * β) := by
    rw [he1, he, hlam, hqQ]
    field_simp
  have he3 : 2 * π * ε / (1.23 * w) * Z < e1 * (Q * W) * Z := by
    rw [he2]
    apply mul_lt_mul_of_pos_right _ hZ0
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    exact mul_comm w β ▸ mul_lt_mul_of_pos_right hβ hw0
  -- altogether
  have hsum : e1 * (Q * W * Z) ≤
      -((πt - l) * (ν * e1)) + R * W * (ρ * ν / (2 - ν)) * e1 + l * (ρ * e1) := by
    have := mul_le_mul_of_nonneg_left hbr he10
    linarith
  have eL : π * ε / w * (2 / 1.23 * (ρ * π - (1 - ρ) ^ 2 / (ρ * (W - 1)))) =
      2 * π * ε / (1.23 * w) * Z := by
    rw [hZd]
    field_simp
  have hexp : -(πt - l - Φ) * DR - R * W * Dω - l * Dl =
      -(πt - l - Φ) * DR + -(R * W * Dω) + -(l * Dl) := by ring
  rw [eL, hexp, t3]
  have he4 : e1 * (Q * W) * Z = e1 * (Q * W * Z) := by ring
  linarith

/-- **STEP-28** (Proposition 5, step `step:prop:od_vs_oo:crossing`, the sum, in abstract reals).
If `0 ≤ Φ ≤ (1 + 𝒯⁺/(2ρ))(1+R⁻)σ⁺ πε/ε_σ⁻` with `σ⁺ = 1/(R⁻(θ⁻−1))` (STEP-61),
`Xθ ≤ 2 + 𝒯⁺` (STEP-62), and the last three terms `S` of the derivative exceed `(πε/w)Y` with
`Y > 1.02` (STEP-63), then with the bounds of STEP-25 `−ΦXθ + S > 0`
(`prop_od_vs_oo_step4_bracket`). -/
theorem prop_od_vs_oo_step4_DF {ρ π w Tb Rl θ1 εl ε Φ Xθ S Y : ℝ}
    (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1) (hπ : 0 < π) (hε : 0 < ε) (hw0 : 0 < w)
    (hT0 : 0 ≤ Tb) (hT : Tb < 3 / 20) (hRl : 0.837 < Rl) (hθ5 : 6.25 * w < θ1)
    (hεl : 0.878 < εl) (hY : 1.02 < Y) (hΦ0 : 0 ≤ Φ)
    (hΦ : Φ ≤ (1 + Tb / (2 * ρ)) * (1 + Rl) * (1 / (Rl * θ1)) * π * ε / εl)
    (hXθ : Xθ ≤ 2 + Tb) (hS : π * ε / w * Y < S) :
    0 < -Φ * Xθ + S := by
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hθ10 : 0 < θ1 := by linarith
  have hRl0 : 0 < Rl := by linarith
  have hεl0 : 0 < εl := by linarith
  have hbrk := prop_od_vs_oo_step4_bracket (ρ := ρ) (T := Tb) (R := Rl) (θ := θ1 + 1) (w := w)
    (ε := εl) hρ hT0 hT hRl hw0.le (by linarith) hεl hY
  have eθ : θ1 + 1 - 1 = θ1 := by ring
  rw [eθ] at hbrk
  have hΦb : Φ * Xθ ≤
      (2 + Tb) * ((1 + Tb / (2 * ρ)) * (1 + Rl) * (1 / (Rl * θ1)) * π * ε / εl) := by
    have h1 : Φ * Xθ ≤ Φ * (2 + Tb) := mul_le_mul_of_nonneg_left hXθ hΦ0
    have h2 := mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 2 + Tb)
    linarith
  have e : π * ε / w * Y -
      (2 + Tb) * ((1 + Tb / (2 * ρ)) * (1 + Rl) * (1 / (Rl * θ1)) * π * ε / εl) =
      π * ε / w * (Y - (2 + Tb) * (1 + Tb / (2 * ρ)) * (1 + Rl) * w * (1 / (Rl * θ1)) / εl) := by
    field_simp
  have hpos : 0 < π * ε / w *
      (Y - (2 + Tb) * (1 + Tb / (2 * ρ)) * (1 + Rl) * w * (1 / (Rl * θ1)) / εl) :=
    mul_pos (by positivity) hbrk
  linarith

/-- **STEP-58** (Proposition 5, step `step:prop:od_vs_oo:derivative`, the formula for `DF`). The
derivative of `F = (1+R)π(τ̃) − Rω − λ_O` at a zero of `F`, written in logarithmic derivatives, with
`τ̃' = (es/τ̃)⁻¹ · (−(DR + Dθ − ed)/δ)`, is
`(−Φ(ed − Dθ) − (π̃ − λ_O − Φ)DR − RωDω − λ_ODλ)/δ`, with
`Φ = (1+R)π̃ ε_t/es`. -/
theorem prop_od_vs_oo_step4_identity {δ τt es εt πt R W l DR Dθ Dω Dl ed : ℝ} (hτ : τt ≠ 0)
    (hes : es ≠ 0) (hz : R * (W - πt) = πt - l) :
    R * (DR / δ) * πt + (1 + R) * (-(εt / τt) * πt * ((es / τt)⁻¹ * -((DR + Dθ - ed) / δ))) -
        (R * (DR / δ) * W + R * (W * (Dω / δ))) - l * (Dl / δ) =
      (-((1 + R) * πt * εt / es) * (ed - Dθ) - (πt - l - (1 + R) * πt * εt / es) * DR -
        R * W * Dω - l * Dl) / δ := by
  have e1 : εt / τt * (es / τt)⁻¹ = εt / es := by field_simp
  have e2 : R * (DR / δ) * πt +
        (1 + R) * (-(εt / τt) * πt * ((es / τt)⁻¹ * -((DR + Dθ - ed) / δ))) -
        (R * (DR / δ) * W + R * (W * (Dω / δ))) - l * (Dl / δ) =
      R * (DR / δ) * πt + (1 + R) * πt * (εt / τt * (es / τt)⁻¹) * ((DR + Dθ - ed) / δ) -
        (R * (DR / δ) * W + R * (W * (Dω / δ))) - l * (Dl / δ) := by ring
  rw [e2, e1]
  linear_combination (-DR / δ) * hz

/-- **STEP-58** (Proposition 5, step `step:prop:od_vs_oo:derivative`, the partial derivatives of
`ln(θ−1)`). With `θ − 1 = U V`, `U = d(1−δ)/δ`, `V = 1 − w/w^D`, `w' = −w g E/δ`,
`w^D' = −w^D/(d(1−δ))` and `T = δ/(d(1−δ))`:
`U'V + UV' = UV · (−1 − δ/(1−δ) + (w/(w^D−w))(gE − T))/δ`. -/
theorem prop_od_vs_oo_step4_θ_identity {d δ w wD w' wD' g E T : ℝ} (hd : d ≠ 0) (hδ : δ ≠ 0)
    (h1 : 1 - δ ≠ 0) (hwD : wD ≠ 0) (hne : wD - w ≠ 0) (hw' : w' = w * (-(g * E) / δ))
    (hwD' : wD' = wD * -(1 / (d * (1 - δ)))) (hT : T = δ / (d * (1 - δ))) :
    -(d / δ ^ 2) * (1 - w / wD) + d * (1 - δ) / δ * (0 - (w' * wD - w * wD') / wD ^ 2) =
      d * (1 - δ) / δ * (1 - w / wD) *
        ((-1 - δ / (1 - δ) + w / (wD - w) * (g * E - T)) / δ) := by
  subst hw' hwD' hT
  field_simp
  ring

namespace Params

variable (p : Params)

/-- **STEP-26**. The facts on the boundary that every bound of the steps
`step:prop:od_vs_oo:verify` and `step:prop:od_vs_oo:wage_bound` starts from: for
`ν ∈ (0, 1−ρ]` with `π̲ = (ω+λ)/2 < 1`, `q > 0`, `λ = qω`, `π̲ = ω(1+q)/2`, `ω > 2^ρ`,
`1 + q < 2^(1−ρ)` and `q < 3/20`. -/
theorem prop_od_vs_oo_step6_setup (hPOP : p.POP) {ν : ℝ} (hν : ν ∈ Ioc 0 (1 - p.ρ))
    (hπ : p.πBound ν < 1) :
    0 < p.qRatio ν ∧ p.lam ν = p.qRatio ν * p.ω ν ∧
    p.πBound ν = p.ω ν * (1 + p.qRatio ν) / 2 ∧ (2 : ℝ) ^ p.ρ < p.ω ν ∧
    1 + p.qRatio ν < (2 : ℝ) ^ (1 - p.ρ) ∧ p.qRatio ν < 3 / 20 := by
  have hr0 := p.ρ_pos
  have hr1 := p.ρ_lt_one
  have hPOP' : 4 / 5 ≤ p.ρ := hPOP
  obtain ⟨hν0, hν1⟩ := hν
  have hq : 0 < p.qRatio ν := by
    unfold qRatio
    exact mul_pos (div_pos hr0 (by linarith)) (div_pos hν0 (by linarith))
  have hlam : p.lam ν = p.qRatio ν * p.ω ν := rfl
  have hπe : p.πBound ν = p.ω ν * (1 + p.qRatio ν) / 2 := by
    rw [πBound, hlam]; ring
  have hω : (2 : ℝ) ^ p.ρ < p.ω ν :=
    Real.rpow_lt_rpow (by norm_num) (by rw [lt_div_iff₀ (by linarith)]; linarith) hr0
  -- `2^ρ (1+q) < ω (1+q) < 2`, and `2 / 2^ρ = 2^(1−ρ)`
  have h2r : (2 : ℝ) ^ (1 - p.ρ) * (2 : ℝ) ^ p.ρ = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hqu : 1 + p.qRatio ν < (2 : ℝ) ^ (1 - p.ρ) := by
    have h2 : (2 : ℝ) ^ p.ρ * (1 + p.qRatio ν) < 2 := by
      rw [hπe] at hπ; nlinarith
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p.ρ,
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - p.ρ)]
  have hu : (2 : ℝ) ^ (1 - p.ρ) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact ⟨hq, hlam, hπe, hω, hqu, by linarith [two_rpow_one_fifth_lt]⟩

/-- **STEP-60** (Proposition 5, step `step:prop:od_vs_oo:wage_bound`). Assume (POP). For
`ν ∈ (0, 1−ρ]` with `π̲(ν) < 1`: `θ⁻ − 1 > 6.25 w₂`, `w₂ = q^(1−ρ)`. AUD-14. -/
theorem prop_od_vs_oo_step6_5 (hPOP : p.POP) {ν : ℝ} (hν : ν ∈ Ioc 0 (1 - p.ρ))
    (hπ : p.πBound ν < 1) :
    6.25 * p.qRatio ν ^ (1 - p.ρ) < p.θLow ν - 1 := by
  obtain ⟨hq, -, hπe, hω, hqu, hq3⟩ := p.prop_od_vs_oo_step6_setup hPOP hν hπ
  have hPOP' : 4 / 5 ≤ p.ρ := hPOP
  have hr1 := p.ρ_lt_one
  set q := p.qRatio ν
  set ω := p.ω ν
  set π := p.πBound ν
  set w := q ^ (1 - p.ρ)
  have hw : 0 ≤ w := Real.rpow_nonneg hq.le _
  have hcore := prop_od_vs_oo_step6_5_core ⟨hq, hq3⟩ ⟨by linarith, by linarith⟩ (u := 1 - p.ρ)
  have ha : 0 < (2 : ℝ) ^ (1 - p.ρ) := by positivity
  have h2r : (2 : ℝ) ^ (1 - p.ρ) * (2 : ℝ) ^ p.ρ = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hπa : 1 + q < π * (2 : ℝ) ^ (1 - p.ρ) := by
    rw [hπe]; nlinarith [mul_lt_mul_of_pos_right hω (by linarith : (0 : ℝ) < 1 + q)]
  -- `θ⁻ − 1 > 6.25w` iff `π(1 + 6.25w) > 7.25w`; multiply by `2^(1−ρ)`
  have key : 7.25 * w < π * (1 + 6.25 * w) := by
    have h1 := mul_lt_mul_of_pos_right hπa (by linarith : (0 : ℝ) < 1 + 6.25 * w)
    have : (2 : ℝ) ^ (1 - p.ρ) * (7.25 * w) < (2 : ℝ) ^ (1 - p.ρ) * (π * (1 + 6.25 * w)) := by
      nlinarith
    exact lt_of_mul_lt_mul_left this ha.le
  have hπ1 : π < 1 := hπ
  change 6.25 * w < (1 - w) / (1 - π) - 1
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)]; linarith

/-- **STEP-26** (proof of Proposition 5, `prop:od_vs_oo`, step `step:prop:od_vs_oo:verify`).
Assume (POP). For every `ν ∈ (0, 1−ρ]` with `π̲(ν) = (ω+λ)/2 < 1`: `𝒯⁺ < 3/20`, `ω − 1 > 0.741`,
`R⁻ > 0.837` and `θ⁻ − 1 > 3.7`. The fifth bound, `θ⁻ − 1 > 6.25 w₂`, is
`prop_od_vs_oo_step6_5` (STEP-60). -/
theorem prop_od_vs_oo_step6 (hPOP : p.POP) {ν : ℝ} (hν : ν ∈ Ioc 0 (1 - p.ρ))
    (hπ : p.πBound ν < 1) :
    p.TBar ν < 3 / 20 ∧ 0.741 < p.ω ν - 1 ∧ 0.837 < p.RLow ν ∧ 3.7 < p.θLow ν - 1 := by
  obtain ⟨hq, -, hπe, hω, hqu, hq3⟩ := p.prop_od_vs_oo_step6_setup hPOP hν hπ
  have hPOP' : 4 / 5 ≤ p.ρ := hPOP
  have hr1 := p.ρ_lt_one
  set q := p.qRatio ν
  set ω := p.ω ν
  set π := p.πBound ν
  -- `ω > 2^ρ ≥ 2^(4/5) > 1.741`
  have hω' : 1.741 < ω := lt_of_lt_of_le two_rpow_four_fifths_gt
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hPOP').trans hω.le)
  have hπ0 : 0.8705 < π := by rw [hπe]; nlinarith
  refine ⟨?_, by linarith, ?_, ?_⟩
  · -- `𝒯⁺ = (1−π)/π < 3/20` iff `π > 1/1.15`
    rw [TBar, div_lt_iff₀ (by linarith)]; linarith
  · -- `R⁻ = (1 + q − 2q^ρ)/(1 − q)`
    have hR : p.RLow ν = (1 + q - 2 * q ^ p.ρ) / (1 - q) := by
      change (π - q ^ p.ρ * ω) / (ω - π) = _
      rw [div_eq_div_iff (by rw [hπe]; nlinarith) (by linarith), hπe]; ring
    rw [hR]; exact prop_od_vs_oo_step6_RLow ⟨hq, hq3⟩ ⟨hPOP', hr1⟩
  · -- `θ⁻ − 1 > 3.7` iff `4.7π > 3.7 + q^(1−ρ)`; multiply by `a = 2^(1−ρ)`, `a 2^ρ = 2`
    have hE := prop_od_vs_oo_step6_E ⟨hq, hq3⟩ ⟨by linarith, by linarith⟩ hqu
    rw [Real.mul_rpow (by norm_num) hq.le] at hE
    have ha : 0 < (2 : ℝ) ^ (1 - p.ρ) := by positivity
    have h2r : (2 : ℝ) ^ (1 - p.ρ) * (2 : ℝ) ^ p.ρ = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hπa : 1 + q < π * (2 : ℝ) ^ (1 - p.ρ) := by
      rw [hπe]; nlinarith [mul_lt_mul_of_pos_right hω (by linarith : (0 : ℝ) < 1 + q)]
    have key : q ^ (1 - p.ρ) + 3.7 < 4.7 * π := by
      have : (2 : ℝ) ^ (1 - p.ρ) * (q ^ (1 - p.ρ) + 3.7) < (2 : ℝ) ^ (1 - p.ρ) * (4.7 * π) := by
        nlinarith
      exact lt_of_mul_lt_mul_left this ha.le
    change 3.7 < (1 - q ^ (1 - p.ρ)) / (1 - π) - 1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)]; linarith

/-- **STEP-25** (Proposition 5, step `step:prop:od_vs_oo:bounds`), the conjuncts in
`ν` and `ρ` alone. Assume (POP). For `ν ∈ (0, 1−ρ]` with `π̲ = (ω+λ)/2 < 1`:
`π̲ > 2^(ρ−1)(1+q)`, `q < 2^(1−ρ) − 1 < 3/20`, `π̲ > 0.87`, `ν ≤ 2(1−ρ)q/ρ < 3/40`,
`σ⁺ < 0.323` and `ε_σ⁻ > 0.878`. The last two from the bounds of step
`step:prop:od_vs_oo:verify` (STEP-26):
`σ⁺ < 1/(0.837 · 3.7)` and `ε_σ⁻ > 1 − 2 · 0.15 · 0.323/0.8`. -/
theorem prop_od_vs_oo_step2_bounds (hPOP : p.POP) {ν : ℝ} (hν : ν ∈ Ioc 0 (1 - p.ρ))
    (hπ : p.πBound ν < 1) :
    (2 : ℝ) ^ (p.ρ - 1) * (1 + p.qRatio ν) < p.πBound ν ∧
    p.qRatio ν < (2 : ℝ) ^ (1 - p.ρ) - 1 ∧ (2 : ℝ) ^ (1 - p.ρ) - 1 < 3 / 20 ∧
    0.87 < p.πBound ν ∧
    ν ≤ 2 * (1 - p.ρ) / p.ρ * p.qRatio ν ∧ 2 * (1 - p.ρ) / p.ρ * p.qRatio ν < 3 / 40 ∧
    p.σBar ν < 0.323 ∧ 0.878 < p.εσLow ν := by
  obtain ⟨hq, -, hπe, hω, hqu, hq3⟩ := p.prop_od_vs_oo_step6_setup hPOP hν hπ
  obtain ⟨hT, -, hR, hθ⟩ := p.prop_od_vs_oo_step6 hPOP hν hπ
  have hPOP' : 4 / 5 ≤ p.ρ := hPOP
  have hr0 := p.ρ_pos
  have hr1 := p.ρ_lt_one
  obtain ⟨hν0, hν1⟩ := hν
  set q := p.qRatio ν with hqdef
  set ω := p.ω ν
  set π := p.πBound ν
  -- `π̲ = ω(1+q)/2 > 2^ρ(1+q)/2`
  have h2r : (2 : ℝ) ^ (p.ρ - 1) = (2 : ℝ) ^ p.ρ / 2 := Real.rpow_sub_one (by norm_num) _
  have hlow : (2 : ℝ) ^ (p.ρ - 1) * (1 + q) < π := by
    rw [h2r, hπe]; nlinarith [mul_lt_mul_of_pos_right hω (by linarith : (0 : ℝ) < 1 + q)]
  have hu : (2 : ℝ) ^ (1 - p.ρ) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- `ω > 2^ρ ≥ 2^(4/5) > 1.741`, so `π̲ > 0.8705`
  have hω' : 1.741 < ω := lt_of_lt_of_le two_rpow_four_fifths_gt
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hPOP').trans hω.le)
  have hπ0 : 0.8705 < π := by rw [hπe]; nlinarith
  -- `2(1−ρ)/ρ · q = 2ν/(2−ν) ≥ ν`, and `2(1−ρ)/ρ ≤ 1/2`
  have hνq : 2 * (1 - p.ρ) / p.ρ * q = 2 * ν / (2 - ν) := by
    rw [hqdef, qRatio]
    have : 1 - p.ρ ≠ 0 := by linarith
    field_simp
  have hνle : ν ≤ 2 * (1 - p.ρ) / p.ρ * q := by
    rw [hνq, le_div_iff₀ (by linarith)]; nlinarith
  have hcoef : 2 * (1 - p.ρ) / p.ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hr0]; linarith
  have hν40 : 2 * (1 - p.ρ) / p.ρ * q < 3 / 40 := by
    have := mul_le_mul_of_nonneg_right hcoef hq.le
    linarith
  -- `σ⁺ = 1/(R⁻(θ⁻−1)) < 1/(0.837 · 3.7) < 0.323`
  have hRθ : 3.0969 < p.RLow ν * (p.θLow ν - 1) := by nlinarith
  have hσ : p.σBar ν < 0.323 := by
    rw [σBar, div_lt_iff₀ (by linarith)]; linarith
  have hσ0 : 0 < p.σBar ν := by rw [σBar]; exact div_pos one_pos (by linarith)
  -- `ε_σ⁻ = 1 − 2𝒯⁺σ⁺/ρ > 1 − 2 · 0.15 · 0.323/0.8`
  have hT0 : 0 ≤ p.TBar ν := by
    rw [TBar]; exact div_nonneg (by linarith) (by linarith)
  have hε : 0.878 < p.εσLow ν := by
    rw [εσLow]
    have h1 : 2 * p.TBar ν * p.σBar ν ≤ 2 * (3 / 20) * 0.323 :=
      mul_le_mul (by linarith) hσ.le hσ0.le (by norm_num)
    have : 2 * p.TBar ν * p.σBar ν / p.ρ < 0.122 := by
      rw [div_lt_iff₀ hr0]; linarith
    linarith
  refine ⟨hlow, by linarith, ?_, by linarith, hνle, hν40, hσ, hε⟩
  linarith [two_rpow_one_fifth_lt]

/-- **STEP-24** (Proposition 5, step `step:prop:od_vs_oo:boundary`). Assume (POP). At `ν = 1−ρ`,
`ω + λ > 2`: there `ω = ((1+ρ)/ρ)^ρ ≥ 2^ρ > √2` and `λ = ω ρ/(1+ρ)` with `ρ/(1+ρ) ≥ 4/9`, and
`(13/9)√2 > 2`. -/
theorem prop_od_vs_oo_step1_sum (hPOP : p.POP) : 2 < p.ω (1 - p.ρ) + p.lam (1 - p.ρ) := by
  have hPOP' : 4 / 5 ≤ p.ρ := hPOP
  have hr1 := p.ρ_lt_one
  have hr0 := p.ρ_pos
  have hs : (18 / 13 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hω : Real.sqrt 2 < p.ω (1 - p.ρ) := by
    have h2 : (2 : ℝ) ≤ (2 - (1 - p.ρ)) / (1 - (1 - p.ρ)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have := Real.rpow_le_rpow (by norm_num) h2 hr0.le
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (1 / 2 : ℝ) < p.ρ)
    rw [Real.sqrt_eq_rpow]; unfold ω; linarith
  have hlam : p.lam (1 - p.ρ) = p.ρ / (1 + p.ρ) * p.ω (1 - p.ρ) := by
    have e : p.ρ / (1 - p.ρ) * ((1 - p.ρ) / (2 - (1 - p.ρ))) = p.ρ / (1 + p.ρ) := by
      rw [show 2 - (1 - p.ρ) = 1 + p.ρ by ring]
      have : 1 - p.ρ ≠ 0 := by linarith
      have : 1 + p.ρ ≠ 0 := by linarith
      field_simp
    unfold lam
    rw [e]
  have hq : 4 / 9 ≤ p.ρ / (1 + p.ρ) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hω0 : 0 ≤ p.ω (1 - p.ρ) := (Real.sqrt_nonneg 2).trans hω.le
  rw [hlam]
  linarith [mul_le_mul_of_nonneg_right hq hω0]

/-- **STEP-63** (Proposition 5, step `step:prop:od_vs_oo:effects`, the bracket of the identity
for `(ω+λ)'(ν)`). Assume (POP). For `ν ∈ (0, 1−ρ]` with `(ω+λ)/2 < 1`:
`β = (1−ρ)(1+q) + 2(1−ν)/(2−ν) < 1.23`, as `1 + q < 2^(1−ρ) ≤ 2^(1/5)`, `1 − ρ ≤ 1/5` and
`2(1−ν)/(2−ν) < 1`. -/
theorem prop_od_vs_oo_effects_β (hPOP : p.POP) {ν : ℝ} (hν : ν ∈ Ioc 0 (1 - p.ρ))
    (hπ : p.πBound ν < 1) :
    (1 - p.ρ) * (1 + p.qRatio ν) + 2 * (1 - ν) / (2 - ν) < 1.23 := by
  obtain ⟨hq, -, -, -, hqu, -⟩ := p.prop_od_vs_oo_step6_setup hPOP hν hπ
  have hPOP' : 4 / 5 ≤ p.ρ := hPOP
  have hr1 := p.ρ_lt_one
  obtain ⟨hν0, hν1⟩ := hν
  have hu : (2 : ℝ) ^ (1 - p.ρ) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h1 : (1 - p.ρ) * (1 + p.qRatio ν) ≤ 1 / 5 * 1.1487 :=
    mul_le_mul (by linarith) (by linarith [two_rpow_one_fifth_lt]) (by linarith) (by norm_num)
  have h2 : 2 * (1 - ν) / (2 - ν) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  linarith

/-- **STEP-62** (Proposition 5, step `step:prop:od_vs_oo:willing`, the reduced inequality).
Assume (POP). For `ν ∈ (0, 1−ρ]` with `(ω+λ)/2 < 1`:
`q < 2(1−ν)/(2−ν) · (1 − q/((1−ρ)(1+q)))`, the inequality to which `2(1−ρ)ε_ν/(2−ν) ≥ 𝒯`
reduces; as `ν < 3/40`, `q < 3/20` and `q < 2^(1−ρ) − 1 ≤ 0.7435(1−ρ)` (`two_rpow_le_chord`), the
right-hand side exceeds `0.925 · 0.2565`. -/
theorem prop_od_vs_oo_willing_q (hPOP : p.POP) {ν : ℝ} (hν : ν ∈ Ioc 0 (1 - p.ρ))
    (hπ : p.πBound ν < 1) :
    p.qRatio ν <
      2 * (1 - ν) / (2 - ν) * (1 - p.qRatio ν / ((1 - p.ρ) * (1 + p.qRatio ν))) := by
  obtain ⟨hq, -, -, -, hqu, hq3⟩ := p.prop_od_vs_oo_step6_setup hPOP hν hπ
  obtain ⟨-, -, -, -, hνle, hν40, -, -⟩ := p.prop_od_vs_oo_step2_bounds hPOP hν hπ
  have hPOP' : 4 / 5 ≤ p.ρ := hPOP
  have hr1 := p.ρ_lt_one
  have hν0 := hν.1
  set q := p.qRatio ν
  -- `q < 2^(1−ρ) − 1 ≤ 0.7435(1−ρ)`
  have hchord := two_rpow_le_chord (u := 1 - p.ρ) ⟨by linarith, by linarith⟩
  have hq' : q < 0.7435 * (1 - p.ρ) := by linarith
  have hb : 0.2565 < 1 - q / ((1 - p.ρ) * (1 + q)) := by
    have : q / ((1 - p.ρ) * (1 + q)) < 0.7435 := by
      rw [div_lt_iff₀ (by nlinarith)]; nlinarith
    linarith
  have ha : 0.925 < 2 * (1 - ν) / (2 - ν) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  nlinarith [mul_lt_mul'' ha hb (by norm_num) (by norm_num)]

/-! ### Steps 1 and 2: the boundary of peace between oligarchies and its bounds -/

/-- **STEP-24** (auxiliary). The inverse of `ν ↦ ω(ν) + λ(ν)` on `(0, 1−ρ)`: `ν̂(δ)` is its value
at `2π(δ)` and `ν₀` its value at `2`. -/
noncomputable def sumInv (y : ℝ) : ℝ :=
  theUnique fun ν ↦ ν ∈ Ioo 0 (1 - p.ρ) ∧ p.ω ν + p.lam ν = y

/-- **STEP-24** (auxiliary). `β = (1−ρ)(1+q) + 2(1−ν)/(2−ν)`, with
`(1−ν)ν (ω+λ)'(ν) = λβ` (`hasDerivAt_sum`). -/
noncomputable def βB (ν : ℝ) : ℝ := (1 - p.ρ) * (1 + p.qRatio ν) + 2 * (1 - ν) / (2 - ν)

/-- **STEP-24** (auxiliary). `ω + λ = 2^ρ` at `ν = 0`. -/
theorem sum_zero : p.ω 0 + p.lam 0 = (2 : ℝ) ^ p.ρ := by simp [ω, lam]

/-- **STEP-24** (auxiliary; RES-19). `ω + λ` is strictly increasing on `[0, 1)`. -/
theorem sum_strictMonoOn : StrictMonoOn (fun ν ↦ p.ω ν + p.lam ν) (Ico 0 1) := by
  obtain ⟨hω, hl, -, -, -, hb⟩ := p.ω_lam_props
  intro x hx y hy hxy
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hxy, hy.2⟩
  simp only
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, p.sum_zero]
    linarith [(hb y hy').1, (hb y hy').2]
  · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨h, hx.2⟩
    linarith [hω hx' hy' hxy, hl hx' hy' hxy]

/-- **STEP-24** (auxiliary). `ω + λ` is continuous at every `ν < 1`. -/
theorem sum_continuousAt {ν : ℝ} (hν : ν < 1) : ContinuousAt (fun ν ↦ p.ω ν + p.lam ν) ν := by
  have h1 : (1 : ℝ) - ν ≠ 0 := (sub_pos.2 hν).ne'
  have h2 : (2 : ℝ) - ν ≠ 0 := by
    have : 0 < 2 - ν := by linarith
    exact this.ne'
  have hω : ContinuousAt p.ω ν :=
    ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      h1).rpow_const (Or.inr p.ρ_pos.le)
  have hl : ContinuousAt p.lam ν :=
    (continuousAt_const.mul (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
      h2)).mul hω
  exact hω.add hl

/-- **STEP-24** (auxiliary; Proposition 5, step `step:prop:od_vs_oo:willing`, the identity for
`(ω+λ)'(ν)`). On `(0,1)`, `(ω+λ)'(ν) = λβ/((1−ν)ν)`. -/
theorem hasDerivAt_sum {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ p.ω y + p.lam y) (p.lam ν * p.βB ν / ((1 - ν) * ν)) ν := by
  have h1 : 0 < 1 - ν := sub_pos.2 hν.2
  have h2 : 0 < 2 - ν := by linarith [hν.2]
  have h0 := hν.1
  have hr1 : 1 - p.ρ ≠ 0 := (sub_pos.2 p.ρ_lt_one).ne'
  have hW : HasDerivAt p.ω (p.ω ν * (p.ρ / ((2 - ν) * (1 - ν)))) ν := breadth_deriv_ω hν
  have hq : HasDerivAt p.qRatio (p.ρ / (1 - p.ρ) * (2 / (2 - ν) ^ 2)) ν := by
    have := ((hasDerivAt_id' ν).div ((hasDerivAt_id' ν).const_sub (2 : ℝ)) h2.ne').const_mul
      (p.ρ / (1 - p.ρ))
    refine HasDerivAt.congr_deriv (f := p.qRatio) this ?_
    ring
  have hlam : HasDerivAt p.lam
      (p.ρ / (1 - p.ρ) * (2 / (2 - ν) ^ 2) * p.ω ν +
        p.qRatio ν * (p.ω ν * (p.ρ / ((2 - ν) * (1 - ν))))) ν := hq.mul hW
  refine (hW.add hlam).congr_deriv ?_
  simp only [lam, βB, qRatio]
  field_simp
  ring

/-- **STEP-24** (auxiliary). `β > 0` and `(ω+λ)'(ν) > 0` on `(0,1)`. -/
theorem sum_deriv_pos {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    0 < p.βB ν ∧ 0 < p.lam ν * p.βB ν / ((1 - ν) * ν) := by
  have h1 : 0 < 1 - ν := sub_pos.2 hν.2
  have h2 : 0 < 2 - ν := by linarith [hν.2]
  have h0 := hν.1
  have hr0 := p.ρ_pos
  have hr1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hq : 0 < p.qRatio ν := by rw [qRatio]; positivity
  have hl := (p.ω_lam_props.2.2.2.2.2 ν hν).2
  have hβ : 0 < p.βB ν := by rw [βB]; positivity
  exact ⟨hβ, by positivity⟩

/-- **STEP-24** (auxiliary; Fact "Intermediate values", ML-03). For `y` strictly between `2^ρ`
and `(ω+λ)(1−ρ)` there is exactly one `ν ∈ (0, 1−ρ)` with `ω + λ = y`. -/
theorem sumInv_existsUnique {y : ℝ}
    (hy : y ∈ Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ))) :
    ∃! ν, ν ∈ Ioo 0 (1 - p.ρ) ∧ p.ω ν + p.lam ν = y := by
  have hr0 := p.ρ_pos
  have hr1 := p.ρ_lt_one
  have hc : ContinuousOn (fun ν ↦ p.ω ν + p.lam ν) (Icc 0 (1 - p.ρ)) := fun ν hν ↦
    (p.sum_continuousAt (by linarith [hν.2])).continuousWithinAt
  have hy' : y ∈ Ioo (p.ω 0 + p.lam 0) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ)) := by
    rw [p.sum_zero]; exact hy
  obtain ⟨ν, hν, h⟩ := intermediate_value_Ioo (by linarith) hc hy'
  refine ⟨ν, ⟨hν, h⟩, fun ν' h' ↦ ?_⟩
  exact p.sum_strictMonoOn.injOn ⟨h'.1.1.le, by linarith [h'.1.2]⟩
    ⟨hν.1.le, by linarith [hν.2]⟩ (h'.2.trans h.symm)

/-- **STEP-24** (auxiliary). `sumInv y` solves `ω + λ = y` in `(0, 1−ρ)`. -/
theorem sumInv_mem {y : ℝ} (hy : y ∈ Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ))) :
    p.sumInv y ∈ Ioo 0 (1 - p.ρ) ∧ p.ω (p.sumInv y) + p.lam (p.sumInv y) = y :=
  theUnique_spec (p.sumInv_existsUnique hy)

/-- **STEP-24** (auxiliary; the continuity half of Fact "Inverse functions", ML-09). If `y` tends
along `F` to the value of `ω + λ` at `t₀ ∈ [0, 1)` and stays in the range, then `sumInv y → t₀`. -/
theorem sumInv_tendsto {F : Filter ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1)
    (hF : ∀ᶠ y in F, y ∈ Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ)))
    (hlim : Tendsto id F (𝓝 (p.ω t₀ + p.lam t₀))) : Tendsto p.sumInv F (𝓝 t₀) := by
  have hr0 := p.ρ_pos
  refine tendsto_of_strictMonoOn_comp (G := fun ν ↦ p.ω ν + p.lam ν) ordConnected_Ico
    p.sum_strictMonoOn ht₀ ?_ ?_
  · exact hF.mono fun y hy ↦ ⟨(p.sumInv_mem hy).1.1.le, by linarith [(p.sumInv_mem hy).1.2]⟩
  · refine hlim.congr' (hF.mono fun y hy ↦ ?_)
    exact (p.sumInv_mem hy).2.symm

/-- **STEP-24** (auxiliary; Fact "Inverse functions", ML-09). `sumInv` is differentiable inside
the range, with the reciprocal derivative. -/
theorem hasDerivAt_sumInv {y : ℝ}
    (hy : y ∈ Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ))) :
    HasDerivAt p.sumInv (p.lam (p.sumInv y) * p.βB (p.sumInv y) /
      ((1 - p.sumInv y) * p.sumInv y))⁻¹ y := by
  have hr0 := p.ρ_pos
  obtain ⟨⟨h0, h1⟩, hS⟩ := p.sumInv_mem hy
  have hx : p.sumInv y ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hev : ∀ᶠ z in 𝓝 y, z ∈ Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ)) :=
    Ioo_mem_nhds hy.1 hy.2
  have hc : ContinuousAt p.sumInv y :=
    p.sumInv_tendsto ⟨hx.1.le, hx.2⟩ hev (by rw [hS]; exact tendsto_id)
  exact HasDerivAt.of_local_left_inverse hc (p.hasDerivAt_sum hx) (p.sum_deriv_pos hx).2.ne'
    (hev.mono fun z hz ↦ (p.sumInv_mem hz).2)

/-- **STEP-24** (auxiliary). `δ̂` exists uniquely, as `π` falls continuously from `1` to `0`. -/
theorem δhat_spec : p.δhat ∈ Ioo 0 1 ∧ p.π p.δhat = (2 : ℝ) ^ (p.ρ - 1) := by
  obtain ⟨hc, hanti, h0, h1⟩ := p.π_props
  have hr1 := p.ρ_lt_one
  have hm : (2 : ℝ) ^ (p.ρ - 1) ∈ Ioo (p.π 1) (p.π 0) := by
    rw [h0, h1]
    exact ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
  obtain ⟨d, hd, h⟩ := intermediate_value_Ioo' zero_le_one hc hm
  have hu : ∃! d, d ∈ Ioo (0 : ℝ) 1 ∧ p.π d = (2 : ℝ) ^ (p.ρ - 1) :=
    ⟨d, ⟨hd, h⟩, fun e he ↦ hanti.injOn ⟨he.1.1.le, he.1.2.le⟩ ⟨hd.1.le, hd.2.le⟩
      (he.2.trans h.symm)⟩
  exact theUnique_spec hu

/-- **STEP-24** (auxiliary). `2 · 2^(ρ−1) = 2^ρ`. -/
theorem two_mul_two_rpow_sub_one : 2 * (2 : ℝ) ^ (p.ρ - 1) = (2 : ℝ) ^ p.ρ := by
  rw [Real.rpow_sub_one (by norm_num)]
  ring

/-- **STEP-24** (auxiliary). Assume (POP). `δ̂ < τ^s` (STEP-38, as `π(δ̂) ≥ 2^(ρ−1)`) and
`δ̂ < δ^*` (RES-37, as `Φ(δ̂) = 2^(ρ−1)(2 + (1−αη)(1−δ̂)/δ̂) > 2^ρ`). -/
theorem δhat_lt (hPOP : p.POP) : p.δhat < p.τs ∧ p.δhat < p.δstar := by
  obtain ⟨hm, he⟩ := p.δhat_spec
  refine ⟨(p.lem_no_entry_step1_1 hPOP hm he.ge).2.2.2.2.2.1,
    (p.lem_tax_cap_part2 hPOP hm ?_).2.2.2⟩
  have hd := p.one_sub_αη_pos
  have h1 : 0 < 1 - p.δhat := sub_pos.2 hm.2
  have h0 := hm.1
  have hpos : 0 < (1 - p.α * p.η) * (1 - p.δhat) / p.δhat := by positivity
  have h2 : 0 < (2 : ℝ) ^ (p.ρ - 1) := by positivity
  have := p.two_mul_two_rpow_sub_one
  rw [Φ, he]
  nlinarith

/-- **STEP-24** (auxiliary). Assume (POP). For `δ ∈ (0, δ̂)`: `δ ∈ (0,1)`, `δ < τ^s`, `δ < δ^*`,
`2π(δ)` lies strictly between `2^ρ` and `(ω+λ)(1−ρ)`, and `π(δ) < 1`. -/
theorem boundary_range (hPOP : p.POP) {δ : ℝ} (hδ : δ ∈ Ioo 0 p.δhat) :
    δ ∈ Ioo (0 : ℝ) 1 ∧ δ < p.τs ∧ δ < p.δstar ∧
      2 * p.π δ ∈ Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ)) ∧ p.π δ < 1 := by
  obtain ⟨hm, he⟩ := p.δhat_spec
  obtain ⟨hs, hst⟩ := p.δhat_lt hPOP
  obtain ⟨-, hanti, h0, -⟩ := p.π_props
  have hδ1 : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans hm.2⟩
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ1.2.le⟩
  have hπ1 : p.π δ < 1 := h0 ▸ hanti ⟨le_rfl, zero_le_one⟩ hδI hδ.1
  have hπ2 : p.π p.δhat < p.π δ := hanti hδI ⟨hm.1.le, hm.2.le⟩ hδ.2
  have := p.two_mul_two_rpow_sub_one
  have := p.prop_od_vs_oo_step1_sum hPOP
  rw [he] at hπ2
  exact ⟨hδ1, hδ.2.trans hs, hδ.2.trans hst, ⟨by linarith, by linarith⟩, hπ1⟩

/-- **STEP-24** (auxiliary). Assume (POP). On `(0, δ̂)`, `ν̂(δ) ∈ (0, 1−ρ)` solves
`ω + λ = 2π(δ)`. -/
theorem νhat_mem (hPOP : p.POP) {δ : ℝ} (hδ : δ ∈ Ioo 0 p.δhat) :
    p.νhat δ ∈ Ioo 0 (1 - p.ρ) ∧ p.ω (p.νhat δ) + p.lam (p.νhat δ) = 2 * p.π δ :=
  p.sumInv_mem (p.boundary_range hPOP hδ).2.2.2.1

/-- **STEP-24** (auxiliary; Fact "Inverse functions", ML-09, composed with RES-27). Assume (POP).
On `(0, δ̂)`, `ν̂'(δ) = 2π'(δ)/(ω+λ)'(ν̂(δ))`. -/
theorem hasDerivAt_νhat (hPOP : p.POP) {δ : ℝ} (hδ : δ ∈ Ioo 0 p.δhat) :
    HasDerivAt p.νhat ((p.lam (p.νhat δ) * p.βB (p.νhat δ) /
      ((1 - p.νhat δ) * p.νhat δ))⁻¹ * (2 * (-(p.negLogDerivπ δ) * p.π δ))) δ := by
  obtain ⟨hδ1, -, -, hy, -⟩ := p.boundary_range hPOP hδ
  exact (p.hasDerivAt_sumInv hy).comp δ ((p.hasDerivAt_π ⟨hδ1.1.le, hδ1.2⟩).const_mul 2)

/-- **STEP-24** (auxiliary; RES-29). Assume (POP), A3, and `ν ∈ (0, 1−ρ]` (free exit at a zero
tax): an oligarchic neighbour pacifies `ν` at `δ` iff `ω + λ ≤ 2π(δ)`. -/
theorem oligPacifies_iff (hPOP : p.POP) {P δ ν : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 1)
    (hδs : δ ≤ p.τs) (hν : ν ∈ Ioc 0 (1 - p.ρ)) :
    p.OligPacifies δ P ν ↔ p.ω ν + p.lam ν ≤ 2 * p.π δ := by
  have hr0 := p.ρ_pos
  have hN : 0 < ν * P := mul_pos hν.1 hP
  have hNP : ν * P < P := by nlinarith [hν.2]
  have hle : ν * P ≤ (1 - p.ρ) * P := mul_le_mul_of_nonneg_right hν.2 hP.le
  have h := p.prop_symmetric_peace_part1_1 hPOP hN hNP hδ hδs (τ₀ := 0) ⟨le_rfl, one_pos⟩
    (p.freeExit_zero_of_le hN hNP hle)
  rw [mul_div_cancel_right₀ _ hP.ne'] at h
  rw [OligPacifies, h]
  constructor <;> intro h' <;> linarith

/-- **STEP-24** (proof of Proposition 5, `prop:od_vs_oo`, step `step:prop:od_vs_oo:boundary`).
Assume (POP) and let `P > 0`. `δ̂` exists uniquely, `δ̂ < τ^s` and `δ̂ < δ^*`. (1) At
`δ ∈ [δ̂, τ^s]` an oligarchic neighbour pacifies no elite. (2) At `δ ∈ (0, δ̂)` it pacifies exactly
the elites `ν ≤ ν̂(δ)`; `ν̂` is differentiable and strictly decreasing on `(0, δ̂)`, `ν̂ → 0` as
`δ → δ̂` and `ν̂ → ν₀` as `δ → 0`. (3) At every capacity in `(0, τ^s]` the elites that a democratic
neighbour pacifies form a down-set of `(0, 1−ρ]`. -/
theorem prop_od_vs_oo_step1 (hPOP : p.POP) {P : ℝ} (hP : 0 < P) :
    (p.δhat ∈ Ioo 0 1 ∧ p.π p.δhat = (2 : ℝ) ^ (p.ρ - 1) ∧ p.δhat < p.τs ∧
      p.δhat < p.δstar) ∧
    (∀ δ ∈ Icc p.δhat p.τs, ∀ ν ∈ Ioc 0 (1 - p.ρ), ¬ p.OligPacifies δ P ν) ∧
    (∀ δ ∈ Ioo 0 p.δhat, p.νhat δ ∈ Ioo 0 (1 - p.ρ) ∧
      p.ω (p.νhat δ) + p.lam (p.νhat δ) = 2 * p.π δ ∧
      ∀ ν ∈ Ioc 0 (1 - p.ρ), (p.OligPacifies δ P ν ↔ ν ≤ p.νhat δ)) ∧
    (∀ δ ∈ Ioo 0 p.δhat, DifferentiableAt ℝ p.νhat δ) ∧ StrictAntiOn p.νhat (Ioo 0 p.δhat) ∧
    Tendsto p.νhat (𝓝[<] p.δhat) (𝓝 0) ∧
    (p.ν0 ∈ Ioo 0 (1 - p.ρ) ∧ p.ω p.ν0 + p.lam p.ν0 = 2 ∧
      Tendsto p.νhat (𝓝[>] 0) (𝓝 p.ν0)) ∧
    ∀ δ ∈ Ioc 0 p.τs, ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ → ν₂ ≤ 1 - p.ρ →
      p.DemPacifies δ P ν₂ → p.DemPacifies δ P ν₁ := by
  obtain ⟨hδm, hδe⟩ := p.δhat_spec
  obtain ⟨hs, hst⟩ := p.δhat_lt hPOP
  obtain ⟨hc, hanti, h0, -⟩ := p.π_props
  have hr0 := p.ρ_pos
  have hr1 := p.ρ_lt_one
  have hsum := p.prop_od_vs_oo_step1_sum hPOP
  have h2ρ : (2 : ℝ) ^ p.ρ < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr1
    rwa [Real.rpow_one] at this
  obtain ⟨hτs, -⟩ := p.τs_spec
  refine ⟨⟨hδm, hδe, hs, hst⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1): `2π(δ) ≤ 2^ρ < ω + λ`
    intro δ hδ ν hν hpac
    have hδ1 : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδm.1.trans_le hδ.1, hδ.2.trans_lt hτs.2⟩
    have hle := (p.oligPacifies_iff hPOP hP hδ1 hδ.2 hν).1 hpac
    have hπle : p.π δ ≤ p.π p.δhat := hanti.antitoneOn ⟨hδm.1.le, hδm.2.le⟩
      ⟨hδ1.1.le, hδ1.2.le⟩ hδ.1
    rw [hδe] at hπle
    have hb := (p.ω_lam_props.2.2.2.2.2 ν ⟨hν.1, by linarith [hν.2]⟩)
    have := p.two_mul_two_rpow_sub_one
    linarith [hb.1, hb.2]
  · -- (2): `ν ≤ ν̂(δ)` iff `ω + λ ≤ 2π(δ)`
    intro δ hδ
    obtain ⟨hδ1, hδs, -, -, -⟩ := p.boundary_range hPOP hδ
    obtain ⟨hm, hS⟩ := p.νhat_mem hPOP hδ
    refine ⟨hm, hS, fun ν hν ↦ ?_⟩
    rw [p.oligPacifies_iff hPOP hP hδ1 hδs.le hν, ← hS]
    exact p.sum_strictMonoOn.le_iff_le ⟨hν.1.le, by linarith [hν.2]⟩
      ⟨hm.1.le, by linarith [hm.2]⟩
  · exact fun δ hδ ↦ (p.hasDerivAt_νhat hPOP hδ).differentiableAt
  · intro x hx y hy hxy
    obtain ⟨hmx, hSx⟩ := p.νhat_mem hPOP hx
    obtain ⟨hmy, hSy⟩ := p.νhat_mem hPOP hy
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, (hx.2.trans hδm.2).le⟩
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, (hy.2.trans hδm.2).le⟩
    have hπ := hanti hxI hyI hxy
    refine (p.sum_strictMonoOn.lt_iff_lt ⟨hmy.1.le, by linarith [hmy.2]⟩
      ⟨hmx.1.le, by linarith [hmx.2]⟩).1 ?_
    simp only [hSx, hSy]
    linarith
  · -- `ν̂ → 0` as `δ → δ̂`: `2π(δ) → 2^ρ` from above
    have hπt : Tendsto (fun δ ↦ 2 * p.π δ) (𝓝[<] p.δhat) (𝓝 ((2 : ℝ) ^ p.ρ)) := by
      have := ((p.hasDerivAt_π ⟨hδm.1.le, hδm.2⟩).continuousAt.tendsto.const_mul
        2).mono_left (nhdsWithin_le_nhds (s := Iio p.δhat))
      rwa [hδe, p.two_mul_two_rpow_sub_one] at this
    have hev : ∀ᶠ δ in 𝓝[<] p.δhat, δ ∈ Ioo 0 p.δhat := Ioo_mem_nhdsLT hδm.1
    have hrange : ∀ᶠ δ in 𝓝[<] p.δhat, 2 * p.π δ ∈
        Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ)) :=
      hev.mono fun δ hδ ↦ (p.boundary_range hPOP hδ).2.2.2.1
    have hg : Tendsto (fun δ ↦ 2 * p.π δ) (𝓝[<] p.δhat)
        (𝓝[Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ))] ((2 : ℝ) ^ p.ρ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hπt, hrange⟩
    have hF : ∀ᶠ y in 𝓝[Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ))] ((2 : ℝ) ^ p.ρ),
        y ∈ Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ)) := self_mem_nhdsWithin
    have hlim : Tendsto id (𝓝[Ioo ((2 : ℝ) ^ p.ρ)
        (p.ω (1 - p.ρ) + p.lam (1 - p.ρ))] ((2 : ℝ) ^ p.ρ)) (𝓝 (p.ω 0 + p.lam 0)) := by
      rw [p.sum_zero]
      exact tendsto_id.mono_left nhdsWithin_le_nhds
    exact (p.sumInv_tendsto ⟨le_rfl, zero_lt_one⟩ hF hlim).comp hg
  · -- `ν₀`, and `ν̂ → ν₀` as `δ → 0`: `sumInv` is continuous at `2`
    have h2m : (2 : ℝ) ∈ Ioo ((2 : ℝ) ^ p.ρ) (p.ω (1 - p.ρ) + p.lam (1 - p.ρ)) := ⟨h2ρ, hsum⟩
    obtain ⟨hm0, hS0⟩ := p.sumInv_mem h2m
    refine ⟨hm0, hS0, ?_⟩
    have hπt : Tendsto (fun δ ↦ 2 * p.π δ) (𝓝[>] 0) (𝓝 2) := by
      have := ((p.hasDerivAt_π ⟨le_rfl, zero_lt_one⟩).continuousAt.tendsto.const_mul
        2).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [h0, mul_one] at this
    exact (p.hasDerivAt_sumInv h2m).continuousAt.tendsto.comp hπt
  · -- (3): STEP-15
    intro δ hδ ν₁ ν₂ h1 h12 h2 hpac
    have hδ1 : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans_lt hτs.2⟩
    exact (p.lem_od_statics_breadth hPOP hP hδ1).2.2 (ν₁ * P) (ν₂ * P) (mul_pos h1 hP)
      (mul_le_mul_of_nonneg_right h12 hP.le)
      (by nlinarith [mul_pos p.ρ_pos hP, mul_le_mul_of_nonneg_right h2 hP.le]) hpac

/-- **STEP-25** (auxiliary; the bound `θ ≥ θ⁻`). If `0 < π < 1`, `0 ≤ w < π ≤ w^D` and
`0 < T ≤ (1−π)/π`, then `(1−w)/(1−π) ≤ 1 + (1 − w/w^D)/T`: the slack `θ − 1 = (1 − w₂/w^D)/T`
is at least `(1 − w₂/π)/𝒯⁺ = (π − w₂)/(1−π)`. -/
theorem prop_od_vs_oo_step2_θ {π w wD T : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hw0 : 0 ≤ w)
    (hw : w < π) (hπD : π ≤ wD) (hT0 : 0 < T) (hT : T ≤ (1 - π) / π) :
    (1 - w) / (1 - π) ≤ 1 + (1 - w / wD) * T⁻¹ := by
  have h1π : 0 < 1 - π := by linarith
  have hD : 0 < wD := by linarith
  have hA : (π - w) / π ≤ 1 - w / wD := by
    have : w / wD ≤ w / π := div_le_div_of_nonneg_left hw0 hπ0 hπD
    have e : (π - w) / π = 1 - w / π := by field_simp
    linarith
  have hA0 : 0 < (π - w) / π := div_pos (by linarith) hπ0
  have hTinv : π / (1 - π) ≤ T⁻¹ := by
    rw [← inv_div]
    exact inv_anti₀ hT0 hT
  have e : (1 - w) / (1 - π) = 1 + (π - w) / π * (π / (1 - π)) := by
    field_simp
    ring
  rw [e]
  have := mul_le_mul hA hTinv (by positivity) (by linarith)
  linarith

/-- **STEP-25**. Assume (POP), and let `P > 0`, `δ ∈ (0, δ̂)`, `ν = ν̂(δ)` and `N = νP` (a point
of the boundary, where `π(δ) = π̲(ν)`, STEP-24). Then: `1/Π₀ = q^ρ ω`, `w₂ = q^(1−ρ)`,
`λ_O = I^D(0) q^ρ ω ≤ q^ρ ω`, `I^D(0) = w^D(1+𝒯) ≤ 1`, `π > 2^(ρ−1)(1+q)`,
`q < 2^(1−ρ) − 1 < 3/20`, `π > 0.87`, `ν ≤ 2(1−ρ)q/ρ < 3/40`, `π ≤ w^D`, `𝒯 ≤ (1−π)/π`,
`θ ≥ θ⁻`; and `𝒯⁺ < 3/20`, `ω − 1 > 0.741`, `R⁻ > 0.837`, `θ⁻ − 1 > 3.7`, `θ⁻ − 1 > 6.25 w₂`,
`σ⁺ < 0.323`, `ε_σ⁻ > 0.878`. -/
theorem prop_od_vs_oo_step2 (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat) :
    1 / p.barrierProfit 0 (p.νhat δ * P) P =
        p.qRatio (p.νhat δ) ^ p.ρ * p.ω (p.νhat δ) ∧
    p.wage 0 (p.νhat δ * P) (P + P) = p.qRatio (p.νhat δ) ^ (1 - p.ρ) ∧
    p.lamO δ (p.νhat δ * P) P =
        p.demIncomeZero δ * (p.qRatio (p.νhat δ) ^ p.ρ * p.ω (p.νhat δ)) ∧
    p.lamO δ (p.νhat δ * P) P ≤ p.qRatio (p.νhat δ) ^ p.ρ * p.ω (p.νhat δ) ∧
    p.demIncomeZero δ = p.demWage δ * (1 + p.taxRatio δ) ∧ p.demIncomeZero δ ≤ 1 ∧
    p.π δ = p.πBound (p.νhat δ) ∧
    (2 : ℝ) ^ (p.ρ - 1) * (1 + p.qRatio (p.νhat δ)) < p.π δ ∧
    p.qRatio (p.νhat δ) < (2 : ℝ) ^ (1 - p.ρ) - 1 ∧ (2 : ℝ) ^ (1 - p.ρ) - 1 < 3 / 20 ∧
    0.87 < p.π δ ∧
    p.νhat δ ≤ 2 * (1 - p.ρ) / p.ρ * p.qRatio (p.νhat δ) ∧
    2 * (1 - p.ρ) / p.ρ * p.qRatio (p.νhat δ) < 3 / 40 ∧
    p.π δ ≤ p.demWage δ ∧ p.taxRatio δ ≤ (1 - p.π δ) / p.π δ ∧
    p.θLow (p.νhat δ) ≤ p.θ δ (p.νhat δ * P) P P ∧
    p.TBar (p.νhat δ) < 3 / 20 ∧ 0.741 < p.ω (p.νhat δ) - 1 ∧ 0.837 < p.RLow (p.νhat δ) ∧
    3.7 < p.θLow (p.νhat δ) - 1 ∧
    6.25 * p.qRatio (p.νhat δ) ^ (1 - p.ρ) < p.θLow (p.νhat δ) - 1 ∧
    p.σBar (p.νhat δ) < 0.323 ∧ 0.878 < p.εσLow (p.νhat δ) := by
  obtain ⟨hδ1, -, -, hy, hπ1⟩ := p.boundary_range hPOP hδ
  obtain ⟨hm, hS⟩ := p.νhat_mem hPOP hδ
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = p.νhat δ := ⟨_, rfl⟩
  rw [← hνd] at hm hS ⊢
  have hr0 := p.ρ_pos
  have hr1 := p.ρ_lt_one
  have hδ0 : δ ∈ Ico (0 : ℝ) 1 := ⟨hδ1.1.le, hδ1.2⟩
  have hν1 : ν ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, by linarith [hm.2]⟩
  have hνI : ν ∈ Ioc 0 (1 - p.ρ) := ⟨hm.1, hm.2.le⟩
  have hN : 0 < ν * P := mul_pos hm.1 hP
  have hNP : ν * P < P := by nlinarith [hν1.2]
  have hdiv : ν * P / P = ν := mul_div_cancel_right₀ _ hP.ne'
  have hπb : p.π δ = p.πBound ν := by rw [πBound, hS]; ring
  have hπb1 : p.πBound ν < 1 := hπb ▸ hπ1
  obtain ⟨hω', -, hPi2, hw2⟩ := p.ω_lam_eq hN hNP
  rw [hdiv] at hω' hPi2 hw2
  obtain ⟨hq, hlamq, hπe, hω, hqu, hq3⟩ := p.prop_od_vs_oo_step6_setup hPOP hνI hπb1
  obtain ⟨hlow, hq2, h23, h87, hνle, hν40, hσ, hε⟩ := p.prop_od_vs_oo_step2_bounds hPOP hνI hπb1
  obtain ⟨hT, hω741, hR, hθ⟩ := p.prop_od_vs_oo_step6 hPOP hνI hπb1
  have hθ5 := p.prop_od_vs_oo_step6_5 hPOP hνI hπb1
  have h2pos : 0 < (2 : ℝ) ^ p.ρ := by positivity
  have hω0 : 0 < p.ω ν := by linarith
  have hlq : p.lam ν / p.ω ν = p.qRatio ν := by rw [hlamq]; field_simp
  rw [hlq] at hPi2 hw2
  have hPi0 := p.barrierProfit_pos (τ := 0) ⟨le_rfl, one_pos⟩ hN hNP
  have hX : 0 < p.qRatio ν ^ p.ρ := by positivity
  have e1 : 1 / p.barrierProfit 0 (ν * P) P = p.qRatio ν ^ p.ρ * p.ω ν := by
    rw [hPi2, Real.rpow_neg hq.le] at hω'
    rw [← hω']
    field_simp
  have e2 : p.wage 0 (ν * P) (P + P) = p.qRatio ν ^ (1 - p.ρ) := by rw [← two_mul]; exact hw2
  have e3 : p.lamO δ (ν * P) P = p.demIncomeZero δ * (p.qRatio ν ^ p.ρ * p.ω ν) := by
    rw [lamO, div_eq_mul_one_div, e1]
  have hI1 : p.demIncomeZero δ ≤ 1 := (p.demIncomeZero_deriv.2.2.2.2 δ hδ1).le
  have e3le : p.lamO δ (ν * P) P ≤ p.qRatio ν ^ p.ρ * p.ω ν := by
    rw [e3]
    exact mul_le_of_le_one_left (by positivity) hI1
  have e4 : p.demIncomeZero δ = p.demWage δ * (1 + p.taxRatio δ) := by
    rw [demIncomeZero, taxRatio, mul_comm (1 - δ)]
  have hπD : p.π δ ≤ p.demWage δ := (p.π_decline hδ0).2.2.2.1
  have hd := p.one_sub_αη_pos
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1.2
  have hT0 : 0 < p.taxRatio δ := by have := hδ1.1; rw [taxRatio]; positivity
  have hπ0 : 0 < p.π δ := p.π_pos hδ0
  -- `π(1+𝒯) ≤ w^D(1+𝒯) = I^D(0) ≤ 1`, a shorter route to `𝒯 ≤ (1−π)/π` than Bernoulli
  have hTle : p.taxRatio δ ≤ (1 - p.π δ) / p.π δ := by
    rw [le_div_iff₀ hπ0]
    have := mul_le_mul_of_nonneg_right hπD (by linarith : (0 : ℝ) ≤ 1 + p.taxRatio δ)
    linarith
  -- `θ ≥ θ⁻`
  have hθlow : p.θLow ν ≤ p.θ δ (ν * P) P P := by
    have hw0 : 0 ≤ p.qRatio ν ^ (1 - p.ρ) := by positivity
    have hθ' : 3.7 < (1 - p.qRatio ν ^ (1 - p.ρ)) / (1 - p.πBound ν) - 1 := hθ
    have h1π : 0 < 1 - p.πBound ν := by linarith
    have hwπ : p.qRatio ν ^ (1 - p.ρ) < p.π δ := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ h1π] at hθ'
      rw [hπb]
      nlinarith
    have h := prop_od_vs_oo_step2_θ hπ0 hπ1 hw0 hwπ hπD hT0 hTle
    have hsub := (p.θ_sub_one_eq (N := ν * P) (P := P) (PD := P) hδ1).2
    rw [e2] at hsub
    have einv : (p.taxRatio δ)⁻¹ = (1 - p.α * p.η) * (1 - δ) / δ := by rw [taxRatio, inv_div]
    rw [einv] at h
    rw [θLow, ← hπb]
    linarith
  refine ⟨e1, e2, e3, e3le, e4, hI1, hπb, by rw [hπb]; exact hlow, hq2, h23,
    by rw [hπb]; exact h87, hνle, hν40, hπD, hTle, hθlow, hT, hω741, hR, hθ, hθ5, hσ, hε⟩

/-- **STEP-27** (proof of Proposition 5, `prop:od_vs_oo`, step `step:prop:od_vs_oo:decisive`). The
decisive tax `τ̃ ∈ (0, δ]`: `τ̃ = δ` if `R(θ−1) ≤ 1`, and otherwise the unique `τ̃ ∈ (0, δ)` with
`σ(τ̃)R(θ−1) = 1` (RES-41). -/
noncomputable def τtilde (δ N P : ℝ) : ℝ :=
  if p.relStrengthOD δ N P P * (p.θ δ N P P - 1) ≤ 1 then δ
  else theUnique fun τ ↦
    τ ∈ Ioo 0 δ ∧ p.σ δ τ * (p.relStrengthOD δ N P P * (p.θ δ N P P - 1)) = 1

/-- **STEP-27** (auxiliary; Proposition 5, step `step:prop:od_vs_oo:decisive`, the case
`M_O(τ̃) ≥ 0`, via STEP-09 and RES-28). Assume (POP), A3, free exit and `π(δ) = (ω+λ)/2`: two
identical oligarchies are at peace with equilibrium tax `τ̲ = δ`, because `Δ = ln σ − ln σ^*`
vanishes at `τ̲` and at `δ = τ̄` and is strictly increasing. -/
theorem τlow_eq_capacity (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (heq : (p.ω (N / P) + p.lam (N / P)) / 2 = p.π δ) :
    (p.contest (identicalOligarchies N P δ)).Peace ∧ p.τlow N P δ = δ := by
  have hpeace := (p.prop_symmetric_peace_part1_1 hPOP hN hNP hδ hδs hτ₀ hA5).2 heq.le
  refine ⟨hpeace, ?_⟩
  obtain ⟨hmem, -, hσl⟩ := p.τlow_eq_of hPOP hN hNP hδ hδs hτ₀ hA5 hpeace
  obtain ⟨-, hanti, h0, -⟩ := p.π_props
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.le⟩
  have hπ1 : p.π δ < 1 := h0 ▸ hanti ⟨le_rfl, zero_le_one⟩ hδI hδ.1
  have hsum : p.ω (N / P) + p.lam (N / P) < 2 := by linarith
  obtain ⟨htb, hπtb, -⟩ := p.tbar_facts hN hNP hτ₀ hA5 hsum
  have hteq : p.tbar (N / P) = δ :=
    hanti.injOn ⟨htb.1.le, htb.2.le⟩ hδI (hπtb.trans heq)
  by_contra hne
  have hlt : p.τlow N P δ < δ := lt_of_le_of_ne hmem.2 hne
  have hd := fun t (ht : t ∈ Ioc 0 δ) ↦
    p.lem_symmetric2 hPOP hN hNP hδ hτ₀ hA5 hsum (τ := t) (hteq ▸ ht)
  have hmono : StrictMonoOn (fun t ↦ Real.log (p.σ δ t) -
      Real.log (p.σstar (p.ω (N / P)) (p.lam (N / P)) t)) (Ioc 0 δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
    · intro t ht
      obtain ⟨d, hd', -⟩ := hd t ht
      exact hd'.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      obtain ⟨d, hd', hpos⟩ := hd t ⟨ht.1, ht.2.le⟩
      rw [hd'.deriv]
      exact hpos
  have h := hmono hmem ⟨hδ.1, le_rfl⟩ hlt
  simp only at h
  have hlω := p.lam_lt_ω hτ₀ hN hNP hA5
  have hσs : p.σstar (p.ω (N / P)) (p.lam (N / P)) δ = 1 := by
    have e : p.ω (N / P) - (p.ω (N / P) + p.lam (N / P)) / 2 =
        (p.ω (N / P) + p.lam (N / P)) / 2 - p.lam (N / P) := by ring
    rw [σstar, ← heq, e, div_self]
    linarith
  rw [hσl, sub_self, p.σ_self hδ, hσs, Real.log_one, sub_self] at h
  exact lt_irrefl _ h

/-- **STEP-27** (auxiliary; RES-41). For `0 < N < P` and `δ ∈ (0, τ^s]`, the decisive tax: if
`R(θ−1) ≤ 1` then `τ̃ = δ`, and if `R(θ−1) > 1` then `τ̃ ∈ (0, δ)` and `σ(τ̃)R(θ−1) = 1`. -/
theorem τtilde_spec {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) :
    (p.relStrengthOD δ N P P * (p.θ δ N P P - 1) ≤ 1 → p.τtilde δ N P = δ) ∧
    (1 < p.relStrengthOD δ N P P * (p.θ δ N P P - 1) →
      p.τtilde δ N P ∈ Ioo 0 δ ∧
        p.σ δ (p.τtilde δ N P) * (p.relStrengthOD δ N P P * (p.θ δ N P P - 1)) = 1) := by
  have hP : 0 < P := hN.trans hNP
  refine ⟨fun h ↦ ite_eq_left h, fun h ↦ ?_⟩
  obtain ⟨τt, hm, he, hu, -⟩ := p.lem_od_outer_part2 hN hNP hP hδ hδs h
  have hex : ∃! τ, τ ∈ Ioo 0 δ ∧
      p.σ δ τ * (p.relStrengthOD δ N P P * (p.θ δ N P P - 1)) = 1 :=
    ⟨τt, ⟨hm, he⟩, fun y hy ↦ hu y hy.1 hy.2⟩
  rw [τtilde, ite_eq_right (not_le.2 h)]
  exact theUnique_spec hex

/-- **STEP-27** (auxiliary; Proposition 5, step `step:prop:od_vs_oo:decisive`, the bound for
`t ≤ τ̃`). If `σ(τ_t) A = 1` for `τ_t ∈ (0, δ)`, `A > 0`, and `𝒯(δ) ≤ T_b`, then for `t ∈ (0, τ_t]`:
`𝒯(t) ≤ T_b/A`, `ε_π(t) ≤ 2T_b/A` and `ε_σ(t) ≥ 1 − ε_π(t)/ρ` (RES-30, STEP-07), as
`𝒯(t) ≤ 𝒯(τ_t) ≤ 𝒯(δ) τ_t/δ ≤ T_b σ(τ_t)` (RES-41). -/
theorem decisive_small {δ τt A Tb t : ℝ} (hδ : δ ∈ Ioo 0 1) (hτt : τt ∈ Ioo 0 δ) (hA : 0 < A)
    (hσ : p.σ δ τt * A = 1) (hT : p.taxRatio δ ≤ Tb) (ht : t ∈ Ioc 0 τt) :
    p.taxRatio t ≤ Tb / A ∧ p.επ t ≤ 2 * (Tb / A) ∧ 1 - p.επ t / p.ρ ≤ p.εσ t := by
  have hd := p.one_sub_αη_pos
  obtain ⟨hτ0, hτδ⟩ := hτt
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hδ.2]⟩
  have hδ0 := hδ.1
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have h1τ : 0 < 1 - τt := by linarith [hδ.2]
  have h1t : 0 < 1 - t := sub_pos.2 ht1.2
  have hTδ : 0 < p.taxRatio δ := by rw [taxRatio]; positivity
  -- `𝒯(t) ≤ 𝒯(τ_t) ≤ 𝒯(δ) τ_t/δ`
  have h1 : p.taxRatio t ≤ p.taxRatio τt := by
    rw [taxRatio, taxRatio, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hd.le (sub_nonneg.2 ht.2)]
  have h2 : p.taxRatio τt ≤ p.taxRatio δ * (τt / δ) := by
    have e : p.taxRatio δ * (τt / δ) = τt / ((1 - p.α * p.η) * (1 - δ)) := by
      rw [taxRatio]
      field_simp
    rw [e, taxRatio]
    apply div_le_div_of_nonneg_left hτ0.le (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  have h3 : τt / δ ≤ p.σ δ τt := p.σ_ge_div hδ ⟨hτ0, hτδ.le⟩
  have hσe : p.σ δ τt = 1 / A := by field_simp; linarith
  have hb : p.taxRatio t ≤ Tb / A := by
    have h4 : p.taxRatio δ * (τt / δ) ≤ Tb * (1 / A) := by
      rw [← hσe]
      exact mul_le_mul hT h3 (by positivity) (by linarith)
    have e : Tb * (1 / A) = Tb / A := by ring
    linarith
  obtain ⟨-, -, -, -, -, -, -, h2T⟩ := p.elasticities_eq ht1
  refine ⟨hb, by linarith, ?_⟩
  have h5 := (p.lem_low_taxes_step2 ht1).2.1
  have e : p.επ t / p.ρ = t / p.ρ * p.negLogDerivπ t := by rw [επ]; ring
  rw [e, εσ]
  exact h5

/-- **STEP-27** (auxiliary; Proposition 5, step `step:prop:od_vs_oo:decisive`, the function
`π + c ln σ`). If `ε_π ≤ c ε_σ` on `[τ, τ_t] ⊂ (0,1)`, then
`π(τ) − π(τ_t) ≤ c (ln σ(τ_t) − ln σ(τ))`: `π + c ln σ` has the derivative `(c ε_σ − π ε_π)/t ≥ 0`,
as `π ≤ 1` and `ε_π ≥ 0`. -/
theorem π_sub_le_log_σ {δ τ τt c : ℝ} (hδ : δ ∈ Ioo 0 1) (hτ : 0 < τ) (hτt : τ ≤ τt)
    (ht1 : τt < 1) (hc : ∀ t ∈ Icc τ τt, p.επ t ≤ c * p.εσ t) :
    p.π τ - p.π τt ≤ c * (Real.log (p.σ δ τt) - Real.log (p.σ δ τ)) := by
  have hsub : Icc τ τt ⊆ Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨hτ.trans_le ht.1, ht.2.trans_lt ht1⟩
  have hd : ∀ t ∈ Icc τ τt, HasDerivAt (fun x ↦ p.π x + c * Real.log (p.σ δ x))
      (-(p.negLogDerivπ t) * p.π t + c * (1 / t - p.strengthBracket t)) t := fun t ht ↦
    (p.hasDerivAt_π ⟨(hsub ht).1.le, (hsub ht).2⟩).add
      ((p.hasDerivAt_log_σ hδ (hsub ht)).const_mul c)
  have hm : MonotoneOn (fun x ↦ p.π x + c * Real.log (p.σ δ x)) (Icc τ τt) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      have ht0 := (hsub ht').1
      have hπ0 := p.π_pos ⟨ht0.le, (hsub ht').2⟩
      have hπ1 := p.π_le_one ⟨ht0.le, (hsub ht').2.le⟩
      obtain ⟨-, hA, hA0, -⟩ := p.π_decline ⟨ht0.le, (hsub ht').2⟩
      have hε0 : 0 ≤ p.επ t := by rw [επ]; exact mul_nonneg ht0.le (by linarith)
      have e : (-(p.negLogDerivπ t) * p.π t + c * (1 / t - p.strengthBracket t)) * t =
          c * p.εσ t - p.επ t * p.π t := by
        rw [εσ, scaledBracket, επ]
        field_simp
        ring
      refine le_of_mul_le_mul_right ?_ ht0
      rw [zero_mul, e]
      nlinarith [hc t ht']
  have h := hm ⟨le_rfl, hτt⟩ ⟨hτt, le_rfl⟩ hτt
  simp only at h
  linarith

/-- **STEP-27** (Proposition 5, step `step:prop:od_vs_oo:decisive`, the final display). With
`y ∈ (0,1)`, `σ = y/(R(θ−1))`, `M_D = θσM − (1−y)(ω−π)`, `M ≤ (1+R) (2𝒯⁺/(R(θ−1)))/ε · L` and
`yL ≤ 1−y`, and the numerical bounds, `M_D < 0`. -/
theorem prop_od_vs_oo_step3_contra {θ R Tb ε ω π y L σ M MD : ℝ} (hT0 : 0 ≤ Tb) (hT : Tb < 3 / 20)
    (hθ : 3.7 < θ - 1) (hR : 0.837 < R) (hε : 0.878 < ε) (hω : 0.741 < ω - 1) (hπ : π ≤ 1)
    (hy0 : 0 < y) (hy1 : y < 1) (hσ : σ = y / (R * (θ - 1)))
    (hMD : MD = θ * σ * M - (1 - y) * (ω - π))
    (hM : M ≤ (1 + R) * (2 * Tb / (R * (θ - 1)) / ε * L)) (hL : y * L ≤ 1 - y) : MD < 0 := by
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < θ - 1 := by linarith
  have hθ0 : 0 < θ := by linarith
  have hε0 : 0 < ε := by linarith
  have hF := prop_od_vs_oo_step3_bound hT hθ hR hε
  obtain ⟨F, hFd⟩ : ∃ F, F = 2 * Tb * θ * (1 + R) / (R ^ 2 * (θ - 1) ^ 2 * ε) := ⟨_, rfl⟩
  rw [← hFd] at hF
  have hF0 : 0 ≤ F := by rw [hFd]; positivity
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have e : θ * σ * ((1 + R) * (2 * Tb / (R * (θ - 1)) / ε * L)) = F * (y * L) := by
    rw [hFd, hσ]
    field_simp
  have h1 : θ * σ * M ≤ F * (y * L) := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have h2 : F * (y * L) ≤ F * (1 - y) := mul_le_mul_of_nonneg_left hL hF0
  have h3 : (1 - y) * 0.741 ≤ (1 - y) * (ω - π) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : F * (1 - y) ≤ 0.31 * (1 - y) := mul_le_mul_of_nonneg_right hF.le (by linarith)
  rw [hMD]
  nlinarith

/-- **STEP-27** (equation (B.28), `eq:cross_sigma`). Assume (POP), and let `P > 0`, `δ ∈ (0, δ̂)`,
`ν = ν̂(δ)`, `N = νP`. (1) If `M_O(τ̃) ≤ 0`, then `R ≥ R⁻`, `R(θ−1) ≥ 1/σ⁺ > 1` and
`σ(τ̃) ≤ σ⁺`. (2) A democratic neighbour pacifies `ν̂(δ)` at `δ` iff `M_O(τ̃) ≥ 0`. -/
theorem prop_od_vs_oo_step3 (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat) :
    (p.oligSlack δ (p.νhat δ * P) P P (p.τtilde δ (p.νhat δ * P) P) ≤ 0 →
      p.RLow (p.νhat δ) ≤ p.relStrengthOD δ (p.νhat δ * P) P P ∧
      1 / p.σBar (p.νhat δ) ≤
        p.relStrengthOD δ (p.νhat δ * P) P P * (p.θ δ (p.νhat δ * P) P P - 1) ∧
      1 < 1 / p.σBar (p.νhat δ) ∧
      p.σ δ (p.τtilde δ (p.νhat δ * P) P) ≤ p.σBar (p.νhat δ)) ∧
    (p.DemPacifies δ P (p.νhat δ) ↔
      0 ≤ p.oligSlack δ (p.νhat δ * P) P P (p.τtilde δ (p.νhat δ * P) P)) := by
  obtain ⟨hδ1, hδs, -, -, hπ1⟩ := p.boundary_range hPOP hδ
  obtain ⟨hm, hS⟩ := p.νhat_mem hPOP hδ
  obtain ⟨-, -, -, e3le, -, -, hπb, -, -, -, -, -, -, -, hTle, hθlow, hT, hω741, hRl, hθl, -,
    hσb, hεb⟩ := p.prop_od_vs_oo_step2 hPOP hP hδ
  unfold DemPacifies
  have hr0 := p.ρ_pos
  generalize p.νhat δ = ν at *
  have hN : 0 < ν * P := mul_pos hm.1 hP
  have hNP : ν * P < P := by nlinarith [hm.2]
  have hdiv : ν * P / P = ν := mul_div_cancel_right₀ _ hP.ne'
  have hle : ν * P ≤ (1 - p.ρ) * P := mul_le_mul_of_nonneg_right hm.2.le hP.le
  have hωO : p.ωO (ν * P) P P = p.ω ν := by
    have := (p.oligDem_objects_eq hN hNP hδ1).1
    rwa [hdiv] at this
  generalize ν * P = N at *
  have hR0 := p.relStrengthOD_pos hδ1 hN hNP hP
  obtain ⟨hspec1, hspec2⟩ := p.τtilde_spec hN hNP hδ1 hδs.le
  have hO : ∀ τ, p.oligSlack δ N P P τ =
      (p.π τ - p.lamO δ N P) - p.relStrengthOD δ N P P * (p.ω ν - p.π τ) := fun τ ↦ by
    rw [(p.slack_identity δ N P P τ).1, hωO]
  have hD : ∀ τ, p.demSlack δ N P P τ = p.θ δ N P P * p.σ δ τ * p.oligSlack δ N P P τ +
      (p.ω ν - p.π τ) * (p.σ δ τ * p.relStrengthOD δ N P P * (p.θ δ N P P - 1) - 1) := fun τ ↦ by
    rw [(p.slack_identity δ N P P τ).2, hωO]
  obtain ⟨R, hRd⟩ : ∃ R, R = p.relStrengthOD δ N P P := ⟨_, rfl⟩
  obtain ⟨th, hthd⟩ : ∃ th, th = p.θ δ N P P := ⟨_, rfl⟩
  obtain ⟨τt, hτd⟩ : ∃ τt, τt = p.τtilde δ N P := ⟨_, rfl⟩
  rw [← hRd] at hR0 hspec1 hspec2 hO hD
  rw [← hthd] at hθlow hspec1 hspec2 hD
  rw [← hτd] at hspec1 hspec2
  rw [← hRd, ← hthd, ← hτd]
  have hθ1 : 3.7 < th - 1 := by linarith
  have hthpos : 0 < th := by linarith
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ1.1.le, hδ1.2.le⟩
  obtain ⟨-, hanti, -, -⟩ := p.π_props
  have hω1 : 1 < p.ω ν := by linarith
  have hσpos : ∀ τ ∈ Ioo (0 : ℝ) δ, 0 < p.σ δ τ := fun τ hτ ↦
    p.σ_pos hδ1 ⟨hτ.1, hτ.2.trans hδ1.2⟩
  -- `τ̃ ∈ (0, δ]`
  have hτI : τt ∈ Ioc 0 δ := by
    rcases le_or_gt (R * (th - 1)) 1 with h | h
    · rw [hspec1 h]
      exact ⟨hδ1.1, le_rfl⟩
    · exact ⟨(hspec2 h).1.1, (hspec2 h).1.2.le⟩
  have hτI1 : τt ∈ Icc (0 : ℝ) 1 := ⟨hτI.1.le, hτI.2.trans hδ1.2.le⟩
  have hπt : p.π δ ≤ p.π τt := hanti.antitoneOn hτI1 hδI hτI.2
  have hπt1 : p.π τt ≤ 1 := p.π_le_one hτI1
  have hsb : 1 / p.σBar ν = p.RLow ν * (p.θLow ν - 1) := by rw [σBar, one_div_one_div]
  have hsb1 : 1 < 1 / p.σBar ν := by rw [hsb]; nlinarith
  have hsb0 : 0 < p.σBar ν := one_div_pos.1 (by linarith)
  -- part (1)
  have part1 : p.oligSlack δ N P P τt ≤ 0 → p.RLow ν ≤ R ∧ 1 / p.σBar ν ≤ R * (th - 1) ∧
      1 < 1 / p.σBar ν ∧ p.σ δ τt ≤ p.σBar ν := by
    intro hM
    rw [hO] at hM
    have hden : 0 < p.ω ν - p.πBound ν := by rw [← hπb]; linarith
    have hRge : p.RLow ν ≤ R := by
      rw [RLow, div_le_iff₀ hden, ← hπb]
      have := mul_le_mul_of_nonneg_left hπt hR0.le
      linarith
    have hA : 1 / p.σBar ν ≤ R * (th - 1) := by
      rw [hsb]
      exact mul_le_mul hRge (by linarith) (by linarith) hR0.le
    refine ⟨hRge, hA, hsb1, ?_⟩
    obtain ⟨hτo, hσA⟩ := hspec2 (by linarith)
    have hs0 := hσpos τt hτo
    have h1 : p.σ δ τt * (1 / p.σBar ν) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hA hs0.le).trans_eq hσA
    rwa [mul_one_div, div_le_one hsb0] at h1
  refine ⟨part1, ?_⟩
  rw [(p.taxDeters_iff hN hNP hP hδ1).2]
  constructor
  · -- no tax deters if `M_O(τ̃) < 0`
    rintro ⟨τ, hτ, hdet⟩
    by_contra! hneg
    obtain ⟨hRge, hA, -, hσt⟩ := part1 hneg.le
    have hA1 : 1 < R * (th - 1) := by linarith
    obtain ⟨hτo, hσA⟩ := hspec2 hA1
    obtain ⟨hprops, -, -, -, hOanti, -⟩ := p.taxDeters_props hN hNP hP hδ1
    obtain ⟨-, -, hτ0⟩ := hprops τ hτ hdet
    have hMτ := hdet.1
    rcases le_or_gt τt τ with hle | hlt
    · have := hOanti.antitoneOn ⟨hτI.1.le, hτI.2⟩ hτ hle
      linarith
    -- `τ < τ̃`
    have hA0 : 0 < R * (th - 1) := by linarith
    have hRb : 0.837 < R := by linarith
    obtain ⟨hσc, hσm, -, -, -⟩ := p.σ_props hδ1 hδs.le
    have hs0 := hσpos τ ⟨hτ0, hlt.trans hτo.2⟩
    have hs1 := hσpos τt hτo
    have hsl : p.σ δ τ < p.σ δ τt := hσm hτ ⟨hτI.1.le, hτI.2⟩ hlt
    obtain ⟨y, hyd⟩ : ∃ y, y = p.σ δ τ * (R * (th - 1)) := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [hyd]; positivity
    have hy1 : y < 1 := by
      have := mul_lt_mul_of_pos_right hsl hA0
      rw [hσA] at this
      rw [hyd]
      exact this
    have hσy : p.σ δ τ = y / (R * (th - 1)) := by rw [hyd]; field_simp
    have hσt1 : p.σ δ τt = 1 / (R * (th - 1)) := by field_simp; linarith
    -- the bound on `π(τ) − π(τ̃)`
    have hT0 : 0 ≤ p.TBar ν := by
      rw [TBar]
      exact div_nonneg (by rw [← hπb]; linarith)
        (by rw [← hπb]; exact (p.π_pos ⟨hδ1.1.le, hδ1.2⟩).le)
    have hTb : p.taxRatio δ ≤ p.TBar ν := by rw [TBar, ← hπb]; exact hTle
    have hinvA : 1 / (R * (th - 1)) ≤ p.σBar ν := by rw [← hσt1]; exact hσt
    obtain ⟨c, hcd⟩ : ∃ c, c = 2 * p.TBar ν / (R * (th - 1)) / p.εσLow ν := ⟨_, rfl⟩
    have hεpos : 0 < p.εσLow ν := by linarith
    have hkσ : 2 * p.TBar ν / (R * (th - 1)) ≤ 2 * p.TBar ν * p.σBar ν := by
      have := mul_le_mul_of_nonneg_left hinvA (by linarith : (0 : ℝ) ≤ 2 * p.TBar ν)
      rwa [mul_one_div] at this
    have hc : ∀ t ∈ Icc τ τt, p.επ t ≤ c * p.εσ t := by
      intro t ht
      obtain ⟨-, h1, h2⟩ := p.decisive_small hδ1 hτo hA0 hσA hTb ⟨hτ0.trans_le ht.1, ht.2⟩
      have h1' : p.επ t ≤ 2 * p.TBar ν / (R * (th - 1)) := by
        have e : 2 * (p.TBar ν / (R * (th - 1))) = 2 * p.TBar ν / (R * (th - 1)) := by ring
        linarith
      have hεt : p.εσLow ν ≤ p.εσ t := by
        have : p.επ t / p.ρ ≤ 2 * p.TBar ν * p.σBar ν / p.ρ :=
          div_le_div_of_nonneg_right (by linarith) hr0.le
        rw [εσLow]
        linarith
      have hk0 : 0 ≤ 2 * p.TBar ν / (R * (th - 1)) := by positivity
      have hc0 : 0 ≤ c := by rw [hcd]; positivity
      calc p.επ t ≤ 2 * p.TBar ν / (R * (th - 1)) := h1'
        _ = c * p.εσLow ν := by rw [hcd]; field_simp
        _ ≤ c * p.εσ t := mul_le_mul_of_nonneg_left hεt hc0
    have hdiff := p.π_sub_le_log_σ hδ1 hτ0 hlt.le (hτo.2.trans hδ1.2) hc
    obtain ⟨L, hLd⟩ : ∃ L, L = Real.log (p.σ δ τt) - Real.log (p.σ δ τ) := ⟨_, rfl⟩
    rw [← hLd] at hdiff
    have hLy : L = -Real.log y := by
      rw [hLd, hσt1, hσy, Real.log_div hy0.ne' hA0.ne', Real.log_div one_ne_zero hA0.ne',
        Real.log_one]
      ring
    have hyL : y * L ≤ 1 - y := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.2 hy0)
      rw [one_div, Real.log_inv] at h
      rw [hLy]
      have := mul_le_mul_of_nonneg_left h hy0.le
      rwa [mul_sub, mul_inv_cancel₀ hy0.ne', mul_one] at this
    -- the slack of the oligarchy at `τ`
    have hMbound : p.oligSlack δ N P P τ ≤
        (1 + R) * (2 * p.TBar ν / (R * (th - 1)) / p.εσLow ν * L) := by
      rw [hO] at hneg hMτ ⊢
      rw [← hcd]
      have h1R : (0 : ℝ) ≤ 1 + R := by linarith
      have := mul_le_mul_of_nonneg_left hdiff h1R
      linarith
    have hMDe : p.demSlack δ N P P τ = th * p.σ δ τ * p.oligSlack δ N P P τ -
        (1 - y) * (p.ω ν - p.π τ) := by
      have hy' : p.σ δ τ * R * (th - 1) = y := by rw [hyd]; ring
      rw [hD, hy']
      ring
    have hπτ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ.1, hτ.2.trans hδ1.2.le⟩
    have hneg' := prop_od_vs_oo_step3_contra hT0 hT hθ1 hRb hεb hω741 hπτ1 hy0 hy1 hσy hMDe hMbound
      hyL
    linarith [hdet.2]
  · intro hM
    rcases le_or_gt (R * (th - 1)) 1 with hA | hA
    · -- `τ̃ = δ`: two identical oligarchies are at peace with `τ̲ = δ`
      have hδt := hspec1 hA
      rw [hδt] at hM
      have heq : (p.ω (N / P) + p.lam (N / P)) / 2 = p.π δ := by rw [hdiv, hS]; ring
      obtain ⟨hpeace, hlow⟩ := p.τlow_eq_capacity hPOP hN hNP hδ1 hδs.le (τ₀ := 0)
        ⟨le_rfl, one_pos⟩ (p.freeExit_zero_of_le hN hNP hle) heq
      have hMD := p.prop_od_peace_taxes_step3 hPOP hN hNP hδ1 hδs.le ⟨le_rfl, one_pos⟩
        (p.freeExit_zero_of_le hN hNP hle) hpeace (by rw [hlow]; exact hM)
      rw [hlow] at hMD
      exact ⟨δ, ⟨hδ1.1.le, le_rfl⟩, hM, hMD.le⟩
    · -- `R(θ−1) > 1`: at `τ̃` the slack identity gives `M_D = θσM_O`
      obtain ⟨hτo, hσA⟩ := hspec2 hA
      refine ⟨τt, ⟨hτo.1.le, hτo.2.le⟩, hM, ?_⟩
      have hs0 := hσpos τt hτo
      have e : p.σ δ τt * R * (th - 1) = 1 := by rw [mul_assoc]; exact hσA
      rw [hD, e, sub_self, mul_zero, add_zero]
      positivity

/-- **STEP-58** (proof of Proposition 5, `prop:od_vs_oo`, step `step:prop:od_vs_oo:derivative`).
`F(δ) = M_O(τ̃)` on the boundary, at `ν = ν̂(δ)`, for `δ ∈ (0, δ̂)`. -/
noncomputable def boundarySlack (P δ : ℝ) : ℝ :=
  p.oligSlack δ (p.νhat δ * P) P P (p.τtilde δ (p.νhat δ * P) P)

/-- **STEP-58** (auxiliary). `R` along the boundary, at `ν = ν̂(x)`. -/
noncomputable def bdR (P x : ℝ) : ℝ := p.relStrengthOD x (p.νhat x * P) P P

/-- **STEP-58** (auxiliary). `θ` along the boundary. -/
noncomputable def bdθ (P x : ℝ) : ℝ := p.θ x (p.νhat x * P) P P

/-- **STEP-58** (auxiliary). `λ_O` along the boundary. -/
noncomputable def bdl (P x : ℝ) : ℝ := p.lamO x (p.νhat x * P) P

/-- **STEP-58** (auxiliary). The decisive tax `τ̃` along the boundary. -/
noncomputable def bdτ (P x : ℝ) : ℝ := p.τtilde x (p.νhat x * P) P

/-- **STEP-58** (auxiliary). `A = R(θ−1)` along the boundary. -/
noncomputable def bdA (P x : ℝ) : ℝ := p.bdR P x * (p.bdθ P x - 1)

/-- **STEP-58** (auxiliary). `L(t) = ln s(t,1;2)`, with `ln σ(x,t) = L(t) − L(x)`. -/
noncomputable def logS (t : ℝ) : ℝ := Real.log (p.barrierStrength t 1 2)

/-- **STEP-58** (Proposition 5, step `step:prop:od_vs_oo:derivative`). The elasticity
`ε_ν = −D ln ν̂` of the boundary, in the form `ε_ν/(1−ν) = 2π ε_π(δ)/(λβ)`. -/
noncomputable def εν (δ : ℝ) : ℝ :=
  (1 - p.νhat δ) * (2 * p.π δ * p.επ δ / (p.lam (p.νhat δ) * p.βB (p.νhat δ)))

/-- **STEP-58** (auxiliary). `L` has the derivative `1/t − b(t)` on `(0,1)`. -/
theorem hasDerivAt_logS {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt p.logS (1 / t - p.strengthBracket t) t :=
  p.hasDerivAt_log_barrierStrength ht one_pos one_lt_two

/-- **STEP-58** (auxiliary; RES-22). `ln σ(x,t) = L(t) − L(x)` for `x, t ∈ (0,1)`. -/
theorem log_σ_eq {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.log (p.σ x t) = p.logS t - p.logS x := by
  have e : p.oligFullStrength x 1 2 = p.barrierStrength x 1 2 := rfl
  rw [← p.barrierStrength_div_eq_σ hx ⟨ht.1.le, ht.2⟩ one_pos one_lt_two, e,
    Real.log_div (p.barrierStrength_pos ht one_pos one_lt_two).ne'
      (p.barrierStrength_pos hx one_pos one_lt_two).ne']
  rfl

/-- **STEP-58** (auxiliary; RES-08). `L` is strictly increasing on `(0, τ^s)`. -/
theorem logS_strictMonoOn : StrictMonoOn p.logS (Ioo 0 p.τs) := by
  obtain ⟨-, -, hmono, -⟩ := p.barrierStrength_peak one_pos one_lt_two
  obtain ⟨hs, -⟩ := p.τs_spec
  intro x hx y hy hxy
  exact Real.log_lt_log (p.barrierStrength_pos ⟨hx.1, hx.2.trans hs.2⟩ one_pos one_lt_two)
    (hmono ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy)

/-- **STEP-58** (auxiliary). `L` is continuous on `(0, τ^s)`. -/
theorem logS_continuousOn : ContinuousOn p.logS (Ioo 0 p.τs) := fun _ hx ↦
  (p.hasDerivAt_logS ⟨hx.1, hx.2.trans p.τs_spec.1.2⟩).continuousAt.continuousWithinAt

/-- **STEP-58** (auxiliary). Assume (POP). On `(0, δ̂)`, `ν̂' = −ε_ν ν̂/δ`. -/
theorem hasDerivAt_νhat_ε (hPOP : p.POP) {δ : ℝ} (hδ : δ ∈ Ioo 0 p.δhat) :
    HasDerivAt p.νhat (-(p.εν δ * p.νhat δ / δ)) δ := by
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hδ
  have hr0 := p.ρ_pos
  have hx : p.νhat δ ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, by linarith [hm.2]⟩
  have hl := (p.ω_lam_props.2.2.2.2.2 _ hx).2
  have hβ := (p.sum_deriv_pos hx).1
  have h0 := hx.1
  have h1 : 1 - p.νhat δ ≠ 0 := (sub_pos.2 hx.2).ne'
  have hδ0 : δ ≠ 0 := hδ.1.ne'
  refine (p.hasDerivAt_νhat hPOP hδ).congr_deriv ?_
  rw [εν, επ]
  field_simp

/-- **STEP-58** (auxiliary; RES-16, RES-19, RES-56, STEP-15, STEP-16). The closed forms along the
boundary, for `x ∈ (0, δ̂)`: `R > 0`, `ln R = Λ(ν^D) − Λ(ν)`,
`λ_O = I^D(0)(c ν/(1−ν))^ρ`, `θ − 1 = (1−αη)(1−x)/x · (1 − (c ν/(2−ν))^(1−ρ)/w^D)`, and
`F = (1+R)π(τ̃) − Rω − λ_O`, with `c = ρ/(1−ρ)`. -/
theorem boundary_closed (hPOP : p.POP) {P x : ℝ} (hP : 0 < P) (hx : x ∈ Ioo 0 p.δhat) :
    0 < p.bdR P x ∧ Real.log (p.bdR P x) = p.Λ (p.νD x) - p.Λ (p.νhat x) ∧
    p.bdl P x = p.demIncomeZero x *
      (p.ρ / (1 - p.ρ) * (p.νhat x / (1 - p.νhat x))) ^ p.ρ ∧
    p.bdθ P x - 1 = (1 - p.α * p.η) * (1 - x) / x *
      (1 - (p.ρ / (1 - p.ρ) * (p.νhat x / (2 - p.νhat x))) ^ (1 - p.ρ) / p.demWage x) ∧
    p.boundarySlack P x =
      (1 + p.bdR P x) * p.π (p.bdτ P x) - p.bdR P x * p.ω (p.νhat x) - p.bdl P x := by
  obtain ⟨hx1, -, -, -, -⟩ := p.boundary_range hPOP hx
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hx
  have hr0 := p.ρ_pos
  have hN : 0 < p.νhat x * P := mul_pos hm.1 hP
  have hNP : p.νhat x * P < P := by nlinarith [hm.2]
  have hdiv : p.νhat x * P / P = p.νhat x := mul_div_cancel_right₀ _ hP.ne'
  obtain ⟨-, -, cL, cw⟩ := p.oligDem_closed_forms_ν hN hNP hx1
  obtain ⟨hω, hR, -⟩ := p.oligDem_objects_eq hN hNP hx1
  have hlog := (p.relStrength_eq hx1 hN hNP).2
  rw [hdiv] at cL cw hω hlog
  rw [← hR] at hlog
  have hsub := (p.θ_sub_one_eq (N := p.νhat x * P) (P := P) (PD := P) hx1).2
  rw [cw] at hsub
  refine ⟨p.relStrengthOD_pos hx1 hN hNP hP, hlog, cL, hsub, ?_⟩
  simp only [boundarySlack, oligSlack, bdR, bdl, bdτ, hω]

/-- **STEP-58** (auxiliary; Proposition 5, step `step:prop:od_vs_oo:derivative`, the partial
derivatives, equation (8), `eq:omega-lambda`, RES-16, RES-56). Assume (POP). At `δ ∈ (0, δ̂)`, along
the boundary, `R`, `ω`, `λ_O` and `θ − 1` have logarithmic derivatives (times `δ`)
`δ r + (ν−ν^s)/(1−ν) ε_ν`, `−ρν/((2−ν)(1−ν)) ε_ν`, `−δK − ρ/(1−ν) ε_ν` and
`−1 − δ/(1−δ) + (w₂/(w^D−w₂))(2(1−ρ)/(2−ν) ε_ν − 𝒯)`, with `r ≤ 0` (`R` falls in `δ` at fixed `ν`,
as `δ < δ^*`; AUD-11) and `K ≥ 0`. -/
theorem boundary_hasDerivAt (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat) :
    ∃ r K : ℝ, r ≤ 0 ∧ 0 ≤ K ∧
      HasDerivAt (p.bdR P) (p.bdR P δ *
        (r + (p.νhat δ - p.νbar) / (1 - p.νhat δ) * (p.εν δ / δ))) δ ∧
      HasDerivAt (fun x ↦ p.ω (p.νhat x)) (p.ω (p.νhat δ) *
        -(p.ρ * p.νhat δ / ((2 - p.νhat δ) * (1 - p.νhat δ)) * (p.εν δ / δ))) δ ∧
      HasDerivAt (p.bdl P) (p.bdl P δ * (-K - p.ρ / (1 - p.νhat δ) * (p.εν δ / δ))) δ ∧
      HasDerivAt (fun x ↦ p.bdθ P x - 1) ((p.bdθ P δ - 1) *
        ((-1 - δ / (1 - δ) + p.qRatio (p.νhat δ) ^ (1 - p.ρ) /
          (p.demWage δ - p.qRatio (p.νhat δ) ^ (1 - p.ρ)) *
            (2 * (1 - p.ρ) / (2 - p.νhat δ) * p.εν δ - p.taxRatio δ)) / δ)) δ := by
  obtain ⟨hδ1, -, hδst, -, -⟩ := p.boundary_range hPOP hδ
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hδ
  obtain ⟨-, -, -, -, -, -, hπb, -, -, -, -, -, -, hπD, -, -, -, -, -, hθl, -, -, -⟩ :=
    p.prop_od_vs_oo_step2 hPOP hP hδ
  obtain ⟨hRpos, -, -, -, -⟩ := p.boundary_closed hPOP hP hδ
  have hn := p.hasDerivAt_νhat_ε hPOP hδ
  have hev : ∀ᶠ x in 𝓝 δ, x ∈ Ioo 0 p.δhat := Ioo_mem_nhds hδ.1 hδ.2
  have hclosed := fun x (hx : x ∈ Ioo 0 p.δhat) ↦ p.boundary_closed hPOP hP hx
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = p.νhat δ := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = p.εν δ := ⟨_, rfl⟩
  rw [← hνd, ← hEd] at hn
  rw [← hνd] at hm hπb hθl
  rw [← hνd, ← hEd]
  have hr0 := p.ρ_pos
  have hr1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hc : 0 < p.ρ / (1 - p.ρ) := div_pos hr0 hr1
  have hx : ν ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, by linarith [hm.2]⟩
  have h0 := hx.1
  have h1ν : 0 < 1 - ν := sub_pos.2 hx.2
  have h2ν : 0 < 2 - ν := by linarith [hx.2]
  have hδ0 := hδ1.1
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1.2
  have hd := p.one_sub_αη_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  obtain ⟨hνb0, hνb1⟩ := p.νbar_mem
  -- `R`, through `ln R = Λ(ν^D) − Λ(ν)`
  have hνDm := (p.νD_eq hδ1 hP).2.1
  have hνD' := p.hasDerivAt_νD hδ1
  obtain ⟨a, had⟩ : ∃ a, a = p.νD δ := ⟨_, rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ Q0, Q0 =
      (1 - p.γ) / ((1 - δ) * ((1 - p.α * p.η) * (1 - δ) + δ * (1 - p.γ))) := ⟨_, rfl⟩
  rw [← had] at hνDm hνD'
  rw [← hQ0] at hνD'
  have hQ0p : 0 < Q0 := by rw [hQ0]; positivity
  have hΛ1 := (p.hasDerivAt_Λ hνDm).comp_of_eq δ hνD' had
  have hΛ2 := (p.hasDerivAt_Λ hx).comp_of_eq δ hn hνd
  have hRlog : HasDerivAt (fun x ↦ Real.log (p.bdR P x)) _ δ :=
    (hΛ1.sub hΛ2).congr_of_eventuallyEq (hev.mono fun x hx' ↦ (hclosed x hx').2.1)
  have hRexp := hRlog.exp
  have hνbar : p.νbar < a := by
    obtain ⟨hanti, hstar, -⟩ := p.prop_strength_part3
    rw [had, ← hstar]
    exact hanti hδ1 p.δstar_mem hδst
  have ha0 := hνDm.1
  have h1a : 0 < 1 - a := sub_pos.2 hνDm.2
  have hνb1' : 0 < 1 - p.νbar := by linarith [hνDm.2]
  have hR : HasDerivAt (p.bdR P) (p.bdR P δ *
      (((1 - p.νbar) / (1 - a) - p.νbar / a) * (-Q0 * a) +
        (ν - p.νbar) / (1 - ν) * (E / δ))) δ := by
    refine (hRexp.congr_of_eventuallyEq (hev.mono fun x hx' ↦ ?_)).congr_deriv ?_
    · simp only [Real.exp_log (hclosed x hx').1]
    · rw [Real.exp_log hRpos]
      congr 1
      field_simp
      ring
  have hrle : ((1 - p.νbar) / (1 - a) - p.νbar / a) * (-Q0 * a) ≤ 0 := by
    have h1 : p.νbar / a < 1 := by rw [div_lt_one ha0]; exact hνbar
    have h2 : 1 < (1 - p.νbar) / (1 - a) := by rw [one_lt_div h1a]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith [mul_pos hQ0p ha0])
  -- `ω`
  have hW : HasDerivAt (fun x ↦ p.ω (p.νhat x)) (p.ω ν *
      -(p.ρ * ν / ((2 - ν) * (1 - ν)) * (E / δ))) δ := by
    have h := (breadth_deriv_ω (r := p.ρ) hx).comp_of_eq δ hn hνd
    refine HasDerivAt.congr_deriv (f := fun x ↦ p.ω (p.νhat x)) h ?_
    have e : ((2 - ν) / (1 - ν)) ^ p.ρ = p.ω ν := rfl
    rw [e]
    field_simp
  -- `λ_O`
  have hI := p.hasDerivAt_demIncomeZero hδ1
  obtain ⟨hK0, -⟩ := p.demIncomeZero_deriv.2.1 δ hδ1
  obtain ⟨K, hKd⟩ : ∃ K, K = 1 / ((1 - p.α * p.η) * (1 - δ)) *
      (p.α * p.η * δ / (1 - p.α * p.η + p.α * p.η * δ)) := ⟨_, rfl⟩
  rw [← hKd] at hI hK0
  have hO := (breadth_deriv_odds (r := p.ρ) hx hc).comp_of_eq δ hn hνd
  have hlc := (hclosed δ hδ).2.2.1
  rw [← hνd] at hlc
  have hL : HasDerivAt (p.bdl P) (p.bdl P δ * (-K - p.ρ / (1 - ν) * (E / δ))) δ := by
    refine ((hI.mul hO).congr_of_eventuallyEq (hev.mono fun x hx' ↦ ?_)).congr_deriv ?_
    · exact (hclosed x hx').2.2.1
    · rw [hlc]
      simp only [Function.comp, ← hνd]
      generalize (p.ρ / (1 - p.ρ) * (ν / (1 - ν))) ^ p.ρ = O0
      field_simp
      ring
  -- `θ − 1 = U V`
  have hU : HasDerivAt (fun x ↦ (1 - p.α * p.η) * (1 - x) / x)
      (-((1 - p.α * p.η) / δ ^ 2)) δ := by
    have h := ((hasDerivAt_const δ (1 - p.α * p.η)).mul
      ((hasDerivAt_id' δ).const_sub (1 : ℝ))).div (hasDerivAt_id' δ) hδ0.ne'
    refine HasDerivAt.congr_deriv h ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hwD : HasDerivAt p.demWage (p.demWage δ * -(1 / ((1 - p.α * p.η) * (1 - δ)))) δ := by
    have h := hasDerivAt_rpow_logDeriv ((hasDerivAt_id' δ).const_sub (1 : ℝ))
      (r := 1 / (1 - p.α * p.η)) h1δ
    refine HasDerivAt.congr_deriv (f := p.demWage) h ?_
    have e : (1 - δ) ^ (1 / (1 - p.α * p.η)) = p.demWage δ := rfl
    rw [e]
    field_simp
  have hw2 := (breadth_deriv_odds2 (r := 1 - p.ρ) hx hc).comp_of_eq δ hn hνd
  obtain ⟨w, hwd⟩ : ∃ w, w = p.qRatio ν ^ (1 - p.ρ) := ⟨_, rfl⟩
  have hwe : (p.ρ / (1 - p.ρ) * (ν / (2 - ν))) ^ (1 - p.ρ) = w := by rw [hwd]; rfl
  have hw2' : HasDerivAt (fun x ↦ (p.ρ / (1 - p.ρ) * (p.νhat x / (2 - p.νhat x))) ^ (1 - p.ρ))
      (w * (-((2 * (1 - p.ρ) / (2 - ν)) * E) / δ)) δ := by
    refine HasDerivAt.congr_deriv hw2 ?_
    rw [hwe]
    field_simp
  have hwD0 := p.demWage_pos hδ1.2
  have hπ0 := p.π_pos (τ := δ) ⟨hδ0.le, hδ1.2⟩
  -- `w₂ < π ≤ w^D`, from `θ⁻ − 1 > 3.7`
  have hwlt : w < p.demWage δ := by
    have hθ' : 3.7 < (1 - p.qRatio ν ^ (1 - p.ρ)) / (1 - p.πBound ν) - 1 := hθl
    have hπ1' : p.πBound ν < 1 := by
      rw [← hπb]
      obtain ⟨-, hanti, h01, -⟩ := p.π_props
      exact h01 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨hδ0.le, hδ1.2.le⟩ hδ0
    have h1π : 0 < 1 - p.πBound ν := by linarith
    rw [lt_sub_iff_add_lt, lt_div_iff₀ h1π, ← hwd] at hθ'
    rw [← hπb] at hθ' h1π
    nlinarith
  have hne : p.demWage δ - w ≠ 0 := (sub_pos.2 hwlt).ne'
  have hV := (hasDerivAt_const δ (1 : ℝ)).sub (hw2'.div hwD hwD0.ne')
  have hθc := (hclosed δ hδ).2.2.2.1
  rw [← hνd] at hθc
  have hθd : HasDerivAt (fun x ↦ p.bdθ P x - 1) ((p.bdθ P δ - 1) *
      ((-1 - δ / (1 - δ) + w / (p.demWage δ - w) *
        (2 * (1 - p.ρ) / (2 - ν) * E - p.taxRatio δ)) / δ)) δ := by
    refine ((hU.mul hV).congr_of_eventuallyEq (hev.mono fun x hx' ↦ ?_)).congr_deriv ?_
    · exact (hclosed x hx').2.2.2.1
    · rw [hθc, hwe]
      simp only [Pi.sub_apply, Pi.div_apply, ← hνd, hwe]
      exact prop_od_vs_oo_step4_θ_identity (g := 2 * (1 - p.ρ) / (2 - ν)) (E := E)
        (T := p.taxRatio δ) hd.ne' hδ0.ne' h1δ.ne' hwD0.ne' hne rfl rfl rfl
  refine ⟨_, K, hrle, hK0.le, hR, hW, hL, ?_⟩
  rw [← hwd]
  exact hθd

/-- **STEP-58** (auxiliary; RES-41). For `x ∈ (0, δ̂)`: `τ̃ ∈ (0, x]`,
`L(τ̃) = L(x) − ln max(A, 1)`, and if `A > 1` then `τ̃ ∈ (0, x)` with `σ(τ̃) A = 1`. At
`A = 1` the two definitions of `τ̃` agree, which is why one formula covers both cases. -/
theorem bdτ_spec (hPOP : p.POP) {P x : ℝ} (hP : 0 < P) (hx : x ∈ Ioo 0 p.δhat) :
    p.bdτ P x ∈ Ioc 0 x ∧
    p.logS (p.bdτ P x) = p.logS x - Real.log (max (p.bdA P x) 1) ∧
    (1 < p.bdA P x → p.bdτ P x ∈ Ioo 0 x ∧ p.σ x (p.bdτ P x) * p.bdA P x = 1) := by
  obtain ⟨hx1, hxs, -, -, -⟩ := p.boundary_range hPOP hx
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hx
  have hr0 := p.ρ_pos
  have hN : 0 < p.νhat x * P := mul_pos hm.1 hP
  have hNP : p.νhat x * P < P := by nlinarith [hm.2]
  obtain ⟨h1, h2⟩ := p.τtilde_spec hN hNP hx1 hxs.le
  rcases le_or_gt (p.bdA P x) 1 with h | h
  · have ht : p.bdτ P x = x := h1 h
    refine ⟨by rw [ht]; exact ⟨hx1.1, le_rfl⟩, ?_, fun h' ↦ absurd h' (not_lt.2 h)⟩
    rw [ht, max_eq_right h, Real.log_one, sub_zero]
  · obtain ⟨ht, he⟩ := h2 h
    have hA0 : 0 < p.bdA P x := by linarith
    refine ⟨⟨ht.1, ht.2.le⟩, ?_, fun _ ↦ ⟨ht, he⟩⟩
    have ht1 : p.bdτ P x ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx1.2⟩
    have hs := p.log_σ_eq hx1 ht1
    have hσ0 := p.σ_pos hx1 ht1
    have hl : Real.log (p.σ x (p.bdτ P x)) + Real.log (p.bdA P x) = 0 := by
      rw [← Real.log_mul hσ0.ne' hA0.ne']
      have he' : p.σ x (p.bdτ P x) * p.bdA P x = 1 := he
      rw [he', Real.log_one]
    rw [max_eq_left h.le]
    linarith

/-- **STEP-28** (Proposition 5, step `step:prop:od_vs_oo:crossing`, the continuity). Assume (POP).
`τ̃` is continuous along the boundary: `L(τ̃) = L(x) − ln max(A, 1)` and `L` is strictly increasing.
-/
theorem bdτ_continuousAt (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat) :
    ContinuousAt (p.bdτ P) δ := by
  obtain ⟨hδ1, hδs, -, -, -⟩ := p.boundary_range hPOP hδ
  have hev : ∀ᶠ x in 𝓝 δ, x ∈ Ioo 0 p.δhat := Ioo_mem_nhds hδ.1 hδ.2
  obtain ⟨r, K, -, -, hR, -, -, hθ⟩ := p.boundary_hasDerivAt hPOP hP hδ
  have hA : ContinuousAt (p.bdA P) δ := (hR.mul hθ).continuousAt
  have hmax : ContinuousAt (fun x ↦ Real.log (max (p.bdA P x) 1)) δ := by
    refine (hA.max continuousAt_const).log ?_
    have : (1 : ℝ) ≤ max (p.bdA P δ) 1 := le_max_right _ _
    linarith
  have hL : ContinuousAt p.logS δ := (p.hasDerivAt_logS hδ1).continuousAt
  have hspec := fun x (hx : x ∈ Ioo 0 p.δhat) ↦ p.bdτ_spec hPOP hP hx
  have hsub : ∀ x ∈ Ioo 0 p.δhat, p.bdτ P x ∈ Ioo 0 p.τs := fun x hx ↦
    ⟨(hspec x hx).1.1, (hspec x hx).1.2.trans_lt (p.boundary_range hPOP hx).2.1⟩
  refine tendsto_of_strictMonoOn_comp ordConnected_Ioo p.logS_strictMonoOn (hsub δ hδ)
    (hev.mono hsub) ?_
  rw [(hspec δ hδ).2.1]
  exact (hL.sub hmax).tendsto.congr' (hev.mono fun x hx ↦ (hspec x hx).2.1.symm)

/-- **STEP-58** (Proposition 5, step `step:prop:od_vs_oo:derivative`). Assume (POP). If
`A = R(θ−1) > 1` at `δ ∈ (0, δ̂)`, then `τ̃` is differentiable along the boundary near `δ`:
`L(τ̃(x)) + (ln A(x) − L(x)) = 0` is a separable equation (ML-09), with
`τ̃' = L'(τ̃)⁻¹ · −(A'/A − L'(δ))`. -/
theorem bdτ_hasDerivAt (hPOP : p.POP) {P δ A' : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat)
    (hA1 : 1 < p.bdA P δ) (hA' : HasDerivAt (p.bdA P) A' δ) :
    HasDerivAt (p.bdτ P) ((1 / p.bdτ P δ - p.strengthBracket (p.bdτ P δ))⁻¹ *
      -(A' / p.bdA P δ - (1 / δ - p.strengthBracket δ))) δ := by
  obtain ⟨hδ1, hδs, -, -, -⟩ := p.boundary_range hPOP hδ
  obtain ⟨hτs, -⟩ := p.τs_spec
  have hev : ∀ᶠ x in 𝓝 δ, x ∈ Ioo 0 p.δhat := Ioo_mem_nhds hδ.1 hδ.2
  have hevA : ∀ᶠ x in 𝓝 δ, 1 < p.bdA P x := hA'.continuousAt.tendsto.eventually (lt_mem_nhds hA1)
  have hspec := fun x (hx : x ∈ Ioo 0 p.δhat) ↦ p.bdτ_spec hPOP hP hx
  have hsub : ∀ x ∈ Ioo 0 p.δhat, p.bdτ P x ∈ Ioo 0 p.τs := fun x hx ↦
    ⟨(hspec x hx).1.1, (hspec x hx).1.2.trans_lt (p.boundary_range hPOP hx).2.1⟩
  have hτ := hsub δ hδ
  have hτ1 : p.bdτ P δ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hτs.2⟩
  have hA0 : p.bdA P δ ≠ 0 := by linarith
  have hH := (hA'.log hA0).sub (p.hasDerivAt_logS hδ1)
  -- `g ≠ 0`, as `ε_σ > 0` on `(0, τ^s)`
  have hg : 1 / p.bdτ P δ - p.strengthBracket (p.bdτ P δ) ≠ 0 := by
    have hpos := p.εσ_props.2.1 _ hτ
    have e : (1 / p.bdτ P δ - p.strengthBracket (p.bdτ P δ)) * p.bdτ P δ = p.εσ (p.bdτ P δ) := by
      rw [εσ, scaledBracket]
      have := hτ.1
      field_simp
    intro h0
    rw [h0, zero_mul] at e
    linarith
  obtain ⟨t, -, -, hte, htd⟩ := exists_implicit_sep hτ p.logS_strictMonoOn p.logS_continuousOn
    (p.hasDerivAt_logS hτ1) hg hH
  refine htd.congr_of_eventuallyEq ?_
  -- both solve the same equation in the same interval
  have hval : p.logS (p.bdτ P δ) + (Real.log (p.bdA P δ) - p.logS δ) = 0 := by
    have := (hspec δ hδ).2.1
    rw [max_eq_left hA1.le] at this
    linarith
  filter_upwards [hev, hevA, hte] with x hx hxA hxt
  obtain ⟨ht1, ht2⟩ := hxt
  have hs := (hspec x hx).2.1
  rw [max_eq_left hxA.le] at hs
  refine p.logS_strictMonoOn.injOn (hsub x hx) ht1 ?_
  simp only [Pi.sub_apply] at ht2
  linarith

/-- **STEP-61** (Proposition 5, step `step:prop:od_vs_oo:factor`, the decisive tax). For
`τ_t ∈ (0, δ)`, `A ≥ 1`, `𝒯(τ_t) ≤ 𝒯(δ)/A` and `𝒯(δ) ≤ 𝒯⁺`: `ε_π(τ_t) ≤ (1 + 𝒯⁺/(2ρ)) ε_π(δ)/A`,
from `ε_π = 𝒯 r(𝒯)` (RES-30) and `prop_od_vs_oo_factor_ratio`. -/
theorem επ_decisive {δ τt A Tb : ℝ} (hδ : δ ∈ Ioo 0 1) (hτt : τt ∈ Ioo 0 δ) (hA : 1 ≤ A)
    (hTt : p.taxRatio τt ≤ p.taxRatio δ / A) (hTb : p.taxRatio δ ≤ Tb) :
    p.επ τt ≤ (1 + Tb / (2 * p.ρ)) * p.επ δ / A := by
  have hτ1 : τt ∈ Ioo (0 : ℝ) 1 := ⟨hτt.1, hτt.2.trans hδ.2⟩
  obtain ⟨-, -, -, e1, -, -, -, -⟩ := p.elasticities_eq hτ1
  obtain ⟨-, -, -, e2, -, -, -, -⟩ := p.elasticities_eq hδ
  have hd := p.one_sub_αη_pos
  have hr0 := p.ρ_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hA0 : 0 < A := by linarith
  have h1τ : 0 < 1 - τt := sub_pos.2 hτ1.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hδ0 := hδ.1
  have hτ0 := hτt.1
  have hT'0 : 0 ≤ p.taxRatio τt := by rw [taxRatio]; positivity
  have hT0 : 0 ≤ p.taxRatio δ := by rw [taxRatio]; positivity
  rw [e1, e2]
  obtain ⟨T', hT'⟩ : ∃ T', T' = p.taxRatio τt := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = p.taxRatio δ := ⟨_, rfl⟩
  rw [← hT'] at hT'0 hTt ⊢
  rw [← hT] at hT0 hTt hTb ⊢
  have hTA : T / A ≤ T := div_le_self hT0 hA
  have hratio := prop_od_vs_oo_factor_ratio (ρ := p.ρ) (γ := p.γ) (a := 1 - p.α * p.η)
    (T' := T') (T := T) hr0 ⟨p.γ_pos.le, p.γ_lt_one.le⟩ hd.le hT'0 (hTt.trans hTA)
  have er : ∀ X : ℝ, 0 ≤ X → X + p.ρ * ((1 - p.γ) * X * (1 + (1 - p.α * p.η) * X) /
      (p.ρ + (1 - p.γ) * X)) =
      X * (1 + p.ρ * (1 - p.γ) * (1 + (1 - p.α * p.η) * X) / (p.ρ + (1 - p.γ) * X)) := by
    intro X hX
    have : 0 < p.ρ + (1 - p.γ) * X := by positivity
    field_simp
  rw [er T' hT'0, er T hT0]
  obtain ⟨r', hr'⟩ : ∃ r', r' = 1 + p.ρ * (1 - p.γ) * (1 + (1 - p.α * p.η) * T') /
      (p.ρ + (1 - p.γ) * T') := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = 1 + p.ρ * (1 - p.γ) * (1 + (1 - p.α * p.η) * T) /
      (p.ρ + (1 - p.γ) * T) := ⟨_, rfl⟩
  rw [← hr', ← hr2] at hratio ⊢
  have hr20 : 0 ≤ r2 := by rw [hr2]; positivity
  have hr'0 : 0 ≤ r' := by rw [hr']; positivity
  have hC : (1 + T / (2 * p.ρ)) ≤ 1 + Tb / (2 * p.ρ) := by
    have := div_le_div_of_nonneg_right hTb (by positivity : (0 : ℝ) ≤ 2 * p.ρ)
    linarith
  calc T' * r' ≤ (T / A) * ((1 + T / (2 * p.ρ)) * r2) :=
        mul_le_mul hTt hratio hr'0 (by positivity)
    _ ≤ (T / A) * ((1 + Tb / (2 * p.ρ)) * r2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hC hr20
    _ = _ := by field_simp

set_option maxHeartbeats 800000 in
-- a long assembly of the derivatives along the boundary
/-- **STEP-58** (Proposition 5, step `step:prop:od_vs_oo:derivative`; equation (B.29),
`eq:cross_derivative`). Assume (POP), let `P > 0`, and let `F = M_O(τ̃)` vanish at `δ ∈ (0, δ̂)`.
Then `R(θ−1) > 1` near `δ` (STEP-27), so `τ̃ < δ` solves `σ(τ̃)R(θ−1) = 1`, and along the boundary
`ν̂` has `−δ ν̂'/ν̂ = ε_ν`, and `R`, `θ − 1`, `ω` and `λ_O` have the logarithmic derivatives
`DR/δ`, `Dθ/δ`, `Dω/δ` and `Dλ/δ` with `DR = δr + (ν−ν^s)/(1−ν) ε_ν` (`r ≤ 0`: `R` falls in `δ` at a
fixed elite share), `Dθ = −1 − δ/(1−δ) + (w₂/(w^D−w₂))(2(1−ρ)/(2−ν) ε_ν − 𝒯)`,
`Dω = −ρν/((2−ν)(1−ν)) ε_ν` and `Dλ = −δK − ρ/(1−ν) ε_ν` (`K ≥ 0`). `F` is differentiable at `δ`,
and `δF' = −Φ(ε_σ(δ) − Dθ) − (π(τ̃) − λ_O − Φ)DR − RωDω − λ_O Dλ` with
`Φ = (1+R)π(τ̃)ε_π(τ̃)/ε_σ(τ̃)`. -/
theorem boundary_deriv_eq (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat)
    (h0 : p.boundarySlack P δ = 0) :
    ∃ r K DR Dθ Dω Dl : ℝ, r ≤ 0 ∧ 0 ≤ K ∧
      DR = δ * r + (p.νhat δ - p.νbar) / (1 - p.νhat δ) * p.εν δ ∧
      Dθ = -1 - δ / (1 - δ) + p.qRatio (p.νhat δ) ^ (1 - p.ρ) /
          (p.demWage δ - p.qRatio (p.νhat δ) ^ (1 - p.ρ)) *
            (2 * (1 - p.ρ) / (2 - p.νhat δ) * p.εν δ - p.taxRatio δ) ∧
      Dω = -(p.ρ * p.νhat δ / ((2 - p.νhat δ) * (1 - p.νhat δ)) * p.εν δ) ∧
      Dl = -(δ * K) - p.ρ / (1 - p.νhat δ) * p.εν δ ∧
      HasDerivAt p.νhat (-(p.εν δ * p.νhat δ / δ)) δ ∧
      HasDerivAt (p.bdR P) (p.bdR P δ * (DR / δ)) δ ∧
      HasDerivAt (fun x ↦ p.bdθ P x - 1) ((p.bdθ P δ - 1) * (Dθ / δ)) δ ∧
      HasDerivAt (fun x ↦ p.ω (p.νhat x)) (p.ω (p.νhat δ) * (Dω / δ)) δ ∧
      HasDerivAt (p.bdl P) (p.bdl P δ * (Dl / δ)) δ ∧
      HasDerivAt (p.boundarySlack P)
        ((-((1 + p.bdR P δ) * p.π (p.bdτ P δ) * p.επ (p.bdτ P δ) / p.εσ (p.bdτ P δ)) *
            (p.εσ δ - Dθ) -
          (p.π (p.bdτ P δ) - p.bdl P δ -
            (1 + p.bdR P δ) * p.π (p.bdτ P δ) * p.επ (p.bdτ P δ) / p.εσ (p.bdτ P δ)) * DR -
          p.bdR P δ * p.ω (p.νhat δ) * Dω - p.bdl P δ * Dl) / δ) δ := by
  obtain ⟨hδ1, hδs, -, -, -⟩ := p.boundary_range hPOP hδ
  obtain ⟨part1, -⟩ := p.prop_od_vs_oo_step3 hPOP hP hδ
  obtain ⟨hR0, -, -, -, hFc⟩ := p.boundary_closed hPOP hP hδ
  obtain ⟨r, K, hr, hK, hR, hW, hl, hθ⟩ := p.boundary_hasDerivAt hPOP hP hδ
  obtain ⟨-, hAge, hsb1, -⟩ := part1 h0.le
  have hA1 : 1 < p.bdA P δ := lt_of_lt_of_le hsb1 hAge
  obtain ⟨-, -, hspec⟩ := p.bdτ_spec hPOP hP hδ
  obtain ⟨hτo, -⟩ := hspec hA1
  have hev : ∀ᶠ x in 𝓝 δ, x ∈ Ioo 0 p.δhat := Ioo_mem_nhds hδ.1 hδ.2
  have hclosed := fun x (hx : x ∈ Ioo 0 p.δhat) ↦ p.boundary_closed hPOP hP hx
  have hAe : p.bdA P δ = p.bdR P δ * (p.bdθ P δ - 1) := rfl
  -- scalars
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = p.νhat δ := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = p.εν δ := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = p.bdR P δ := ⟨_, rfl⟩
  obtain ⟨th, hthd⟩ : ∃ th, th = p.bdθ P δ := ⟨_, rfl⟩
  obtain ⟨l, hld⟩ : ∃ l, l = p.bdl P δ := ⟨_, rfl⟩
  obtain ⟨τt, hτd⟩ : ∃ τt, τt = p.bdτ P δ := ⟨_, rfl⟩
  rw [← hνd, ← hEd, ← hRd] at hR
  rw [← hνd, ← hEd] at hW
  rw [← hνd, ← hEd, ← hld] at hl
  rw [← hνd, ← hEd, ← hthd] at hθ
  rw [← hRd] at hR0 hAe hFc
  rw [← hthd] at hAe
  rw [← hld] at hFc
  rw [← hτd] at hτo hFc
  obtain ⟨w, hwd⟩ : ∃ w, w = p.qRatio ν ^ (1 - p.ρ) := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g, g = 2 * (1 - p.ρ) / (2 - ν) := ⟨_, rfl⟩
  obtain ⟨DR, hDR⟩ : ∃ DR, DR = δ * r + (ν - p.νbar) / (1 - ν) * E := ⟨_, rfl⟩
  obtain ⟨Dθ, hDθ⟩ : ∃ Dθ, Dθ = -1 - δ / (1 - δ) + w / (p.demWage δ - w) *
      (g * E - p.taxRatio δ) := ⟨_, rfl⟩
  obtain ⟨Dω, hDω⟩ : ∃ Dω, Dω = -(p.ρ * ν / ((2 - ν) * (1 - ν)) * E) := ⟨_, rfl⟩
  obtain ⟨Dl, hDl⟩ : ∃ Dl, Dl = -(δ * K) - p.ρ / (1 - ν) * E := ⟨_, rfl⟩
  rw [← hwd, ← hgd, ← hDθ] at hθ
  have hFz : (1 + R) * p.π τt - R * p.ω ν - l = 0 := by rw [← hνd] at hFc; linarith
  have hzero : R * (p.ω ν - p.π τt) = p.π τt - l := by linear_combination -hFz
  have hδ0 := hδ1.1
  have hτ1 : τt ∈ Ioo (0 : ℝ) 1 := ⟨hτo.1, hτo.2.trans hδ1.2⟩
  have hτ0' : τt ∈ Ico (0 : ℝ) 1 := ⟨hτ1.1.le, hτ1.2⟩
  have hes0 : 0 < p.εσ τt := p.εσ_props.2.1 τt ⟨hτo.1, by linarith [hτo.2, hδs]⟩
  rw [hAe] at hA1
  have hth1 : 0 < th - 1 := by
    by_contra! hc
    have := mul_nonpos_of_nonneg_of_nonpos hR0.le hc
    linarith
  -- the derivatives in logarithmic form
  have hR2 : HasDerivAt (p.bdR P) (R * (DR / δ)) δ := by
    refine hR.congr_deriv ?_
    rw [hDR]
    field_simp
  have hW2 : HasDerivAt (fun x ↦ p.ω (p.νhat x)) (p.ω ν * (Dω / δ)) δ := by
    refine hW.congr_deriv ?_
    rw [hDω]
    field_simp
  have hl2 : HasDerivAt (p.bdl P) (l * (Dl / δ)) δ := by
    refine hl.congr_deriv ?_
    rw [hDl]
    field_simp
  have hA' : HasDerivAt (p.bdA P) (R * (DR / δ) * (th - 1) + R * ((th - 1) * (Dθ / δ))) δ := by
    have h := hR2.mul hθ
    rw [← hthd, ← hRd] at h
    exact h
  have hA2 : p.bdA P δ = R * (th - 1) := hAe
  have hτ' := p.bdτ_hasDerivAt hPOP hP hδ (by rw [hA2]; exact hA1) hA'
  rw [← hτd, hA2] at hτ'
  have hgs : 1 / τt - p.strengthBracket τt = p.εσ τt / τt := by
    have := hτ1.1
    rw [εσ, scaledBracket]
    field_simp
  have hgδ : 1 / δ - p.strengthBracket δ = p.εσ δ / δ := by
    rw [εσ, scaledBracket]
    field_simp
  have hAq : (R * (DR / δ) * (th - 1) + R * ((th - 1) * (Dθ / δ))) / (R * (th - 1)) =
      (DR + Dθ) / δ := by
    field_simp
  rw [hgs, hgδ, hAq] at hτ'
  have hτ2 : HasDerivAt (p.bdτ P) ((p.εσ τt / τt)⁻¹ * -((DR + Dθ - p.εσ δ) / δ)) δ := by
    refine hτ'.congr_deriv ?_
    congr 2
    ring
  have hnl : p.negLogDerivπ τt = p.επ τt / τt := by
    have := hτ1.1
    rw [επ]
    field_simp
  have hπc : HasDerivAt (fun x ↦ p.π (p.bdτ P x))
      (-(p.επ τt / τt) * p.π τt * ((p.εσ τt / τt)⁻¹ * -((DR + Dθ - p.εσ δ) / δ))) δ := by
    have h := p.hasDerivAt_π hτ0'
    rw [hnl, hτd] at h
    rw [hτd]
    exact h.comp δ (hτd ▸ hτ2)
  have hF := (((hR2.const_add 1).mul hπc).sub (hR2.mul hW2)).sub hl2
  have hFd : HasDerivAt (p.boundarySlack P) (R * (DR / δ) * p.π τt +
      (1 + R) * (-(p.επ τt / τt) * p.π τt * ((p.εσ τt / τt)⁻¹ * -((DR + Dθ - p.εσ δ) / δ))) -
      (R * (DR / δ) * p.ω ν + R * (p.ω ν * (Dω / δ))) - l * (Dl / δ)) δ := by
    refine (hF.congr_of_eventuallyEq (hev.mono fun x hx' ↦ ?_)).congr_deriv ?_
    · exact (hclosed x hx').2.2.2.2
    · simp only [← hRd, ← hτd, ← hνd]
  have hfin := hFd.congr_deriv
    (prop_od_vs_oo_step4_identity (Dθ := Dθ) hτ1.1.ne' hes0.ne' hzero)
  refine ⟨r, K, DR, Dθ, Dω, Dl, hr, hK, ?_, ?_, ?_, ?_, p.hasDerivAt_νhat_ε hPOP hδ, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hDR, hνd, hEd]
  · rw [hDθ, hwd, hgd, hνd, hEd]
  · rw [hDω, hνd, hEd]
  · rw [hDl, hνd, hEd]
  · rw [← hRd]
    exact hR2
  · rw [← hthd]
    exact hθ
  · rw [← hνd]
    exact hW2
  · rw [← hld]
    exact hl2
  · rw [← hRd, ← hτd, ← hνd, ← hld]
    exact hfin

/-- **STEP-61** (Proposition 5, step `step:prop:od_vs_oo:factor`). Assume (POP) and let `P > 0`.
At a zero of `F = M_O(τ̃)` in `(0, δ̂)`, the factor `Φ = (1+R)π(τ̃)ε_π(τ̃)/ε_σ(τ̃)` of the first two
terms of (B.29), `eq:cross_derivative`, satisfies `0 ≤ Φ ≤ (1 + 𝒯⁺/(2ρ))(1+R⁻)σ⁺πε_π(δ)/ε_σ⁻`,
and this bound is below `π(τ̃) − λ_O`. -/
theorem prop_od_vs_oo_factor (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat)
    (h0 : p.boundarySlack P δ = 0) :
    0 ≤ (1 + p.bdR P δ) * p.π (p.bdτ P δ) * p.επ (p.bdτ P δ) / p.εσ (p.bdτ P δ) ∧
    (1 + p.bdR P δ) * p.π (p.bdτ P δ) * p.επ (p.bdτ P δ) / p.εσ (p.bdτ P δ) ≤
      (1 + p.TBar (p.νhat δ) / (2 * p.ρ)) * (1 + p.RLow (p.νhat δ)) * p.σBar (p.νhat δ) *
        p.π δ * p.επ δ / p.εσLow (p.νhat δ) ∧
    (1 + p.TBar (p.νhat δ) / (2 * p.ρ)) * (1 + p.RLow (p.νhat δ)) * p.σBar (p.νhat δ) *
        p.π δ * p.επ δ / p.εσLow (p.νhat δ) < p.π (p.bdτ P δ) - p.bdl P δ := by
  obtain ⟨hδ1, -, -, -, hπ1⟩ := p.boundary_range hPOP hδ
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hδ
  obtain ⟨-, -, e3, e3le, -, -, hπb, -, -, -, -, -, -, -, hTle, hθlow, hT, hω741, hRl, hθl, -, -,
    hεb⟩ := p.prop_od_vs_oo_step2 hPOP hP hδ
  obtain ⟨part1, -⟩ := p.prop_od_vs_oo_step3 hPOP hP hδ
  obtain ⟨hR0, -, -, -, hFc⟩ := p.boundary_closed hPOP hP hδ
  obtain ⟨-, hAge, hsb1, -⟩ := part1 h0.le
  have hA1 : 1 < p.bdA P δ := lt_of_lt_of_le hsb1 hAge
  have hAge' : 1 / p.σBar (p.νhat δ) ≤ p.bdR P δ * (p.bdθ P δ - 1) := hAge
  obtain ⟨-, -, hspec⟩ := p.bdτ_spec hPOP hP hδ
  obtain ⟨hτo, hσA⟩ := hspec hA1
  have hθlow' : p.θLow (p.νhat δ) ≤ p.bdθ P δ := hθlow
  have e3' : p.bdl P δ = p.demIncomeZero δ *
      (p.qRatio (p.νhat δ) ^ p.ρ * p.ω (p.νhat δ)) := e3
  have e3le' : p.bdl P δ ≤ p.qRatio (p.νhat δ) ^ p.ρ * p.ω (p.νhat δ) := e3le
  have hAe : p.bdA P δ = p.bdR P δ * (p.bdθ P δ - 1) := rfl
  -- scalars
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = p.νhat δ := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = p.bdR P δ := ⟨_, rfl⟩
  obtain ⟨th, hthd⟩ : ∃ th, th = p.bdθ P δ := ⟨_, rfl⟩
  obtain ⟨l, hld⟩ : ∃ l, l = p.bdl P δ := ⟨_, rfl⟩
  obtain ⟨τt, hτd⟩ : ∃ τt, τt = p.bdτ P δ := ⟨_, rfl⟩
  rw [← hνd] at hm hπb hT hω741 hRl hθl hεb hθlow' e3' e3le' hAge' hsb1 ⊢
  rw [← hRd] at hR0 hAe hFc hAge' ⊢
  rw [← hthd] at hθlow' hAe hAge'
  rw [← hld] at e3' e3le' hFc ⊢
  rw [← hτd] at hτo hσA hFc ⊢
  have hFz : (1 + R) * p.π τt - R * p.ω ν - l = 0 := by rw [← hνd] at hFc; linarith
  have hr0 := p.ρ_pos
  have hPOP' : (4 : ℝ) / 5 ≤ p.ρ := hPOP
  have hρI : p.ρ ∈ Ico (4 / 5 : ℝ) 1 := ⟨hPOP', p.ρ_lt_one⟩
  have hνI : ν ∈ Ioc 0 (1 - p.ρ) := ⟨hm.1, hm.2.le⟩
  have hδ0 := hδ1.1
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1.2
  have hd := p.one_sub_αη_pos
  have hδ0' : δ ∈ Ico (0 : ℝ) 1 := ⟨hδ0.le, hδ1.2⟩
  have hπ0 : 0 < p.π δ := p.π_pos hδ0'
  have hπb1 : p.πBound ν < 1 := hπb ▸ hπ1
  obtain ⟨hq, -, hπe, -, -, hq3⟩ := p.prop_od_vs_oo_step6_setup hPOP hνI hπb1
  have hτ1 : τt ∈ Ioo (0 : ℝ) 1 := ⟨hτo.1, hτo.2.trans hδ1.2⟩
  have hτ0' : τt ∈ Ico (0 : ℝ) 1 := ⟨hτ1.1.le, hτ1.2⟩
  have hτI : τt ∈ Icc (0 : ℝ) 1 := ⟨hτ1.1.le, hτ1.2.le⟩
  have hπt : p.π δ ≤ p.π τt :=
    p.π_props.2.1.antitoneOn hτI ⟨hδ0.le, hδ1.2.le⟩ hτo.2.le
  have hπt1 : p.π τt ≤ 1 := p.π_le_one hτI
  have hW1 : 1 < p.ω ν := by linarith
  have hzero : R * (p.ω ν - p.π τt) = p.π τt - l := by linear_combination -hFz
  have hA0 : 0 < R * (th - 1) := mul_pos hR0 (by linarith)
  rw [hAe] at hA1 hσA
  have hl0 : 0 ≤ l := by
    rw [e3']
    have := p.demIncomeZero_pos hδ0'
    positivity
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = p.qRatio ν ^ p.ρ := ⟨_, rfl⟩
  rw [← hQd] at e3le'
  have hqbd : p.qRatio ν ∈ Ioo (0 : ℝ) (3 / 20) := ⟨hq, hq3⟩
  have h39 := prop_od_vs_oo_factor_q hqbd hρI
  rw [← hQd] at h39
  have hπe' : p.π δ = p.ω ν * (1 + p.qRatio ν) / 2 := by rw [hπb]; exact hπe
  have hXle : Q * p.ω ν ≤ 0.39 * p.π δ := by
    have e : Q * p.ω ν = 2 * Q / (1 + p.qRatio ν) * p.π δ := by
      rw [hπe']
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h39.le hπ0.le
  have hTb0 : 0 ≤ p.TBar ν := by
    rw [TBar, ← hπb]
    exact div_nonneg (by linarith) hπ0.le
  have hTb : p.taxRatio δ ≤ p.TBar ν := by rw [TBar, ← hπb]; exact hTle
  obtain ⟨-, -, -, -, -, -, hTε, hε2⟩ := p.elasticities_eq hδ1
  have hT0 : 0 < p.taxRatio δ := by rw [taxRatio]; positivity
  have hε0 : 0 < p.επ δ := by linarith
  have hsb0 : 0 < p.σBar ν := one_div_pos.1 (by linarith)
  have hinvA : 1 / (R * (th - 1)) ≤ p.σBar ν := (one_div_le hA0 hsb0).2 hAge'
  -- the decisive tax: `ε_π(τ̃)` and `ε_σ(τ̃)`
  obtain ⟨hTsm, -, -⟩ := p.decisive_small hδ1 hτo hA0 hσA (le_refl (p.taxRatio δ))
    ⟨hτo.1, le_rfl⟩
  obtain ⟨-, hεtb, hest⟩ := p.decisive_small hδ1 hτo hA0 hσA hTb ⟨hτo.1, le_rfl⟩
  have hεdec := p.επ_decisive hδ1 hτo hA1.le hTsm hTb
  obtain ⟨-, -, -, -, -, -, hTεt, -⟩ := p.elasticities_eq hτ1
  have hTt0 : 0 < p.taxRatio τt := by
    have := hτo.1
    have : 0 < 1 - τt := sub_pos.2 hτ1.2
    rw [taxRatio]
    positivity
  have hεt0 : 0 ≤ p.επ τt := by linarith
  have hεl0 : 0 < p.εσLow ν := by linarith
  have hes : p.εσLow ν ≤ p.εσ τt := by
    have h1 : 2 * (p.TBar ν / (R * (th - 1))) ≤ 2 * p.TBar ν * p.σBar ν := by
      have := mul_le_mul_of_nonneg_left hinvA hTb0
      rw [mul_one_div] at this
      linarith
    have h2 : p.επ τt / p.ρ ≤ 2 * p.TBar ν * p.σBar ν / p.ρ :=
      div_le_div_of_nonneg_right (by linarith) hr0.le
    rw [εσLow]
    linarith
  have hes0 : 0 < p.εσ τt := by linarith
  obtain ⟨Φ, hΦd⟩ : ∃ Φ, Φ = (1 + R) * p.π τt * p.επ τt / p.εσ τt := ⟨_, rfl⟩
  rw [← hΦd]
  have hΦ0 : 0 ≤ Φ := by
    rw [hΦd]
    have := p.π_pos hτ0'
    positivity
  -- the rest of the factor, at the zero
  have hRLe : p.RLow ν = (p.π δ - Q * p.ω ν) / (p.ω ν - p.π δ) := by
    rw [RLow, ← hπb, ← hQd]
  have hXπ : Q * p.ω ν < p.π δ := by linarith
  have hΦle := prop_od_vs_oo_factor_le (ρ := p.ρ) (π := p.π δ) (πt := p.π τt) (W := p.ω ν)
    (R := R) (l := l) (X := Q * p.ω ν) (θ := th) (θl := p.θLow ν) (Tb := p.TBar ν)
    (ε := p.επ δ) (εt := p.επ τt) (es := p.εσ τt) (εl := p.εσLow ν) hr0 hπ0 hπt hl0 e3le' hXπ
    (by linarith) hR0 hzero (by linarith) (by linarith) hTb0 hε0.le hεt0 hεl0 hes hεdec
  rw [← hRLe, ← hΦd] at hΦle
  have hΦ23 := prop_od_vs_oo_factor_bound (ρ := p.ρ) (T := p.TBar ν) (R := p.RLow ν)
    (θ := p.θLow ν) (ε := p.εσLow ν) (e := p.επ δ) hPOP' hTb0 hT hRl hθl hεb hε0.le
    (by linarith)
  obtain ⟨B, hBd⟩ : ∃ B, B = (1 + p.TBar ν / (2 * p.ρ)) * (1 + p.RLow ν) * p.σBar ν *
      p.π δ * p.επ δ / p.εσLow ν := ⟨_, rfl⟩
  rw [← hBd]
  have e1 : (1 + p.TBar ν / (2 * p.ρ)) * (1 + p.RLow ν) * (1 / (p.RLow ν * (p.θLow ν - 1))) *
      (p.π δ * p.επ δ / p.εσLow ν) = B := by
    rw [hBd, σBar]
    ring
  rw [e1] at hΦle
  have hBπ : B < 0.23 * p.π δ := by
    have e2 : B = (1 + p.TBar ν / (2 * p.ρ)) * (1 + p.RLow ν) *
        (1 / (p.RLow ν * (p.θLow ν - 1))) * p.επ δ / p.εσLow ν * p.π δ := by
      rw [hBd, σBar]
      ring
    rw [e2]
    exact mul_lt_mul_of_pos_right hΦ23 hπ0
  exact ⟨hΦ0, hΦle, by linarith⟩

/-- **STEP-62** (Proposition 5, step `step:prop:od_vs_oo:willing`). Assume (POP) and let `P > 0`.
Along the boundary, at every `δ ∈ (0, δ̂)`, `θ − 1` is differentiable in `δ`, and its derivative
`d` satisfies `ε_σ(δ) − δ d/(θ−1) ≤ 2 + 𝒯⁺`: by the partial derivatives of STEP-58,
`−δ d/(θ−1) = 1 + δ/(1−δ) + (𝒯 − 2(1−ρ)ε_ν/(2−ν)) w₂/(w^D − w₂)` with `w₂ = w(0,N;2P)`, and the
coefficient of the last fraction is not positive (`prop_od_vs_oo_willing_q`). -/
theorem prop_od_vs_oo_willing (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat) :
    (∃ d, HasDerivAt (fun x ↦ p.bdθ P x - 1) d δ) ∧
    ∀ d, HasDerivAt (fun x ↦ p.bdθ P x - 1) d δ →
      p.εσ δ - δ * d / (p.bdθ P δ - 1) ≤ 2 + p.TBar (p.νhat δ) := by
  obtain ⟨hδ1, -, -, -, hπ1⟩ := p.boundary_range hPOP hδ
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hδ
  obtain ⟨-, -, -, -, -, -, hπb, -, -, -, -, -, -, hπD, hTle, hθlow, -, hω741, -, hθl, -, -, -⟩ :=
    p.prop_od_vs_oo_step2 hPOP hP hδ
  obtain ⟨_, _, -, -, -, -, -, hθ⟩ := p.boundary_hasDerivAt hPOP hP hδ
  refine ⟨⟨_, hθ⟩, fun d hd ↦ ?_⟩
  have hθlow' : p.θLow (p.νhat δ) ≤ p.bdθ P δ := hθlow
  have hθ1 : 0 < p.bdθ P δ - 1 := by linarith
  have hδ0 := hδ1.1
  have key : ∀ a X : ℝ, a ≠ 0 → δ * (a * (X / δ)) / a = X := fun a X ha ↦ by field_simp
  rw [hd.unique hθ, key _ _ hθ1.ne']
  have hEe : p.εν δ = (1 - p.νhat δ) * (2 * p.π δ * p.επ δ /
      (p.lam (p.νhat δ) * p.βB (p.νhat δ))) := rfl
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = p.νhat δ := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = p.εν δ := ⟨_, rfl⟩
  rw [← hνd] at hm hπb hθl hω741 hEe ⊢
  rw [← hEd] at hEe ⊢
  have hr0 := p.ρ_pos
  have hr1' := p.ρ_lt_one
  have hW0 : 0 < p.ω ν := by linarith
  have hx : ν ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, by linarith [hm.2]⟩
  have hν0 := hx.1
  have hνI : ν ∈ Ioc 0 (1 - p.ρ) := ⟨hm.1, hm.2.le⟩
  have h1ν : 0 < 1 - ν := sub_pos.2 hx.2
  have h2ν : 0 < 2 - ν := by linarith [hx.2]
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1.2
  have hd := p.one_sub_αη_pos
  have hδ0' : δ ∈ Ico (0 : ℝ) 1 := ⟨hδ0.le, hδ1.2⟩
  have hπ0 : 0 < p.π δ := p.π_pos hδ0'
  have hπb1 : p.πBound ν < 1 := hπb ▸ hπ1
  obtain ⟨hq, hlamq, hπe, -, -, -⟩ := p.prop_od_vs_oo_step6_setup hPOP hνI hπb1
  have hπe' : p.π δ = p.ω ν * (1 + p.qRatio ν) / 2 := by rw [hπb]; exact hπe
  obtain ⟨-, -, -, -, -, -, hTε, -⟩ := p.elasticities_eq hδ1
  have hT0 : 0 < p.taxRatio δ := by rw [taxRatio]; positivity
  have hε0 : 0 < p.επ δ := by linarith
  -- the coefficient `2(1−ρ)ε_ν/(2−ν) − 𝒯` is not negative
  obtain ⟨g, hgd⟩ : ∃ g, g = 2 * (1 - p.ρ) / (2 - ν) := ⟨_, rfl⟩
  have hβ0 := (p.sum_deriv_pos hx).1
  have hl' := (p.ω_lam_props.2.2.2.2.2 ν hx).2
  have hwill := p.prop_od_vs_oo_willing_q hPOP hνI hπb1
  have hr1 : 0 < 1 - p.ρ := by linarith
  obtain ⟨G, hGd⟩ : ∃ G, G = 2 * (1 - ν) / (2 - ν) := ⟨_, rfl⟩
  rw [← hGd] at hwill
  have hG0 : 0 < G := by rw [hGd]; positivity
  have hkey : p.qRatio ν * p.βB ν < G * ((1 - p.ρ) * (1 + p.qRatio ν)) := by
    have hb : 0 < (1 - p.ρ) * (1 + p.qRatio ν) := by positivity
    have h := mul_lt_mul_of_pos_right hwill hb
    have e : G * (1 - p.qRatio ν / ((1 - p.ρ) * (1 + p.qRatio ν))) *
        ((1 - p.ρ) * (1 + p.qRatio ν)) = G * ((1 - p.ρ) * (1 + p.qRatio ν)) -
          G * p.qRatio ν := by
      field_simp
    rw [e] at h
    have e2 : p.βB ν = (1 - p.ρ) * (1 + p.qRatio ν) + G := by rw [βB, hGd]
    rw [e2]
    linarith
  have hgE : p.taxRatio δ ≤ g * E := by
    have e : g * E = G * ((1 - p.ρ) * (1 + p.qRatio ν)) / (p.qRatio ν * p.βB ν) * p.επ δ := by
      rw [hgd, hEe, hGd, hlamq, hπe']
      field_simp
    rw [e]
    have h1 : 1 ≤ G * ((1 - p.ρ) * (1 + p.qRatio ν)) / (p.qRatio ν * p.βB ν) := by
      rw [one_le_div (by positivity)]
      exact hkey.le
    exact hTε.trans (le_mul_of_one_le_left hε0.le h1)
  -- `w₂ < w^D`
  obtain ⟨w, hwd⟩ : ∃ w, w = p.qRatio ν ^ (1 - p.ρ) := ⟨_, rfl⟩
  rw [← hwd, ← hgd]
  have hwlt : w < p.demWage δ := by
    have hθ' : 3.7 < (1 - p.qRatio ν ^ (1 - p.ρ)) / (1 - p.πBound ν) - 1 := hθl
    have h1π : 0 < 1 - p.πBound ν := by linarith
    rw [lt_sub_iff_add_lt, lt_div_iff₀ h1π, ← hwd, ← hπb] at hθ'
    have h4 : 0 < 4.7 * (1 - p.π δ) := by rw [hπb]; linarith
    linarith
  have hw0 : 0 < w := by rw [hwd]; positivity
  have hne0 : 0 < p.demWage δ - w := sub_pos.2 hwlt
  have hdδ : δ / (1 - δ) ≤ p.taxRatio δ := by
    rw [taxRatio]
    apply div_le_div_of_nonneg_left hδ0.le (by positivity)
    have : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
    exact mul_le_of_le_one_left h1δ.le (by linarith)
  have hTb : p.taxRatio δ ≤ p.TBar ν := by
    rw [TBar, ← hπb]
    exact hTle
  have h1 := p.εσ_props.1 δ hδ1
  have h2 : 0 ≤ w / (p.demWage δ - w) * (g * E - p.taxRatio δ) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- **STEP-63** (Proposition 5, step `step:prop:od_vs_oo:effects`). Assume (POP) and let `P > 0`.
At a zero of `F = M_O(τ̃)` in `(0, δ̂)`, with `Φ` as in STEP-61, `w₂ = w(0,N;2P)` and
`Z = ρπ − (1−ρ)²/(ρ(ω_O−1))` (`ω_O = ω` at equal sizes): `(2/1.23)Z > 1.02`, and for the
derivatives `R'`, `ω_O'`, `λ_O'` along the boundary the last three terms of (B.29)
(`eq:cross_derivative`),
`−(π(τ̃) − λ_O − Φ)·δR'/R − Rω_O·δ ln ω_O' − λ_O·δ ln λ_O'`, exceed `(πε_π(δ)/w₂)(2/1.23)Z`
(here `Rω_O·δ ln ω_O' = R·δω_O'` and `λ_O·δ ln λ_O' = δλ_O'`). AUD-11: `R` falls in `δ` at a fixed
elite share; the change of the elite share is bounded separately. -/
theorem prop_od_vs_oo_effects (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat)
    (h0 : p.boundarySlack P δ = 0) :
    1.02 < 2 / 1.23 * (p.ρ * p.π δ - (1 - p.ρ) ^ 2 / (p.ρ * (p.ω (p.νhat δ) - 1))) ∧
    ∀ dR dω dl : ℝ, HasDerivAt (p.bdR P) dR δ → HasDerivAt (fun x ↦ p.ω (p.νhat x)) dω δ →
      HasDerivAt (p.bdl P) dl δ →
      p.π δ * p.επ δ / p.wage 0 (p.νhat δ * P) (P + P) *
          (2 / 1.23 * (p.ρ * p.π δ - (1 - p.ρ) ^ 2 / (p.ρ * (p.ω (p.νhat δ) - 1)))) <
        -(p.π (p.bdτ P δ) - p.bdl P δ -
            (1 + p.bdR P δ) * p.π (p.bdτ P δ) * p.επ (p.bdτ P δ) / p.εσ (p.bdτ P δ)) *
          (δ * dR / p.bdR P δ) -
        p.bdR P δ * (δ * dω) - δ * dl := by
  obtain ⟨hδ1, -, -, -, hπ1⟩ := p.boundary_range hPOP hδ
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hδ
  obtain ⟨-, hw2, e3, -, e4, -, hπb, -, -, -, h87, hνle, -, hπD, -, -, -, hω741, -, -, -, -, -⟩ :=
    p.prop_od_vs_oo_step2 hPOP hP hδ
  have hPOP' : (4 : ℝ) / 5 ≤ p.ρ := hPOP
  have hρI : p.ρ ∈ Ico (4 / 5 : ℝ) 1 := ⟨hPOP', p.ρ_lt_one⟩
  refine ⟨prop_od_vs_oo_effects_first hρI h87 hω741, fun dR dω dl hdR hdω hdl ↦ ?_⟩
  obtain ⟨hΦ0, hΦB, hB⟩ := p.prop_od_vs_oo_factor hPOP hP hδ h0
  have hgap := hΦB.trans hB.le
  obtain ⟨hR0, -, -, -, hFc⟩ := p.boundary_closed hPOP hP hδ
  obtain ⟨r, K, DR, _, Dω, Dl, hr, hK, hDR, -, hDω, hDl, -, hRd', -, hWd', hld', -⟩ :=
    p.boundary_deriv_eq hPOP hP hδ h0
  obtain ⟨part1, -⟩ := p.prop_od_vs_oo_step3 hPOP hP hδ
  obtain ⟨-, hAge, hsb1, -⟩ := part1 h0.le
  have hA1 : 1 < p.bdA P δ := lt_of_lt_of_le hsb1 hAge
  obtain ⟨-, -, hspec⟩ := p.bdτ_spec hPOP hP hδ
  obtain ⟨hτo, -⟩ := hspec hA1
  have hδ0 := hδ1.1
  rw [hdR.unique hRd', hdω.unique hWd', hdl.unique hld', hw2]
  have kR : δ * (p.bdR P δ * (DR / δ)) / p.bdR P δ = DR := by field_simp
  have kW : p.bdR P δ * (δ * (p.ω (p.νhat δ) * (Dω / δ))) =
      p.bdR P δ * p.ω (p.νhat δ) * Dω := by field_simp
  have kl : δ * (p.bdl P δ * (Dl / δ)) = p.bdl P δ * Dl := by field_simp
  rw [kR, kW, kl]
  have e3' : p.bdl P δ = p.demIncomeZero δ *
      (p.qRatio (p.νhat δ) ^ p.ρ * p.ω (p.νhat δ)) := e3
  have hEe : p.εν δ = (1 - p.νhat δ) * (2 * p.π δ * p.επ δ /
      (p.lam (p.νhat δ) * p.βB (p.νhat δ))) := rfl
  -- scalars
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = p.νhat δ := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = p.εν δ := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = p.bdR P δ := ⟨_, rfl⟩
  obtain ⟨l, hld⟩ : ∃ l, l = p.bdl P δ := ⟨_, rfl⟩
  obtain ⟨τt, hτd⟩ : ∃ τt, τt = p.bdτ P δ := ⟨_, rfl⟩
  rw [← hνd] at hm hπb hνle hω741 e3' hEe hDR hDω hDl hFc ⊢
  rw [← hEd] at hEe hDR hDω hDl
  rw [← hRd] at hR0 hFc hgap hΦ0 ⊢
  rw [← hld] at e3' hFc hgap ⊢
  rw [← hτd] at hτo hFc hgap hΦ0 ⊢
  obtain ⟨Φ, hΦd⟩ : ∃ Φ, Φ = (1 + R) * p.π τt * p.επ τt / p.εσ τt := ⟨_, rfl⟩
  rw [← hΦd] at hgap hΦ0 ⊢
  have hFz : (1 + R) * p.π τt - R * p.ω ν - l = 0 := by linarith
  have hzero : R * (p.ω ν - p.π τt) = p.π τt - l := by linear_combination -hFz
  have hr0 := p.ρ_pos
  have hx : ν ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, by linarith [hm.2]⟩
  have hνI : ν ∈ Ioc 0 (1 - p.ρ) := ⟨hm.1, hm.2.le⟩
  have h1ν : 0 < 1 - ν := sub_pos.2 hx.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1.2
  have hd := p.one_sub_αη_pos
  have hδ0' : δ ∈ Ico (0 : ℝ) 1 := ⟨hδ0.le, hδ1.2⟩
  have hπb1 : p.πBound ν < 1 := hπb ▸ hπ1
  obtain ⟨hq, hlamq, hπe, -, -, hq3⟩ := p.prop_od_vs_oo_step6_setup hPOP hνI hπb1
  have hτ1 : τt ∈ Ioo (0 : ℝ) 1 := ⟨hτo.1, hτo.2.trans hδ1.2⟩
  have hτI : τt ∈ Icc (0 : ℝ) 1 := ⟨hτ1.1.le, hτ1.2.le⟩
  have hπt : p.π δ ≤ p.π τt :=
    p.π_props.2.1.antitoneOn hτI ⟨hδ0.le, hδ1.2.le⟩ hτo.2.le
  have hπt1 : p.π τt ≤ 1 := p.π_le_one hτI
  have hW1 : 1 < p.ω ν := by linarith
  have hl0 : 0 ≤ l := by
    rw [e3']
    have := p.demIncomeZero_pos hδ0'
    positivity
  -- `Q = q^ρ`, `w = q^(1−ρ)`
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = p.qRatio ν ^ p.ρ := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w, w = p.qRatio ν ^ (1 - p.ρ) := ⟨_, rfl⟩
  rw [← hQd] at e3'
  rw [← hwd]
  have hQ0 : 0 < Q := by rw [hQd]; positivity
  have hw0 : 0 < w := by rw [hwd]; positivity
  have hw1 : w ≤ 1 := by
    rw [hwd]
    exact Real.rpow_le_one hq.le (by linarith) (by linarith [p.ρ_lt_one])
  have hqQ : p.qRatio ν = Q * w := by
    rw [hQd, hwd, ← Real.rpow_add hq]
    norm_num
  have hπe' : p.π δ = p.ω ν * (1 + p.qRatio ν) / 2 := by rw [hπb]; exact hπe
  obtain ⟨-, -, -, -, -, -, hTε, -⟩ := p.elasticities_eq hδ1
  have hT0 : 0 < p.taxRatio δ := by rw [taxRatio]; positivity
  have hε0 : 0 < p.επ δ := by linarith
  have hβ0 := (p.sum_deriv_pos hx).1
  have hl' := (p.ω_lam_props.2.2.2.2.2 ν hx).2
  have hβ : p.βB ν < 1.23 := p.prop_od_vs_oo_effects_β hPOP hνI hπb1
  -- the signs of the derivatives in `δ` at a fixed elite share (AUD-11)
  have hDRle : DR ≤ (ν - p.νbar) / (1 - ν) * E := by
    rw [hDR]
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ0.le hr]
  have hDlle : Dl ≤ -(p.ρ / (1 - ν) * E) := by
    rw [hDl]
    linarith [mul_nonneg hδ0.le hK]
  have hE0 : 0 ≤ E := by
    rw [hEe]
    have := hl'
    positivity
  have he : E / (1 - ν) = 2 * p.π δ * p.επ δ / (p.lam ν * p.βB ν) := by
    rw [hEe]
    field_simp
  have hwD0 := p.demWage_pos hδ1.2
  have hlQ : p.π δ * (Q * p.ω ν) ≤ l := by
    rw [e3']
    have hI : p.demWage δ ≤ p.demIncomeZero δ := by
      rw [e4]
      exact le_mul_of_one_le_right hwD0.le (by linarith)
    exact mul_le_mul_of_nonneg_right (hπD.trans hI) (by positivity)
  have h := prop_od_vs_oo_effects_bound (ρ := p.ρ) (ν := ν) (νb := p.νbar) (q := p.qRatio ν)
    (Q := Q) (w := w) (W := p.ω ν) (lam := p.lam ν) (π := p.π δ) (πt := p.π τt) (R := R)
    (l := l) (ε := p.επ δ) (Φ := Φ) (DR := DR) (Dω := Dω) (Dl := Dl) (E := E) (β := p.βB ν)
    hρI hm.1 hx.2 p.νbar_mem.1.le hE0 hq hQ0 hw0 hw1 hqQ hlamq hω741 h87 (by linarith) hπt hπt1
    hR0 hl0 hlQ hzero hνle hβ0 hβ hε0 hΦ0 hgap hDRle hDω hDlle he
  linarith

/-- **STEP-28** (Proposition 5, step `step:prop:od_vs_oo:crossing`). Assume (POP) and let `P > 0`.
At a zero of `F` in `(0, δ̂)`, `F` is differentiable with `F' > 0`: in the derivative (B.29),
`eq:cross_derivative`, of STEP-58, the first term is at least
`−(2+𝒯⁺)(1+𝒯⁺/(2ρ))(1+R⁻)σ⁺πε_π(δ)/ε_σ⁻` (STEP-61, STEP-62),
and the last three exceed `(πε_π(δ)/w₂)(2/1.23)Z` with `(2/1.23)Z > 1.02` (STEP-63);
`prop_od_vs_oo_step4_DF` gives the sign. -/
theorem boundary_deriv_pos (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 p.δhat)
    (h0 : p.boundarySlack P δ = 0) : ∃ d, HasDerivAt (p.boundarySlack P) d δ ∧ 0 < d := by
  obtain ⟨hδ1, -, -, -, hπ1⟩ := p.boundary_range hPOP hδ
  obtain ⟨-, hw2, -, -, -, -, hπb, -, -, -, -, -, -, -, -, hθlow, hT, -, hRl, hθl, hθ5, -,
    hεb⟩ := p.prop_od_vs_oo_step2 hPOP hP hδ
  obtain ⟨hR0, -, -, -, -⟩ := p.boundary_closed hPOP hP hδ
  obtain ⟨_, _, DR, Dθ, Dω, Dl, -, -, -, -, -, -, -, hRd', hθd', hWd', hld', hFd⟩ :=
    p.boundary_deriv_eq hPOP hP hδ h0
  obtain ⟨hΦ0, hΦ, -⟩ := p.prop_od_vs_oo_factor hPOP hP hδ h0
  obtain ⟨-, hX⟩ := p.prop_od_vs_oo_willing hPOP hP hδ
  obtain ⟨hY, hS⟩ := p.prop_od_vs_oo_effects hPOP hP hδ h0
  have hXθ := hX _ hθd'
  have hS' := hS _ _ _ hRd' hWd' hld'
  have hδ0 := hδ1.1
  have hθlow' : p.θLow (p.νhat δ) ≤ p.bdθ P δ := hθlow
  have hθ1 : 0 < p.bdθ P δ - 1 := by linarith
  have kθ : δ * ((p.bdθ P δ - 1) * (Dθ / δ)) / (p.bdθ P δ - 1) = Dθ := by field_simp
  have kR : δ * (p.bdR P δ * (DR / δ)) / p.bdR P δ = DR := by field_simp
  have kW : p.bdR P δ * (δ * (p.ω (p.νhat δ) * (Dω / δ))) =
      p.bdR P δ * p.ω (p.νhat δ) * Dω := by field_simp
  have kl : δ * (p.bdl P δ * (Dl / δ)) = p.bdl P δ * Dl := by field_simp
  rw [kθ] at hXθ
  rw [kR, kW, kl, hw2] at hS'
  have hσ : (1 + p.TBar (p.νhat δ) / (2 * p.ρ)) * (1 + p.RLow (p.νhat δ)) *
      p.σBar (p.νhat δ) * p.π δ * p.επ δ / p.εσLow (p.νhat δ) =
      (1 + p.TBar (p.νhat δ) / (2 * p.ρ)) * (1 + p.RLow (p.νhat δ)) *
      (1 / (p.RLow (p.νhat δ) * (p.θLow (p.νhat δ) - 1))) * p.π δ * p.επ δ /
        p.εσLow (p.νhat δ) := by rw [σBar]
  rw [hσ] at hΦ
  have hPOP' : (4 : ℝ) / 5 ≤ p.ρ := hPOP
  have hδ0' : δ ∈ Ico (0 : ℝ) 1 := ⟨hδ0.le, hδ1.2⟩
  have hπ0 : 0 < p.π δ := p.π_pos hδ0'
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1.2
  have hd := p.one_sub_αη_pos
  obtain ⟨-, -, -, -, -, -, hTε, -⟩ := p.elasticities_eq hδ1
  have hT0 : 0 < p.taxRatio δ := by rw [taxRatio]; positivity
  have hε0 : 0 < p.επ δ := by linarith
  have hTb0 : 0 ≤ p.TBar (p.νhat δ) := by
    rw [TBar, ← hπb]
    exact div_nonneg (by linarith) hπ0.le
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hδ
  have hq : 0 < p.qRatio (p.νhat δ) := by
    have hr0 := p.ρ_pos
    have hr1 := p.ρ_lt_one
    unfold qRatio
    exact mul_pos (div_pos hr0 (by linarith)) (div_pos hm.1 (by linarith [hm.2]))
  have hDF := prop_od_vs_oo_step4_DF (ρ := p.ρ) (π := p.π δ)
    (w := p.qRatio (p.νhat δ) ^ (1 - p.ρ)) (Tb := p.TBar (p.νhat δ)) (Rl := p.RLow (p.νhat δ))
    (θ1 := p.θLow (p.νhat δ) - 1) (εl := p.εσLow (p.νhat δ)) (ε := p.επ δ)
    ⟨hPOP', p.ρ_lt_one⟩ hπ0 hε0 (by positivity) hTb0 hT hRl hθ5 hεb hY hΦ0 hΦ hXθ hS'
  refine ⟨_, hFd, div_pos ?_ hδ0⟩
  linarith

/-- **STEP-28**. Assume (POP) and let `P > 0`. `F` is continuous on `(0, δ̂)`, and at every zero
it is differentiable with `F' > 0`; hence for `0 < δ₁ < δ₂ < δ̂`, `F(δ₁) ≥ 0` implies
`F(δ₂) ≥ 0`. AUD-11: "R falls in δ" is read as the partial derivative at fixed `ν`. -/
theorem prop_od_vs_oo_step4 (hPOP : p.POP) {P : ℝ} (hP : 0 < P) :
    ContinuousOn (p.boundarySlack P) (Ioo 0 p.δhat) ∧
    (∀ δ ∈ Ioo 0 p.δhat, p.boundarySlack P δ = 0 →
      ∃ d, HasDerivAt (p.boundarySlack P) d δ ∧ 0 < d) ∧
    ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < δ₂ → δ₂ < p.δhat →
      0 ≤ p.boundarySlack P δ₁ → 0 ≤ p.boundarySlack P δ₂ := by
  have hev : ∀ δ ∈ Ioo 0 p.δhat, ∀ᶠ x in 𝓝 δ, x ∈ Ioo 0 p.δhat := fun δ hδ ↦
    Ioo_mem_nhds hδ.1 hδ.2
  have hclosed := fun x (hx : x ∈ Ioo 0 p.δhat) ↦ p.boundary_closed hPOP hP hx
  have hF : ∀ δ ∈ Ioo 0 p.δhat, ContinuousAt (p.boundarySlack P) δ := by
    intro δ hδ
    obtain ⟨hδ1, hδs, -, -, -⟩ := p.boundary_range hPOP hδ
    obtain ⟨r, K, -, -, hR, hW, hl, -⟩ := p.boundary_hasDerivAt hPOP hP hδ
    obtain ⟨hmem, -, -⟩ := p.bdτ_spec hPOP hP hδ
    have hτ : p.bdτ P δ ∈ Ico (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2.trans_lt hδ1.2⟩
    have hπ : ContinuousAt (fun x ↦ p.π (p.bdτ P x)) δ :=
      ContinuousAt.comp (g := p.π) (f := p.bdτ P) (p.hasDerivAt_π hτ).continuousAt
        (p.bdτ_continuousAt hPOP hP hδ)
    have h1 : ContinuousAt (fun x ↦ 1 + p.bdR P x) δ := continuousAt_const.add hR.continuousAt
    have h : ContinuousAt (fun x ↦ (1 + p.bdR P x) * p.π (p.bdτ P x) -
        p.bdR P x * p.ω (p.νhat x) - p.bdl P x) δ :=
      ((h1.mul hπ).sub (hR.continuousAt.mul hW.continuousAt)).sub hl.continuousAt
    exact h.congr ((hev δ hδ).mono fun x hx ↦ (hclosed x hx).2.2.2.2.symm)
  refine ⟨fun x hx ↦ (hF x hx).continuousWithinAt,
    fun δ hδ h0 ↦ p.boundary_deriv_pos hPOP hP hδ h0, ?_⟩
  intro δ₁ δ₂ h1 h12 h2 hs
  have hsub : Icc δ₁ δ₂ ⊆ Ioo 0 p.δhat := fun x hx ↦ ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩
  refine nonneg_of_deriv_pos_at_zeros h12 (fun x hx ↦ (hF x (hsub hx)).continuousWithinAt)
    (fun u hu h0 ↦ ?_) hs
  obtain ⟨d, hd, hpos⟩ := p.boundary_deriv_pos hPOP hP (hsub hu) h0
  exact ⟨d, hd.hasDerivWithinAt, hpos⟩

/-- **STEP-29** (proof of Proposition 5, `prop:od_vs_oo`, step `step:prop:od_vs_oo:conclusion`). The
switch capacity `δ^S = inf{δ ∈ (0, δ̂) : F(δ) ≥ 0}`. -/
noncomputable def δS (P : ℝ) : ℝ := sInf {δ | δ ∈ Ioo 0 p.δhat ∧ 0 ≤ p.boundarySlack P δ}

/-- **STEP-29** (auxiliary). `ν^D` is continuous on `[0,1)`. -/
theorem νD_continuousAt {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : ContinuousAt p.νD x := by
  have hψ := (p.ψ_bounds ⟨hx.1, hx.2.le⟩).1
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have hη : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hc : ContinuousAt p.ψ x := by
    unfold ψ
    fun_prop
  have hl : ContinuousAt (fun t : ℝ ↦ (1 - p.η) * (1 - t)) x := by fun_prop
  have h : ContinuousAt (fun t ↦ (1 - p.η) * (1 - t) / (p.ψ t + (1 - p.η) * (1 - t))) x :=
    hl.div (hc.add hl) (by positivity)
  exact h

/-- **STEP-29** (auxiliary). `w^D` is continuous at every `x < 1`. -/
theorem demWage_continuousAt {x : ℝ} (hx : x < 1) : ContinuousAt p.demWage x := by
  have h1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
  exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1)

/-- **STEP-29** (auxiliary). `I^D(0)` is continuous at every `x < 1`. -/
theorem demIncomeZero_continuousAt {x : ℝ} (hx : x < 1) : ContinuousAt p.demIncomeZero x := by
  have h1 : 0 < 1 - x := sub_pos.2 hx
  have hd := p.one_sub_αη_pos
  have hw := p.demWage_continuousAt hx
  have h : ContinuousAt (fun t ↦ p.demWage t * (1 + t / ((1 - t) * (1 - p.α * p.η)))) x :=
    hw.mul (continuousAt_const.add (continuousAt_id.div (by fun_prop) (by positivity)))
  exact h

/-- **STEP-29** (auxiliary). `ω` is continuous at every `ν < 1`. -/
theorem ω_continuousAt {ν : ℝ} (hν : ν < 1) : ContinuousAt p.ω ν := by
  have h1 : (1 : ℝ) - ν ≠ 0 := (sub_pos.2 hν).ne'
  exact ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
    h1).rpow_const (Or.inr p.ρ_pos.le)

/-- **STEP-59** (auxiliary). At zero capacity, `ν^D = 1 − ρ` and `I^D(0) = 1`. -/
theorem νD_zero : p.νD 0 = 1 - p.ρ ∧ p.demIncomeZero 0 = 1 ∧ p.demWage 0 = 1 := by
  have hd := p.one_sub_αη_pos
  refine ⟨?_, by simp [demIncomeZero, demWage], by simp [demWage]⟩
  have e : (1 - p.α) * p.η + (1 - p.η) = 1 - p.α * p.η := by ring
  simp only [νD, ψ, ρ, sub_zero, mul_one, mul_zero, add_zero, e]
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, e, div_self hd.ne']

/-- **STEP-29** (auxiliary; RES-16). `R` along the boundary in closed form. -/
theorem bdR_eq (hPOP : p.POP) {P x : ℝ} (hP : 0 < P) (hx : x ∈ Ioo 0 p.δhat) :
    p.bdR P x = ((1 - p.νhat x) / (1 - p.νD x)) ^ (1 - p.νbar) *
      (p.νhat x / p.νD x) ^ p.νbar := by
  obtain ⟨hx1, -, -, -, -⟩ := p.boundary_range hPOP hx
  obtain ⟨hm, -⟩ := p.νhat_mem hPOP hx
  have hr0 := p.ρ_pos
  have hN : 0 < p.νhat x * P := mul_pos hm.1 hP
  have hNP : p.νhat x * P < P := by nlinarith [hm.2]
  have hdiv : p.νhat x * P / P = p.νhat x := mul_div_cancel_right₀ _ hP.ne'
  obtain ⟨-, h, -, -⟩ := p.oligDem_closed_forms_ν hN hNP hx1
  rw [hdiv] at h
  exact h

/-- **STEP-29** (Proposition 5, step `step:prop:od_vs_oo:conclusion`, the interval `[δ^S, δ̂)`).
Assume (POP): `F > 0` near `δ̂`, since `ν̂ → 0`, so `R → 0` and `λ_O → 0`, while `θ − 1` stays
bounded; then `τ̃ = δ` and `F → π(δ̂) = 2^(ρ−1)`. -/
theorem boundarySlack_pos_near (hPOP : p.POP) {P : ℝ} (hP : 0 < P) :
    ∃ ε > 0, ∀ δ ∈ Ioo (p.δhat - ε) p.δhat, 0 < p.boundarySlack P δ := by
  obtain ⟨hm, he⟩ := p.δhat_spec
  obtain ⟨-, -, -, -, -, ht, -, -⟩ := p.prop_od_vs_oo_step1 hPOP hP
  have hr0 := p.ρ_pos
  have hr1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hd := p.one_sub_αη_pos
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hev : ∀ᶠ x in 𝓝[<] p.δhat, x ∈ Ioo 0 p.δhat := Ioo_mem_nhdsLT hm.1
  obtain ⟨hD0, hD1⟩ := (p.νD_eq hm hP).2.1
  have hνD : Tendsto p.νD (𝓝[<] p.δhat) (𝓝 (p.νD p.δhat)) :=
    (p.νD_continuousAt ⟨hm.1.le, hm.2⟩).tendsto.mono_left nhdsWithin_le_nhds
  have hw : Tendsto p.demWage (𝓝[<] p.δhat) (𝓝 (p.demWage p.δhat)) :=
    (p.demWage_continuousAt hm.2).tendsto.mono_left nhdsWithin_le_nhds
  have hI : Tendsto p.demIncomeZero (𝓝[<] p.δhat) (𝓝 (p.demIncomeZero p.δhat)) :=
    (p.demIncomeZero_continuousAt hm.2).tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] p.δhat) (𝓝 p.δhat) := tendsto_id.mono_left
    nhdsWithin_le_nhds
  have hw0 : p.demWage p.δhat ≠ 0 := (p.demWage_pos hm.2).ne'
  -- `R → 0`
  have hR : Tendsto (p.bdR P) (𝓝[<] p.δhat) (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ ((1 - p.νhat x) / (1 - p.νD x)) ^ (1 - p.νbar) *
        (p.νhat x / p.νD x) ^ p.νbar) (𝓝[<] p.δhat)
        (𝓝 (((1 - 0) / (1 - p.νD p.δhat)) ^ (1 - p.νbar) * (0 / p.νD p.δhat) ^ p.νbar)) :=
      ((((tendsto_const_nhds.sub ht).div (tendsto_const_nhds.sub hνD)
        (sub_pos.2 hD1).ne').rpow_const (Or.inr (by linarith))).mul
        ((ht.div hνD hD0.ne').rpow_const (Or.inr hb0.le)))
    rw [zero_div, Real.zero_rpow hb0.ne', mul_zero] at h1
    exact h1.congr' (hev.mono fun x hx ↦ (p.bdR_eq hPOP hP hx).symm)
  -- `θ − 1` stays bounded
  have hθ : Tendsto (fun x ↦ p.bdθ P x - 1) (𝓝[<] p.δhat)
      (𝓝 ((1 - p.α * p.η) * (1 - p.δhat) / p.δhat *
        (1 - (p.ρ / (1 - p.ρ) * (0 / (2 - 0))) ^ (1 - p.ρ) / p.demWage p.δhat))) := by
    have hq : Tendsto (fun x ↦ (p.ρ / (1 - p.ρ) * (p.νhat x / (2 - p.νhat x))) ^ (1 - p.ρ))
        (𝓝[<] p.δhat) (𝓝 ((p.ρ / (1 - p.ρ) * (0 / (2 - 0))) ^ (1 - p.ρ))) :=
      ((tendsto_const_nhds.mul (ht.div (tendsto_const_nhds.sub ht) (by norm_num))).rpow_const
        (Or.inr hr1.le))
    have h1 : Tendsto (fun x ↦ (1 - p.α * p.η) * (1 - x) / x *
        (1 - (p.ρ / (1 - p.ρ) * (p.νhat x / (2 - p.νhat x))) ^ (1 - p.ρ) / p.demWage x))
        (𝓝[<] p.δhat) _ :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hid)).div hid hm.1.ne').mul
        (tendsto_const_nhds.sub (hq.div hw hw0))
    exact h1.congr' (hev.mono fun x hx ↦ (p.boundary_closed hPOP hP hx).2.2.2.1.symm)
  -- `A → 0`, so `A < 1` and `τ̃ = δ` near `δ̂`
  have hA : Tendsto (p.bdA P) (𝓝[<] p.δhat) (𝓝 0) := by
    have := hR.mul hθ
    rwa [zero_mul] at this
  have hA1 : ∀ᶠ x in 𝓝[<] p.δhat, p.bdA P x < 1 :=
    hA.eventually (eventually_lt_nhds (by norm_num))
  -- `λ_O → 0`
  have hl : Tendsto (p.bdl P) (𝓝[<] p.δhat) (𝓝 0) := by
    have hq : Tendsto (fun x ↦ (p.ρ / (1 - p.ρ) * (p.νhat x / (1 - p.νhat x))) ^ p.ρ)
        (𝓝[<] p.δhat) (𝓝 ((p.ρ / (1 - p.ρ) * (0 / (1 - 0))) ^ p.ρ)) :=
      ((tendsto_const_nhds.mul (ht.div (tendsto_const_nhds.sub ht) (by norm_num))).rpow_const
        (Or.inr hr0.le))
    have h1 := hI.mul hq
    rw [zero_div, mul_zero, Real.zero_rpow hr0.ne', mul_zero] at h1
    exact h1.congr' (hev.mono fun x hx ↦ (p.boundary_closed hPOP hP hx).2.2.1.symm)
  have hω : Tendsto (fun x ↦ p.ω (p.νhat x)) (𝓝[<] p.δhat) (𝓝 (p.ω 0)) :=
    (p.ω_continuousAt (by norm_num)).tendsto.comp ht
  have hπ : Tendsto p.π (𝓝[<] p.δhat) (𝓝 (p.π p.δhat)) :=
    (p.hasDerivAt_π ⟨hm.1.le, hm.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF : Tendsto (p.boundarySlack P) (𝓝[<] p.δhat) (𝓝 ((2 : ℝ) ^ (p.ρ - 1))) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hR).mul hπ).sub (hR.mul hω) |>.sub hl
    have e : (1 + 0) * p.π p.δhat - 0 * p.ω 0 - 0 = (2 : ℝ) ^ (p.ρ - 1) := by rw [he]; ring
    rw [e] at h1
    refine h1.congr' ((hev.and hA1).mono fun x hx ↦ ?_)
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx1', hxs, -, -, -⟩ := p.boundary_range hPOP hx1
    obtain ⟨hmx, -⟩ := p.νhat_mem hPOP hx1
    have hN : 0 < p.νhat x * P := mul_pos hmx.1 hP
    have hNP : p.νhat x * P < P := by nlinarith [hmx.2]
    have hτ : p.bdτ P x = x := (p.τtilde_spec hN hNP hx1' hxs.le).1 hx2.le
    rw [(p.boundary_closed hPOP hP hx1).2.2.2.2, hτ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (p.ρ - 1) := by positivity
  have h2 : ∀ᶠ x in 𝓝[<] p.δhat, 0 < p.boundarySlack P x :=
    hF.eventually (eventually_gt_nhds hpos)
  obtain ⟨l, hl', hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h2
  refine ⟨p.δhat - l, sub_pos.2 hl', fun δ hδ ↦ hsub ?_⟩
  exact ⟨by linarith [hδ.1], hδ.2⟩

/-- **STEP-59** (auxiliary; Proposition 5, step `step:prop:od_vs_oo:positive`). The
limit of `F` as `δ → 0`, `Z = 1 − λ_O⁰ − R⁰(ω₀ − 1)`, with `λ_O⁰ = 1/Π₀(ν₀)` and
`R⁰ = ((1−ν₀)/ρ)^(1−ν^s) (ν₀/(1−ρ))^(ν^s)`. -/
noncomputable def Zlim : ℝ :=
  1 - (p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ -
    ((1 - p.ν0) / p.ρ) ^ (1 - p.νbar) * (p.ν0 / (1 - p.ρ)) ^ p.νbar * (p.ω p.ν0 - 1)

/-- **STEP-59** (Proposition 5, step `step:prop:od_vs_oo:positive`). Assume (POP):
`F → Z` as `δ → 0`. -/
theorem boundarySlack_tendsto_zero (hPOP : p.POP) {P : ℝ} (hP : 0 < P) :
    Tendsto (p.boundarySlack P) (𝓝[>] 0) (𝓝 p.Zlim) := by
  obtain ⟨hm, -⟩ := p.δhat_spec
  obtain ⟨-, -, -, -, -, -, ⟨h0m, -, ht⟩, -⟩ := p.prop_od_vs_oo_step1 hPOP hP
  have hr0 := p.ρ_pos
  have hr1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  obtain ⟨hνz, hIz, -⟩ := p.νD_zero
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 p.δhat := Ioo_mem_nhdsGT hm.1
  have hνD : Tendsto p.νD (𝓝[>] 0) (𝓝 (1 - p.ρ)) := by
    have := (p.νD_continuousAt (x := 0) ⟨le_rfl, one_pos⟩).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hνz] at this
  have hI : Tendsto p.demIncomeZero (𝓝[>] 0) (𝓝 1) := by
    have := (p.demIncomeZero_continuousAt (x := 0) one_pos).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hIz] at this
  have h1ν : 0 < 1 - p.ν0 := by linarith [h0m.2]
  have hR : Tendsto (p.bdR P) (𝓝[>] 0)
      (𝓝 (((1 - p.ν0) / p.ρ) ^ (1 - p.νbar) * (p.ν0 / (1 - p.ρ)) ^ p.νbar)) := by
    have h1 : Tendsto (fun x ↦ ((1 - p.νhat x) / (1 - p.νD x)) ^ (1 - p.νbar) *
        (p.νhat x / p.νD x) ^ p.νbar) (𝓝[>] 0)
        (𝓝 (((1 - p.ν0) / (1 - (1 - p.ρ))) ^ (1 - p.νbar) * (p.ν0 / (1 - p.ρ)) ^ p.νbar)) :=
      ((((tendsto_const_nhds.sub ht).div (tendsto_const_nhds.sub hνD)
        (by simpa using hr0.ne')).rpow_const (Or.inr (by linarith))).mul
        ((ht.div hνD hr1.ne').rpow_const (Or.inr hb0.le)))
    rw [sub_sub_cancel] at h1
    exact h1.congr' (hev.mono fun x hx ↦ (p.bdR_eq hPOP hP hx).symm)
  have hl : Tendsto (p.bdl P) (𝓝[>] 0)
      (𝓝 ((p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ)) := by
    have hq : Tendsto (fun x ↦ (p.ρ / (1 - p.ρ) * (p.νhat x / (1 - p.νhat x))) ^ p.ρ)
        (𝓝[>] 0) (𝓝 ((p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ)) :=
      ((tendsto_const_nhds.mul (ht.div (tendsto_const_nhds.sub ht) h1ν.ne')).rpow_const
        (Or.inr hr0.le))
    have h1 := hI.mul hq
    rw [one_mul] at h1
    exact h1.congr' (hev.mono fun x hx ↦ (p.boundary_closed hPOP hP hx).2.2.1.symm)
  have hω : Tendsto (fun x ↦ p.ω (p.νhat x)) (𝓝[>] 0) (𝓝 (p.ω p.ν0)) :=
    (p.ω_continuousAt (by linarith [h0m.2])).tendsto.comp ht
  -- `0 < τ̃ ≤ δ`, so `τ̃ → 0` and `π(τ̃) → 1`
  have hτ : Tendsto (p.bdτ P) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid ?_ ?_
    · exact hev.mono fun x hx ↦ (p.bdτ_spec hPOP hP hx).1.1.le
    · exact hev.mono fun x hx ↦ (p.bdτ_spec hPOP hP hx).1.2
  have hπ : Tendsto (fun x ↦ p.π (p.bdτ P x)) (𝓝[>] 0) (𝓝 1) := by
    have := (p.hasDerivAt_π (τ := 0) ⟨le_rfl, one_pos⟩).continuousAt.tendsto.comp hτ
    rwa [p.π_props.2.2.1] at this
  have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hR).mul hπ).sub (hR.mul hω) |>.sub hl
  have e : (1 + ((1 - p.ν0) / p.ρ) ^ (1 - p.νbar) * (p.ν0 / (1 - p.ρ)) ^ p.νbar) * 1 -
      ((1 - p.ν0) / p.ρ) ^ (1 - p.νbar) * (p.ν0 / (1 - p.ρ)) ^ p.νbar * p.ω p.ν0 -
      (p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ = p.Zlim := by
    rw [Zlim]
    ring
  rw [e] at h1
  exact h1.congr' (hev.mono fun x hx ↦ (p.boundary_closed hPOP hP hx).2.2.2.2.symm)

/-- **STEP-59** (auxiliary). `ν₀` and `ω` depend on `α`, `η`, `γ` only through `ρ`. -/
theorem ω_congr {p' : Params} (hρ : p'.ρ = p.ρ) : p'.ω = p.ω := by
  funext ν
  simp only [ω, hρ]

/-- **STEP-59** (auxiliary). `ν₀` depends on the parameters only through `ρ`. -/
theorem ν0_congr {p' : Params} (hρ : p'.ρ = p.ρ) : p'.ν0 = p.ν0 := by
  simp only [ν0, lam, hρ, p.ω_congr hρ]

/-- **STEP-59** (auxiliary). `Z` written with `ρ`, `ν₀`, `ω` of any parameters with the same `ρ`
and `ν^s = γ(1−ρ)`: only `R⁰` depends on `γ`. -/
theorem Zlim_congr {p' : Params} (hρ : p'.ρ = p.ρ) :
    p'.Zlim = 1 - (p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ -
      ((1 - p.ν0) / p.ρ) ^ (1 - p'.γ * (1 - p.ρ)) * (p.ν0 / (1 - p.ρ)) ^ (p'.γ * (1 - p.ρ)) *
        (p.ω p.ν0 - 1) := by
  simp only [Zlim, νbar, hρ, p.ν0_congr hρ, p.ω_congr hρ]

/-- **STEP-59** (Proposition 5, step `step:prop:od_vs_oo:positive`, the constant).
Assume (POP). At `γ = 0` the limit of `F` would be negative:
`R⁰(ω₀ − 1) = ((1−ν₀)/ρ)(ω₀ − 1) > ω₀ − 1 = 1 − λ₀ > 1 − λ_O⁰`, since `ν₀ < 1−ρ`, `ω₀ + λ₀ = 2`, and
`λ₀ = q ω₀ < q^ρ ω₀ = λ_O⁰` with `q = λ₀/ω₀ < 1`. -/
theorem Zlim_at_zero (hPOP : p.POP) {P : ℝ} (hP : 0 < P) :
    0 < (1 - p.ν0) / p.ρ * (p.ω p.ν0 - 1) +
      (p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ - 1 := by
  obtain ⟨-, -, -, -, -, -, ⟨h0m, h2, -⟩, -⟩ := p.prop_od_vs_oo_step1 hPOP hP
  have hr0 := p.ρ_pos
  have hr1 := p.ρ_lt_one
  have hr1' : 0 < 1 - p.ρ := sub_pos.2 hr1
  obtain ⟨-, -, -, -, h2ρ, hb⟩ := p.ω_lam_props
  have h1ν : 0 < 1 - p.ν0 := by linarith [h0m.2]
  have h2ν : 0 < 2 - p.ν0 := by linarith [h0m.2]
  obtain ⟨hω, hl⟩ := hb p.ν0 ⟨h0m.1, by linarith [h0m.2]⟩
  have hω1 : 1 < p.ω p.ν0 := h2ρ.trans hω
  have hq0 : 0 < p.qRatio p.ν0 := by
    have := h0m.1
    rw [qRatio]
    positivity
  have hlq : p.lam p.ν0 = p.qRatio p.ν0 * p.ω p.ν0 := rfl
  have hq1 : p.qRatio p.ν0 < 1 := by
    have h : p.qRatio p.ν0 * p.ω p.ν0 < 1 * p.ω p.ν0 := by
      rw [← hlq]
      linarith
    exact lt_of_mul_lt_mul_right h (by linarith)
  have hL : (p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ = p.qRatio p.ν0 ^ p.ρ * p.ω p.ν0 := by
    have e : p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0)) =
        p.qRatio p.ν0 * ((2 - p.ν0) / (1 - p.ν0)) := by
      rw [qRatio]
      field_simp
    rw [e, Real.mul_rpow hq0.le (by positivity)]
    rfl
  have hqρ : p.qRatio p.ν0 < p.qRatio p.ν0 ^ p.ρ := by
    have := Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hr1
    rwa [Real.rpow_one] at this
  have hratio : 1 < (1 - p.ν0) / p.ρ := by
    rw [lt_div_iff₀ hr0]
    linarith [h0m.2]
  have h3 : p.lam p.ν0 < (p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ := by
    rw [hL, hlq]
    exact mul_lt_mul_of_pos_right hqρ (by linarith)
  have h4 : p.ω p.ν0 - 1 < (1 - p.ν0) / p.ρ * (p.ω p.ν0 - 1) := by
    have := mul_lt_mul_of_pos_right hratio (by linarith : 0 < p.ω p.ν0 - 1)
    linarith
  linarith

/-- **STEP-59** (auxiliary). Assume (POP). If `Z < 0`, then `F < 0` near `0`, so `δ^S > 0`. -/
theorem δS_pos_of_Zlim_neg (hPOP : p.POP) {P : ℝ} (hP : 0 < P) (hZ : p.Zlim < 0) :
    0 < p.δS P := by
  obtain ⟨hm, -⟩ := p.δhat_spec
  obtain ⟨ε, hε, hnear⟩ := p.boundarySlack_pos_near hPOP hP
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), p.boundarySlack P x < 0 :=
    (p.boundarySlack_tendsto_zero hPOP hP).eventually (eventually_lt_nhds hZ)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
  have hne : {δ | δ ∈ Ioo 0 p.δhat ∧ 0 ≤ p.boundarySlack P δ}.Nonempty := by
    refine ⟨max (p.δhat - ε / 2) (p.δhat / 2), ?_⟩
    have h1 : p.δhat - ε < max (p.δhat - ε / 2) (p.δhat / 2) :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h3 : max (p.δhat - ε / 2) (p.δhat / 2) < p.δhat :=
      max_lt (by linarith) (by linarith [hm.1])
    have h4 : 0 < max (p.δhat - ε / 2) (p.δhat / 2) :=
      lt_of_lt_of_le (by linarith [hm.1]) (le_max_right _ _)
    exact ⟨⟨h4, h3⟩, (hnear _ ⟨h1, h3⟩).le⟩
  refine lt_of_lt_of_le hu (le_csInf hne fun b hb ↦ ?_)
  by_contra! h
  have := hsub (show b ∈ Ioo 0 u from ⟨hb.1.1, h⟩)
  exact absurd hb.2 (not_le.2 this)

/-- **STEP-29** (Proposition 5, step `step:prop:od_vs_oo:conclusion`). Assume (POP) and let
`P > 0`. `F > 0` near `δ̂`; `0 ≤ δ^S < δ̂` and `{δ ∈ (0, δ̂) : F(δ) ≥ 0} = [δ^S, δ̂) ∩ (0, δ̂)`. -/
theorem prop_od_vs_oo_step5_1 (hPOP : p.POP) {P : ℝ} (hP : 0 < P) :
    (∃ ε > 0, ∀ δ ∈ Ioo (p.δhat - ε) p.δhat, 0 < p.boundarySlack P δ) ∧
    0 ≤ p.δS P ∧ p.δS P < p.δhat ∧
    {δ | δ ∈ Ioo 0 p.δhat ∧ 0 ≤ p.boundarySlack P δ} = Ico (p.δS P) p.δhat ∩ Ioo 0 p.δhat := by
  obtain ⟨hm, -⟩ := p.δhat_spec
  obtain ⟨ε, hε, hnear⟩ := p.boundarySlack_pos_near hPOP hP
  obtain ⟨hcont, -, hup⟩ := p.prop_od_vs_oo_step4 hPOP hP
  have hbdd : BddBelow {δ | δ ∈ Ioo 0 p.δhat ∧ 0 ≤ p.boundarySlack P δ} :=
    ⟨0, fun x hx ↦ hx.1.1.le⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ Ioo (max (p.δhat - ε) 0) p.δhat :=
    nonempty_Ioo.2 (max_lt (by linarith) hm.1)
  have hx₀S : x₀ ∈ {δ | δ ∈ Ioo 0 p.δhat ∧ 0 ≤ p.boundarySlack P δ} :=
    ⟨⟨(le_max_right _ _).trans_lt hx₀.1, hx₀.2⟩,
      (hnear x₀ ⟨(le_max_left _ _).trans_lt hx₀.1, hx₀.2⟩).le⟩
  have hne : {δ | δ ∈ Ioo 0 p.δhat ∧ 0 ≤ p.boundarySlack P δ}.Nonempty := ⟨x₀, hx₀S⟩
  have hlt : p.δS P < p.δhat := (csInf_le hbdd hx₀S).trans_lt hx₀.2
  -- above `δ^S`, `F ≥ 0`: the single crossing
  have hab : ∀ y ∈ Ioo (p.δS P) p.δhat, 0 ≤ p.boundarySlack P y := by
    intro y hy
    obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne hy.1
    exact hup s y hs.1.1 hsy hy.2 hs.2
  refine ⟨⟨ε, hε, hnear⟩, le_csInf hne fun b hb ↦ hb.1.1.le, hlt, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨⟨csInf_le hbdd ⟨hx, hs⟩, hx.2⟩, hx⟩
  · rintro ⟨⟨h1, h2⟩, hx⟩
    refine ⟨hx, ?_⟩
    rcases h1.eq_or_lt with h | h
    · -- `x = δ^S`: `F` is continuous and nonnegative to the right of it
      have hc : Tendsto (p.boundarySlack P) (𝓝[>] x) (𝓝 (p.boundarySlack P x)) :=
        ((hcont x hx).continuousAt (Ioo_mem_nhds hx.1 hx.2)).tendsto.mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsGT h2] with y hy
      exact hab y ⟨h ▸ hy.1, hy.2⟩
    · exact hab x ⟨h, h2⟩

/-- **STEP-59** (Proposition 5, step `step:prop:od_vs_oo:positive`). Assume (POP) and let `P > 0`.
There is `γ̄ ∈ (0,1]`, depending on `ρ` only (it serves every parameter choice with the same `ρ`
and every population), such that `δ^S > 0` for every `γ ∈ (0, γ̄)`. -/
theorem prop_od_vs_oo_step5_2 (hPOP : p.POP) {P : ℝ} (hP : 0 < P) :
    ∃ γbar ∈ Ioc (0 : ℝ) 1, ∀ p' : Params, p'.ρ = p.ρ →
      ∀ (g : ℝ) (h : g ∈ Ioo 0 1), g < γbar → ∀ P' : ℝ, 0 < P' → 0 < (p'.withγ g h).δS P' := by
  -- `γ̄`: `Z` is continuous in `γ` and negative at `γ = 0`
  have hr0 := p.ρ_pos
  have hr1 := p.ρ_lt_one
  obtain ⟨-, -, -, -, -, -, ⟨h0m, -, -⟩, -⟩ := p.prop_od_vs_oo_step1 hPOP hP
  have hbase1 : 0 < (1 - p.ν0) / p.ρ := by
    have : 0 < 1 - p.ν0 := by linarith [h0m.2]
    positivity
  have hbase2 : 0 < p.ν0 / (1 - p.ρ) := div_pos h0m.1 (sub_pos.2 hr1)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun g ↦
      ((1 - p.ν0) / p.ρ) ^ (1 - g * (1 - p.ρ)) * (p.ν0 / (1 - p.ρ)) ^ (g * (1 - p.ρ)) *
        (p.ω p.ν0 - 1) + (p.ρ / (1 - p.ρ) * (p.ν0 / (1 - p.ν0))) ^ p.ρ - 1 := ⟨_, rfl⟩
  have hGc : ContinuousAt G 0 := by
    rw [hG]
    refine ContinuousAt.sub (ContinuousAt.add (ContinuousAt.mul (ContinuousAt.mul ?_ ?_)
      continuousAt_const) continuousAt_const) continuousAt_const
    · exact continuousAt_const.rpow (by fun_prop) (Or.inl hbase1.ne')
    · exact continuousAt_const.rpow (by fun_prop) (Or.inl hbase2.ne')
  have hG0 : 0 < G 0 := by
    have := p.Zlim_at_zero hPOP hP
    rw [hG]
    simpa using this
  obtain ⟨u, hu, hball⟩ := Metric.eventually_nhds_iff.1 (hGc.eventually (eventually_gt_nhds hG0))
  refine ⟨min u 1, ⟨lt_min hu one_pos, min_le_right _ _⟩, fun p' hρ g h hg P' hP' ↦ ?_⟩
  have hρ'' : (p'.withγ g h).ρ = p.ρ := hρ
  have hPOP' : (p'.withγ g h).POP := by
    change 4 / 5 ≤ (p'.withγ g h).ρ
    rw [hρ'']
    exact hPOP
  refine (p'.withγ g h).δS_pos_of_Zlim_neg hPOP' hP' ?_
  have hgu : dist g 0 < u := by
    rw [Real.dist_eq, sub_zero, abs_of_pos h.1]
    exact hg.trans_le (min_le_left _ _)
  have hpos := hball hgu
  rw [hG] at hpos
  have e := p.Zlim_congr hρ''
  have eγ : (p'.withγ g h).γ = g := rfl
  rw [eγ] at e
  rw [e]
  simp only at hpos
  linarith

/-- **RES-46** (Section 4.5, `subsec:dyads_compared`, Proposition 5, `prop:od_vs_oo`; proof in
Appendix B.11, `appendix:dyads_compared`), part 1, "Full army". Assume (POP), A3, free exit and A7.
If `R ≥ 1` or `θ ≤ 1 + R`, a democracy pacifies an oligarchy that taxes at capacity only where an
identical oligarchy does. -/
theorem prop_od_vs_oo_part1 (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hR : 1 ≤ p.relStrengthOD δ N P P ∨ p.θ δ N P P ≤ 1 + p.relStrengthOD δ N P P)
    (hpeace : p.CapacityPeace δ N P P) :
    (p.contest (identicalOligarchies N P δ)).Peace :=
  p.prop_od_vs_oo_full_army hPOP hN hNP hδ hδs hτ₀ hA5 hR hpeace

/-- **RES-46**, part 2, "Chosen tax". Assume (POP), let the oligarchy choose its tax given its
firms, and let
`P > 0`. With `δ^S < δ̂` of STEP-29: at every `δ ∈ (0, δ^S)`, an oligarchic neighbour pacifies
every elite `ν ∈ (0, 1−ρ]` that a democratic one pacifies, and `ν̂(δ)` besides; at every
`δ ∈ [δ^S, τ^s]`, a democratic neighbour pacifies every elite that an oligarchic one pacifies;
and `δ^S > 0` for `γ < γ̄(ρ)`, at every population. -/
theorem prop_od_vs_oo_part2 (hPOP : p.POP) {P : ℝ} (hP : 0 < P) :
    p.δS P < p.δhat ∧
    (∀ δ ∈ Ioo 0 (p.δS P),
      (∀ ν ∈ Ioc 0 (1 - p.ρ), p.DemPacifies δ P ν → p.OligPacifies δ P ν) ∧
      p.OligPacifies δ P (p.νhat δ) ∧ ¬ p.DemPacifies δ P (p.νhat δ)) ∧
    (∀ δ ∈ Icc (p.δS P) p.τs, 0 < δ →
      ∀ ν ∈ Ioc 0 (1 - p.ρ), p.OligPacifies δ P ν → p.DemPacifies δ P ν) ∧
    ∃ γbar ∈ Ioc (0 : ℝ) 1, ∀ p' : Params, p'.ρ = p.ρ →
      ∀ (g : ℝ) (h : g ∈ Ioo 0 1), g < γbar → ∀ P' : ℝ, 0 < P' → 0 < (p'.withγ g h).δS P' := by
  obtain ⟨-, -, hlt, hset⟩ := p.prop_od_vs_oo_step5_1 hPOP hP
  have hγ := p.prop_od_vs_oo_step5_2 hPOP hP
  obtain ⟨⟨-, -, hs, -⟩, hno, hex, -, -, -, -, hdown⟩ := p.prop_od_vs_oo_step1 hPOP hP
  refine ⟨hlt, fun δ hδ ↦ ?_, fun δ hδ h0δ ν hν hO ↦ ?_, hγ⟩
  · -- below `δ^S`: the democratic neighbour does not pacify `ν̂(δ)`, and pacifies a down-set
    have hδ' : δ ∈ Ioo 0 p.δhat := ⟨hδ.1, hδ.2.trans hlt⟩
    obtain ⟨hmem, -, hiff⟩ := hex δ hδ'
    have hδs : δ ∈ Ioc 0 p.τs := ⟨hδ.1, (hδ'.2.trans hs).le⟩
    have hnot : ¬ p.DemPacifies δ P (p.νhat δ) := by
      intro hD
      have hS : δ ∈ {δ | δ ∈ Ioo 0 p.δhat ∧ 0 ≤ p.boundarySlack P δ} :=
        ⟨hδ', (p.prop_od_vs_oo_step3 hPOP hP hδ').2.1 hD⟩
      rw [hset] at hS
      exact absurd hS.1.1 (not_le.2 hδ.2)
    refine ⟨fun ν hν hD ↦ ?_, (hiff _ ⟨hmem.1, hmem.2.le⟩).2 le_rfl, hnot⟩
    refine (hiff ν hν).2 ?_
    by_contra! hlt'
    exact hnot (hdown δ hδs (p.νhat δ) ν hmem.1 hlt'.le hν.2 hD)
  · -- from `δ^S` on: `ν̂(δ)` is pacified by the democracy where the oligarchy pacifies anything
    rcases lt_or_ge δ p.δhat with hl | hg
    · have hδ' : δ ∈ Ioo 0 p.δhat := ⟨h0δ, hl⟩
      obtain ⟨hmem, -, hiff⟩ := hex δ hδ'
      have hS : δ ∈ {δ | δ ∈ Ioo 0 p.δhat ∧ 0 ≤ p.boundarySlack P δ} := by
        rw [hset]
        exact ⟨⟨hδ.1, hl⟩, hδ'⟩
      have hD : p.DemPacifies δ P (p.νhat δ) := (p.prop_od_vs_oo_step3 hPOP hP hδ').2.2 hS.2
      exact hdown δ ⟨h0δ, hδ.2⟩ ν (p.νhat δ) hν.1 ((hiff ν hν).1 hO) hmem.2.le hD
    · exact absurd hO (hno δ ⟨hg, hδ.2⟩ ν hν)

end Params

end DemOlig
