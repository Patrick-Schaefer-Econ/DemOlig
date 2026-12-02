/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.OligOligCompStat
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Oligarchy versus democracy

Section 4.4 (`subsec:olig_dem`) of the paper and Appendices B.8 (`appendix:od_cs`, the peace
condition) and B.9 (`appendix:od_tax`, the chosen tax): the deterrence conditions of an oligarchy
and a democracy, their slacks, an oligarchy that taxes at capacity, Proposition 4
(`prop:od_peace`), with who pays for peace, and Lemma B.12 (`lem:od_statics`). The contest
is `p.contest (oligDem N P PD δ)`: nation `0` is the oligarchy, nation `1` the democracy, whose
armament is a budget `B = b B̄^D` with `b ∈ [0,1]`.

The objects `ω_O`, `R`, `λ_O`, `θ` and the slacks are stated for a democracy of any population
`P_D` (AUD-12); equal size (A7, `P_D = P`) is assumed only where a proof uses it.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

/-- **DEF-24** (Section 4.4, `subsec:olig_dem`). An oligarchy of population `P` with `N` firms
(nation `0`) and a democracy of population `P_D` (nation `1`), both of capacity `δ`. A7 is
`P_D = P`. AUD-12: the definitions hold for any `P_D`. -/
def oligDem (N P PD δ : ℝ) : Fin 2 → Nation := ![⟨.olig N, P, δ⟩, ⟨.dem, PD, δ⟩]

/-- **STEP-21** (Proposition 4, steps `step:prop:od_peace:bounds` and
`step:prop:od_peace:willing`). For `ρ ∈ [4/5, 1)`: `2^(1−ρ) − 1 < 3/20` (from `1.15^5 > 2`, here
`2^(1/5) < 1.1487`), `2^(ρ−1) > 0.87` (from `0.87^5 < 1/2`) and `(3/20)^(1−ρ) < 2^(ρ−1)`. -/
theorem prop_od_peace_taxes_step2_two_rpow {ρ : ℝ} (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1) :
    (2 : ℝ) ^ (1 - ρ) - 1 < 3 / 20 ∧ 0.87 < (2 : ℝ) ^ (ρ - 1) ∧
      (3 / 20 : ℝ) ^ (1 - ρ) < (2 : ℝ) ^ (ρ - 1) := by
  obtain ⟨h1, h2⟩ := hρ
  have hu : (2 : ℝ) ^ (1 - ρ) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hl : (2 : ℝ) ^ (-1 / 5 : ℝ) ≤ (2 : ℝ) ^ (ρ - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hhalf : (2 : ℝ) ^ (ρ - 1) = (1 / 2 : ℝ) ^ (1 - ρ) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  refine ⟨by linarith [two_rpow_one_fifth_lt], by linarith [two_rpow_neg_one_fifth_gt], ?_⟩
  rw [hhalf]
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)

/-- **STEP-21** (Proposition 4, step `step:prop:od_peace:bounds`). For `q = λ/ω ∈ (0, 3/20)` and
`ρ ≥ 4/5`: `q^(−ρ)/2 > 9/4`, as `q^(−ρ) ≥ q^(−4/5) > (20/3)^(4/5) > 4.5` (from `4.5^5 < (20/3)^4`);
so `πΠ₀ > 9/4`. -/
theorem prop_od_peace_taxes_step2_prize {q ρ : ℝ} (hq : q ∈ Ioo 0 (3 / 20)) (hρ : 4 / 5 ≤ ρ) :
    9 / 4 < q ^ (-ρ) / 2 := by
  obtain ⟨hq0, hq1⟩ := hq
  have h1 : q ^ (-(4 / 5 : ℝ)) ≤ q ^ (-ρ) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) (by linarith)
  have h2 : (3 / 20 : ℝ) ^ (-(4 / 5 : ℝ)) < q ^ (-(4 / 5 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg hq0 hq1 (by norm_num)
  have h3 : 4.5 < (3 / 20 : ℝ) ^ (-(4 / 5 : ℝ)) := by
    have h5 : ((3 / 20 : ℝ) ^ (-(4 / 5 : ℝ))) ^ 5 = (20 / 3) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (-(4 / 5 : ℝ)) * ((5 : ℕ) : ℝ) = -4 by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    by_contra h
    have := pow_le_pow_left₀ (by positivity) (not_lt.1 h) 5
    rw [h5] at this; norm_num at this
  linarith

/-- **STEP-21** (Proposition 4, step `step:prop:od_peace:willing`). For `ρ ∈ [4/5, 1)`:
`(1 − (3/20)^(1−ρ))/(1 − 2^(ρ−1)) > 12/5`. The ratio is the slope of the chord of the convex
`x ↦ x^L`, `L = log₂(20/3) ≥ 1` (ML-07), between `2^(ρ−1)` and `1`, as
`(2^(ρ−1))^L = (3/20)^(1−ρ)`; it increases with the left end, so it is at least its value at
`2^(−1/5)`, which exceeds `0.315/0.13` (from `0.685^5 > 3/20` and `2^(−1/5) > 0.87055`). -/
theorem prop_od_peace_taxes_step3_θ {ρ : ℝ} (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1) :
    12 / 5 < (1 - (3 / 20 : ℝ) ^ (1 - ρ)) / (1 - (2 : ℝ) ^ (ρ - 1)) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  set L := Real.logb 2 (20 / 3) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hf : ConvexOn ℝ (Ici 0) fun x : ℝ ↦ x ^ L := convexOn_rpow hL1
  have hpow : ∀ u : ℝ, ((2 : ℝ) ^ (-u)) ^ L = (3 / 20 : ℝ) ^ u := by
    intro u
    rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num)]
    norm_num
  set a0 := (2 : ℝ) ^ (-(1 / 5 : ℝ)) with ha0
  set y := (2 : ℝ) ^ (-(1 - ρ)) with hy
  have hya : (2 : ℝ) ^ (ρ - 1) = y := by rw [hy]; congr 1; ring
  have ha0lt : a0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hylt : y < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ha0y : a0 ≤ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsec := hf.secant_mono (a := 1) (x := a0) (y := y) (by simp)
    (by rw [ha0]; exact mem_Ici.2 (by positivity)) (by rw [hy]; exact mem_Ici.2 (by positivity))
    ha0lt.ne hylt.ne ha0y
  simp only [Real.one_rpow] at hsec
  rw [ha0, hpow, hy, hpow] at hsec
  rw [← ha0, ← hy] at hsec
  -- the slope at `a0`: `(1 − (3/20)^(1/5))/(1 − 2^(−1/5)) > 0.315/0.13`
  have hX : (3 / 20 : ℝ) ^ (1 / 5 : ℝ) < 0.685 := by
    have h5 : ((3 / 20 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 3 / 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 5
    rw [h5] at this; norm_num at this
  have ha0' : 0.87055 < a0 := by
    have := two_rpow_neg_one_fifth_gt
    rw [ha0]; convert this using 2; norm_num
  have e : ∀ a b : ℝ, (a - 1) / (b - 1) = (1 - a) / (1 - b) := fun a b ↦ by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [e, e] at hsec
  have hslope : 12 / 5 < (1 - (3 / 20 : ℝ) ^ (1 / 5 : ℝ)) / (1 - a0) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  rw [hya]
  exact lt_of_lt_of_le hslope hsec

/-- **STEP-21** (Proposition 4, step `step:prop:od_peace:willing`, the contradiction with (B.26),
`eq:cn_contra`). If `θ > 12/5`, `X > 5/4` and `Y < 0.13`, then `(1 − 2/θ) X > Y` (as
`(1/6)(5/4) > 0.13`); applied with `X = πΠ₀ − I^D(0)`, `Y = I^D(0) − w^D`. -/
theorem prop_od_peace_taxes_step3_final {θ X Y : ℝ} (hθ : 12 / 5 < θ) (hX : 5 / 4 < X)
    (hY : Y < 0.13) : Y < (1 - 2 / θ) * X := by
  have hθ0 : 0 < θ := by linarith
  have h : 1 / 6 < 1 - 2 / θ := by
    have : 2 / θ < 5 / 6 := by rw [div_lt_iff₀ hθ0]; linarith
    linarith
  nlinarith

/-- **STEP-21** (Proposition 4, steps `step:prop:od_peace:reduction` and
`step:prop:od_peace:willing`, over abstract reals). With `σ(π − λ) = ω − π` (`σ = σ^*(τ̲)`),
`M_O ≥ 0`, `λ_OΠ₀ = I^D(0)`, `(λ_O − λ)Π₀ = θ(I^D(0) − w^D)` (RES-43), `θ > 12/5`,
`πΠ₀ − I^D(0) > 5/4` and `I^D(0) − w^D < 0.13`: `M_D > 0`. Otherwise dividing `M_D ≤ 0` by `σ` gives
(B.26) (`eq:cn_contra`), `(θ−2)(πΠ₀ − I^D(0)) ≤ θ(I^D(0) − w^D)`, against
`prop_od_peace_taxes_step3_final`. -/
theorem prop_od_peace_taxes_step3_core {θ σ R ω l lO π K0 I0 wD : ℝ} (hσ : 0 < σ)
    (hK0 : 0 < K0) (hσeq : σ * (π - l) = ω - π) (hMO : 0 ≤ (1 + R) * π - R * ω - lO)
    (hlO : lO * K0 = I0) (hlam : (lO - l) * K0 = θ * (I0 - wD)) (hθ : 12 / 5 < θ)
    (hX : 5 / 4 < π * K0 - I0) (hY : I0 - wD < 0.13) :
    0 < θ * σ * (π - lO) - (1 + σ * R) * (ω - π) := by
  by_contra! h
  have hMO' : R * (ω - π) ≤ π - lO := by linarith
  have h1 : σ * (θ * (π - lO)) ≤ σ * ((π - l) + (π - lO)) := by
    nlinarith [mul_le_mul_of_nonneg_left hMO' hσ.le]
  have h2 : (θ - 2) * (π - lO) ≤ lO - l := by
    have := le_of_mul_le_mul_left h1 hσ
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hK0.le
  have h4 : θ * (lO * K0) = θ * I0 := by rw [hlO]
  have h5 : (θ - 2) * (π * K0 - I0) ≤ θ * (I0 - wD) := by nlinarith
  have hθ0 : 0 < θ := by linarith
  have hfin := prop_od_peace_taxes_step3_final hθ hX hY
  have e : θ * ((1 - 2 / θ) * (π * K0 - I0)) = (θ - 2) * (π * K0 - I0) := by
    field_simp
  nlinarith [mul_lt_mul_of_pos_left hfin hθ0]

/-- **STEP-50** (Lemma B.11, `lem:tax_cap`, step `step:lem:tax_cap:root`). With
`c = (√5 − 1)/2`: for `ρ ∈ [4/5, 1)`, `g₁(x₀) = e^(−cρ) c^ρ (2 + (1+√5)/(2ρ)) < 0.959 · 2^ρ`.
The ratio to `2^ρ` is `B^ρ (2 + (1+√5)/(2ρ))` with `B = c e^(−c)/2 < 1`, so it falls in `ρ` and is
at most `B^(4/5)(2 + (5/4)(1+√5)/2)`; with `√5 ∈ (2.2360679, 2.236068)` and
`e^c ≥ 1.855269` (seven terms of the exponential series) this is below `0.959` through
`B⁴ < b⁵`, `b = 0.959/(2 + 1.25 · 1.618034)` (the value at `ρ = 4/5` is about `0.95887`). -/
theorem lem_tax_cap_ratio {ρ : ℝ} (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1) :
    Real.exp (-((√5 - 1) / 2 * ρ)) * ((√5 - 1) / 2) ^ ρ * (2 + (1 + √5) / (2 * ρ)) <
      0.959 * (2 : ℝ) ^ ρ := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hρpos : 0 < ρ := by linarith
  -- `2.2360679 < √5 < 2.236068`, so `c = (√5−1)/2 ∈ (0.6180339, 0.618034)`
  have hs1 : 2.2360679 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs2 : √5 < 2.236068 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, c = (√5 - 1) / 2 := ⟨_, rfl⟩
  rw [← hc]
  have hc1 : 0.6180339 < c := by rw [hc]; linarith
  have hc2 : c < 0.618034 := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  -- `e^c ≥ e^0.6180339 ≥ 1.855269` (seven Taylor terms)
  have hexp : 1.855269 ≤ Real.exp c := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6180339) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    have := Real.exp_le_exp.2 hc1.le
    linarith
  -- `B = c e^(−c)/2 ≤ 0.618034/3.710538`
  obtain ⟨B, hB⟩ : ∃ B, B = c * Real.exp (-c) / 2 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hBhi : B ≤ 0.618034 / 3.710538 := by
    rw [hB, Real.exp_neg, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    nlinarith
  have hB1 : B ≤ 1 := by linarith [show (0.618034 : ℝ) / 3.710538 < 1 by norm_num]
  -- the left-hand side is `B^ρ (2 + (1+√5)/(2ρ)) 2^ρ`
  have hlhs : Real.exp (-(c * ρ)) * c ^ ρ * (2 + (1 + √5) / (2 * ρ)) =
      B ^ ρ * (2 + (1 + √5) / (2 * ρ)) * (2 : ℝ) ^ ρ := by
    have e1 : B ^ ρ = c ^ ρ * Real.exp (-(c * ρ)) / (2 : ℝ) ^ ρ := by
      rw [hB, Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hc0.le (by positivity),
        ← Real.exp_mul, neg_mul]
    rw [e1]
    have : (2 : ℝ) ^ ρ ≠ 0 := by positivity
    field_simp
  rw [hlhs]
  -- `B^ρ ≤ B^(4/5) < 0.959/(2 + 1.25 · 1.618034)`
  have hBρ : B ^ ρ ≤ B ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB0 hB1 hρ0
  have hB45 : B ^ (4 / 5 : ℝ) < 0.959 / (2 + 1.25 * 1.618034) := by
    have h5 : (B ^ (4 / 5 : ℝ)) ^ 5 = B ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; norm_num
    have h4 : B ^ 4 ≤ (0.618034 / 3.710538) ^ 4 := pow_le_pow_left₀ hB0.le hBhi 4
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 5
    rw [h5] at this
    have : (0.959 / (2 + 1.25 * 1.618034) : ℝ) ^ 5 > (0.618034 / 3.710538) ^ 4 := by norm_num
    linarith
  have hφ : 2 + (1 + √5) / (2 * ρ) ≤ 2 + 1.25 * 1.618034 := by
    have : (1 + √5) / (2 * ρ) ≤ (1 + √5) / (2 * (4 / 5)) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have : (1 + √5) / (2 * (4 / 5) : ℝ) < 1.25 * 1.618034 := by
      rw [div_lt_iff₀ (by norm_num)]; linarith
    linarith
  have h2ρ : 0 < (2 : ℝ) ^ ρ := by positivity
  have hprod : B ^ ρ * (2 + (1 + √5) / (2 * ρ)) < 0.959 := by
    have hφ0 : 0 < 2 + (1 + √5) / (2 * ρ) := by positivity
    calc B ^ ρ * (2 + (1 + √5) / (2 * ρ)) ≤ B ^ (4 / 5 : ℝ) * (2 + 1.25 * 1.618034) :=
          mul_le_mul hBρ hφ hφ0.le (by positivity)
      _ < 0.959 / (2 + 1.25 * 1.618034) * (2 + 1.25 * 1.618034) :=
          mul_lt_mul_of_pos_right hB45 (by norm_num)
      _ = 0.959 := by norm_num
  nlinarith

/-- **STEP-15** (auxiliary). The derivative of a positive power through the logarithmic
derivative: if `f` has derivative `f'` at `x` and `f(x) > 0`, then `f^r` has derivative
`f(x)^r · r f'/f(x)`. -/
theorem hasDerivAt_rpow_logDeriv {f : ℝ → ℝ} {f' x r : ℝ} (hf : HasDerivAt f f' x)
    (hx : 0 < f x) : HasDerivAt (fun y ↦ f y ^ r) (f x ^ r * (r * (f' / f x))) x := by
  have := hf.rpow_const (p := r) (Or.inl hx.ne')
  convert this using 1
  rw [Real.rpow_sub_one hx.ne']
  field_simp

/-- **STEP-15** (auxiliary). On `(0,1)`, `x ↦ ((2−x)/(1−x))^r`, the prize `ω` for `r = ρ`, has
the logarithmic derivative `r/((2−x)(1−x))`. -/
theorem breadth_deriv_ω {x r : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ ((2 - y) / (1 - y)) ^ r)
      (((2 - x) / (1 - x)) ^ r * (r / ((2 - x) * (1 - x)))) x := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h2 : 0 < 2 - x := by linarith [hx.2]
  have hi : HasDerivAt (fun y ↦ (2 - y) / (1 - y)) (1 / (1 - x) ^ 2) x := by
    have := ((hasDerivAt_id' x).const_sub (2 : ℝ)).div ((hasDerivAt_id' x).const_sub (1 : ℝ))
      h1.ne'
    convert this using 1; ring
  convert hasDerivAt_rpow_logDeriv hi (r := r) (by positivity) using 2
  field_simp

/-- **STEP-15** (auxiliary). On `(0,1)`, `x ↦ (c x/(1−x))^r` (`c > 0`), the shape of `λ_O`
for `c = ρ/(1−ρ)`, `r = ρ`, has the logarithmic derivative `r/(x(1−x))`. -/
theorem breadth_deriv_odds {x c r : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) :
    HasDerivAt (fun y ↦ (c * (y / (1 - y))) ^ r)
      ((c * (x / (1 - x))) ^ r * (r / (x * (1 - x)))) x := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h0 := hx.1
  have hi : HasDerivAt (fun y ↦ c * (y / (1 - y))) (c / (1 - x) ^ 2) x := by
    have := ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub (1 : ℝ)) h1.ne').const_mul c
    convert this using 1; ring
  convert hasDerivAt_rpow_logDeriv hi (r := r) (by positivity) using 2
  field_simp

/-- **STEP-15** (auxiliary). On `(0,1)`, `x ↦ (c x/(2−x))^r` (`c > 0`), the wage `w₂` for
`c = ρ/(1−ρ)`, `r = 1−ρ`, has the logarithmic derivative `2r/(x(2−x))`. -/
theorem breadth_deriv_odds2 {x c r : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) :
    HasDerivAt (fun y ↦ (c * (y / (2 - y))) ^ r)
      ((c * (x / (2 - x))) ^ r * (r * 2 / (x * (2 - x)))) x := by
  have h2 : 0 < 2 - x := by linarith [hx.2]
  have h0 := hx.1
  have hi : HasDerivAt (fun y ↦ c * (y / (2 - y))) (2 * c / (2 - x) ^ 2) x := by
    have := ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub (2 : ℝ)) h2.ne').const_mul c
    convert this using 1; ring
  convert hasDerivAt_rpow_logDeriv hi (r := r) (by positivity) using 2
  field_simp

/-- **STEP-15** (auxiliary). On `(0,1)`, with `a ∈ (0,1)`,
`x ↦ ((1−x)/(1−a))^(1−b) (x/a)^b`, the ratio `R` for `a = ν^D`, `b = ν^s` (RES-16), has the
logarithmic derivative `(b−x)/(x(1−x))`. -/
theorem breadth_deriv_R {x a b : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ ((1 - y) / (1 - a)) ^ (1 - b) * (y / a) ^ b)
      (((1 - x) / (1 - a)) ^ (1 - b) * (x / a) ^ b * ((b - x) / (x * (1 - x)))) x := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h0 := hx.1
  have ha1 : 0 < 1 - a := sub_pos.2 ha.2
  have ha0 := ha.1
  have hi1 : HasDerivAt (fun y ↦ (1 - y) / (1 - a)) (-1 / (1 - a)) x := by
    have := ((hasDerivAt_id' x).const_sub (1 : ℝ)).div_const (1 - a)
    convert this using 1
  have hi2 : HasDerivAt (fun y ↦ y / a) (1 / a) x := (hasDerivAt_id x).div_const a
  have := (hasDerivAt_rpow_logDeriv hi1 (r := 1 - b) (by positivity)).mul
    (hasDerivAt_rpow_logDeriv hi2 (r := b) (by positivity))
  convert this using 1
  field_simp
  ring

/-- **STEP-15** (auxiliary; the display "at a zero of `M_O`"). Let `x ∈ (0,1)`, `b = ν^s > 0`,
`R > 0`, `W' ≥ 0` (the derivative of `ω_O`), `λ_O > 0`, `π ≤ 1`, `π < ω_O` and
`ρλ_O > x`. At a zero of `M_O = (1+R)π − Rω_O − λ_O` the derivative
`R(b−x)/(x(1−x)) · (π − ω_O) − RW' − λ_Oρ/(x(1−x))` is negative: times `x(1−x)` it is
`−(b−x)(π−λ_O) − RW'x(1−x) − ρλ_O < (π−λ_O)(x−b) − x < 0`, as `0 < π − λ_O ≤ 1`. -/
theorem breadth_sign_O {x b ρ R W W' l π : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hb : 0 < b)
    (hR : 0 < R) (hW' : 0 ≤ W') (hl : 0 < l) (hπ1 : π ≤ 1) (hπW : π < W) (hρl : x < ρ * l)
    (hzero : (1 + R) * π - R * W - l = 0) :
    R * ((b - x) / (x * (1 - x))) * (π - W) - R * W' - l * (ρ / (x * (1 - x))) < 0 := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have hk : 0 < x * (1 - x) := mul_pos hx.1 h1
  have h0 := hx.1
  have hm : 0 < π - l := by
    have : π - l = R * (W - π) := by linarith
    rw [this]; exact mul_pos hR (sub_pos.2 hπW)
  suffices h : (R * ((b - x) / (x * (1 - x))) * (π - W) - R * W' - l * (ρ / (x * (1 - x)))) *
      (x * (1 - x)) < 0 from by
    by_contra! h'; nlinarith
  have e : (R * ((b - x) / (x * (1 - x))) * (π - W) - R * W' - l * (ρ / (x * (1 - x)))) *
      (x * (1 - x)) = -(b - x) * (π - l) - R * W' * (x * (1 - x)) - ρ * l := by
    field_simp
    linear_combination (b - x) * hzero
  rw [e]
  nlinarith [mul_pos hb hm, mul_nonneg (mul_nonneg hR.le hW') hk.le,
    mul_nonneg hx.1.le (by linarith : (0 : ℝ) ≤ 1 - (π - l))]

/-- **STEP-15** (auxiliary; the display "at a zero of `M_D`"). With the hypotheses of
`breadth_sign_O`, `θ > 0`, `σ > 0`, `w' ≥ 0` (the derivative of `w₂`) and `g > 0` (the gap
`I^D(0) − w^D`): at a zero of `M_D = θσ(π − λ_O) − (1+σR)(ω_O − π)` its derivative is
negative. Times `x(1−x)` it is below `K(x − ρλ_O) < 0` with `K = (1+σR)(ω_O − π)`: the terms
in `w'` and `W'` are nonpositive, `θσλ_Oρ ≥ θσλ_Oρ(π−λ_O) = Kλ_Oρ`, and
`σR(x−b)(ω_O−π) < Kx`. -/
theorem breadth_sign_D {x b ρ R W W' l π θ σ w' g : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hb : 0 < b) (hR : 0 < R) (hW' : 0 ≤ W') (hl : 0 < l) (hπ1 : π ≤ 1) (hπW : π < W)
    (hρl : x < ρ * l) (hθ : 0 < θ) (hσ : 0 < σ) (hw' : 0 ≤ w') (hg : 0 < g)
    (hzero : θ * σ * (π - l) - (1 + σ * R) * (W - π) = 0) :
    -(w' / g) * σ * (π - l) - θ * σ * (l * (ρ / (x * (1 - x)))) -
        σ * (R * ((b - x) / (x * (1 - x)))) * (W - π) - (1 + σ * R) * W' < 0 := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have hk : 0 < x * (1 - x) := mul_pos hx.1 h1
  have h0 := hx.1
  have hK : 0 < (1 + σ * R) * (W - π) := mul_pos (by positivity) (sub_pos.2 hπW)
  have hθσ : 0 < θ * σ := mul_pos hθ hσ
  have hm : 0 < π - l := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hθσ.le h]
  have hm1 : π - l ≤ 1 := by linarith
  suffices h : (-(w' / g) * σ * (π - l) - θ * σ * (l * (ρ / (x * (1 - x)))) -
        σ * (R * ((b - x) / (x * (1 - x)))) * (W - π) - (1 + σ * R) * W') *
      (x * (1 - x)) < 0 from by
    by_contra! h'; nlinarith
  have e : (-(w' / g) * σ * (π - l) - θ * σ * (l * (ρ / (x * (1 - x)))) -
        σ * (R * ((b - x) / (x * (1 - x)))) * (W - π) - (1 + σ * R) * W') * (x * (1 - x)) =
      -(w' / g * σ * (π - l) * (x * (1 - x))) - θ * σ * l * ρ -
        σ * R * (b - x) * (W - π) - (1 + σ * R) * W' * (x * (1 - x)) := by
    field_simp
  rw [e]
  have t1 : 0 ≤ w' / g * σ * (π - l) * (x * (1 - x)) := by positivity
  have t2 : 0 ≤ (1 + σ * R) * W' * (x * (1 - x)) := by positivity
  -- `θσλρ ≥ θσλρ(π − λ) = Kλρ`
  have t3 : (1 + σ * R) * (W - π) * (l * ρ) ≤ θ * σ * l * ρ := by
    have hρ : 0 < ρ := by
      by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl.le h]
    have : θ * σ * (π - l) * (l * ρ) ≤ θ * σ * (l * ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hθσ.le hm1) (by positivity)
    nlinarith
  -- `σR(x − b)(W − π) < σRx(W − π) ≤ Kx`
  have t4 : -(σ * R * (b - x) * (W - π)) < (1 + σ * R) * (W - π) * x := by
    nlinarith [mul_pos (mul_pos (mul_pos hσ hR) hb) (sub_pos.2 hπW),
      mul_pos (sub_pos.2 hπW) hx.1]
  nlinarith [mul_pos hK (by linarith : 0 < ρ * l - x)]

/-- **RES-68** (equation (B.23), `eq:dlnR`). For `ν, v ∈ (0,1)`,
`v ↦ ((1−ν)/(1−v))^(1−b) (ν/v)^b`, the ratio `R` as a function of `v = ν^D` (RES-16), has the
logarithmic derivative `(1−b)/(1−v) − b/v`. -/
theorem capacity_deriv_Rv {v ν b : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun w ↦ ((1 - ν) / (1 - w)) ^ (1 - b) * (ν / w) ^ b)
      (((1 - ν) / (1 - v)) ^ (1 - b) * (ν / v) ^ b * ((1 - b) / (1 - v) - b / v)) v := by
  have h1 : 0 < 1 - v := sub_pos.2 hv.2
  have h0 := hv.1
  have hν1 : 0 < 1 - ν := sub_pos.2 hν.2
  have hν0 := hν.1
  have hi1 : HasDerivAt (fun w ↦ (1 - ν) / (1 - w)) ((1 - ν) / (1 - v) ^ 2) v := by
    have := (hasDerivAt_const v (1 - ν)).div ((hasDerivAt_id' v).const_sub (1 : ℝ)) h1.ne'
    convert this using 1; ring
  have hi2 : HasDerivAt (fun w ↦ ν / w) (-ν / v ^ 2) v := by
    have := (hasDerivAt_const v ν).div (hasDerivAt_id' v) h0.ne'
    convert this using 1; ring
  have := (hasDerivAt_rpow_logDeriv hi1 (r := 1 - b) (by positivity)).mul
    (hasDerivAt_rpow_logDeriv hi2 (r := b) (by positivity))
  convert this using 1
  field_simp
  ring

/-- **STEP-17** (auxiliary; "at a zero of `M_O`"). With `R, c, π, λ_O > 0`, `π < ω_O`,
`π' = −Aπ` with `A > c`, `λ_O' = −kλ_O` with `k ≤ c`, and `∂ ln R = r` with `−r ≤ c`: at a zero
of `M_O`, where `R(ω_O − π) = π − λ_O`, the derivative
`Rr(π − ω_O) + (1+R)π' − λ_O' = −r(π−λ_O) − (1+R)Aπ + kλ_O` is negative, as
`−r(π−λ_O) ≤ c(π−λ_O)`, `Aπ > cπ` and `kλ_O ≤ cλ_O`. -/
theorem capacity_sign_O {R r π ω l A k c : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : 0 < π) (hl : 0 < l)
    (hπω : π < ω) (hA : c < A) (hk : k ≤ c) (hr : -r ≤ c)
    (hzero : (1 + R) * π - R * ω - l = 0) :
    R * r * (π - ω) + (1 + R) * (-A * π) - (-k * l) < 0 := by
  have hm : 0 < π - l := by nlinarith
  have e : R * r * (π - ω) = -r * (π - l) := by linear_combination r * hzero
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hr hm.le, mul_lt_mul_of_pos_right hA hπ,
    mul_le_mul_of_nonneg_right hk hl.le, mul_pos (mul_pos hR (hc.trans hA)) hπ]

/-- **STEP-17** (auxiliary; "at a zero of `M_D` with `θ > 0`"). With the hypotheses of
`capacity_sign_O`, `θ > 0` and `θ' ≤ 0`: at a zero of `M_D = θ(π − λ_O) − (1+R)(ω_O − π)` (at
`τ = δ`, `σ = 1`) the derivative `θ'(π−λ_O) + θ(π' − λ_O') − Rr(ω_O−π) + (1+R)π'` is negative:
`−rR(ω_O−π) ≤ cR(ω_O−π) ≤ cθ(π−λ_O)` and `θ(π' − λ_O') < −cθ(π−λ_O)`. -/
theorem capacity_sign_D {R r π ω l A k c θ θ' : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : 0 < π)
    (hl : 0 < l) (hπω : π < ω) (hA : c < A) (hk : k ≤ c) (hr : -r ≤ c) (hθ : 0 < θ)
    (hθ' : θ' ≤ 0) (hzero : θ * 1 * (π - l) - (1 + 1 * R) * (ω - π) = 0) :
    θ' * (π - l) + θ * (-A * π - (-k * l)) - R * r * (ω - π) + (1 + R) * (-A * π) < 0 := by
  have hK : 0 < (1 + R) * (ω - π) := mul_pos (by linarith) (sub_pos.2 hπω)
  have hm : 0 < π - l := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.le h]
  have hθm : θ * (π - l) = (1 + R) * (ω - π) := by linarith
  have hRω : 0 < R * (ω - π) := mul_pos hR (sub_pos.2 hπω)
  -- `−rR(ω − π) ≤ cR(ω − π) ≤ cθ(π − λ)`
  have t1 : -r * (R * (ω - π)) ≤ c * (θ * (π - l)) := by
    have := mul_le_mul_of_nonneg_right hr hRω.le
    have : c * (R * (ω - π)) ≤ c * (θ * (π - l)) :=
      mul_le_mul_of_nonneg_left (by rw [hθm]; nlinarith) hc.le
    linarith
  -- `θ(−Aπ + kλ) < −cθ(π − λ)`
  have t2 : θ * (-A * π - (-k * l)) < -(c * (θ * (π - l))) := by
    have h1 : A * π > c * π := mul_lt_mul_of_pos_right hA hπ
    have h2 : k * l ≤ c * l := mul_le_mul_of_nonneg_right hk hl.le
    nlinarith [mul_lt_mul_of_pos_left (by linarith : -A * π - (-k * l) < -(c * (π - l))) hθ]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hθ' hm.le, mul_pos (by linarith : (0 : ℝ) < 1 + R)
    (mul_pos (hc.trans hA) hπ)]

/-- **STEP-17** (auxiliary). `∂θ ≤ 0` where `θ > 0`: with the gap `g = I^D(0) − w^D > 0`, its
derivative `g' ≥ 0`, `I^D(0)' ≤ 0` and `I^D(0) > w₂`, the quotient rule gives
`(I^D(0)'g − (I^D(0) − w₂)g')/g² ≤ 0`. -/
theorem capacity_sign_θ {I0 I0' w g g' : ℝ} (hg : 0 < g) (hI : w < I0) (hI' : I0' ≤ 0)
    (hg' : 0 ≤ g') : (I0' * g - (I0 - w) * g') / g ^ 2 ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg (sub_pos.2 hI).le hg']) (by positivity)

/-- **STEP-18** (auxiliary; "at a zero of `M_O`"). With `R, π, λ_O > 0`, `π < ω_O`,
`∂_γ ln π = a > 0` and `∂_γ ln R = b ≤ a`: at a zero of `M_O`, where `R(ω_O − π) = π − λ_O`,
the derivative `Rb(π − ω_O) + (1+R)πa = −b(π−λ_O) + (1+R)πa` exceeds `Rπa > 0`, as
`b(π − λ_O) < aπ`. -/
theorem capital_sign_O {R π ω l a b : ℝ} (hR : 0 < R) (hπ : 0 < π) (hl : 0 < l) (hπω : π < ω)
    (ha : 0 < a) (hb : b ≤ a) (hzero : (1 + R) * π - R * ω - l = 0) :
    0 < R * b * (π - ω) + (1 + R) * (π * a) := by
  have hm : π - l = R * (ω - π) := by linarith
  have hm0 : 0 < π - l := by rw [hm]; exact mul_pos hR (sub_pos.2 hπω)
  have e : R * b * (π - ω) = -(b * (π - l)) := by rw [hm]; ring
  rw [e]
  have : b * (π - l) < a * π := by
    rcases le_or_gt 0 b with h | h
    · calc b * (π - l) ≤ a * (π - l) := mul_le_mul_of_nonneg_right hb hm0.le
        _ < a * π := mul_lt_mul_of_pos_left (by linarith) ha
    · exact (mul_neg_of_neg_of_pos h hm0).trans (mul_pos ha hπ)
  nlinarith [mul_pos (mul_pos hR hπ) ha]

/-- **STEP-18** (auxiliary; "at a zero of `M_D`"). With the hypotheses of `capital_sign_O`
and `θ > 0`: at a zero of `M_D` (at `τ = δ`, `σ = 1`) the derivative
`θπa + (1+R)πa − Rb(ω_O − π)` exceeds `(1+R)πa > 0`, as `Rb(ω_O−π) < θπa`
(`R(ω_O−π) < (1+R)(ω_O−π) = θ(π−λ_O) < θπ`). `ω_O`, `λ_O`, `θ` do not depend on `γ`. -/
theorem capital_sign_D {R π ω l a b θ : ℝ} (hR : 0 < R) (hπ : 0 < π) (hl : 0 < l) (hπω : π < ω)
    (ha : 0 < a) (hb : b ≤ a) (hθ : 0 < θ)
    (hzero : θ * 1 * (π - l) - (1 + 1 * R) * (ω - π) = 0) :
    0 < θ * (π * a) + (1 + R) * (π * a) - R * b * (ω - π) := by
  have hK : 0 < ω - π := sub_pos.2 hπω
  have hθm : θ * (π - l) = (1 + R) * (ω - π) := by linarith
  -- `R(ω − π) < (1+R)(ω − π) = θ(π − λ) < θπ`
  have h1 : R * (ω - π) < θ * π := by nlinarith [mul_pos hθ hl]
  have : R * b * (ω - π) < θ * (π * a) := by
    rcases le_or_gt 0 b with h | h
    · calc R * b * (ω - π) = b * (R * (ω - π)) := by ring
        _ ≤ a * (R * (ω - π)) := mul_le_mul_of_nonneg_right hb (mul_pos hR hK).le
        _ < a * (θ * π) := mul_lt_mul_of_pos_left h1 ha
        _ = θ * (π * a) := by ring
    · have : R * b * (ω - π) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR h) hK
      exact this.trans (by positivity)
  nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 + R) hπ) ha]

/-- **RES-61** (auxiliary). For `ρ ∈ (0,1)` and `π ≤ 1`, `x ↦ ((1+x)^ρ − π)/x` is strictly
decreasing on `(0,∞)`: its derivative has the sign of `π − (1+x)^(ρ−1)(1 + (1−ρ)x)`, which is
negative, since `(1+x)^(1−ρ) < 1 + (1−ρ)x` and `π ≤ 1`. -/
theorem od_size_ratio_strictAntiOn {ρ π : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hπ : π ≤ 1) :
    StrictAntiOn (fun x : ℝ ↦ ((1 + x) ^ ρ - π) / x) (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ ((1 + x) ^ ρ - π) / x)
      ((1 * ρ * (1 + x) ^ (ρ - 1) * x - ((1 + x) ^ ρ - π) * 1) / x ^ 2) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
    have h2 := h1.rpow_const (p := ρ) (Or.inl (by positivity))
    exact (h2.sub_const π).div (hasDerivAt_id' x) hx0.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hx0 : (0 : ℝ) < x := hx
  rw [(hd x hx).deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have h1x : (0 : ℝ) < 1 + x := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + x) ^ (ρ - 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hpow : (1 + x) ^ ρ = u * (1 + x) := by
    rw [hu, Real.rpow_sub_one h1x.ne', div_mul_cancel₀ _ h1x.ne']
  have hinv : u * (1 + x) ^ (1 - ρ) = 1 := by
    rw [hu, ← Real.rpow_add h1x, show ρ - 1 + (1 - ρ) = 0 by ring, Real.rpow_zero]
  have hB : (1 + x) ^ (1 - ρ) < 1 + (1 - ρ) * x :=
    rpow_one_add_lt_one_add_mul_self (by linarith) hx0.ne' (by linarith) (by linarith)
  have hgt : 1 < u * (1 + (1 - ρ) * x) := by
    have := mul_lt_mul_of_pos_left hB hu0; linarith
  rw [hpow, ← hu]
  nlinarith

namespace Params

variable (p : Params)

/-! ### Deterrence and slacks -/

/-- **DEF-24**. The oligarchy's normalised payoff from victory, `ω_O = Π(0,N;P+P_D)/Π(0,N;P)`. -/
noncomputable def ωO (N P PD : ℝ) : ℝ := p.barrierProfit 0 N (P + PD) / p.barrierProfit 0 N P

/-- **DEF-24**. The oligarchy's relative strength `R = s̄^O(N)/s̄^D`, with `s̄^D` the
democracy's full strength at its population `P_D`. -/
noncomputable def relStrengthOD (δ N P PD : ℝ) : ℝ :=
  p.oligFullStrength δ N P / p.demFullStrength δ PD

/-- **DEF-24**. The oligarchy's normalised payoff from defeat by a democracy,
`λ_O = I^D(0)/Π(0,N;P)`. -/
noncomputable def lamO (δ N P : ℝ) : ℝ := p.demIncomeZero δ / p.barrierProfit 0 N P

/-- **DEF-24**. The democracy's willingness to arm (`φ` in the paper),
`θ = (I^D(0) − w₂)/(I^D(0) − w^D)` with `w₂ = w(0,N;P+P_D)`. -/
noncomputable def θ (δ N P PD : ℝ) : ℝ :=
  (p.demIncomeZero δ - p.wage 0 N (P + PD)) / (p.demIncomeZero δ - p.demWage δ)

/-- **DEF-24** (auxiliary). For `0 < N < P` and `P_D > 0`,
`ω_O = [(P + P_D − N)/(P − N)]^ρ > 1` (RES-14). -/
theorem ωO_eq {N P PD : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD) :
    p.ωO N P PD = ((P + PD - N) / (P - N)) ^ p.ρ ∧ 1 < p.ωO N P PD := by
  have hρ := p.ρ_pos
  have hPN : 0 < P - N := sub_pos.2 hNP
  have hQ : N < P + PD := by linarith
  have hQN : 0 < P + PD - N := by linarith
  obtain ⟨W0, -, -⟩ := p.warPayoff_eq hN hNP
  obtain ⟨WQ, -, -⟩ := p.warPayoff_eq hN hQ
  simp only [oligWinPayoff] at W0 WQ
  have hk : 0 < (1 - p.ρ) / p.ρ := div_pos (sub_pos.2 p.ρ_lt_one) hρ
  have hρ1 : 1 - p.ρ ≠ 0 := (sub_pos.2 p.ρ_lt_one).ne'
  have e : p.ωO N P PD = ((P + PD - N) / (P - N)) ^ p.ρ := by
    rw [ωO, W0, WQ, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  refine ⟨e, ?_⟩
  rw [e]
  exact Real.one_lt_rpow (by rw [one_lt_div hPN]; linarith) hρ

/-- **DEF-24** (auxiliary). The democracy's full strength is positive: `s̄^D > 0`. -/
theorem demFullStrength_pos {δ PD : ℝ} (hδ : δ ∈ Ioo 0 1) (hPD : 0 < PD) :
    0 < p.demFullStrength δ PD :=
  p.fullStrength_pos (n := ⟨.dem, PD, δ⟩) ⟨hPD, hδ, trivial⟩

/-- **DEF-24** (auxiliary). `R > 0`. -/
theorem relStrengthOD_pos {δ N P PD : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P)
    (hPD : 0 < PD) : 0 < p.relStrengthOD δ N P PD :=
  div_pos (p.barrierStrength_pos hδ hN hNP) (p.demFullStrength_pos hδ hPD)

/-- **DEF-24**. Under A7, `ω_O = ω` and `R` is the ratio `relStrength` of RES-16; in general
`R = (P/P_D) R₁` with `R₁` that ratio at equal populations. -/
theorem oligDem_objects_eq {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1) :
    p.ωO N P P = p.ω (N / P) ∧ p.relStrengthOD δ N P P = p.relStrength δ N P ∧
      ∀ PD, 0 < PD → p.relStrengthOD δ N P PD = P / PD * p.relStrength δ N P := by
  have hP : 0 < P := hN.trans hNP
  refine ⟨?_, rfl, fun PD hPD ↦ ?_⟩
  · rw [ωO, ← two_mul]; exact (p.ω_lam_eq hN hNP).1
  · rw [relStrengthOD, relStrength, (p.demStrength_eq hδ hPD (p.demFullBudget_pos hδ hPD).le
      le_rfl).2.2, (p.demStrength_eq hδ hP (p.demFullBudget_pos hδ hP).le le_rfl).2.2]
    have h1 : 0 < p.νD δ := (p.νD_eq hδ hP).2.1.1
    have h2 : 0 < 1 - p.νD δ := sub_pos.2 (p.νD_eq hδ hP).2.1.2
    have := p.κ_pos
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hψ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
    have : 0 < (1 - δ) ^ (p.γ * p.η / (1 - p.α * p.η)) := by positivity
    have : 0 < p.ψ δ ^ (-(1 - p.νbar)) := by positivity
    have : 0 < p.νD δ ^ p.νbar := by positivity
    have : 0 < (1 - p.νD δ) ^ (1 - p.νbar) := by positivity
    have := hδ.1
    field_simp

/-- **RES-33** (auxiliary). For `0 < N < P`, `P_D > 0`, `δ ∈ (0,1)`, `τ ∈ [0, δ]` and
`B ∈ [0, B̄^D]`, with `b = B/B̄^D`: the oligarchy is deterred at `(τ, B)` iff
`R(ω_O − π(τ)) ≤ b(π(τ) − λ_O)`, and the democracy iff `b ≤ θσ(τ)R/(1 + σ(τ)R)`. -/
theorem oligDem_deterred_iff {N P PD δ τ B : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Icc 0 δ) (hB : B ∈ Icc 0 (p.demFullBudget δ PD)) :
    ((p.contest (oligDem N P PD δ)).Deterred 0 ![τ, B] ↔
      p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) ≤
        B / p.demFullBudget δ PD * (p.π τ - p.lamO δ N P)) ∧
    ((p.contest (oligDem N P PD δ)).Deterred 1 ![τ, B] ↔
      B / p.demFullBudget δ PD ≤ p.θ δ N P PD * p.σ δ τ * p.relStrengthOD δ N P PD /
        (1 + p.σ δ τ * p.relStrengthOD δ N P PD)) := by
  have hτ1 : τ ∈ Ico 0 1 := ⟨hτ.1, hτ.2.trans_lt hδ.2⟩
  have hBbar := p.demFullBudget_pos hδ hPD
  have hsO : 0 < p.oligFullStrength δ N P := p.barrierStrength_pos hδ hN hNP
  have hsD := p.demFullStrength_pos hδ hPD
  have hPi0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hσ0 := p.σ_nonneg hδ hτ
  obtain ⟨hDS, -, -⟩ := p.demStrength_eq hδ hPD hB.1 hB.2
  obtain ⟨hDI, -, hgap, -⟩ := p.demIncome_eq hδ hPD hB.1 hB.2
  have hσ := p.barrierStrength_div_eq_σ hδ hτ1 hN hNP
  have hI := p.barrierProfit_div_eq_π hτ1 hN hNP
  rw [div_eq_iff hPi0.ne'] at hI
  have hR : p.relStrengthOD δ N P PD = p.oligFullStrength δ N P / p.demFullStrength δ PD := rfl
  obtain ⟨b, hb⟩ : ∃ b, b = B / p.demFullBudget δ PD := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; exact div_nonneg hB.1 hBbar.le
  rw [← hb] at hDS hDI ⊢
  constructor
  · change p.oligFullStrength δ N P / (p.oligFullStrength δ N P + p.demStrength δ B PD) *
        p.oligWinPayoff N (P + PD) + (1 - p.oligFullStrength δ N P /
          (p.oligFullStrength δ N P + p.demStrength δ B PD)) * p.demIncomeZero δ ≤
        p.barrierProfit τ N P ↔ _
    have hW : p.oligWinPayoff N (P + PD) = p.ωO N P PD * p.barrierProfit 0 N P := by
      rw [ωO, div_mul_cancel₀ _ hPi0.ne']; rfl
    have hL : p.demIncomeZero δ = p.lamO δ N P * p.barrierProfit 0 N P := by
      rw [lamO, div_mul_cancel₀ _ hPi0.ne']
    rw [hDS, hW, hL, hI, hR]
    obtain ⟨sO, hsO'⟩ : ∃ s, s = p.oligFullStrength δ N P := ⟨_, rfl⟩
    obtain ⟨sD, hsD'⟩ : ∃ s, s = p.demFullStrength δ PD := ⟨_, rfl⟩
    rw [← hsO', ← hsD']
    rw [← hsO'] at hsO
    rw [← hsD'] at hsD
    have hd : 0 < sO + sD * b := by positivity
    have e : sO / (sO + sD * b) * (p.ωO N P PD * p.barrierProfit 0 N P) +
        (1 - sO / (sO + sD * b)) * (p.lamO δ N P * p.barrierProfit 0 N P) =
        (sO * p.ωO N P PD + sD * b * p.lamO δ N P) / (sO + sD * b) *
          p.barrierProfit 0 N P := by
      field_simp; ring
    rw [e, mul_le_mul_iff_of_pos_right hPi0, div_le_iff₀ hd, div_mul_eq_mul_div,
      div_le_iff₀ hsD]
    constructor <;> intro h <;> nlinarith
  · change p.demFullStrength δ PD / (p.demFullStrength δ PD + p.barrierStrength τ N P) *
        p.demIncomeZero δ + (1 - p.demFullStrength δ PD /
          (p.demFullStrength δ PD + p.barrierStrength τ N P)) * p.oligDefeatPayoff N (P + PD) ≤
        p.demIncome δ B PD ↔ _
    have hs : p.barrierStrength τ N P = p.σ δ τ * p.oligFullStrength δ N P := by
      rw [← hσ, div_mul_cancel₀ _ hsO.ne']
    rw [hs, hDI, hR, θ]
    simp only [oligDefeatPayoff]
    generalize p.wage 0 N (P + PD) = w2
    generalize p.demIncomeZero δ = I0 at hgap ⊢
    generalize p.demWage δ = wD at hgap ⊢
    generalize p.σ δ τ = s at hσ0 ⊢
    generalize p.oligFullStrength δ N P = sO at hsO ⊢
    generalize p.demFullStrength δ PD = sD at hsD ⊢
    have hD : 0 < 1 + s * (sO / sD) := by positivity
    have e1 : sD / (sD + s * sO) = 1 / (1 + s * (sO / sD)) := by field_simp
    have e2 : 1 / (1 + s * (sO / sD)) * I0 + (1 - 1 / (1 + s * (sO / sD))) * w2 =
        (I0 + s * (sO / sD) * w2) / (1 + s * (sO / sD)) := by field_simp; ring
    have e3 : (I0 - w2) / (I0 - wD) * s * (sO / sD) / (1 + s * (sO / sD)) =
        (I0 - w2) * (s * (sO / sD)) / ((I0 - wD) * (1 + s * (sO / sD))) := by
      field_simp
    rw [e1, e2, e3, div_le_iff₀ hD, le_div_iff₀ (mul_pos hgap hD)]
    constructor <;> intro h <;> nlinarith

/-- **RES-33** (Section 4.4, `subsec:olig_dem`, equation (10), `eq:od_budget`). For `0 < N < P`,
`P_D > 0`, `δ ∈ (0,1)`, `τ ∈ [0, δ]` and `b ∈ [0,1]`: the pair `(τ, b B̄^D)` is mutually deterring
iff `π(τ) > λ_O` and `R(ω_O − π(τ))/(π(τ) − λ_O) ≤ b ≤ min{1, θσ(τ)R/(1 + σ(τ)R)}`. -/
theorem oligDem_mutuallyDeterring_iff {N P PD δ τ b : ℝ} (hN : 0 < N) (hNP : N < P)
    (hPD : 0 < PD) (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Icc 0 δ) (hb : b ∈ Icc 0 1) :
    (p.contest (oligDem N P PD δ)).MutuallyDeterring ![τ, b * p.demFullBudget δ PD] ↔
      p.lamO δ N P < p.π τ ∧
      p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) / (p.π τ - p.lamO δ N P) ≤ b ∧
      b ≤ min 1 (p.θ δ N P PD * p.σ δ τ * p.relStrengthOD δ N P PD /
        (1 + p.σ δ τ * p.relStrengthOD δ N P PD)) := by
  have hBbar := p.demFullBudget_pos hδ hPD
  have hB : b * p.demFullBudget δ PD ∈ Icc 0 (p.demFullBudget δ PD) :=
    ⟨mul_nonneg hb.1 hBbar.le, mul_le_of_le_one_left hBbar.le hb.2⟩
  obtain ⟨h0, h1⟩ := p.oligDem_deterred_iff hN hNP hPD hδ hτ hB
  rw [mul_div_cancel_right₀ _ hBbar.ne'] at h0 h1
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hω := (p.ωO_eq hN hNP hPD).2
  have hπ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ.1, hτ.2.trans hδ.2.le⟩
  have hpos : 0 < p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) := mul_pos hR (by linarith)
  have harms : ∀ i, (![τ, b * p.demFullBudget δ PD] : Fin 2 → ℝ) i ∈
      (p.contest (oligDem N P PD δ)).arms i := by
    intro i; fin_cases i
    · exact hτ
    · exact hB
  constructor
  · rintro ⟨-, hdet⟩
    have d0 := h0.1 (hdet 0)
    have d1 := h1.1 (hdet 1)
    have hl : p.lamO δ N P < p.π τ := by
      by_contra! hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.1 (sub_nonpos.2 hle)]
    exact ⟨hl, by rw [div_le_iff₀ (sub_pos.2 hl)]; exact d0, le_min hb.2 d1⟩
  · rintro ⟨hl, hL, hU⟩
    refine ⟨harms, fun i ↦ ?_⟩
    fin_cases i
    · exact h0.2 (by rwa [div_le_iff₀ (sub_pos.2 hl)] at hL)
    · exact h1.2 (hU.trans (min_le_right _ _))

/-- **RES-34** (auxiliary). For `0 < N < P` and `P_D > 0`: `ω_O`, `λ_O` and `θ` do not depend on
`γ`, as the payoffs at a zero tax depend on `ρ` only (RES-14). -/
theorem oligDem_objects_withγ {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (g : ℝ) (h : g ∈ Ioo 0 1) :
    (p.withγ g h).ωO N P PD = p.ωO N P PD ∧
      (p.withγ g h).lamO δ N P = p.lamO δ N P ∧ (p.withγ g h).θ δ N P PD = p.θ δ N P PD := by
  have hP : 0 < P := hN.trans hNP
  have hQ : N < P + PD := by linarith
  have hinv : ∀ Q : ℝ, N < Q →
      (p.withγ g h).barrierProfit 0 N Q = p.barrierProfit 0 N Q ∧
        (p.withγ g h).wage 0 N Q = p.wage 0 N Q := by
    intro Q hNQ
    obtain ⟨a1, a2, -⟩ := (p.withγ g h).warPayoff_eq hN hNQ
    obtain ⟨b1, b2, -⟩ := p.warPayoff_eq hN hNQ
    simp only [oligWinPayoff, oligDefeatPayoff] at a1 a2 b1 b2
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  obtain ⟨e1, e3⟩ := hinv (P + PD) hQ
  obtain ⟨e2, -⟩ := hinv P hNP
  refine ⟨by rw [ωO, ωO, e1, e2], by rw [lamO, lamO, e2]; rfl, ?_⟩
  rw [θ, θ, e3]; rfl

/-- **RES-34** (Appendix B.1, `appendix:preliminaries`, the paragraph “Full mobilisation”,
`par:full_mobilisation`). For `0 < N < P`,
`P_D > 0`, `δ ∈ (0,1)` and free exit at some tax `τ₀ ∈ [0,1)` (A5): `0 < λ_O ≤ I^D(0) ≤ 1` and
`θ < 1 + (1−αη)(1−δ)/δ`; `R` depends on `δ` only through `ν^D`; `ω_O`, `λ_O` and `θ` do not
depend on `γ` (and `ω_O`, `Π(0,N;P)`, `w₂` not on `δ`, as their definitions show); and if
`P_D ≥ P`, then `ω_O ≥ ω > 2^ρ`. -/
theorem oligDem_full_mobilisation {N P PD δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    0 < p.lamO δ N P ∧ p.lamO δ N P ≤ p.demIncomeZero δ ∧ p.demIncomeZero δ ≤ 1 ∧
    p.θ δ N P PD < 1 + (1 - p.α * p.η) * (1 - δ) / δ ∧
    p.relStrengthOD δ N P PD = P / PD * (((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) *
      ((N / P) / p.νD δ) ^ p.νbar) ∧
    (∀ (g : ℝ) (h : g ∈ Ioo 0 1), (p.withγ g h).ωO N P PD = p.ωO N P PD ∧
      (p.withγ g h).lamO δ N P = p.lamO δ N P ∧ (p.withγ g h).θ δ N P PD = p.θ δ N P PD) ∧
    (P ≤ PD → p.ω (N / P) ≤ p.ωO N P PD ∧ (2 : ℝ) ^ p.ρ < p.ω (N / P)) := by
  have hP : 0 < P := hN.trans hNP
  have hQ : N < P + PD := by linarith
  have hδ0 : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hI0 := p.demIncomeZero_pos hδ0
  have hPi0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  obtain ⟨-, hPi1, -, -, -⟩ := p.freeExit_bounds hτ₀ hN hNP hA5
  have hI1 := (p.demIncomeZero_deriv.2.2.2.2 δ hδ).le
  obtain ⟨-, -, hratio⟩ := p.demIncomeZero_sub_demWage
  have hgap := (p.demIncome_eq hδ hPD (p.demFullBudget_pos hδ hPD).le le_rfl).2.2.1
  have hw2 := (p.wage_spec ⟨le_rfl, one_pos⟩ hN hQ).2.2.1
  refine ⟨div_pos hI0 hPi0, div_le_self hI0.le hPi1, hI1, ?_, ?_,
    fun g h ↦ p.oligDem_objects_withγ hN hNP hPD g h, fun hPP ↦ ?_⟩
  · rw [θ, ← hratio δ hδ]
    exact div_lt_div_of_pos_right (by linarith) hgap
  · rw [(p.oligDem_objects_eq hN hNP hδ).2.2 PD hPD, (p.relStrength_eq hδ hN hNP).1]
  · have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
    refine ⟨?_, ((p.ω_lam_props).2.2.2.2.2 _ hν).1⟩
    rw [(p.ωO_eq hN hNP hPD).1, ω]
    have hPN : 0 < P - N := sub_pos.2 hNP
    have e : (2 - N / P) / (1 - N / P) = (P + P - N) / (P - N) := by field_simp; ring
    rw [e]
    have hPPN : 0 < P + P - N := by linarith
    refine Real.rpow_le_rpow (by positivity) ?_ p.ρ_pos.le
    exact div_le_div_of_nonneg_right (by linarith) hPN.le

/-- **DEF-25** (Appendix B.8, `appendix:od_cs`, "Slacks", equation (B.20), `eq:cs_olig`). The
oligarchy's slack at the tax `τ`, `M_O(τ) = (1+R)π(τ) − Rω_O − λ_O`. -/
noncomputable def oligSlack (δ N P PD τ : ℝ) : ℝ :=
  (1 + p.relStrengthOD δ N P PD) * p.π τ - p.relStrengthOD δ N P PD * p.ωO N P PD -
    p.lamO δ N P

/-- **DEF-25** (equation (B.21), `eq:cs_dem`). The democracy's slack at the tax `τ`,
`M_D(τ) = θσ(τ)(π(τ) − λ_O) − (1 + σ(τ)R)(ω_O − π(τ))`. -/
noncomputable def demSlack (δ N P PD τ : ℝ) : ℝ :=
  p.θ δ N P PD * p.σ δ τ * (p.π τ - p.lamO δ N P) -
    (1 + p.σ δ τ * p.relStrengthOD δ N P PD) * (p.ωO N P PD - p.π τ)

/-- **RES-35** (Appendix B.8, `appendix:od_cs`, "Slacks"). The tax `τ` deters if both slacks are
nonnegative. -/
def TaxDeters (δ N P PD τ : ℝ) : Prop := 0 ≤ p.oligSlack δ N P PD τ ∧ 0 ≤ p.demSlack δ N P PD τ

/-- **RES-35**, part 1 (equation (B.24), `eq:slack_identity`). For all values:
`M_O = (π − λ_O) − R(ω_O − π)` and `M_D = θσM_O + (ω_O − π)(σR(θ−1) − 1)`. -/
theorem slack_identity (δ N P PD τ : ℝ) :
    p.oligSlack δ N P PD τ = (p.π τ - p.lamO δ N P) -
        p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) ∧
      p.demSlack δ N P PD τ = p.θ δ N P PD * p.σ δ τ * p.oligSlack δ N P PD τ +
        (p.ωO N P PD - p.π τ) * (p.σ δ τ * p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1) - 1) := by
  constructor <;> · simp only [oligSlack, demSlack]; ring

/-- **RES-68** (proof of Lemma B.12, `lem:od_statics`, before its steps; equation (B.22),
`eq:at_zero`). At a tax `τ ∈ [0, δ]`, with `π = π(τ)` and `σ = σ(τ)`: at a zero of `M_O`,
`ω_O − π = (π − λ_O)/R`, and at a zero of `M_D`, `ω_O − π = θσ(π − λ_O)/(1 + σR)`; hence
`π > λ_O` at a zero of `M_O`, and at a zero of `M_D` if `θ > 0`, as `ω_O > 1 ≥ π`. AUD-12: for
every `P_D > 0`. -/
theorem slack_zero_relations {δ N P PD τ : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P)
    (hPD : 0 < PD) (hτ : τ ∈ Icc 0 δ) :
    (p.oligSlack δ N P PD τ = 0 →
      p.ωO N P PD - p.π τ = (p.π τ - p.lamO δ N P) / p.relStrengthOD δ N P PD ∧
        p.lamO δ N P < p.π τ) ∧
    (p.demSlack δ N P PD τ = 0 →
      p.ωO N P PD - p.π τ = p.θ δ N P PD * p.σ δ τ * (p.π τ - p.lamO δ N P) /
          (1 + p.σ δ τ * p.relStrengthOD δ N P PD) ∧
        (0 < p.θ δ N P PD → p.lamO δ N P < p.π τ)) := by
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hσ := p.σ_nonneg hδ hτ
  have hω := (p.ωO_eq hN hNP hPD).2
  have hπ := p.π_le_one ⟨hτ.1, hτ.2.trans hδ.2.le⟩
  have hgap : 0 < p.ωO N P PD - p.π τ := by linarith
  have h1σR : 0 < 1 + p.σ δ τ * p.relStrengthOD δ N P PD := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [oligSlack] at h
    have e : p.π τ - p.lamO δ N P =
        p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) := by linear_combination h
    refine ⟨by rw [eq_div_iff hR.ne']; linear_combination -h, ?_⟩
    have := mul_pos hR hgap
    linarith
  · rw [demSlack] at h
    have e : p.θ δ N P PD * p.σ δ τ * (p.π τ - p.lamO δ N P) =
        (1 + p.σ δ τ * p.relStrengthOD δ N P PD) * (p.ωO N P PD - p.π τ) := by
      linear_combination h
    refine ⟨by rw [eq_div_iff h1σR.ne']; linear_combination -h, fun hθ ↦ ?_⟩
    have hpos : 0 < p.θ δ N P PD * p.σ δ τ * (p.π τ - p.lamO δ N P) := e ▸ mul_pos h1σR hgap
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hθ.le hσ) (sub_nonpos.2 hle)
    linarith

/-- **RES-68** (equation (B.23), `eq:dlnR`, its bracket). For `δ ∈ (0,1)` and `v = ν^D(δ)`, the
bracket `(1−ν^s)v/(1−v) − ν^s` is positive iff `δ < δ^*`; it is at most
`v/(1−v) ≤ (1−η)/((1−α)η) = (1−ρ)/ρ`, by `ψ(δ) ≥ (1−α)η(1−δ)`, and `(1−ρ)/ρ ≤ 1/2` under (POP).
The logarithmic derivative itself is `capacity_deriv_Rv`. -/
theorem dlnR_bracket {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    (0 < (1 - p.νbar) * (p.νD δ / (1 - p.νD δ)) - p.νbar ↔ δ < p.δstar) ∧
      (1 - p.νbar) * (p.νD δ / (1 - p.νD δ)) - p.νbar ≤ p.νD δ / (1 - p.νD δ) ∧
      p.νD δ / (1 - p.νD δ) ≤ (1 - p.ρ) / p.ρ ∧ (p.POP → (1 - p.ρ) / p.ρ ≤ 1 / 2) := by
  obtain ⟨-, hv, hvr⟩ := p.νD_eq hδ one_pos
  obtain ⟨hanti, hstar, -⟩ := p.prop_strength_part3
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have h1v : 0 < 1 - p.νD δ := sub_pos.2 hv.2
  have hq : 0 ≤ p.νD δ / (1 - p.νD δ) := div_nonneg hv.1.le h1v.le
  refine ⟨?_, by nlinarith [mul_nonneg hb0.le hq], ?_, fun hPOP ↦ ?_⟩
  · have e : (1 - p.νbar) * (p.νD δ / (1 - p.νD δ)) - p.νbar =
        (p.νD δ - p.νbar) / (1 - p.νD δ) := by
      field_simp
      ring
    rw [e, div_pos_iff_of_pos_right h1v, sub_pos, ← hstar]
    exact StrictAntiOn.lt_iff_gt hanti p.δstar_mem hδ
  · have hr : (1 - p.η) / ((1 - p.α) * p.η) = (1 - p.ρ) / p.ρ := by
      have h4 := p.ρ_identities.2.2.2.1
      rw [div_eq_div_iff ha.ne' hρ.ne']
      rw [div_eq_div_iff hρ1.ne' hη1.ne'] at h4
      linarith
    have hψ := p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩
    rw [hvr, ← hr, div_le_div_iff₀ hψ.1 ha]
    have := mul_le_mul_of_nonneg_left hψ.2.1 hη1.le
    nlinarith [this]
  · have h : (4 : ℝ) / 5 ≤ p.ρ := hPOP
    rw [div_le_iff₀ hρ]
    linarith

/-- **RES-35**, part 2. For `0 < N < P`, `P_D > 0`, `δ ∈ (0,1)` and `τ ∈ [0, δ]`: some
`b ∈ [0,1]` makes `(τ, b B̄^D)` mutually deterring iff `τ` deters, and then the least such `b`
is `R(ω_O − π(τ))/(π(τ) − λ_O)`. There is peace iff some `τ ∈ [0, δ]` deters. -/
theorem taxDeters_iff {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) :
    (∀ τ ∈ Icc 0 δ,
      ((∃ b ∈ Icc (0 : ℝ) 1,
          (p.contest (oligDem N P PD δ)).MutuallyDeterring ![τ, b * p.demFullBudget δ PD]) ↔
        p.TaxDeters δ N P PD τ) ∧
      (p.TaxDeters δ N P PD τ →
        IsLeast {b | b ∈ Icc 0 1 ∧
            (p.contest (oligDem N P PD δ)).MutuallyDeterring ![τ, b * p.demFullBudget δ PD]}
          (p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) / (p.π τ - p.lamO δ N P)))) ∧
    ((p.contest (oligDem N P PD δ)).Peace ↔ ∃ τ ∈ Icc 0 δ, p.TaxDeters δ N P PD τ) := by
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hω := (p.ωO_eq hN hNP hPD).2
  have hBbar := p.demFullBudget_pos hδ hPD
  -- for a deterring `τ`, the least budget share `L` lies in `[0,1]` and is deterring
  have key : ∀ τ ∈ Icc 0 δ, p.TaxDeters δ N P PD τ →
      p.lamO δ N P < p.π τ ∧
      p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) / (p.π τ - p.lamO δ N P) ∈ Icc 0 1 ∧
      (p.contest (oligDem N P PD δ)).MutuallyDeterring
        ![τ, p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) / (p.π τ - p.lamO δ N P) *
          p.demFullBudget δ PD] := by
    intro τ hτ ⟨hMO, hMD⟩
    have hπ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ.1, hτ.2.trans hδ.2.le⟩
    have hσ0 := p.σ_nonneg hδ hτ
    rw [(p.slack_identity δ N P PD τ).1] at hMO
    have hpos : 0 < p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) := mul_pos hR (by linarith)
    have hl : p.lamO δ N P < p.π τ := by linarith
    have hd := sub_pos.2 hl
    have hL1 : p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) / (p.π τ - p.lamO δ N P) ≤ 1 := by
      rw [div_le_one hd]; linarith
    have hLmem : p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) / (p.π τ - p.lamO δ N P) ∈
        Icc 0 1 := ⟨(div_pos hpos hd).le, hL1⟩
    refine ⟨hl, hLmem, (p.oligDem_mutuallyDeterring_iff hN hNP hPD hδ hτ hLmem).2 ⟨hl, le_rfl,
      le_min hL1 ?_⟩⟩
    have hD : 0 < 1 + p.σ δ τ * p.relStrengthOD δ N P PD := by positivity
    rw [div_le_div_iff₀ hd hD]
    simp only [demSlack] at hMD
    nlinarith
  have fwd : ∀ τ ∈ Icc 0 δ, ∀ b ∈ Icc (0 : ℝ) 1,
      (p.contest (oligDem N P PD δ)).MutuallyDeterring ![τ, b * p.demFullBudget δ PD] →
      p.TaxDeters δ N P PD τ := by
    intro τ hτ b hb hmd
    obtain ⟨hl, hL, hU⟩ := (p.oligDem_mutuallyDeterring_iff hN hNP hPD hδ hτ hb).1 hmd
    have hd := sub_pos.2 hl
    have hσ0 := p.σ_nonneg hδ hτ
    have hD : 0 < 1 + p.σ δ τ * p.relStrengthOD δ N P PD := by positivity
    have hLU := hL.trans (hU.trans (min_le_right _ _))
    have hL1 := hL.trans (hU.trans (min_le_left _ _))
    rw [div_le_one hd] at hL1
    rw [div_le_div_iff₀ hd hD] at hLU
    refine ⟨by rw [(p.slack_identity δ N P PD τ).1]; linarith, ?_⟩
    simp only [demSlack]
    nlinarith
  refine ⟨fun τ hτ ↦ ⟨⟨fun ⟨b, hb, hmd⟩ ↦ fwd τ hτ b hb hmd,
    fun h ↦ ⟨_, (key τ hτ h).2.1, (key τ hτ h).2.2⟩⟩,
    fun h ↦ ⟨⟨(key τ hτ h).2.1, (key τ hτ h).2.2⟩, fun b ⟨hb, hmd⟩ ↦
      ((p.oligDem_mutuallyDeterring_iff hN hNP hPD hδ hτ hb).1 hmd).2.1⟩⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨a, harms, hdet⟩
    have ha0 : a 0 ∈ Icc 0 δ := harms 0
    have ha1 : a 1 ∈ Icc 0 (p.demFullBudget δ PD) := harms 1
    have hb : a 1 / p.demFullBudget δ PD ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha1.1 hBbar.le, (div_le_one hBbar).2 ha1.2⟩
    have ha : a = ![a 0, a 1 / p.demFullBudget δ PD * p.demFullBudget δ PD] := by
      rw [div_mul_cancel₀ _ hBbar.ne']
      ext i; fin_cases i <;> rfl
    refine ⟨a 0, ha0, fwd (a 0) ha0 _ hb ?_⟩
    rw [← ha]
    exact ⟨harms, hdet⟩
  · rintro ⟨τ, hτ, h⟩
    exact ⟨_, (key τ hτ h).2.2⟩

/-- **RES-35** (auxiliary). `σ` is continuous on `[0, δ]` at every capacity `δ ∈ (0,1)`,
without A3: it is `s(·,1;2)/s̄^O(1)` there (RES-22, RES-08). -/
theorem σ_continuousOn {δ : ℝ} (hδ : δ ∈ Ioo 0 1) : ContinuousOn (p.σ δ) (Icc 0 δ) := by
  have hs := p.barrierStrength_pos hδ one_pos one_lt_two
  have hc := (p.barrierStrength_peak one_pos one_lt_two).1.mono
    (fun t (ht : t ∈ Icc 0 δ) ↦ (⟨ht.1, ht.2.trans_lt hδ.2⟩ : t ∈ Ico (0 : ℝ) 1))
  refine (hc.div_const (p.oligFullStrength δ 1 2)).congr fun t ht ↦ ?_
  exact (p.barrierStrength_div_eq_σ hδ ⟨ht.1, ht.2.trans_lt hδ.2⟩ one_pos one_lt_two).symm

/-- **RES-35**, parts 3 and 4. A deterring `τ ∈ [0, δ]` has `θ > 0`, `π(τ) > λ_O` and `τ > 0`;
`M_D(0) = −(ω_O − 1) < 0`; `M_O` is continuous and strictly decreasing on `[0, δ]`, and `M_D`
is continuous there, without A3. -/
theorem taxDeters_props {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) :
    (∀ τ ∈ Icc 0 δ, p.TaxDeters δ N P PD τ →
      0 < p.θ δ N P PD ∧ p.lamO δ N P < p.π τ ∧ 0 < τ) ∧
    p.demSlack δ N P PD 0 = -(p.ωO N P PD - 1) ∧ p.demSlack δ N P PD 0 < 0 ∧
    ContinuousOn (p.oligSlack δ N P PD) (Icc 0 δ) ∧
    StrictAntiOn (p.oligSlack δ N P PD) (Icc 0 δ) ∧
    ContinuousOn (p.demSlack δ N P PD) (Icc 0 δ) := by
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hω := (p.ωO_eq hN hNP hPD).2
  have hσ00 : p.σ δ 0 = 0 := by simp [σ]
  have hπ0 : p.π 0 = 1 := p.π_props.2.2.1
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hδ.2.le
  have hπc : ContinuousOn p.π (Icc 0 δ) := p.π_props.1.mono hsub
  have hσc := p.σ_continuousOn hδ
  have hMD0 : p.demSlack δ N P PD 0 = -(p.ωO N P PD - 1) := by
    simp only [demSlack, hσ00, hπ0]; ring
  refine ⟨fun τ hτ ⟨hMO, hMD⟩ ↦ ?_, hMD0, by rw [hMD0]; linarith, ?_, ?_, ?_⟩
  · have hπ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ.1, hτ.2.trans hδ.2.le⟩
    have hσ0 := p.σ_nonneg hδ hτ
    rw [(p.slack_identity δ N P PD τ).1] at hMO
    have hRω : 0 < p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) := mul_pos hR (by linarith)
    have hl : p.lamO δ N P < p.π τ := by linarith
    simp only [demSlack] at hMD
    have hpos : 0 < (1 + p.σ δ τ * p.relStrengthOD δ N P PD) * (p.ωO N P PD - p.π τ) :=
      mul_pos (by positivity) (by linarith)
    have hθσ : 0 < p.θ δ N P PD * p.σ δ τ := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_pos.2 hl).le]
    have hσpos : 0 < p.σ δ τ := by
      rcases hσ0.eq_or_lt with h | h
      · rw [← h, mul_zero] at hθσ; exact absurd hθσ (lt_irrefl 0)
      · exact h
    refine ⟨pos_of_mul_pos_left hθσ hσ0, hl, ?_⟩
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h, hσ00] at hσpos; exact absurd hσpos (lt_irrefl 0)
    · exact h
  · exact ((continuousOn_const.mul hπc).sub continuousOn_const).sub continuousOn_const
  · intro x hx y hy hxy
    have := p.π_props.2.1 (hsub hx) (hsub hy) hxy
    simp only [oligSlack]
    nlinarith
  · exact ((continuousOn_const.mul hσc).mul (hπc.sub continuousOn_const)).sub
      ((continuousOn_const.add (hσc.mul continuousOn_const)).mul (continuousOn_const.sub hπc))

/-! ### An oligarchy that taxes at capacity -/

/-- **DEF-26** (Section 4.4.1, `subsubsec:od_peace`). The oligarchy taxes at capacity, so that its
armament is `δ`: it and a democracy are at peace if `δ` and some budget are mutually deterring.
AUD-08: the paper's "let the oligarchy tax at capacity", encoded by the armament `δ`. -/
def CapacityPeace (δ N P PD : ℝ) : Prop :=
  ∃ B, (p.contest (oligDem N P PD δ)).MutuallyDeterring ![δ, B]

/-- **RES-37** (Appendix B.8, `appendix:od_cs`, Lemma B.11, `lem:tax_cap`).
`Φ(τ) = π(τ)(2 + (1−αη)(1−τ)/τ)`. -/
noncomputable def Φ (τ : ℝ) : ℝ := p.π τ * (2 + (1 - p.α * p.η) * (1 - τ) / τ)

/-- **RES-37**, part 1; **STEP-49** (step `step:lem:tax_cap:ineq` of the proof, whose claim is
this part). Assume free exit and `P_D ≥ P`. If `τ ∈ (0, δ]`, `θ > 0` and
`M_D(τ) ≥ 0`, then `Φ(τ) > 2^ρ`, provided A3 (`δ ≤ τ^s`) holds or `τ = δ`. The proof uses A3
only for `σ(τ) ≤ 1`, which also holds at `τ = δ` for every capacity (`σ_self`); the case
`τ = δ` without A3 is what STEP-17 uses. The lemma's (POP) is not needed for this part. -/
theorem lem_tax_cap_part1 {N P PD δ τ₀ τ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hPPD : P ≤ PD) (hδ : δ ∈ Ioo 0 1) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) (hτ : τ ∈ Ioc 0 δ)
    (hδτ : δ ≤ p.τs ∨ τ = δ) (hθ : 0 < p.θ δ N P PD) (hMD : 0 ≤ p.demSlack δ N P PD τ) :
    (2 : ℝ) ^ p.ρ < p.Φ τ := by
  have hP : 0 < P := hN.trans hNP
  have hPD : 0 < PD := hP.trans_le hPPD
  have hτ1 : τ ∈ Icc 0 δ := ⟨hτ.1.le, hτ.2⟩
  have hτ01 : τ ∈ Ico 0 1 := ⟨hτ.1.le, hτ.2.trans_lt hδ.2⟩
  obtain ⟨hl0, -, -, hθb, -, -, hωb⟩ := p.oligDem_full_mobilisation hN hNP hPD hδ hτ₀ hA5
  obtain ⟨hωω, hω2⟩ := hωb hPPD
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hπ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ01.1, hτ01.2.le⟩
  have hπ0 := p.π_pos hτ01
  have hω1 := (p.ωO_eq hN hNP hPD).2
  -- `σ(τ) ∈ (0, 1]`
  have hσ0 : 0 < p.σ δ τ := by
    have h1τ : 0 < 1 - τ := sub_pos.2 hτ01.2
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hψτ := (p.ψ_bounds ⟨hτ01.1, hτ01.2.le⟩).1
    have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
    have := hτ.1; have := hδ.1
    rw [σ]; positivity
  have hσ1 : p.σ δ τ ≤ 1 := by
    rcases hδτ with hs | he
    · obtain ⟨-, hm, -, h1, -⟩ := p.σ_props hδ hs
      rw [← h1]; exact hm.monotoneOn hτ1 ⟨hδ.1.le, le_rfl⟩ hτ.2
    · rw [he, p.σ_self hδ]
  -- `θσ(π − λ_O) ≥ (1 + σR)(ω_O − π) > ω_O − π`, and the left side is below `θπ`
  simp only [demSlack] at hMD
  have hgap : 0 < p.ωO N P PD - p.π τ := by linarith
  have h1 : p.ωO N P PD - p.π τ < p.θ δ N P PD * p.π τ := by
    have hθσ : p.θ δ N P PD * p.σ δ τ ≤ p.θ δ N P PD := mul_le_of_le_one_right hθ.le hσ1
    have hpl : 0 < p.π τ - p.lamO δ N P := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hθ hσ0).le h, mul_pos hσ0 hR]
    nlinarith [mul_pos (mul_pos hσ0 hR) hgap, mul_le_mul_of_nonneg_right hθσ hpl.le]
  -- `θ < 1 + (1−αη)(1−δ)/δ ≤ 1 + (1−αη)(1−τ)/τ`
  have hd := p.one_sub_αη_pos
  have hθτ : p.θ δ N P PD < 1 + (1 - p.α * p.η) * (1 - τ) / τ := by
    refine hθb.trans_le ?_
    have : (1 - δ) / δ ≤ (1 - τ) / τ := by
      rw [div_le_div_iff₀ hδ.1 hτ.1]; nlinarith [hτ.2]
    have := mul_le_mul_of_nonneg_left this hd.le
    rw [mul_div_assoc, mul_div_assoc]; linarith
  rw [Φ]
  nlinarith

/-- **STEP-50** (auxiliary). For `ρ, y > 0`, `e^(−y)(y/ρ)^ρ = e^(−y + ρ ln y)/ρ^ρ`. -/
theorem exp_neg_mul_div_rpow {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 < y) :
    Real.exp (-y) * (y / ρ) ^ ρ = Real.exp (-y + ρ * Real.log y) / ρ ^ ρ := by
  rw [Real.exp_add, Real.div_rpow hy.le hρ.le, Real.rpow_def_of_pos hy, mul_comm (Real.log y) ρ]
  ring

/-- **STEP-50** (auxiliary). `x ↦ e^(−x)(x/ρ)^ρ` is monotone on `(0, ρ]`: for `x ≤ y ≤ ρ`,
`ρ ln(y/x) ≥ ρ(1 − x/y) ≥ y − x`. -/
theorem taxcap_h_mono {ρ x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyρ : y ≤ ρ) :
    Real.exp (-x) * (x / ρ) ^ ρ ≤ Real.exp (-y) * (y / ρ) ^ ρ := by
  have hy : 0 < y := hx.trans_le hxy
  have hρ : 0 < ρ := hy.trans_le hyρ
  rw [exp_neg_mul_div_rpow hρ hx, exp_neg_mul_div_rpow hρ hy]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  -- `ρ ln(y/x) ≥ ρ(1 − x/y) ≥ y − x`
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at h1
  have h2 : y - x ≤ ρ * (1 - x / y) := by
    rw [one_sub_div hy.ne', mul_div_assoc', le_div_iff₀ hy]
    nlinarith
  nlinarith

/-- **STEP-50** (auxiliary; Lemma B.11, `lem:tax_cap`). For `ρ ∈ [4/5, 1)` and
`x ≥ x₀ = cρ`, `c = (√5−1)/2`: `g₁(x) = e^(−x)(x/ρ)^ρ(2 + 1/x) ≤ g₁(x₀)`. The logarithmic
derivative of `g₁` is `−n(x)/(x(2x+1))` with `n(x) = 2x² − (2ρ−1)x + 1 − ρ ≥ 0` on `[x₀, ∞)`. -/
theorem taxcap_g1_le {ρ x : ℝ} (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1) (hx : (√5 - 1) / 2 * ρ ≤ x) :
    Real.exp (-x) * (x / ρ) ^ ρ * (2 + x⁻¹) ≤
      Real.exp (-((√5 - 1) / 2 * ρ)) * ((√5 - 1) / 2 * ρ / ρ) ^ ρ *
        (2 + ((√5 - 1) / 2 * ρ)⁻¹) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hρpos : 0 < ρ := by linarith
  have hs1 : 2.2360679 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs2 : √5 < 2.236068 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, c = (√5 - 1) / 2 := ⟨_, rfl⟩
  rw [← hc] at hx ⊢
  have hc1 : 0.6180339 < c := by rw [hc]; linarith
  have hc2 : c < 0.618034 := by rw [hc]; linarith
  have hcc : c ^ 2 = 1 - c := by rw [hc]; ring_nf; rw [hsq]; ring
  have hx0 : 0 < c * ρ := by positivity
  have hxpos : 0 < x := hx0.trans_le hx
  -- `ℓ(y) = −y + ρ ln y + ln(2 + 1/y)` is antitone on `[cρ, ∞)`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ → ℝ, ℓ = fun y ↦ -y + ρ * Real.log y + Real.log (2 + y⁻¹) :=
    ⟨_, rfl⟩
  have hderiv : ∀ y : ℝ, 0 < y →
      HasDerivAt ℓ (-(2 * y ^ 2 - (2 * ρ - 1) * y + 1 - ρ) / (y * (2 * y + 1))) y := by
    intro y hy
    rw [hℓ]
    have h1 := ((hasDerivAt_id y).neg.add ((Real.hasDerivAt_log hy.ne').const_mul ρ)).add
      (((hasDerivAt_inv hy.ne').const_add 2).log (by positivity))
    refine h1.congr_deriv ?_
    field_simp
    ring
  have hanti : AntitoneOn ℓ (Ici (c * ρ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun y hy ↦ (hderiv y (hx0.trans_le hy)).continuousAt.continuousWithinAt
    · exact fun y hy ↦ (hderiv y (hx0.trans_le (interior_subset hy))).differentiableAt
        |>.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : 0 < y := hx0.trans hy
      rw [(hderiv y hy0).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rw [neg_nonpos]
      have hd : 0 < y - c * ρ := sub_pos.2 hy
      nlinarith [mul_pos hd hρpos, sq_nonneg (y - c * ρ), mul_pos hρpos (sub_pos.2 hρ1),
        mul_pos (mul_pos hρpos hρpos) (sub_pos.2 hρ1)]
  have hG : ∀ y : ℝ, 0 < y →
      Real.exp (-y) * (y / ρ) ^ ρ * (2 + y⁻¹) = Real.exp (ℓ y) / ρ ^ ρ := by
    intro y hy
    rw [exp_neg_mul_div_rpow hρpos hy, hℓ]
    simp only
    rw [Real.exp_add (-y + ρ * Real.log y), Real.exp_log (by positivity)]
    ring
  rw [hG x hxpos, hG (c * ρ) hx0]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.2 (hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx)) (by positivity)

/-- **STEP-50** (auxiliary). The bound at the root of `ε_τ = ρ`, over abstract reals: for
`ρ ∈ [4/5, 1)`, `τ, x, π₀ > 0` with `π₀ ≤ e^(−x)(x/ρ)^ρ` and `ρ(ρ−x)(1−τ) < x²`,
`π₀(2 + (1−τ)/x) < 2^ρ`: for `x ≥ x₀` use `(1−τ)/x < 1/x` and `taxcap_g1_le`; for `x < x₀`,
`(1−τ)/x < x/(ρ(ρ−x)) ≤ 1/x₀` and `taxcap_h_mono`; then `g₁(x₀) < 0.959 · 2^ρ`
(`lem_tax_cap_ratio`). -/
theorem taxcap_root_bound {ρ τ x π0 : ℝ} (hρI : ρ ∈ Ico (4 / 5 : ℝ) 1) (hτ : 0 < τ)
    (hx0 : 0 < x) (hπpos : 0 < π0) (hπle : π0 ≤ Real.exp (-x) * (x / ρ) ^ ρ)
    (hineq : ρ * (ρ - x) * (1 - τ) < x ^ 2) : π0 * (2 + (1 - τ) / x) < (2 : ℝ) ^ ρ := by
  have hρ : 0 < ρ := by linarith [hρI.1]
  have hs1 : 2.2360679 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs2 : √5 < 2.236068 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, c = (√5 - 1) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c < 1 := by rw [hc]; linarith
  have hcc : c ^ 2 = 1 - c := by rw [hc]; ring_nf; rw [hsq]; ring
  have hg1 : Real.exp (-(c * ρ)) * (c * ρ / ρ) ^ ρ * (2 + (c * ρ)⁻¹) <
      (2 : ℝ) ^ ρ := by
    have h := lem_tax_cap_ratio hρI
    rw [← hc] at h
    have e1 : c * ρ / ρ = c := by field_simp
    have hcinv : c * ((1 + √5) / 2) = 1 := by rw [hc]; ring_nf; rw [hsq]; norm_num
    have e2 : (c * ρ)⁻¹ = (1 + √5) / (2 * ρ) := by
      rw [mul_inv, inv_eq_of_mul_eq_one_right hcinv]; field_simp
    rw [e1, e2]
    have : (0 : ℝ) < (2 : ℝ) ^ ρ := by positivity
    linarith
  have hx0ρ : c * ρ < ρ := by nlinarith
  rcases le_or_gt (c * ρ) x with hcx | hcx
  · -- `x ≥ x₀`: `(1−τ)/x < 1/x`, and `g₁` falls on `[x₀, ∞)`
    have h1 : (1 - τ) / x < x⁻¹ := by
      rw [← one_div]; exact div_lt_div_of_pos_right (by linarith [hτ]) hx0
    have := taxcap_g1_le hρI (by subst hc; exact hcx)
    rw [← hc] at this
    calc π0 * (2 + (1 - τ) / x) = π0 * (2 + (1 - τ) / x) := rfl
      _ < π0 * (2 + x⁻¹) := mul_lt_mul_of_pos_left ((add_lt_add_iff_left 2).2 h1) hπpos
      _ ≤ Real.exp (-x) * (x / ρ) ^ ρ * (2 + x⁻¹) :=
          mul_le_mul_of_nonneg_right hπle (by positivity)
      _ ≤ _ := this
      _ < _ := hg1
  · -- `x < x₀`: `(1−τ)/x < x/(ρ(ρ−x)) ≤ 1/x₀`, and `e^(−x)(x/ρ)^ρ` rises on `(0, ρ]`
    have hρx : 0 < ρ - x := by linarith only [hcx, hx0ρ]
    have h1 : (1 - τ) / x < x / (ρ * (ρ - x)) := by
      rw [div_lt_div_iff₀ hx0 (by positivity)]; nlinarith [hineq]
    have h2 : x / (ρ * (ρ - x)) ≤ (c * ρ)⁻¹ := by
      have hρc : 0 < ρ - c * ρ := by linarith
      have e : (c * ρ)⁻¹ = c * ρ / (ρ * (ρ - c * ρ)) := by
        field_simp; nlinarith [hcc]
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hρ hρ, mul_pos hρ (sub_pos.2 hcx)]
    have h3 := taxcap_h_mono hx0 hcx.le hx0ρ.le
    have hA : 0 ≤ 2 + (c * ρ)⁻¹ := by positivity
    calc π0 * (2 + (1 - τ) / x) = π0 * (2 + (1 - τ) / x) := rfl
      _ < π0 * (2 + (c * ρ)⁻¹) :=
          mul_lt_mul_of_pos_left ((add_lt_add_iff_left 2).2 (h1.trans_le h2)) hπpos
      _ ≤ Real.exp (-x) * (x / ρ) ^ ρ * (2 + (c * ρ)⁻¹) :=
          mul_le_mul_of_nonneg_right hπle hA
      _ ≤ Real.exp (-(c * ρ)) * (c * ρ / ρ) ^ ρ * (2 + (c * ρ)⁻¹) :=
          mul_le_mul_of_nonneg_right h3 hA
      _ < _ := hg1

/-- **STEP-50** (auxiliary). `Φ` is strictly decreasing on `(0,1)`, a product of positive
strictly decreasing factors. -/
theorem Φ_strictAntiOn : StrictAntiOn p.Φ (Ioo 0 1) := by
  have hd := p.one_sub_αη_pos
  intro x hx y hy hxy
  have hπ := p.π_props.2.1 ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
  have hπy := p.π_pos ⟨hy.1.le, hy.2⟩
  have hA : (1 - p.α * p.η) * (1 - y) / y < (1 - p.α * p.η) * (1 - x) / x := by
    rw [div_lt_div_iff₀ hy.1 hx.1]; nlinarith [mul_pos hd (sub_pos.2 hxy)]
  have hAy : 0 ≤ (1 - p.α * p.η) * (1 - y) / y := by
    have := sub_pos.2 hy.2; have := hy.1; positivity
  simp only [Φ]
  exact mul_lt_mul'' hπ (by linarith) hπy.le (by linarith)

/-- **STEP-51** (auxiliary). For `τ ∈ (0,1)`, `ε_τ(τ) ≥ τ/(1−αη)`: the difference is
`ρ(1 − (1−τ)ψ(0)/ψ(τ)) ≥ 0`. -/
theorem ετ_ge {τ : ℝ} (hτ : τ ∈ Ioo 0 1) : τ / (1 - p.α * p.η) ≤ p.ετ τ := by
  have hd := p.one_sub_αη_pos
  have hρ := p.ρ_pos
  obtain ⟨hψ, -, -, hψ0⟩ := p.ψ_bounds ⟨hτ.1.le, hτ.2.le⟩
  have hid := (p.ψ_identities τ).2.2.1
  have hψ00 := (p.ψ_identities τ).1
  -- `ε_τ − τ/(1−αη) = ρ(1 − (1−τ)ψ(0)/ψ(τ)) ≥ 0`
  have e : p.ετ τ - τ / (1 - p.α * p.η) = p.ρ * (1 - (1 - τ) * p.ψ 0 / p.ψ τ) := by
    have h1 : τ * p.ψ' = p.ψ τ - p.ψ 0 := by rw [hψ00]; linarith
    rw [ετ, c1, show τ * (1 - τ) * p.ψ' = (1 - τ) * (τ * p.ψ') by ring, h1]
    field_simp
    ring
  have : (1 - τ) * p.ψ 0 / p.ψ τ ≤ 1 := by
    rw [div_le_one hψ]; linarith
  nlinarith

/-- **STEP-50** (auxiliary). Assume (POP). At `τ ∈ (0,1)` with `ε_τ(τ) = ρ`: `τψ(τ) = ψ₀²(1−τ)`
(`ψ₀ = (1−α)η`), so `π(τ) = (1−τ)^(1/(1−αη))(τ/ψ₀)^ρ ≤ e^(−x)(x/ρ)^ρ` with `x = τ/(1−αη)`;
`γ > 0` gives `ρ(ρ−x)(1−τ) < x²`; hence `Φ(τ) < 2^ρ` (`taxcap_root_bound`). -/
theorem Φ_lt_at_root (hPOP : p.POP) {τ : ℝ} (hτ : τ ∈ Ioo 0 1) (hε : p.ετ τ = p.ρ) :
    p.Φ τ < (2 : ℝ) ^ p.ρ := by
  have hρ := p.ρ_pos
  have hρ1 := p.ρ_lt_one
  have hd := p.one_sub_αη_pos
  have hg := p.γ_pos
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  obtain ⟨hψ, -, -, -⟩ := p.ψ_bounds ⟨hτ.1.le, hτ.2.le⟩
  set k := 1 - p.α * p.η with hk
  set ψ0 := (1 - p.α) * p.η with hψ0def
  have hψ0k : ψ0 = p.ρ * k := (p.ρ_identities).2.1
  have hψ0 : 0 < ψ0 := by rw [hψ0k]; positivity
  have hid0 := (p.ψ_identities τ).1
  have hid1 := (p.ψ_identities τ).2.1
  have hid2 := (p.ψ_identities τ).2.2.1
  -- from `ε_τ = ρ`: `τψ(τ) = ψ₀²(1−τ)`
  have key : τ * p.ψ τ = ψ0 ^ 2 * (1 - τ) := by
    have h1 : τ * p.ψ' = p.ψ τ - ψ0 := by rw [hψ0def, ← hid0]; linarith
    have e1 : p.ετ τ = (1 / k + p.ρ) * τ + p.ρ * ((1 - τ) * (p.ψ τ - ψ0) / p.ψ τ) := by
      rw [ετ, c1, ← h1]; ring
    rw [e1] at hε
    have e2 : ((1 / k + p.ρ) * τ + p.ρ * ((1 - τ) * (p.ψ τ - ψ0) / p.ψ τ)) * (k * p.ψ τ) =
        p.ρ * (k * p.ψ τ) := by rw [hε]
    field_simp at e2
    rw [hψ0k] at e2 ⊢
    nlinarith [e2]
  -- `π(τ) = (1−τ)^(1/k) (τ/ψ₀)^ρ ≤ e^(−x) (x/ρ)^ρ` with `x = τ/k`
  obtain ⟨x, hx⟩ : ∃ x, x = τ / k := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact div_pos hτ.1 hd
  have hxρ : x / p.ρ = τ / ψ0 := by rw [hx, hψ0k]; field_simp
  have hbase : (1 - p.α) * p.η * (1 - τ) / p.ψ τ = τ / ψ0 := by
    rw [← hψ0def, div_eq_div_iff hψ.ne' hψ0.ne']; nlinarith [key]
  have hπeq : p.π τ = p.demWage τ * (x / p.ρ) ^ p.ρ := by
    rw [π, hbase, hxρ]; rfl
  have hw := (p.π_decline ⟨hτ.1.le, hτ.2⟩).2.2.2.2.1
  rw [← hk, ← hx] at hw
  have hπle : p.π τ ≤ Real.exp (-x) * (x / p.ρ) ^ p.ρ := by
    rw [hπeq]; exact mul_le_mul_of_nonneg_right hw (by positivity)
  have hπpos := p.π_pos ⟨hτ.1.le, hτ.2⟩
  -- `Φ(τ) = π(τ)(2 + (1−τ)/x)`
  have hΦ : p.Φ τ = p.π τ * (2 + (1 - τ) / x) := by
    rw [Φ, ← hk, hx]; congr 2; field_simp
  -- `ρ(ρ−x)(1−τ) < x²`, from `ψ(τ) < ψ₀(1−τ) + τ` (`γ > 0`)
  have hψlt : p.ψ τ < ψ0 * (1 - τ) + τ := by rw [hid1, hid0]; nlinarith [hτ.1]
  have hineq : p.ρ * (p.ρ - x) * (1 - τ) < x ^ 2 := by
    have h1 : ψ0 ^ 2 * (1 - τ) < τ * (ψ0 * (1 - τ) + τ) := by
      rw [← key]; exact mul_lt_mul_of_pos_left hψlt hτ.1
    have hτx : τ = x * k := by rw [hx]; field_simp
    rw [hψ0k, hτx] at h1
    have hk2 : 0 < k ^ 2 := by positivity
    have : k ^ 2 * (p.ρ * (p.ρ - x) * (1 - τ)) < k ^ 2 * x ^ 2 := by
      rw [hτx]; nlinarith [h1]
    exact lt_of_mul_lt_mul_left this hk2.le
  -- the ratio at the bound: `g₁(x₀) < 0.959 · 2^ρ`
  rw [hΦ]
  exact taxcap_root_bound ⟨hPOP, hρ1⟩ hτ.1 hx0 hπpos hπle hineq

/-- **STEP-51** (auxiliary). Assume (POP). `Φ(δ^*) ≤ γ(2+γ)/(1+γ) < 3/2 < 2^(4/5) ≤ 2^ρ`: at `δ^*`,
`(1−αη)(1−δ^*)/δ^* = γ`, and `π(δ^*) ≤ (γ/(γ+k))^(1/k) ≤ γ/(1+γ)` with `k = 1−αη` by
Bernoulli's inequality (ML-06). -/
theorem Φ_δstar_lt (hPOP : p.POP) : p.Φ p.δstar < (2 : ℝ) ^ p.ρ := by
  have hd := p.one_sub_αη_pos
  have hg := p.γ_pos
  have hg1 := p.γ_lt_one
  obtain ⟨hs0, hs1⟩ := p.δstar_mem
  set k := 1 - p.α * p.η with hk
  have hk1 : k < 1 := by rw [hk]; nlinarith [p.α_pos, p.η_pos]
  have hδs : p.δstar = k / (p.γ + k) := by rw [δstar, hk]; ring_nf
  have h1δ : 1 - p.δstar = p.γ / (p.γ + k) := by rw [hδs]; field_simp; ring
  have hfac : k * (1 - p.δstar) / p.δstar = p.γ := by rw [h1δ, hδs]; field_simp
  -- `π(δ^*) ≤ (γ/(γ+k))^(1/k) ≤ γ/(1+γ)` (Bernoulli)
  have hπ := (p.π_decline ⟨hs0.le, hs1⟩).2.2.2.1
  have hw : p.demWage p.δstar ≤ p.γ / (1 + p.γ) := by
    rw [demWage, ← hk, h1δ]
    have hs : (-1 : ℝ) ≤ k / p.γ := by
      have : 0 ≤ k / p.γ := by positivity
      linarith
    have hB := one_add_mul_self_le_rpow_one_add hs (p := 1 / k) (by rw [le_div_iff₀ hd]; linarith)
    have e1 : 1 / k * (k / p.γ) = 1 / p.γ := by field_simp
    have e2 : p.γ / (p.γ + k) = (1 + k / p.γ)⁻¹ := by field_simp
    rw [e1] at hB
    rw [e2, Real.inv_rpow (by positivity)]
    have e3 : p.γ / (1 + p.γ) = (1 + 1 / p.γ)⁻¹ := by field_simp; ring
    rw [e3]
    exact inv_anti₀ (by positivity) hB
  have hΦ : p.Φ p.δstar ≤ p.γ / (1 + p.γ) * (2 + p.γ) := by
    rw [Φ, ← hk, hfac]
    exact mul_le_mul_of_nonneg_right (hπ.trans hw) (by positivity)
  have h32 : p.γ / (1 + p.γ) * (2 + p.γ) < 3 / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have h2 : (3 / 2 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) := by
    have h5 : ((2 : ℝ) ^ (4 / 5 : ℝ)) ^ 5 = 2 ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra h
    have := pow_le_pow_left₀ (by positivity) (not_lt.1 h) 5
    rw [h5] at this; norm_num at this
  have h3 : (2 : ℝ) ^ (4 / 5 : ℝ) ≤ (2 : ℝ) ^ p.ρ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hPOP
  linarith

/-- **STEP-50** (Lemma B.11, `lem:tax_cap`, step `step:lem:tax_cap:root`), with `Φ_lt_at_root`.
Assume (POP). Every `τ ∈ (0,1)` with `Φ(τ) > 2^ρ` satisfies `ε_τ(τ) < ρ`: `Φ` falls strictly,
`ε_τ` rises strictly, and `Φ < 2^ρ` at the root of `ε_τ = ρ`. AUD-20: under (POP) only. -/
theorem lem_tax_cap_step2 (hPOP : p.POP) {τ : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hΦ : (2 : ℝ) ^ p.ρ < p.Φ τ) : p.ετ τ < p.ρ := by
  have hρ := p.ρ_pos
  have hρ1 := p.ρ_lt_one
  obtain ⟨hεc, hεm⟩ := p.ετ_strictMonoOn
  obtain ⟨hR, hR1⟩ := p.τR_spec
  have hε0 : p.ετ 0 = 0 := by simp [ετ]
  -- the root `τ_ρ ∈ (0, τ^R)` of `ε_τ = ρ`
  obtain ⟨t, ht, hεt⟩ : ∃ t ∈ Icc 0 p.τR, p.ετ t = p.ρ :=
    intermediate_value_Icc hR.1.le (hεc.mono (Icc_subset_Icc le_rfl hR.2.le))
      ⟨by rw [hε0]; exact hρ.le, by rw [hR1]; exact hρ1.le⟩
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hε0] at hεt; linarith
    · exact h
  have ht1 : t ∈ Ioo 0 1 := ⟨ht0, ht.2.trans_lt hR.2⟩
  have hΦt := p.Φ_lt_at_root hPOP ht1 hεt
  have hτt : τ < t := by
    by_contra! h
    have := p.Φ_strictAntiOn.antitoneOn ht1 hτ h
    linarith
  exact hεt ▸ hεm ⟨hτ.1.le, hτ.2.le⟩ ⟨ht0.le, ht1.2.le⟩ hτt

/-- **STEP-51** (Lemma B.11, `lem:tax_cap`, step `step:lem:tax_cap:bounds`). Assume (POP). Every
`τ ∈ (0,1)` with `Φ(τ) > 2^ρ` satisfies `τ < τ^R`, `τ < (1−α)η` and `τ < δ^*`: by
`ε_τ(τ) < ρ < 1` (STEP-50), `ε_τ(τ) ≥ τ/(1−αη)`, and `Φ(δ^*) < 2^ρ`. -/
theorem lem_tax_cap_step3 (hPOP : p.POP) {τ : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hΦ : (2 : ℝ) ^ p.ρ < p.Φ τ) : τ < p.τR ∧ τ < (1 - p.α) * p.η ∧ τ < p.δstar := by
  have hρ1 := p.ρ_lt_one
  have hετ := p.lem_tax_cap_step2 hPOP hτ hΦ
  obtain ⟨hR, hR1⟩ := p.τR_spec
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have := p.ετ_strictMonoOn.2.monotoneOn ⟨hR.1.le, hR.2.le⟩ ⟨hτ.1.le, hτ.2.le⟩ h
    linarith
  · have := p.ετ_ge hτ
    have hd := p.one_sub_αη_pos
    rw [(p.ρ_identities).2.1]
    rw [div_le_iff₀ hd] at this
    nlinarith
  · by_contra! h
    have := p.Φ_strictAntiOn.antitoneOn p.δstar_mem hτ h
    linarith [p.Φ_δstar_lt hPOP]

/-- **RES-37**, part 2. Assume (POP). Every `τ ∈ (0,1)` with `Φ(τ) > 2^ρ` satisfies
`ε_τ(τ) < ρ`, `τ < τ^R`, `τ < (1−α)η` and `τ < δ^*` (STEP-50, STEP-51). The other hypotheses
of the lemma are not needed for this part. -/
theorem lem_tax_cap_part2 (hPOP : p.POP) {τ : ℝ} (hτ : τ ∈ Ioo 0 1)
    (hΦ : (2 : ℝ) ^ p.ρ < p.Φ τ) :
    p.ετ τ < p.ρ ∧ τ < p.τR ∧ τ < (1 - p.α) * p.η ∧ τ < p.δstar :=
  ⟨p.lem_tax_cap_step2 hPOP hτ hΦ, p.lem_tax_cap_step3 hPOP hτ hΦ⟩

/-! ### Peace at capacity (Proposition 4, `prop:od_peace`, part 1); comparative statics (Lemma B.12,
`lem:od_statics`) -/

/-- **STEP-14** (auxiliary). For `0 < N < P`, `P_D > 0` and `δ ∈ (0,1)`: if `(τ, B)` is mutually
deterring, then `τ ∈ [0, δ]` deters (RES-35 with `b = B/B̄^D`). -/
theorem oligDem_taxDeters_of_mutuallyDeterring {N P PD δ τ B : ℝ} (hN : 0 < N) (hNP : N < P)
    (hPD : 0 < PD) (hδ : δ ∈ Ioo 0 1)
    (h : (p.contest (oligDem N P PD δ)).MutuallyDeterring ![τ, B]) :
    τ ∈ Icc 0 δ ∧ p.TaxDeters δ N P PD τ := by
  have hBbar := p.demFullBudget_pos hδ hPD
  have hτ : τ ∈ Icc 0 δ := h.1 0
  have hB : B ∈ Icc 0 (p.demFullBudget δ PD) := h.1 1
  have hb : B / p.demFullBudget δ PD ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hB.1 hBbar.le, (div_le_one hBbar).2 hB.2⟩
  refine ⟨hτ, ((p.taxDeters_iff hN hNP hPD hδ).1 τ hτ).1.1 ⟨_, hb, ?_⟩⟩
  rwa [div_mul_cancel₀ _ hBbar.ne']

/-- **STEP-14** (auxiliary). An oligarchy that taxes at capacity is at peace with a democracy iff
the tax `δ` deters (RES-35). -/
theorem capacityPeace_iff_taxDeters {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) : p.CapacityPeace δ N P PD ↔ p.TaxDeters δ N P PD δ := by
  constructor
  · rintro ⟨B, h⟩
    exact (p.oligDem_taxDeters_of_mutuallyDeterring hN hNP hPD hδ h).2
  · intro h
    obtain ⟨b, -, hmd⟩ := ((p.taxDeters_iff hN hNP hPD hδ).1 δ ⟨hδ.1.le, le_rfl⟩).1.2 h
    exact ⟨_, hmd⟩

/-- **STEP-14** (proof of Proposition 4, `prop:od_peace`, part 1). For every `P_D > 0` (AUD-12),
given `θ > 0`: the first threshold `π(δ) ≥ R/(1+R) ω_O + 1/(1+R) λ_O` is `M_O(δ) ≥ 0`, and the
second `π(δ) ≥ (1+R)/(1+R+θ) ω_O + θ/(1+R+θ) λ_O` is `M_D(δ) ≥ 0`. (POP), A3 and free exit are
not needed. -/
theorem capacity_thresholds_iff_slacks {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) :
    0 < p.θ δ N P PD →
      ((p.relStrengthOD δ N P PD / (1 + p.relStrengthOD δ N P PD) * p.ωO N P PD +
          1 / (1 + p.relStrengthOD δ N P PD) * p.lamO δ N P ≤ p.π δ ↔
        0 ≤ p.oligSlack δ N P PD δ) ∧
      ((1 + p.relStrengthOD δ N P PD) /
            (1 + p.relStrengthOD δ N P PD + p.θ δ N P PD) * p.ωO N P PD +
          p.θ δ N P PD / (1 + p.relStrengthOD δ N P PD + p.θ δ N P PD) * p.lamO δ N P ≤
          p.π δ ↔
        0 ≤ p.demSlack δ N P PD δ)) := by
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hσ := p.σ_self hδ
  obtain ⟨R, hRd⟩ : ∃ R, R = p.relStrengthOD δ N P PD := ⟨_, rfl⟩
  obtain ⟨θ, hθd⟩ : ∃ θ, θ = p.θ δ N P PD := ⟨_, rfl⟩
  obtain ⟨ω, hωd⟩ : ∃ ω, ω = p.ωO N P PD := ⟨_, rfl⟩
  obtain ⟨l, hld⟩ : ∃ l, l = p.lamO δ N P := ⟨_, rfl⟩
  obtain ⟨π, hπd⟩ : ∃ π, π = p.π δ := ⟨_, rfl⟩
  have hMO : p.oligSlack δ N P PD δ = (1 + R) * π - R * ω - l := by
    rw [oligSlack, hRd, hωd, hld, hπd]
  have hMD : p.demSlack δ N P PD δ = θ * (π - l) - (1 + R) * (ω - π) := by
    rw [demSlack, hσ, hRd, hωd, hld, hπd, hθd]; ring
  rw [← hRd] at hR ⊢
  rw [← hθd, ← hωd, ← hld, ← hπd, hMO, hMD]
  intro hθ
  have hR1 : 0 < 1 + R := by linarith
  have hd : 0 < 1 + R + θ := by linarith
  constructor
  · rw [show R / (1 + R) * ω + 1 / (1 + R) * l = (R * ω + l) / (1 + R) by field_simp,
      div_le_iff₀ hR1]
    constructor <;> intro h <;> linarith
  · rw [show (1 + R) / (1 + R + θ) * ω + θ / (1 + R + θ) * l =
        ((1 + R) * ω + θ * l) / (1 + R + θ) by field_simp, div_le_iff₀ hd]
    constructor <;> intro h <;> linarith

/-- **STEP-14**. For every `P_D > 0` with `λ_O < ω_O` (which free exit and `P_D ≥ P` give,
RES-34): if `θ > 0`, the first threshold `(Rω_O + λ_O)/(1+R)` is at least the second
`((1+R)ω_O + θλ_O)/(1+R+θ)` iff `R(θ−1) ≥ 1`. No proof uses it; it is the claim of the text after
Proposition 4 (`prop:od_peace`) and the last sentence of the proof of its part 1. -/
theorem capacity_thresholds_order {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) (hω : p.lamO δ N P < p.ωO N P PD) :
    0 < p.θ δ N P PD →
      ((p.relStrengthOD δ N P PD * p.ωO N P PD + p.lamO δ N P) /
            (1 + p.relStrengthOD δ N P PD) ≥
          ((1 + p.relStrengthOD δ N P PD) * p.ωO N P PD + p.θ δ N P PD * p.lamO δ N P) /
            (1 + p.relStrengthOD δ N P PD + p.θ δ N P PD) ↔
        1 ≤ p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1)) := by
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  generalize p.relStrengthOD δ N P PD = R at hR ⊢
  generalize p.θ δ N P PD = θ
  generalize p.ωO N P PD = ω at hω ⊢
  generalize p.lamO δ N P = l at hω ⊢
  intro hθ
  have hR1 : 0 < 1 + R := by linarith
  have hd : 0 < 1 + R + θ := by linarith
  rw [ge_iff_le, div_le_div_iff₀ hd hR1]
  have e : (R * ω + l) * (1 + R + θ) - ((1 + R) * ω + θ * l) * (1 + R) =
      (ω - l) * (R * (θ - 1) - 1) := by ring
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_pos (sub_pos.2 hω) (by linarith : 0 < 1 - R * (θ - 1))]
  · intro h
    nlinarith [mul_nonneg (sub_pos.2 hω).le (by linarith : 0 ≤ R * (θ - 1) - 1)]

/-- **STEP-15** (auxiliary). Under A7, for `0 < N < P`, with `ν = N/P`:
`ω_O = ((2−ν)/(1−ν))^ρ`, `R = ((1−ν)/(1−ν^D))^(1−ν^s) (ν/ν^D)^(ν^s)`,
`λ_O = I^D(0) (ρ/(1−ρ) · ν/(1−ν))^ρ` and `w₂ = (ρ/(1−ρ) · ν/(2−ν))^(1−ρ)` (RES-14, RES-16). -/
theorem oligDem_closed_forms_ν {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1) :
    p.ωO N P P = ((2 - N / P) / (1 - N / P)) ^ p.ρ ∧
    p.relStrengthOD δ N P P =
      ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) * ((N / P) / p.νD δ) ^ p.νbar ∧
    p.lamO δ N P = p.demIncomeZero δ * (p.ρ / (1 - p.ρ) * ((N / P) / (1 - N / P))) ^ p.ρ ∧
    p.wage 0 N (P + P) = (p.ρ / (1 - p.ρ) * ((N / P) / (2 - N / P))) ^ (1 - p.ρ) := by
  have hP : 0 < P := hN.trans hNP
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hPN : 0 < P - N := sub_pos.2 hNP
  obtain ⟨hω, hR, -⟩ := p.oligDem_objects_eq hN hNP hδ
  refine ⟨by rw [hω, ω], by rw [hR, (p.relStrength_eq hδ hN hNP).1], ?_, ?_⟩
  · obtain ⟨W0, -, -⟩ := p.warPayoff_eq hN hNP
    rw [lamO, show p.barrierProfit 0 N P = p.oligWinPayoff N P from rfl, W0]
    have e : p.ρ / (1 - p.ρ) * ((N / P) / (1 - N / P)) =
        ((1 - p.ρ) / p.ρ * ((P - N) / N))⁻¹ := by
      field_simp
    rw [e, Real.inv_rpow (by positivity), div_eq_mul_inv]
  · have hQ : N < P + P := by linarith
    obtain ⟨-, W2, -⟩ := p.warPayoff_eq hN hQ
    rw [show p.wage 0 N (P + P) = p.oligDefeatPayoff N (P + P) from rfl, W2]
    congr 2
    field_simp
    ring

/-- **STEP-15** (auxiliary). Under A7, at fixed `P`, `δ` and `τ`, the slacks as functions of
`ν`, `ν ↦ M_O(τ)` and `ν ↦ M_D(τ)` at `N = νP`, have at every `ν ∈ (0,1)` the derivatives
obtained from `∂ ln ω_O = ρ/((2−ν)(1−ν))`, `∂ ln λ_O = ρ/(ν(1−ν))`,
`∂ ln R = (ν^s−ν)/(ν(1−ν))` and `∂θ = −∂w₂/(I^D(0) − w^D)` with `∂ ln w₂ = 2(1−ρ)/(ν(2−ν))`;
`π(τ)` and `σ(τ)` do not depend on `ν`. (The paper differentiates in `ln ν`; the signs
agree.) -/
theorem slacks_hasDerivAt_ν {P δ τ x : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ p.oligSlack δ (y * P) P P τ)
      (p.relStrengthOD δ (x * P) P P * ((p.νbar - x) / (x * (1 - x))) *
          (p.π τ - p.ωO (x * P) P P) -
        p.relStrengthOD δ (x * P) P P *
          (p.ωO (x * P) P P * (p.ρ / ((2 - x) * (1 - x)))) -
        p.lamO δ (x * P) P * (p.ρ / (x * (1 - x)))) x ∧
    HasDerivAt (fun y ↦ p.demSlack δ (y * P) P P τ)
      (-(p.wage 0 (x * P) (P + P) * ((1 - p.ρ) * 2 / (x * (2 - x))) /
            (p.demIncomeZero δ - p.demWage δ)) * p.σ δ τ * (p.π τ - p.lamO δ (x * P) P) -
        p.θ δ (x * P) P P * p.σ δ τ * (p.lamO δ (x * P) P * (p.ρ / (x * (1 - x)))) -
        p.σ δ τ * (p.relStrengthOD δ (x * P) P P * ((p.νbar - x) / (x * (1 - x)))) *
          (p.ωO (x * P) P P - p.π τ) -
        (1 + p.σ δ τ * p.relStrengthOD δ (x * P) P P) *
          (p.ωO (x * P) P P * (p.ρ / ((2 - x) * (1 - x))))) x := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hc : 0 < p.ρ / (1 - p.ρ) := div_pos hρ hρ1
  have ha := (p.νD_eq hδ hP).2.1
  -- the closed forms hold on `(0,1)`
  have hcf : ∀ y ∈ Ioo (0 : ℝ) 1, p.ωO (y * P) P P = ((2 - y) / (1 - y)) ^ p.ρ ∧
      p.relStrengthOD δ (y * P) P P =
        ((1 - y) / (1 - p.νD δ)) ^ (1 - p.νbar) * (y / p.νD δ) ^ p.νbar ∧
      p.lamO δ (y * P) P = p.demIncomeZero δ * (p.ρ / (1 - p.ρ) * (y / (1 - y))) ^ p.ρ ∧
      p.wage 0 (y * P) (P + P) = (p.ρ / (1 - p.ρ) * (y / (2 - y))) ^ (1 - p.ρ) := by
    intro y hy
    have h := p.oligDem_closed_forms_ν (mul_pos hy.1 hP) (show y * P < P by nlinarith [hy.2]) hδ
    rwa [mul_div_cancel_right₀ _ hP.ne'] at h
  obtain ⟨cω, cR, cL, cw⟩ := hcf x hx
  have hR := breadth_deriv_R (b := p.νbar) hx ha
  have hW := breadth_deriv_ω (r := p.ρ) hx
  have hL := (breadth_deriv_odds (r := p.ρ) hx hc).const_mul (p.demIncomeZero δ)
  have hw := breadth_deriv_odds2 (r := 1 - p.ρ) hx hc
  have hθ := ((hasDerivAt_const x (p.demIncomeZero δ)).sub hw).div_const
    (p.demIncomeZero δ - p.demWage δ)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
  constructor
  · have hF := (((hR.const_add 1).mul_const (p.π τ)).sub (hR.mul hW)).sub hL
    refine (hF.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_)).congr_deriv ?_
    · obtain ⟨eω, eR, eL, -⟩ := hcf y hy
      simp only [oligSlack, eω, eR, eL, Pi.sub_apply, Pi.mul_apply]
    · rw [cω, cR, cL]; ring
  · have hF := (((hθ.mul_const (p.σ δ τ)).mul ((hasDerivAt_const x (p.π τ)).sub hL)).sub
      (((hR.const_mul (p.σ δ τ)).const_add 1).mul (hW.sub (hasDerivAt_const x (p.π τ)))))
    refine (hF.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_)).congr_deriv ?_
    · obtain ⟨eω, eR, eL, ew⟩ := hcf y hy
      simp only [demSlack, θ, eω, eR, eL, ew, Pi.sub_apply, Pi.mul_apply]
    · rw [cω, cR, cL, cw, θ, cw]; simp only [Pi.sub_apply]; ring

/-- **STEP-15** (auxiliary). Under A7, `θ` is strictly decreasing in `N` on `(0, P)`: the wage
`w₂ = w(0,N;2P)` rises with `N` and the gap `I^D(0) − w^D > 0` does not depend on it. -/
theorem θ_strictAntiOn_N {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 1) :
    StrictAntiOn (fun N ↦ p.θ δ N P P) (Ioo 0 P) := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hδ0 : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hgap : 0 < p.demIncomeZero δ - p.demWage δ := by
    rw [p.demIncomeZero_sub_demWage.1 δ hδ0]
    have := p.one_sub_αη_pos; have := sub_pos.2 hδ.2; have := hδ.1
    positivity
  intro N₁ h₁ N₂ h₂ h12
  obtain ⟨-, -, -, w1⟩ := p.oligDem_closed_forms_ν h₁.1 h₁.2 hδ
  obtain ⟨-, -, -, w2⟩ := p.oligDem_closed_forms_ν h₂.1 h₂.2 hδ
  simp only [θ]
  refine div_lt_div_of_pos_right ?_ hgap
  rw [w1, w2]
  have hx1 : 0 < N₁ / P := div_pos h₁.1 hP
  have hx2 : N₂ / P < 1 := (div_lt_one hP).2 h₂.2
  have hx12 : N₁ / P < N₂ / P := div_lt_div_of_pos_right h12 hP
  have : (N₁ / P) / (2 - N₁ / P) < (N₂ / P) / (2 - N₂ / P) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have := Real.rpow_lt_rpow (mul_pos (div_pos hρ hρ1) (div_pos hx1 (by linarith))).le
    (mul_lt_mul_of_pos_left this (div_pos hρ hρ1)) hρ1
  linarith

/-- **STEP-15** (auxiliary; "where `θ > 0`, `ρλ_O > ν`"). Assume (POP) and A7. If `θ > 0`,
then `ν < ρλ_O`: `θ > 0` is `I^D(0) > w₂`, so `λ_O > w₂/Π₀ = λ = ρ/(1−ρ) · ν/(2−ν) · ω`, and
`ρλ ≥ (4/5) · 4 · (ν/2) · 1 > ν`, as `ρ/(1−ρ) ≥ 4` and `ω > 1`. -/
theorem ν_lt_ρ_lamO (hPOP : p.POP) {N P δ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hθ : 0 < p.θ δ N P P) : N / P < p.ρ * p.lamO δ N P := by
  have hP : 0 < P := hN.trans hNP
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hδ0 : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hgap : 0 < p.demIncomeZero δ - p.demWage δ := by
    rw [p.demIncomeZero_sub_demWage.1 δ hδ0]
    have := p.one_sub_αη_pos; have := sub_pos.2 hδ.2; have := hδ.1
    positivity
  have hPi0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  -- `θ > 0` is `I^D(0) > w₂`, so `λ_O > w₂/Π₀ = λ`
  have hI : p.wage 0 N (P + P) < p.demIncomeZero δ := by
    have := hθ; rw [θ] at this
    have := (div_pos_iff_of_pos_right hgap).1 this
    linarith
  have hlam : p.lam (N / P) < p.lamO δ N P := by
    rw [← (p.ω_lam_eq hN hNP).2.1, lamO, two_mul]
    exact div_lt_div_of_pos_right hI hPi0
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have hω := ((p.ω_lam_props).2.2.2.2.2 _ hν).1
  have h2 := (p.ω_lam_props).2.2.2.2.1
  -- `ρλ = ρ²/(1−ρ) · ν/(2−ν) · ω > (4/5) · 4 · (ν/2) · 1`
  have hA : 4 ≤ p.ρ / (1 - p.ρ) := by
    rw [le_div_iff₀ hρ1]; have : (4 : ℝ) / 5 ≤ p.ρ := hPOP; linarith
  have hB : N / P / 2 ≤ N / P / (2 - N / P) :=
    div_le_div_of_nonneg_left hν.1.le (by linarith [hν.2]) (by linarith [hν.1])
  have hlam' : p.lam (N / P) = p.ρ / (1 - p.ρ) * (N / P / (2 - N / P)) * p.ω (N / P) := rfl
  have h3 : 4 * (N / P / 2) ≤ p.ρ / (1 - p.ρ) * (N / P / (2 - N / P)) :=
    mul_le_mul hA hB (by linarith [hν.1]) (by linarith)
  have h4 : 4 * (N / P / 2) * 1 ≤ p.lam (N / P) := by
    rw [hlam']; exact mul_le_mul h3 (by linarith) zero_le_one (by linarith [hν.1])
  have : (4 : ℝ) / 5 ≤ p.ρ := hPOP
  nlinarith [hν.1]

/-- **STEP-15** (auxiliary). Free exit at a zero tax follows from `N ≤ (1−ρ)P` (the converse
of RES-15): with `y = ρ/(1−ρ) · N/(P−N) ≤ 1`, `w(0,N;P) = y^(1−ρ) ≤ 1 ≤ y^(−ρ) = Π(0,N;P)`. -/
theorem freeExit_zero_of_le {N P : ℝ} (hN : 0 < N) (hNP : N < P) (h : N ≤ (1 - p.ρ) * P) :
    p.wage 0 N P ≤ p.barrierProfit 0 N P := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hPN : 0 < P - N := sub_pos.2 hNP
  obtain ⟨W0, L0, -⟩ := p.warPayoff_eq hN hNP
  change p.oligDefeatPayoff N P ≤ p.oligWinPayoff N P
  rw [W0, L0]
  have hy : p.ρ / (1 - p.ρ) * (N / (P - N)) ≤ 1 := by
    rw [div_mul_div_comm, div_le_one (by positivity)]; nlinarith
  have hy0 : 0 < p.ρ / (1 - p.ρ) * (N / (P - N)) := by positivity
  have e : (1 - p.ρ) / p.ρ * ((P - N) / N) = (p.ρ / (1 - p.ρ) * (N / (P - N)))⁻¹ := by
    field_simp
  rw [e]
  calc (p.ρ / (1 - p.ρ) * (N / (P - N))) ^ (1 - p.ρ) ≤ 1 :=
        Real.rpow_le_one hy0.le hy hρ1.le
    _ ≤ (p.ρ / (1 - p.ρ) * (N / (P - N)))⁻¹ ^ p.ρ :=
        Real.one_le_rpow ((one_le_inv₀ hy0).2 hy) hρ.le

/-- **STEP-15** (proof of Lemma B.12, `lem:od_statics`, "Breadth"). Assume (POP) and A7, and
vary `N`
at fixed `P` and `δ`, over `N ∈ (0, P)`. Then `θ` is strictly decreasing in `N`; a tax
`τ ∈ (0, δ]` that deters at `N₂` deters at every `N₁ ∈ (0, N₂]`; hence peace at `N₂` implies
peace at `N₁` when the oligarchy chooses its tax. -/
theorem lem_od_statics_breadth (hPOP : p.POP) {P δ : ℝ} (hP : 0 < P) (hδ : δ ∈ Ioo 0 1) :
    StrictAntiOn (fun N ↦ p.θ δ N P P) (Ioo 0 P) ∧
    (∀ τ ∈ Ioc 0 δ, ∀ N₁ N₂ : ℝ, 0 < N₁ → N₁ ≤ N₂ → N₂ < P →
      p.TaxDeters δ N₂ P P τ → p.TaxDeters δ N₁ P P τ) ∧
    (∀ N₁ N₂ : ℝ, 0 < N₁ → N₁ ≤ N₂ → N₂ < P →
      (p.contest (oligDem N₂ P P δ)).Peace → (p.contest (oligDem N₁ P P δ)).Peace) := by
  have hρ := p.ρ_pos
  have hanti := p.θ_strictAntiOn_N hP hδ
  have h2 : ∀ τ ∈ Ioc 0 δ, ∀ N₁ N₂ : ℝ, 0 < N₁ → N₁ ≤ N₂ → N₂ < P →
      p.TaxDeters δ N₂ P P τ → p.TaxDeters δ N₁ P P τ := by
    intro τ hτ N₁ N₂ hN₁ h12 hN₂P hdet
    rcases h12.eq_or_lt with h | h
    · rwa [h]
    have hN₂0 : 0 < N₂ := hN₁.trans h
    have hx12 : N₁ / P < N₂ / P := div_lt_div_of_pos_right h hP
    have hx₁ : 0 < N₁ / P := div_pos hN₁ hP
    have hx₂ : N₂ / P < 1 := (div_lt_one hP).2 hN₂P
    have hx1P : N₁ / P * P = N₁ := div_mul_cancel₀ _ hP.ne'
    have hx2P : N₂ / P * P = N₂ := div_mul_cancel₀ _ hP.ne'
    have hmem : ∀ u ∈ Icc (N₁ / P) (N₂ / P),
        u ∈ Ioo (0 : ℝ) 1 ∧ 0 < u * P ∧ u * P < P ∧ u * P ≤ N₂ := by
      intro u hu
      have hu0 : 0 < u := hx₁.trans_le hu.1
      have hu1 : u < 1 := hu.2.trans_lt hx₂
      refine ⟨⟨hu0, hu1⟩, mul_pos hu0 hP, by nlinarith, ?_⟩
      calc u * P ≤ N₂ / P * P := mul_le_mul_of_nonneg_right hu.2 hP.le
        _ = N₂ := hx2P
    have hθ₂ := ((p.taxDeters_props hN₂0 hN₂P hP hδ).1 τ ⟨hτ.1.le, hτ.2⟩ hdet).1
    -- at every point of `[ν₁, ν₂]`: `θ > 0`, `ρλ_O > ν` and the signs of the objects
    have hpt : ∀ u ∈ Icc (N₁ / P) (N₂ / P),
        0 < p.θ δ (u * P) P P ∧ u < p.ρ * p.lamO δ (u * P) P ∧
        0 < p.relStrengthOD δ (u * P) P P ∧ 0 < p.lamO δ (u * P) P ∧
        p.π τ < p.ωO (u * P) P P ∧ 0 < p.ωO (u * P) P P := by
      intro u hu
      obtain ⟨hu, hN0, hNP', hN2⟩ := hmem u hu
      have hθu : 0 < p.θ δ (u * P) P P := by
        rcases hN2.eq_or_lt with e | e
        · rw [e]; exact hθ₂
        · exact hθ₂.trans (hanti ⟨hN0, hNP'⟩ ⟨hN₂0, hN₂P⟩ e)
      have hρl := p.ν_lt_ρ_lamO hPOP hN0 hNP' hδ hθu
      rw [mul_div_cancel_right₀ _ hP.ne'] at hρl
      have hω := (p.ωO_eq hN0 hNP' hP).2
      have hπ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ.1.le, hτ.2.trans hδ.2.le⟩
      exact ⟨hθu, hρl, p.relStrengthOD_pos hδ hN0 hNP' hP,
        div_pos (p.demIncomeZero_pos ⟨hδ.1.le, hδ.2⟩)
          (p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN0 hNP'), by linarith, by linarith⟩
    have hder := fun u (hu : u ∈ Icc (N₁ / P) (N₂ / P)) ↦
      p.slacks_hasDerivAt_ν (τ := τ) hP hδ (hmem u hu).1
    have hνb := p.νbar_mem.1
    have hπ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ.1.le, hτ.2.trans hδ.2.le⟩
    have hσ : 0 < p.σ δ τ := by
      have h1τ : 0 < 1 - τ := sub_pos.2 (hτ.2.trans_lt hδ.2)
      have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
      have hψτ := (p.ψ_bounds ⟨hτ.1.le, (hτ.2.trans hδ.2.le)⟩).1
      have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
      have := hτ.1; have := hδ.1
      rw [σ]; positivity
    have hδ0 : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
    have hgap : 0 < p.demIncomeZero δ - p.demWage δ := by
      rw [p.demIncomeZero_sub_demWage.1 δ hδ0]
      have := p.one_sub_αη_pos; have := sub_pos.2 hδ.2; have := hδ.1
      positivity
    have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
    constructor
    · -- `M_O(ν₁) < 0` would give `M_O(ν₂) < 0`
      by_contra hneg
      have := neg_of_deriv_neg_at_zeros hx12
        (fun u hu ↦ (hder u hu).1.continuousAt.continuousWithinAt)
        (fun u hu hz ↦ by
          obtain ⟨hu', -, -, -⟩ := hmem u hu
          obtain ⟨-, hρl, hR, hl, hπW, hω0⟩ := hpt u hu
          refine ⟨_, (hder u hu).1.hasDerivWithinAt, breadth_sign_O hu' hνb hR ?_ hl hπ1 hπW
            hρl hz⟩
          have := hu'.2; have := hu'.1
          exact mul_nonneg hω0.le (div_nonneg hρ.le (by nlinarith)))
        (by rw [hx1P]; exact not_le.1 hneg)
      rw [hx2P] at this
      exact absurd hdet.1 (not_le.2 this)
    · by_contra hneg
      have := neg_of_deriv_neg_at_zeros hx12
        (fun u hu ↦ (hder u hu).2.continuousAt.continuousWithinAt)
        (fun u hu hz ↦ by
          obtain ⟨hu', hN0, hNP', -⟩ := hmem u hu
          obtain ⟨hθu, hρl, hR, hl, hπW, hω0⟩ := hpt u hu
          have hw2 : 0 < p.wage 0 (u * P) (P + P) :=
            (p.wage_spec ⟨le_rfl, one_pos⟩ hN0 (by linarith)).2.2.1
          have := hu'.2; have := hu'.1
          refine ⟨_, (hder u hu).2.hasDerivWithinAt, breadth_sign_D hu' hνb hR ?_ hl hπ1 hπW
            hρl hθu hσ ?_ hgap hz⟩
          · exact mul_nonneg hω0.le (div_nonneg hρ.le (by nlinarith))
          · exact mul_nonneg hw2.le (div_nonneg (by linarith) (by nlinarith)))
        (by rw [hx1P]; exact not_le.1 hneg)
      rw [hx2P] at this
      exact absurd hdet.2 (not_le.2 this)
  have h3 : ∀ N₁ N₂ : ℝ, 0 < N₁ → N₁ ≤ N₂ → N₂ < P →
      (p.contest (oligDem N₂ P P δ)).Peace → (p.contest (oligDem N₁ P P δ)).Peace := by
    intro N₁ N₂ hN₁ h12 hN₂P hpeace
    have hN₂0 : 0 < N₂ := hN₁.trans_le h12
    obtain ⟨τ, hτ, hdet⟩ := ((p.taxDeters_iff hN₂0 hN₂P hP hδ).2).1 hpeace
    have hτ0 := ((p.taxDeters_props hN₂0 hN₂P hP hδ).1 τ hτ hdet).2.2
    exact ((p.taxDeters_iff hN₁ (h12.trans_lt hN₂P) hP hδ).2).2
      ⟨τ, hτ, h2 τ ⟨hτ0, hτ.2⟩ N₁ N₂ hN₁ h12 hN₂P hdet⟩
  exact ⟨hanti, h2, h3⟩

/-- **STEP-16** (proof of Lemma B.12, `lem:od_statics`, step 2). For
`δ ∈ (0,1)`:
`θ − 1 = (w^D − w₂)/(I^D(0) − w^D) = (1−αη)(1−δ)/δ · (1 − w₂/w^D)`. -/
theorem θ_sub_one_eq {N P PD δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    p.θ δ N P PD - 1 =
        (p.demWage δ - p.wage 0 N (P + PD)) / (p.demIncomeZero δ - p.demWage δ) ∧
      p.θ δ N P PD - 1 =
        (1 - p.α * p.η) * (1 - δ) / δ * (1 - p.wage 0 N (P + PD) / p.demWage δ) := by
  have hd := p.one_sub_αη_pos
  have hδ0 : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hw := p.demWage_pos hδ.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  obtain ⟨-, -, hratio⟩ := p.demIncomeZero_sub_demWage
  have hr := hratio δ hδ
  have hI0 := p.demIncomeZero_pos hδ0
  have hgap : 0 < p.demIncomeZero δ - p.demWage δ := by
    have := (p.demIncomeZero_sub_demWage.1 δ hδ0)
    rw [this]; have := hδ.1; positivity
  have e1 : p.θ δ N P PD - 1 =
      (p.demWage δ - p.wage 0 N (P + PD)) / (p.demIncomeZero δ - p.demWage δ) := by
    rw [θ, sub_eq_iff_eq_add, div_add_one hgap.ne']; congr 1; ring
  refine ⟨e1, ?_⟩
  rw [e1]
  -- `I^D(0) − w^D = δ w^D/((1−αη)(1−δ))`
  have hk : p.demIncomeZero δ - p.demWage δ = δ * p.demWage δ / ((1 - p.α * p.η) * (1 - δ)) := by
    have h2 : p.demIncomeZero δ = (1 + (1 - p.α * p.η) * (1 - δ) / δ) *
        (p.demIncomeZero δ - p.demWage δ) := by
      rw [← hr, div_mul_cancel₀ _ hgap.ne']
    have hδ0' := hδ.1
    rw [eq_div_iff (by positivity)]
    field_simp at h2
    linear_combination -h2
  rw [hk]
  have := hδ.1
  field_simp

/-- **RES-60** (proof of Lemma B.12, `lem:od_statics`, step 2), part 1. For
`0 < N < P` and `P_D > 0` (AUD-12), `R(θ − 1)` is strictly decreasing in `δ` on the capacities in
`(0, δ^*]` at which `θ > 1`: there `θ − 1 = (1−αη)(1−δ)/δ · (1 − w₂/w^D)` (STEP-16) falls
strictly, since `w^D` falls, and `R` falls (Proposition 1, `prop:strength`, part 3). -/
theorem lem_od_statics_cases_part1 {N P PD : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD) :
    StrictAntiOn (fun d ↦ p.relStrengthOD d N P PD * (p.θ d N P PD - 1))
      {d | d ∈ Ioc 0 p.δstar ∧ 1 < p.θ d N P PD} := by
  have hst := p.δstar_mem
  have hP : 0 < P := hN.trans hNP
  have hk := p.one_sub_αη_pos
  obtain ⟨-, -, hR⟩ := p.prop_strength_part3
  intro x hx y hy hxy
  simp only [mem_ofPred_eq] at hx hy
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.1, hx.1.2.trans_lt hst.2⟩
  have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.1, hy.1.2.trans_lt hst.2⟩
  -- `R` falls strictly (RES-17, part 3); `R = (P/P_D) R₁`
  have hRx := (p.oligDem_objects_eq hN hNP hx1).2.2 PD hPD
  have hRy := (p.oligDem_objects_eq hN hNP hy1).2.2 PD hPD
  have hRlt : p.relStrength y N P < p.relStrength x N P := (hR N P hN hNP).1 hx.1 hy.1 hxy
  have hRy0 : 0 < p.relStrengthOD y N P PD := p.relStrengthOD_pos hy1 hN hNP hPD
  have hRlt' : p.relStrengthOD y N P PD < p.relStrengthOD x N P PD := by
    rw [hRx, hRy]; exact mul_lt_mul_of_pos_left hRlt (div_pos hP hPD)
  -- `θ − 1 = c(δ) (1 − w₂/w^D(δ))` (STEP-16), `c` strictly decreasing, `w^D` decreasing
  have ex := (p.θ_sub_one_eq (N := N) (P := P) (PD := PD) hx1).2
  have ey := (p.θ_sub_one_eq (N := N) (P := P) (PD := PD) hy1).2
  have hw2 : 0 < p.wage 0 N (P + PD) := p.wage_zero_pos hN (by linarith)
  have hwx := p.demWage_pos hx1.2
  have hwy := p.demWage_pos hy1.2
  have hw : p.demWage y < p.demWage x :=
    p.demWage_antitone_demIncomeZero_eq.1 ⟨hx1.1.le, hx1.2⟩ ⟨hy1.1.le, hy1.2⟩ hxy
  have hc : (1 - p.α * p.η) * (1 - y) / y < (1 - p.α * p.η) * (1 - x) / x := by
    rw [div_lt_div_iff₀ hy1.1 hx1.1]; nlinarith [hx1.1]
  have hcy : 0 < (1 - p.α * p.η) * (1 - y) / y := by
    have := sub_pos.2 hy1.2; have := hy1.1; positivity
  have hg : 1 - p.wage 0 N (P + PD) / p.demWage y ≤ 1 - p.wage 0 N (P + PD) / p.demWage x := by
    have := div_le_div_of_nonneg_left hw2.le hwy hw.le
    linarith
  have hgy : 0 < 1 - p.wage 0 N (P + PD) / p.demWage y := by
    have h := hy.2
    rw [← sub_pos, ey] at h
    exact pos_of_mul_pos_right h hcy.le
  have hθ : p.θ y N P PD - 1 < p.θ x N P PD - 1 := by
    rw [ex, ey]
    calc (1 - p.α * p.η) * (1 - y) / y * (1 - p.wage 0 N (P + PD) / p.demWage y)
        < (1 - p.α * p.η) * (1 - x) / x * (1 - p.wage 0 N (P + PD) / p.demWage y) :=
          mul_lt_mul_of_pos_right hc hgy
      _ ≤ (1 - p.α * p.η) * (1 - x) / x * (1 - p.wage 0 N (P + PD) / p.demWage x) :=
          mul_le_mul_of_nonneg_left hg (hcy.trans hc).le
  have hθy : 0 < p.θ y N P PD - 1 := sub_pos.2 hy.2
  calc p.relStrengthOD y N P PD * (p.θ y N P PD - 1)
      < p.relStrengthOD x N P PD * (p.θ y N P PD - 1) := mul_lt_mul_of_pos_right hRlt' hθy
    _ < p.relStrengthOD x N P PD * (p.θ x N P PD - 1) :=
        mul_lt_mul_of_pos_left hθ (hRy0.trans hRlt')

/-- **RES-60** (proof of Lemma B.12, `lem:od_statics`, step 2), part 2. For
`0 < N < P` and `δ ∈ [δ^*, 1)`: `ν^D ≤ ν^s`, `γδ/((1−αη)(1−δ)) ≥ 1`,
`ν^s/ν^D = γ(1 + (1−γ)δ/((1−αη)(1−δ)))`, `R ≤ (ν^s/ν^D)^(ν^s) ≤ γδ/((1−αη)(1−δ))`, and
`R(θ − 1) < γ < 1`. -/
theorem lem_od_statics_cases_part2 {N P δ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ico p.δstar 1) :
    p.νD δ ≤ p.νbar ∧ 1 ≤ p.γ * δ / ((1 - p.α * p.η) * (1 - δ)) ∧
      p.νbar / p.νD δ = p.γ * (1 + (1 - p.γ) * δ / ((1 - p.α * p.η) * (1 - δ))) ∧
      p.relStrengthOD δ N P P ≤ (p.νbar / p.νD δ) ^ p.νbar ∧
      (p.νbar / p.νD δ) ^ p.νbar ≤ p.γ * δ / ((1 - p.α * p.η) * (1 - δ)) ∧
      p.relStrengthOD δ N P P * (p.θ δ N P P - 1) < p.γ ∧ p.γ < 1 := by
  have hst := p.δstar_mem
  have hP : 0 < P := hN.trans hNP
  have hk := p.one_sub_αη_pos
  have hγ := p.γ_pos
  have hγ1 := p.γ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hδ1 : δ ∈ Ioo (0 : ℝ) 1 := ⟨hst.1.trans_le hδ.1, hδ.2⟩
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1.2
  obtain ⟨hanti, hstar, -⟩ := p.prop_strength_part3
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hb1' : 0 < 1 - p.νbar := by linarith [p.ρ_pos]
  have hDmem := (p.νD_eq hδ1 hP).2.1
  have hD : 0 < p.νD δ := hDmem.1
  have hD1 : 0 < 1 - p.νD δ := sub_pos.2 hDmem.2
  -- `ν^D ≤ ν^s` at `δ ≥ δ^*`
  have hDb : p.νD δ ≤ p.νbar := hstar ▸ hanti.antitoneOn hst hδ1 hδ.1
  -- `γδ/((1−αη)(1−δ)) ≥ 1` at `δ ≥ δ^*`
  have hX : 1 ≤ p.γ * δ / ((1 - p.α * p.η) * (1 - δ)) := by
    have h := hδ.1
    rw [δstar, div_le_iff₀ (by linarith)] at h
    rw [le_div_iff₀ (by positivity)]; linarith
  -- the expression for `ν^D`
  have hratio : p.νbar / p.νD δ = p.γ * (1 + (1 - p.γ) * δ / ((1 - p.α * p.η) * (1 - δ))) := by
    have hk' : 1 - p.η * p.α ≠ 0 := by rw [mul_comm]; exact hk.ne'
    rw [p.νD_eq_div hδ1.2, νbar, p.ρ_identities.1]
    field_simp
  have hratio1 : 1 ≤ p.νbar / p.νD δ := by rw [le_div_iff₀ hD, one_mul]; exact hDb
  -- `R ≤ (ν^s/ν^D)^(ν^s)`: `Λ^O ≥ 0`, and the term of `Λ^D` in `1−ν^s` is not positive
  have hR0 : 0 < p.relStrengthOD δ N P P := p.relStrengthOD_pos hδ1 hN hNP hP
  have hRle : p.relStrengthOD δ N P P ≤ (p.νbar / p.νD δ) ^ p.νbar := by
    have hlog := (p.relStrength_eq hδ1 hN hNP).2
    have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
    have hΛO := ((p.prop_strength_part2).2.2.2 (N / P) hν).1
    have hterm : (1 - p.νbar) * Real.log ((1 - p.νbar) / (1 - p.νD δ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb1'.le
        (Real.log_nonpos (by positivity) ((div_le_one hD1).2 (by linarith)))
    rw [← Real.log_le_log_iff hR0 (by positivity), Real.log_rpow (by positivity)]
    change Real.log (p.relStrength δ N P) ≤ _
    rw [hlog, Λ]
    linarith
  have hpow : (p.νbar / p.νD δ) ^ p.νbar ≤ p.νbar / p.νD δ := by
    calc (p.νbar / p.νD δ) ^ p.νbar ≤ (p.νbar / p.νD δ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hratio1 (by linarith)
      _ = p.νbar / p.νD δ := Real.rpow_one _
  have hleX : p.νbar / p.νD δ ≤ p.γ * δ / ((1 - p.α * p.η) * (1 - δ)) := by
    have e : p.γ * (1 + (1 - p.γ) * δ / ((1 - p.α * p.η) * (1 - δ))) =
        p.γ + (1 - p.γ) * (p.γ * δ / ((1 - p.α * p.η) * (1 - δ))) := by ring
    rw [hratio, e]
    nlinarith [mul_le_mul_of_nonneg_left hX hγ.le]
  refine ⟨hDb, hX, hratio, hRle, hpow.trans hleX, ?_, hγ1⟩
  -- `R(θ − 1) ≤ γδ/((1−αη)(1−δ)) · (1−αη)(1−δ)/δ · (1 − w₂/w^D) = γ(1 − w₂/w^D) < γ`
  have hw2 : 0 < p.wage 0 N (P + P) := p.wage_zero_pos hN (by linarith)
  have hwD := p.demWage_pos hδ1.2
  have hg : 1 - p.wage 0 N (P + P) / p.demWage δ < 1 := by
    have := div_pos hw2 hwD; linarith
  have hc : 0 < (1 - p.α * p.η) * (1 - δ) / δ := by have := hδ1.1; positivity
  rw [(p.θ_sub_one_eq (N := N) (P := P) (PD := P) hδ1).2]
  rcases le_or_gt (1 - p.wage 0 N (P + P) / p.demWage δ) 0 with h0 | h0
  · exact (mul_nonpos_of_nonneg_of_nonpos hR0.le
      (mul_nonpos_of_nonneg_of_nonpos hc.le h0)).trans_lt hγ
  · have hXc : p.γ * δ / ((1 - p.α * p.η) * (1 - δ)) * ((1 - p.α * p.η) * (1 - δ) / δ) =
        p.γ := by
      have := hδ1.1; field_simp
    calc p.relStrengthOD δ N P P * ((1 - p.α * p.η) * (1 - δ) / δ *
          (1 - p.wage 0 N (P + P) / p.demWage δ))
        ≤ p.γ * δ / ((1 - p.α * p.η) * (1 - δ)) * ((1 - p.α * p.η) * (1 - δ) / δ *
          (1 - p.wage 0 N (P + P) / p.demWage δ)) :=
          mul_le_mul_of_nonneg_right ((hRle.trans hpow).trans hleX) (by positivity)
      _ = p.γ * (1 - p.wage 0 N (P + P) / p.demWage δ) := by rw [← mul_assoc, hXc]
      _ < p.γ * 1 := mul_lt_mul_of_pos_left hg hγ
      _ = p.γ := mul_one _

/-- **STEP-17** (proof of Lemma B.12, `lem:od_statics`, "State capacity"). The capacity `δ` is
peaceful if `θ > 0` and both slacks are nonnegative at the tax `τ = δ`. -/
def IsPeacefulCapacity (δ N P PD : ℝ) : Prop :=
  0 < p.θ δ N P PD ∧ 0 ≤ p.oligSlack δ N P PD δ ∧ 0 ≤ p.demSlack δ N P PD δ

/-- **STEP-17** (auxiliary). For `δ ∈ (0,1)`, `I^D(0)' = −k I^D(0)` with `k` the logarithmic
decline of RES-56, part 2. -/
theorem hasDerivAt_demIncomeZero {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt p.demIncomeZero
      (-(1 / ((1 - p.α * p.η) * (1 - d)) *
        (p.α * p.η * d / (1 - p.α * p.η + p.α * p.η * d))) * p.demIncomeZero d) d := by
  have hd0 : d ∈ Ico 0 1 := ⟨hd.1.le, hd.2⟩
  have h : HasDerivAt (fun t ↦ Real.exp (-(-Real.log (p.demIncomeZero t))))
      (Real.exp (-(-Real.log (p.demIncomeZero d))) *
        -(1 / ((1 - p.α * p.η) * (1 - d)) *
          (p.α * p.η * d / (1 - p.α * p.η + p.α * p.η * d)))) d :=
    (p.demIncomeZero_deriv.1 d hd0).neg.exp
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hd.1 hd.2] with t ht
    simp only [neg_neg, Real.exp_log (p.demIncomeZero_pos ⟨ht.1.le, ht.2⟩)]
  · rw [neg_neg, Real.exp_log (p.demIncomeZero_pos hd0)]
    ring

/-- **STEP-17** (auxiliary; RES-56, part 3, differentiated). For `δ ∈ (0,1)`, the gap
`I^D(0) − w^D = δ/(1−αη) (1−δ)^(αη/(1−αη))` has a derivative at `δ`, nonnegative for
`δ ≤ 1−αη`. -/
theorem hasDerivAt_demGap {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    ∃ g', HasDerivAt (fun e ↦ p.demIncomeZero e - p.demWage e) g' d ∧
      (d ≤ 1 - p.α * p.η → 0 ≤ g') := by
  have hd1 : 0 < 1 - d := sub_pos.2 hd.2
  have hd0 := hd.1
  have hk := p.one_sub_αη_pos
  have ha : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
  set m := p.α * p.η / (1 - p.α * p.η) with hm
  have hi : HasDerivAt (fun e ↦ 1 - e) (-1) d := (hasDerivAt_id' d).const_sub 1
  have hpow := hasDerivAt_rpow_logDeriv hi (r := m) hd1
  have hF := ((hasDerivAt_id' d).div_const (1 - p.α * p.η)).mul hpow
  refine ⟨_, hF.congr_of_eventuallyEq ?_, fun hle ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhds hd.1 hd.2] with t ht
    exact p.demIncomeZero_sub_demWage.1 t ⟨ht.1.le, ht.2⟩
  · have hmd : m * d ≤ 1 - d := by
      rw [hm, div_mul_eq_mul_div, div_le_iff₀ hk]; nlinarith
    have : 0 < (1 - d) ^ m := by positivity
    have e : 1 / (1 - p.α * p.η) * (1 - d) ^ m + d / (1 - p.α * p.η) *
        ((1 - d) ^ m * (m * (-1 / (1 - d)))) =
        (1 - d) ^ m / (1 - p.α * p.η) * ((1 - d - m * d) / (1 - d)) := by
      field_simp; ring
    rw [e]
    exact mul_nonneg (by positivity) (div_nonneg (by linarith) hd1.le)

/-- **STEP-17** (auxiliary; `ν^D` in `δ`, for equation (B.23), `eq:dlnR`). For `δ ∈ (0,1)`,
`−∂ ln ν^D = (1−γ)/((1−δ)((1−αη)(1−δ) + δ(1−γ)))`, from `ν^D = (1−η)/(1−αη + (1−γ)δ/(1−δ))`. -/
theorem hasDerivAt_νD {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt p.νD (-((1 - p.γ) / ((1 - d) * ((1 - p.α * p.η) * (1 - d) + d * (1 - p.γ)))) *
      p.νD d) d := by
  have hd1 : 0 < 1 - d := sub_pos.2 hd.2
  have hd0 := hd.1
  have hk := p.one_sub_αη_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hD : 0 < (1 - p.α * p.η) + (1 - p.γ) * (d / (1 - d)) := by positivity
  have hi : HasDerivAt (fun e ↦ (1 - p.α * p.η) + (1 - p.γ) * (e / (1 - e)))
      ((1 - p.γ) * (1 / (1 - d) ^ 2)) d := by
    have := (((hasDerivAt_id' d).div ((hasDerivAt_id' d).const_sub (1 : ℝ)) hd1.ne').const_mul
      (1 - p.γ)).const_add (1 - p.α * p.η)
    convert this using 1; ring
  have hF := (hasDerivAt_const d (1 - p.η)).div hi hD.ne'
  refine (hF.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hd.1 hd.2] with t ht
    exact p.νD_eq_div ht.2
  · rw [p.νD_eq_div hd.2]
    field_simp
    ring

/-- **STEP-17** (auxiliary). For `δ ∈ (0,1)`, `θ > 0` iff `I^D(0) > w₂`. -/
theorem θ_pos_iff {N P PD d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    0 < p.θ d N P PD ↔ p.wage 0 N (P + PD) < p.demIncomeZero d := by
  have hgap : 0 < p.demIncomeZero d - p.demWage d := by
    rw [p.demIncomeZero_sub_demWage.1 d ⟨hd.1.le, hd.2⟩]
    have := p.one_sub_αη_pos; have := sub_pos.2 hd.2; have := hd.1
    positivity
  rw [θ, div_pos_iff_of_pos_right hgap, sub_pos]

/-- **STEP-17** (auxiliary; the bounds (B.22), `eq:at_zero`, and (B.23), `eq:dlnR`). Assume (POP),
let `0 < N < P`, `P_D > 0` (AUD-12), and vary the capacity `δ ∈ (0,1)` with the tax `τ = δ`,
so that `σ = 1`. With `c = 1/((1−αη)(1−δ))`, the slacks have derivatives in `δ` of the form
used by `capacity_sign_O` and `capacity_sign_D`: `π' = −Aπ` with `A > c` (RES-27),
`λ_O' = −kλ_O` with `k ≤ c` (RES-56; `Π₀` does not depend on `δ`), `∂ ln R = r` with `−r ≤ c`
(the bracket of (B.23), `eq:dlnR` is at most `ν^D/(1−ν^D) ≤ (1−ρ)/ρ ≤ 1` under (POP), and
`−∂ ln ν^D ≤ c`), and `∂θ ≤ 0` where `θ > 0` and `δ ≤ 1−αη`. -/
theorem slacks_hasDerivAt_δ (hPOP : p.POP) {N P PD d : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hd : d ∈ Ioo (0 : ℝ) 1) :
    ∃ A k r, 1 / ((1 - p.α * p.η) * (1 - d)) < A ∧ k ≤ 1 / ((1 - p.α * p.η) * (1 - d)) ∧
      -r ≤ 1 / ((1 - p.α * p.η) * (1 - d)) ∧
      HasDerivAt (fun e ↦ p.oligSlack e N P PD e)
        (p.relStrengthOD d N P PD * r * (p.π d - p.ωO N P PD) +
          (1 + p.relStrengthOD d N P PD) * (-A * p.π d) - (-k * p.lamO d N P)) d ∧
      ∃ θ', (d ≤ 1 - p.α * p.η → 0 < p.θ d N P PD → θ' ≤ 0) ∧
      HasDerivAt (fun e ↦ p.demSlack e N P PD e)
        (θ' * (p.π d - p.lamO d N P) +
          p.θ d N P PD * (-A * p.π d - (-k * p.lamO d N P)) -
          p.relStrengthOD d N P PD * r * (p.ωO N P PD - p.π d) +
          (1 + p.relStrengthOD d N P PD) * (-A * p.π d)) d := by
  have hP : 0 < P := hN.trans hNP
  have hd0 : d ∈ Ico 0 1 := ⟨hd.1.le, hd.2⟩
  have hd1 : 0 < 1 - d := sub_pos.2 hd.2
  have hk := p.one_sub_αη_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hρ := p.ρ_pos
  have hPi0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨hπd, hA, -⟩ := p.π_decline hd0
  have hπ := p.hasDerivAt_π hd0
  have hK := (p.demIncomeZero_deriv.2.1 d hd)
  have hI0 := p.hasDerivAt_demIncomeZero hd
  set K := 1 / ((1 - p.α * p.η) * (1 - d)) * (p.α * p.η * d / (1 - p.α * p.η + p.α * p.η * d))
    with hKdef
  have hl : HasDerivAt (fun e ↦ p.lamO e N P) (-K * p.lamO d N P) d := by
    have := hI0.div_const (p.barrierProfit 0 N P)
    refine this.congr_deriv ?_
    rw [lamO]; ring
  -- `R` through `ν^D`
  have hνD := p.hasDerivAt_νD hd
  have hνDm := (p.νD_eq hd hP).2.1
  set q := (1 - p.γ) / ((1 - d) * ((1 - p.α * p.η) * (1 - d) + d * (1 - p.γ))) with hqdef
  have hgv := capacity_deriv_Rv (b := p.νbar) hνDm hν
  have hRc := ((hgv.comp d hνD).const_mul (P / PD))
  set r := ((1 - p.νbar) / (1 - p.νD d) - p.νbar / p.νD d) * (-q * p.νD d) with hrdef
  have hR : HasDerivAt (fun e ↦ p.relStrengthOD e N P PD) (p.relStrengthOD d N P PD * r) d := by
    have hcf : ∀ e ∈ Ioo (0 : ℝ) 1, p.relStrengthOD e N P PD = P / PD *
        (((1 - N / P) / (1 - p.νD e)) ^ (1 - p.νbar) * ((N / P) / p.νD e) ^ p.νbar) := by
      intro e he
      rw [(p.oligDem_objects_eq hN hNP he).2.2 PD hPD, (p.relStrength_eq he hN hNP).1]
    refine (hRc.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hd.1 hd.2] with e he
      exact hcf e he
    · rw [hcf d hd]; simp only [hrdef]; ring
  -- the bound `−r ≤ c`
  have hd0' := hd.1
  have hq : 0 < q := by rw [hqdef]; positivity
  have hqc : q ≤ 1 / ((1 - p.α * p.η) * (1 - d)) := by
    rw [hqdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
    have hγ := p.γ_pos
    have key : (1 - p.γ) * (1 - p.α * p.η) ≤ (1 - p.α * p.η) * (1 - d) + d * (1 - p.γ) := by
      have e : (1 - p.α * p.η) * (1 - d) + d * (1 - p.γ) - (1 - p.γ) * (1 - p.α * p.η) =
          (1 - d) * (p.γ * (1 - p.α * p.η)) + d * (p.α * p.η * (1 - p.γ)) := by ring
      have : 0 ≤ (1 - d) * (p.γ * (1 - p.α * p.η)) + d * (p.α * p.η * (1 - p.γ)) := by
        have := hd.1; positivity
      linarith
    have := mul_le_mul_of_nonneg_left key hd1.le
    linarith [show (1 - p.γ) * ((1 - p.α * p.η) * (1 - d)) =
      (1 - d) * ((1 - p.γ) * (1 - p.α * p.η)) by ring]
  have hrc : -r ≤ 1 / ((1 - p.α * p.η) * (1 - d)) := by
    obtain ⟨hv0, hv1⟩ := hνDm
    have hb := p.νbar_mem
    have hratio := (p.νD_eq hd hP).2.2
    obtain ⟨hψ, hψlow, -, -⟩ := p.ψ_bounds ⟨hd.1.le, hd.2.le⟩
    have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
    have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
    -- `ν^D/(1−ν^D) ≤ (1−η)/((1−α)η) = (1−ρ)/ρ ≤ 1`
    have hx : p.νD d / (1 - p.νD d) ≤ 1 := by
      rw [hratio, div_le_one hψ]
      have h1 : (1 - p.η) * (1 - d) ≤ (1 - p.α) * p.η * (1 - d) := by
        have : 1 - p.η ≤ (1 - p.α) * p.η := by
          obtain ⟨-, h2, h3, -⟩ := p.ρ_identities
          have : (1 : ℝ) / 2 ≤ p.ρ := by have : (4 : ℝ) / 5 ≤ p.ρ := hPOP; linarith
          have := mul_le_mul_of_nonneg_right (show 1 - p.ρ ≤ p.ρ by linarith) hk.le
          linarith
        exact mul_le_mul_of_nonneg_right this hd1.le
      linarith
    have e : -r = q * ((1 - p.νbar) * (p.νD d / (1 - p.νD d)) - p.νbar) := by
      rw [hrdef]; field_simp
    rw [e]
    have : (1 - p.νbar) * (p.νD d / (1 - p.νD d)) - p.νbar ≤ 1 := by
      have hb1 : 0 ≤ 1 - p.νbar := by linarith [hb.2, p.ρ_pos]
      have := mul_le_mul_of_nonneg_left hx hb1
      linarith [hb.1]
    calc q * ((1 - p.νbar) * (p.νD d / (1 - p.νD d)) - p.νbar) ≤ q * 1 :=
          mul_le_mul_of_nonneg_left this hq.le
      _ ≤ _ := by rw [mul_one]; exact hqc
  refine ⟨p.negLogDerivπ d, K, r, hA, hK.2.le, hrc, ?_, ?_⟩
  · have h := (((hR.const_add 1).mul hπ).sub (hR.mul_const (p.ωO N P PD))).sub hl
    refine h.congr_deriv ?_
    ring
  · obtain ⟨g', hgap, hg'⟩ := p.hasDerivAt_demGap hd
    have hgap0 : 0 < p.demIncomeZero d - p.demWage d := by
      rw [p.demIncomeZero_sub_demWage.1 d hd0]; have := hd.1; positivity
    have hθ := (hI0.sub_const (p.wage 0 N (P + PD))).div hgap hgap0.ne'
    refine ⟨_, fun hle hθ0 ↦ capacity_sign_θ hgap0 ((p.θ_pos_iff hd).1 hθ0)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hK.1.le) (p.demIncomeZero_pos hd0).le)
      (hg' hle), ?_⟩
    have h := (hθ.mul (hπ.sub hl)).sub
      ((hR.const_add 1).mul ((hasDerivAt_const d (p.ωO N P PD)).sub hπ))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hd.1 hd.2] with e he
      simp only [demSlack, p.σ_self he, θ, Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
      ring
    · simp only [θ, Pi.sub_apply, Pi.div_apply]
      ring

/-- **STEP-17** (Lemma B.12, `lem:od_statics`, step `step:lem:od_statics:capacity`, with equations
(B.22), `eq:at_zero`, and (B.23), `eq:dlnR`, of RES-68). Assume (POP) and free exit, let `P_D > 0`
(AUD-12), and vary `δ` with the rest fixed. If `δ₂ ∈ (0,1)` is peaceful, and either `P_D = P` or
`δ₂ ≤ (1−α)η/2`, then every `δ₁ ∈ (0, δ₂]` is peaceful (AUD-07). -/
theorem lem_od_statics_capacity (hPOP : p.POP) {N P PD τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hPD : 0 < PD) (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    ∀ δ₂ ∈ Ioo (0 : ℝ) 1, p.IsPeacefulCapacity δ₂ N P PD →
      PD = P ∨ δ₂ ≤ (1 - p.α) * p.η / 2 →
      ∀ δ₁ ∈ Ioc 0 δ₂, p.IsPeacefulCapacity δ₁ N P PD := by
  have hk := p.one_sub_αη_pos
  intro δ₂ hδ₂ ⟨hθ₂, hO₂, hD₂⟩ hcase δ₁ hδ₁
  rcases hδ₁.2.eq_or_lt with e | h12
  · rw [e]; exact ⟨hθ₂, hO₂, hD₂⟩
  have hmem : ∀ u ∈ Icc δ₁ δ₂, u ∈ Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨hδ₁.1.trans_le hu.1, hu.2.trans_lt hδ₂.2⟩
  -- `θ > 0` on `[δ₁, δ₂]`: `I^D(0)` falls in `δ` and `w₂` does not depend on it (AUD-07)
  have hθu : ∀ u ∈ Icc δ₁ δ₂, 0 < p.θ u N P PD := by
    intro u hu
    have hu' := hmem u hu
    rw [p.θ_pos_iff hu']
    refine ((p.θ_pos_iff hδ₂).1 hθ₂).trans_le ?_
    exact p.demIncomeZero_deriv.2.2.1.antitoneOn ⟨hu'.1.le, hu'.2⟩ ⟨hδ₂.1.le, hδ₂.2⟩ hu.2
  have hfacts : ∀ u ∈ Icc δ₁ δ₂, 0 < p.relStrengthOD u N P PD ∧
      0 < 1 / ((1 - p.α * p.η) * (1 - u)) ∧ 0 < p.π u ∧ 0 < p.lamO u N P ∧
      p.π u < p.ωO N P PD := by
    intro u hu
    have hu' := hmem u hu
    have hu0 : u ∈ Ico 0 1 := ⟨hu'.1.le, hu'.2⟩
    have := sub_pos.2 hu'.2
    exact ⟨p.relStrengthOD_pos hu' hN hNP hPD, by positivity, p.π_pos hu0,
      div_pos (p.demIncomeZero_pos hu0) (p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP),
      (p.π_le_one ⟨hu'.1.le, hu'.2.le⟩).trans_lt (p.ωO_eq hN hNP hPD).2⟩
  have hcO : ContinuousOn (fun e ↦ p.oligSlack e N P PD e) (Icc δ₁ δ₂) := fun u hu ↦ by
    obtain ⟨A, k, r, hA, hk', hr, h, -⟩ := p.slacks_hasDerivAt_δ hPOP hN hNP hPD (hmem u hu)
    exact h.continuousAt.continuousWithinAt
  have hcD : ContinuousOn (fun e ↦ p.demSlack e N P PD e) (Icc δ₁ δ₂) := fun u hu ↦ by
    obtain ⟨A, k, r, hA, hk', hr, hO, θ', hθ', h⟩ :=
      p.slacks_hasDerivAt_δ hPOP hN hNP hPD (hmem u hu)
    exact h.continuousAt.continuousWithinAt
  refine ⟨hθu δ₁ ⟨le_rfl, h12.le⟩, ?_, ?_⟩
  · by_contra hneg
    have := neg_of_deriv_neg_at_zeros h12 hcO (fun u hu hz ↦ by
        obtain ⟨A, k, r, hA, hk', hr, hO, -⟩ := p.slacks_hasDerivAt_δ hPOP hN hNP hPD (hmem u hu)
        obtain ⟨hR, hc, hπ, hl, hπω⟩ := hfacts u hu
        exact ⟨_, hO.hasDerivWithinAt, capacity_sign_O hR hc hπ hl hπω hA hk' hr hz⟩)
      (not_le.1 hneg)
    exact absurd hO₂ (not_le.2 this)
  · by_contra hneg
    have := neg_of_deriv_neg_at_zeros h12 hcD (fun u hu hz ↦ by
        obtain ⟨A, k, r, hA, hk', hr, -, θ', hθ', hD⟩ :=
          p.slacks_hasDerivAt_δ hPOP hN hNP hPD (hmem u hu)
        obtain ⟨hR, hc, hπ, hl, hπω⟩ := hfacts u hu
        have hu' := hmem u hu
        have hz' : p.demSlack u N P PD u = 0 := hz
        -- at a zero of `M_D`, `δ < 1 − αη`
        have hle : u ≤ 1 - p.α * p.η := by
          have hαη : (1 - p.α) * p.η ≤ 1 - p.α * p.η := by
            have := p.η_lt_one
            linarith [show (1 - p.α) * p.η = p.η - p.α * p.η by ring]
          rcases hcase with hPDP | hsmall
          · have hΦ := p.lem_tax_cap_part1 hN hNP hPDP.ge hu' hτ₀ hA5 ⟨hu'.1, le_rfl⟩
              (Or.inr rfl) (hθu u hu) hz'.ge
            exact ((p.lem_tax_cap_part2 hPOP hu' hΦ).2.2.1).le.trans hαη
          · have := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
            linarith [hu.2]
        rw [demSlack, p.σ_self hu'] at hz'
        exact ⟨_, hD.hasDerivWithinAt, capacity_sign_D hR hc hπ hl hπω hA hk' hr (hθu u hu)
          (hθ' hle (hθu u hu)) hz'⟩)
      (not_le.1 hneg)
    exact absurd hD₂ (not_le.2 this)

/-- **STEP-18** (auxiliary). Assume (POP) and A7, and vary `γ` at fixed `N`, `P`,
`α`, `η`, `δ`, at the tax `τ = δ`. The slacks at `p.withγ g`, as functions of `g ∈ (0,1)`,
have at every `u ∈ (0,1)` derivatives of the form used by `capital_sign_O` and
`capital_sign_D`: `∂_γ ln π = a = ρδ/ψ(δ) > 0` (`∂_γ ψ(δ) = −δ`), and `∂_γ ln R = b` with
`b ≤ a` where `ν ≤ ν^D`: the first term of `b`, `(1−ρ) ln(ν(1−ν^D)/((1−ν)ν^D))`, is then
nonpositive, and the rest is at most `(1−ρ)δ/ψ ≤ ρδ/ψ` (as `ν^D ≤ 1−ρ` and (POP)).
`ln R` is the explicit function of `γ` of `prop_strength_part4`. -/
theorem slacks_hasDerivAt_γ (hPOP : p.POP) {N P δ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ a b, 0 < a ∧ (N / P ≤ (p.withγ u hu).νD δ → b ≤ a) ∧
      HasDerivAt (fun g ↦ if h : g ∈ Ioo (0 : ℝ) 1 then (p.withγ g h).oligSlack δ N P P δ else 0)
        ((p.withγ u hu).relStrengthOD δ N P P * b * ((p.withγ u hu).π δ - p.ωO N P P) +
          (1 + (p.withγ u hu).relStrengthOD δ N P P) * ((p.withγ u hu).π δ * a)) u ∧
      HasDerivAt (fun g ↦ if h : g ∈ Ioo (0 : ℝ) 1 then (p.withγ g h).demSlack δ N P P δ else 0)
        (p.θ δ N P P * ((p.withγ u hu).π δ * a) +
          (1 + (p.withγ u hu).relStrengthOD δ N P P) * ((p.withγ u hu).π δ * a) -
          (p.withγ u hu).relStrengthOD δ N P P * b * (p.ωO N P P - (p.withγ u hu).π δ)) u := by
  have hP : 0 < P := hN.trans hNP
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hα1 : 0 < 1 - p.α := sub_pos.2 p.α_lt_one
  have ha0 : 0 < (1 - p.α) * p.η := mul_pos hα1 p.η_pos
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hδ0 := hδ.1
  obtain ⟨ν, hν⟩ : ∃ ν, ν = N / P := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; exact div_pos hN hP
  have hν1 : 0 < 1 - ν := by rw [hν, sub_pos, div_lt_one hP]; exact hNP
  obtain ⟨A, hA⟩ : ∃ A, A = (1 - p.α) * p.η * (1 - δ) + δ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - p.η) * (1 - δ) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hψpos : ∀ g ∈ Ioo (0 : ℝ) 1, 0 < A - g * δ := fun g hg ↦ by
    rw [hA]; nlinarith [mul_pos ha0 h1δ, mul_pos (sub_pos.2 hg.2) hδ0]
  have hqψ : ∀ g (hg : g ∈ Ioo (0 : ℝ) 1), (p.withγ g hg).ψ δ = A - g * δ := fun g hg ↦ by
    change (1 - p.α) * p.η * (1 - δ) + (1 - g) * δ = A - g * δ
    rw [hA]; ring
  obtain ⟨lR, hlR⟩ : ∃ lR : ℝ → ℝ, lR = fun g ↦ Real.log (A - g * δ + c) +
      g * (1 - p.ρ) * (Real.log ν - Real.log c) +
      (1 - g * (1 - p.ρ)) * (Real.log (1 - ν) - Real.log (A - g * δ)) := ⟨_, rfl⟩
  -- `R = exp(lR(γ))` and `π = C · (B/(A − γδ))^ρ`
  have hR : ∀ g (hg : g ∈ Ioo (0 : ℝ) 1),
      (p.withγ g hg).relStrengthOD δ N P P = Real.exp (lR g) := by
    intro g hg
    have hψ := hψpos g hg
    have hqD : (p.withγ g hg).νD δ = c / (A - g * δ + c) := by
      change (1 - p.η) * (1 - δ) / ((p.withγ g hg).ψ δ + (1 - p.η) * (1 - δ)) = _
      rw [hqψ g hg, hc]
    have hq1D : 1 - (p.withγ g hg).νD δ = (A - g * δ) / (A - g * δ + c) := by
      rw [hqD]; field_simp; ring
    have hqb : (p.withγ g hg).νbar = g * (1 - p.ρ) := rfl
    have hpos := (p.withγ g hg).relStrength_pos hδ hN hNP
    rw [((p.withγ g hg).oligDem_objects_eq hN hNP hδ).2.1, ← Real.exp_log hpos]
    congr 1
    rw [((p.withγ g hg).relStrength_eq hδ hN hNP).1, ← hν, hq1D, hqD, hqb,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_div hν1.ne' (by positivity),
      Real.log_div hν0.ne' (by positivity), Real.log_div (hψpos g hg).ne' (by positivity),
      Real.log_div hc0.ne' (by positivity), hlR]
    ring
  have hπ : ∀ g (hg : g ∈ Ioo (0 : ℝ) 1), (p.withγ g hg).π δ =
      (1 - δ) ^ (1 / (1 - p.α * p.η)) * ((1 - p.α) * p.η * (1 - δ) / (A - g * δ)) ^ p.ρ := by
    intro g hg
    change (1 - δ) ^ (1 / (1 - p.α * p.η)) *
      ((1 - p.α) * p.η * (1 - δ) / (p.withγ g hg).ψ δ) ^ p.ρ = _
    rw [hqψ g hg]
  -- the invariant objects
  have hinv := p.oligDem_objects_withγ (δ := δ) hN hNP hP
  -- derivatives
  have hψu := hψpos u hu
  have hderR : HasDerivAt lR
      (-δ / (A - u * δ + c) + (1 - p.ρ) * (Real.log ν - Real.log c) -
        (1 - p.ρ) * (Real.log (1 - ν) - Real.log (A - u * δ)) +
        (1 - u * (1 - p.ρ)) * (δ / (A - u * δ))) u := by
    have hlin := (hasDerivAt_id' u).mul_const δ
    have h1 := ((hlin.const_sub A).add_const c).log (add_pos hψu hc0).ne'
    have h2 := ((hasDerivAt_id' u).mul_const (1 - p.ρ)).mul_const (Real.log ν - Real.log c)
    have h3 := (((hasDerivAt_id' u).mul_const (1 - p.ρ)).const_sub 1).mul
      (((hlin.const_sub A).log hψu.ne').const_sub (Real.log (1 - ν)))
    have h := (h1.add h2).add h3
    rw [hlR]
    refine h.congr_deriv ?_
    field_simp
    ring
  set b := -δ / (A - u * δ + c) + (1 - p.ρ) * (Real.log ν - Real.log c) -
        (1 - p.ρ) * (Real.log (1 - ν) - Real.log (A - u * δ)) +
        (1 - u * (1 - p.ρ)) * (δ / (A - u * δ)) with hb
  set a := p.ρ * (δ / (A - u * δ)) with hadef
  have hexpR := hderR.exp
  have hPiγ : HasDerivAt (fun g ↦ (1 - δ) ^ (1 / (1 - p.α * p.η)) *
      ((1 - p.α) * p.η * (1 - δ) / (A - g * δ)) ^ p.ρ)
      ((1 - δ) ^ (1 / (1 - p.α * p.η)) *
        ((1 - p.α) * p.η * (1 - δ) / (A - u * δ)) ^ p.ρ * a) u := by
    have hi : HasDerivAt (fun g ↦ (1 - p.α) * p.η * (1 - δ) / (A - g * δ))
        ((1 - p.α) * p.η * (1 - δ) * δ / (A - u * δ) ^ 2) u := by
      have := (hasDerivAt_const u ((1 - p.α) * p.η * (1 - δ))).div
        (((hasDerivAt_id' u).mul_const δ).const_sub A) hψu.ne'
      convert this using 1; ring
    have := (hasDerivAt_rpow_logDeriv hi (r := p.ρ) (by positivity)).const_mul
      ((1 - δ) ^ (1 / (1 - p.α * p.η)))
    refine this.congr_deriv ?_
    have := p.η_pos
    rw [hadef]; field_simp
  have hev : ∀ᶠ g in 𝓝 u, g ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hu.1 hu.2
  refine ⟨a, b, by positivity, fun hle ↦ ?_, ?_, ?_⟩
  · -- `∂ ln R ≤ (1−ρ)δ/ψ ≤ ρδ/ψ = ∂ ln π`
    obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = A - u * δ := ⟨_, rfl⟩
    have hqD : (p.withγ u hu).νD δ = c / (ψ + c) := by
      change (1 - p.η) * (1 - δ) / ((p.withγ u hu).ψ δ + (1 - p.η) * (1 - δ)) = _
      rw [hqψ u hu, hc, hψdef]
    rw [hqD, ← hν, le_div_iff₀ (by rw [hψdef]; positivity)] at hle
    rw [← hψdef] at hψu hb hadef
    have hlog : Real.log ν - Real.log c - (Real.log (1 - ν) - Real.log ψ) ≤ 0 := by
      have h1 : ν * ψ ≤ (1 - ν) * c := by nlinarith
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hν0.ne' hψu.ne', Real.log_mul hν1.ne' hc0.ne'] at this
      linarith
    have hcfrac : c / (ψ + c) ≤ 1 - p.ρ := by
      rw [div_le_iff₀ (by positivity)]
      have hc' : c = (1 - p.ρ) * (1 - p.α * p.η) * (1 - δ) := by rw [hc, p.ρ_identities.2.2.1]
      have : (1 - p.α * p.η) * (1 - δ) ≤ ψ + c := by
        rw [hψdef, hA, hc]; nlinarith [mul_pos (sub_pos.2 hu.2) hδ0]
      rw [hc']
      nlinarith
    have e2 : δ / ψ - δ / (ψ + c) = δ / ψ * (c / (ψ + c)) := by field_simp; ring
    have h2 : δ / ψ * (c / (ψ + c)) ≤ δ / ψ * (1 - p.ρ) :=
      mul_le_mul_of_nonneg_left hcfrac (by positivity)
    have h3 : 0 ≤ u * (1 - p.ρ) * (δ / ψ) := by have := hu.1; positivity
    have hPOP' : 1 - p.ρ ≤ p.ρ := by have : (4 : ℝ) / 5 ≤ p.ρ := hPOP; linarith
    have h4 : δ / ψ * (1 - p.ρ) ≤ p.ρ * (δ / ψ) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hPOP' (by positivity)
    have hD : b = (1 - p.ρ) * (Real.log ν - Real.log c - (Real.log (1 - ν) - Real.log ψ)) +
        ((δ / ψ - δ / (ψ + c)) - u * (1 - p.ρ) * (δ / ψ)) := by rw [hb]; ring
    rw [hD, e2, hadef]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hρ1.le hlog]
  · have h := (((hexpR.const_add 1).mul hPiγ).sub (hexpR.mul_const (p.ωO N P P))).sub_const
      (p.lamO δ N P)
    refine (h.congr_of_eventuallyEq (hev.mono fun g hg ↦ ?_)).congr_deriv ?_
    · simp only [hg, dite_true]
      obtain ⟨eω, eL, -⟩ := hinv g hg
      rw [oligSlack, hR g hg, hπ g hg, eω, eL]
      rfl
    · rw [hR u hu, hπ u hu]; ring
  · have h := ((hasDerivAt_const u (p.θ δ N P P)).mul (hPiγ.sub_const (p.lamO δ N P))).sub
      ((hexpR.const_add 1).mul ((hasDerivAt_const u (p.ωO N P P)).sub hPiγ))
    refine (h.congr_of_eventuallyEq (hev.mono fun g hg ↦ ?_)).congr_deriv ?_
    · simp only [hg, dite_true]
      obtain ⟨eω, eL, eθ⟩ := hinv g hg
      rw [demSlack, (p.withγ g hg).σ_self hδ, hR g hg, hπ g hg, eω, eL, eθ]
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    · rw [hR u hu, hπ u hu]; simp only [Pi.sub_apply]; ring

/-- **STEP-18** (proof of Lemma B.12, `lem:od_statics`, "Capital intensity"). Assume (POP) and
A7, and vary `γ` with `N`, `P`, `α`, `η`, `δ` fixed. If an oligarchy that taxes at capacity
and a democracy are at peace at the parameters `p`, with `ν ≤ ν^D` there, then for every
`γ₂ ∈ [γ, 1)` the tax `δ` deters at `γ₂`: there is peace. A3 and free exit are not needed. -/
theorem lem_od_statics_capital (hPOP : p.POP) {N P δ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hpeace : p.CapacityPeace δ N P P) (hν : N / P ≤ p.νD δ) :
    ∀ (g : ℝ) (h : g ∈ Ioo 0 1), p.γ ≤ g →
      (p.withγ g h).TaxDeters δ N P P δ ∧ (p.withγ g h).CapacityPeace δ N P P := by
  have hP : 0 < P := hN.trans hNP
  have hTD := (p.capacityPeace_iff_taxDeters hN hNP hP hδ).1 hpeace
  have hθ := ((p.taxDeters_props hN hNP hP hδ).1 δ ⟨hδ.1.le, le_rfl⟩ hTD).1
  have hinv := p.oligDem_objects_withγ (δ := δ) hN hNP hP
  have hω := (p.ωO_eq hN hNP hP).2
  have hl : 0 < p.lamO δ N P :=
    div_pos (p.demIncomeZero_pos ⟨hδ.1.le, hδ.2⟩) (p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP)
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  intro g hg hγg
  -- the deterring tax `δ` at `g`
  have hTDg : (p.withγ g hg).TaxDeters δ N P P δ := by
    rcases hγg.eq_or_lt with e | hlt
    · subst e; exact hTD
    have hmem : ∀ u ∈ Icc p.γ g, u ∈ Ioo (0 : ℝ) 1 := fun u hu ↦
      ⟨p.γ_pos.trans_le hu.1, hu.2.trans_lt hg.2⟩
    -- `ν ≤ ν^D` on `[γ, g]`: `ψ(δ)` falls in `γ`
    have hνu : ∀ u (hu : u ∈ Icc p.γ g), N / P ≤ (p.withγ u (hmem u hu)).νD δ := by
      intro u hu
      refine hν.trans ?_
      change (1 - p.η) * (1 - δ) / (p.ψ δ + (1 - p.η) * (1 - δ)) ≤
        (1 - p.η) * (1 - δ) / ((p.withγ u (hmem u hu)).ψ δ + (1 - p.η) * (1 - δ))
      have hψu := ((p.withγ u (hmem u hu)).ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      change (1 - p.α) * p.η * (1 - δ) + (1 - u) * δ + (1 - p.η) * (1 - δ) ≤
        (1 - p.α) * p.η * (1 - δ) + (1 - p.γ) * δ + (1 - p.η) * (1 - δ)
      nlinarith [hu.1, hδ.1]
    -- the facts at `u`
    have hfacts : ∀ u (hu : u ∈ Icc p.γ g),
        0 < (p.withγ u (hmem u hu)).relStrengthOD δ N P P ∧ 0 < (p.withγ u (hmem u hu)).π δ ∧
          (p.withγ u (hmem u hu)).π δ < p.ωO N P P := by
      intro u hu
      have hδ0 : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
      exact ⟨(p.withγ u (hmem u hu)).relStrengthOD_pos hδ hN hNP hP,
        (p.withγ u (hmem u hu)).π_pos hδ0,
        ((p.withγ u (hmem u hu)).π_le_one ⟨hδ.1.le, hδ.2.le⟩).trans_lt hω⟩
    have hder := fun u (hu : u ∈ Icc p.γ g) ↦
      p.slacks_hasDerivAt_γ hPOP hN hNP hδ (hmem u hu)
    have hγ0 : p.γ ∈ Ioo (0 : ℝ) 1 := ⟨p.γ_pos, p.γ_lt_one⟩
    constructor
    · have := nonneg_of_deriv_pos_at_zeros hlt
        (f := fun g ↦ if h : g ∈ Ioo (0 : ℝ) 1 then (p.withγ g h).oligSlack δ N P P δ else 0)
        (fun u hu ↦ by
          obtain ⟨a, b, -, -, h, -⟩ := hder u hu
          exact h.continuousAt.continuousWithinAt)
        (fun u hu hz ↦ by
          obtain ⟨a, b, ha, hb, hO, -⟩ := hder u hu
          obtain ⟨hR, hπ, hπω⟩ := hfacts u hu
          have hz' : (p.withγ u (hmem u hu)).oligSlack δ N P P δ = 0 := by
            simpa only [hmem u hu, dite_true] using hz
          obtain ⟨eω, eL, -⟩ := hinv u (hmem u hu)
          rw [oligSlack, eω, eL] at hz'
          exact ⟨_, hO.hasDerivWithinAt, capital_sign_O hR hπ hl hπω ha (hb (hνu u hu)) hz'⟩)
        (by simp only [hγ0, dite_true]; exact hTD.1)
      simpa only [hg, dite_true] using this
    · have := nonneg_of_deriv_pos_at_zeros hlt
        (f := fun g ↦ if h : g ∈ Ioo (0 : ℝ) 1 then (p.withγ g h).demSlack δ N P P δ else 0)
        (fun u hu ↦ by
          obtain ⟨a, b, -, -, -, h⟩ := hder u hu
          exact h.continuousAt.continuousWithinAt)
        (fun u hu hz ↦ by
          obtain ⟨a, b, ha, hb, -, hD⟩ := hder u hu
          obtain ⟨hR, hπ, hπω⟩ := hfacts u hu
          have hz' : (p.withγ u (hmem u hu)).demSlack δ N P P δ = 0 := by
            simpa only [hmem u hu, dite_true] using hz
          obtain ⟨eω, eL, eθ⟩ := hinv u (hmem u hu)
          rw [demSlack, (p.withγ u (hmem u hu)).σ_self hδ, eω, eL, eθ] at hz'
          exact ⟨_, hD.hasDerivWithinAt, capital_sign_D hR hπ hl hπω ha (hb (hνu u hu)) hθ hz'⟩)
        (by simp only [hγ0, dite_true]; exact hTD.2)
      simpa only [hg, dite_true] using this
  exact ⟨hTDg, ((p.withγ g hg).capacityPeace_iff_taxDeters hN hNP hP hδ).2 hTDg⟩

/-- **RES-44** (Lemma B.12, `lem:od_statics`), part 1, breadth. Assume (POP) and A7. A pair at war
stays at war with a broader elite: if `N₁ ≤ N₂ < P`, war at `N₁` implies war at `N₂`, whether the
oligarchy chooses its tax or taxes at capacity. A3 and free exit are not needed. -/
theorem lem_od_statics_part1 (hPOP : p.POP) {N₁ N₂ P δ : ℝ} (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂)
    (hNP : N₂ < P) (hδ : δ ∈ Ioo 0 1) :
    (¬ (p.contest (oligDem N₁ P P δ)).Peace → ¬ (p.contest (oligDem N₂ P P δ)).Peace) ∧
      (¬ p.CapacityPeace δ N₁ P P → ¬ p.CapacityPeace δ N₂ P P) := by
  have hN₂0 : 0 < N₂ := hN₁.trans_le hN
  have hP : 0 < P := hN₂0.trans hNP
  obtain ⟨-, h2, h3⟩ := p.lem_od_statics_breadth hPOP hP hδ
  refine ⟨fun h hp ↦ h (h3 N₁ N₂ hN₁ hN hNP hp), fun h hp ↦ h ?_⟩
  rw [p.capacityPeace_iff_taxDeters hN₂0 hNP hP hδ] at hp
  rw [p.capacityPeace_iff_taxDeters hN₁ (hN.trans_lt hNP) hP hδ]
  exact h2 δ ⟨hδ.1, le_rfl⟩ N₁ N₂ hN₁ hN hNP hp

/-- **RES-44** (Lemma B.12, `lem:od_statics`), part 2, capacity. Assume (POP), free exit and A7. A
pair at war at the tax `δ` stays at war there with a more capable state: for
`0 < δ₁ ≤ δ₂ < 1`, war at `δ₁` implies war at `δ₂`. A3's bound `δ₂ ≤ τ^s` is not needed. -/
theorem lem_od_statics_part2 (hPOP : p.POP) {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < 1 →
      ¬ p.CapacityPeace δ₁ N P P → ¬ p.CapacityPeace δ₂ N P P := by
  intro δ₁ δ₂ h1 h12 hs hw hp
  have hP : 0 < P := hN.trans hNP
  have hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1 := ⟨h1.trans_le h12, hs⟩
  have hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1 := ⟨h1, h12.trans_lt hδ₂.2⟩
  rw [p.capacityPeace_iff_taxDeters hN hNP hP hδ₂] at hp
  have hθ := ((p.taxDeters_props hN hNP hP hδ₂).1 δ₂ ⟨hδ₂.1.le, le_rfl⟩ hp).1
  obtain ⟨-, hO, hD⟩ := p.lem_od_statics_capacity hPOP hN hNP hP hτ₀ hA5 δ₂ hδ₂ ⟨hθ, hp⟩
    (Or.inl rfl) δ₁ ⟨h1, h12⟩
  exact hw ((p.capacityPeace_iff_taxDeters hN hNP hP hδ₁).2 ⟨hO, hD⟩)

/-- **RES-44** (Lemma B.12, `lem:od_statics`), part 3, capital intensity. Assume (POP) and A7. A
pair at peace at the tax `δ` stays at peace there with more capital-intensive war if `ν ≤ ν^D`.
A3 and free exit are not needed. -/
theorem lem_od_statics_part3 (hPOP : p.POP) {N P δ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hpeace : p.CapacityPeace δ N P P) (hν : N / P ≤ p.νD δ) :
    ∀ (g : ℝ) (h : g ∈ Ioo 0 1), p.γ ≤ g → (p.withγ g h).CapacityPeace δ N P P :=
  fun g h hg ↦ (p.lem_od_statics_capital hPOP hN hNP hδ hpeace hν g h hg).2

/-! ### Who pays for peace (Proposition 4, `prop:od_peace`, parts 2 and 3)

The oligarchy chooses its tax given its firms: its armament is any `τ ∈ [0, δ]`. -/

/-- **RES-40** (Appendix B.9, `appendix:od_tax`, Lemma B.13, `lem:od_floor`). The smallest deterring
tax `τ̲^D`, where some tax deters. -/
noncomputable def τlowD (δ N P PD : ℝ) : ℝ :=
  theUnique (IsLeast {τ | τ ∈ Icc 0 δ ∧ p.TaxDeters δ N P PD τ})

/-- **RES-40**. For `0 < N < P`, `P_D > 0` (AUD-12) and `δ ∈ (0,1)`: if some tax deters, then
`τ̲^D ∈ (0, δ]` is the smallest deterring tax, `M_D(τ̲^D) = 0 ≤ M_O(τ̲^D)`, and with
`b^* = R(ω_O − π(τ̲^D))/(π(τ̲^D) − λ_O)` the pair `(τ̲^D, b^* B̄^D)` is the equilibrium
armament. (POP), A3, free exit and A7, standing in this subsection, are not needed. -/
theorem lem_od_floor {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) (h : ∃ τ ∈ Icc 0 δ, p.TaxDeters δ N P PD τ) :
    p.τlowD δ N P PD ∈ Ioc 0 δ ∧
    IsLeast {τ | τ ∈ Icc 0 δ ∧ p.TaxDeters δ N P PD τ} (p.τlowD δ N P PD) ∧
    p.demSlack δ N P PD (p.τlowD δ N P PD) = 0 ∧ 0 ≤ p.oligSlack δ N P PD (p.τlowD δ N P PD) ∧
    (p.contest (oligDem N P PD δ)).IsEquilibriumArmament
      ![p.τlowD δ N P PD,
        p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π (p.τlowD δ N P PD)) /
          (p.π (p.τlowD δ N P PD) - p.lamO δ N P) * p.demFullBudget δ PD] := by
  obtain ⟨hprops, -, hMD0, hcO, hantiO, hcD⟩ := p.taxDeters_props hN hNP hPD hδ
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hω := (p.ωO_eq hN hNP hPD).2
  have hBbar := p.demFullBudget_pos hδ hPD
  have hdet := (p.taxDeters_iff hN hNP hPD hδ).1
  -- the deterring taxes form a nonempty compact set; `τ̲^D` is its least element
  have hSeq : {τ | τ ∈ Icc 0 δ ∧ p.TaxDeters δ N P PD τ} =
      (Icc 0 δ ∩ p.oligSlack δ N P PD ⁻¹' Ici 0) ∩ (Icc 0 δ ∩ p.demSlack δ N P PD ⁻¹' Ici 0) := by
    ext τ
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h1, h3⟩, fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hcpt : IsCompact {τ | τ ∈ Icc 0 δ ∧ p.TaxDeters δ N P PD τ} := by
    refine isCompact_Icc.of_isClosed_subset ?_ fun τ hτ ↦ hτ.1
    rw [hSeq]
    exact (hcO.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).inter
      (hcD.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  obtain ⟨x, hx⟩ := hcpt.exists_isLeast (by obtain ⟨τ, hτ, h⟩ := h; exact ⟨τ, hτ, h⟩)
  have hL : IsLeast {τ | τ ∈ Icc 0 δ ∧ p.TaxDeters δ N P PD τ} (p.τlowD δ N P PD) :=
    theUnique_spec ⟨x, hx, fun y hy ↦ hy.unique hx⟩
  obtain ⟨t, ht⟩ : ∃ t, t = p.τlowD δ N P PD := ⟨_, rfl⟩
  rw [← ht] at hL ⊢
  obtain ⟨⟨htI, htdet⟩, hleast⟩ := hL
  obtain ⟨-, -, ht0⟩ := hprops t htI htdet
  -- `M_D(τ̲^D) = 0`: `M_D(0) < 0`, and a zero of `M_D` in `[0, τ̲^D]` deters
  have hMDt : p.demSlack δ N P PD t = 0 := by
    have hsub : Icc 0 t ⊆ Icc 0 δ := Icc_subset_Icc le_rfl htI.2
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht0.le (hcD.mono hsub)
      ⟨hMD0.le, htdet.2⟩
    have hcS : c ∈ {τ | τ ∈ Icc 0 δ ∧ p.TaxDeters δ N P PD τ} :=
      ⟨hsub hc, (hantiO.antitoneOn (hsub hc) htI hc.2) |> htdet.1.trans, hc0.ge⟩
    rw [← le_antisymm hc.2 (hleast hcS)]
    exact hc0
  refine ⟨⟨ht0, htI.2⟩, ⟨⟨htI, htdet⟩, hleast⟩, hMDt, htdet.1, ?_⟩
  -- the least budget share `L(τ)` rises in `τ` over the deterring taxes
  have hLmono : ∀ τ ∈ Icc 0 δ, p.TaxDeters δ N P PD τ → t ≤ τ →
      p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π t) / (p.π t - p.lamO δ N P) ≤
        p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) / (p.π τ - p.lamO δ N P) := by
    intro τ hτ hτdet htτ
    have hlt := (hprops t htI htdet).2.1
    have hlτ := (hprops τ hτ hτdet).2.1
    have hπ : p.π τ ≤ p.π t := p.π_props.2.1.antitoneOn ⟨htI.1, htI.2.trans hδ.2.le⟩
      ⟨hτ.1, hτ.2.trans hδ.2.le⟩ htτ
    have hπ1 : p.π t ≤ 1 := p.π_le_one ⟨htI.1, htI.2.trans hδ.2.le⟩
    rw [div_le_div_iff₀ (sub_pos.2 hlt) (sub_pos.2 hlτ)]
    nlinarith [mul_nonneg (mul_nonneg hR.le (sub_nonneg.2 hπ))
      (by linarith : (0 : ℝ) ≤ p.ωO N P PD - p.lamO δ N P)]
  obtain ⟨⟨-, hmd⟩, -⟩ := (hdet t htI).2 htdet
  refine ⟨hmd, fun b hb i ↦ ?_⟩
  have hbeq : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
  rw [hbeq] at hb
  obtain ⟨hb0, hbdet⟩ := p.oligDem_taxDeters_of_mutuallyDeterring hN hNP hPD hδ hb
  have htb := hleast ⟨hb0, hbdet⟩
  fin_cases i
  · exact htb
  · change _ * p.demFullBudget δ PD ≤ b 1
    have hB : b 1 ∈ Icc 0 (p.demFullBudget δ PD) := hb.1 1
    have hs : b 1 / p.demFullBudget δ PD ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hB.1 hBbar.le, (div_le_one hBbar).2 hB.2⟩
    have hb' : (p.contest (oligDem N P PD δ)).MutuallyDeterring
        ![b 0, b 1 / p.demFullBudget δ PD * p.demFullBudget δ PD] := by
      rwa [div_mul_cancel₀ _ hBbar.ne']
    have hle := ((hdet (b 0) hb0).2 hbdet).2 ⟨hs, hb'⟩
    calc _ ≤ p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π (b 0)) /
            (p.π (b 0) - p.lamO δ N P) * p.demFullBudget δ PD :=
          mul_le_mul_of_nonneg_right (hLmono (b 0) hb0 hbdet htb) hBbar.le
      _ ≤ b 1 / p.demFullBudget δ PD * p.demFullBudget δ PD :=
          mul_le_mul_of_nonneg_right hle hBbar.le
      _ = b 1 := div_mul_cancel₀ _ hBbar.ne'

/-- **RES-41** (Appendix B.9, `appendix:od_tax`, Lemma B.14, `lem:od_outer`), part 1. For
`0 < N < P`, `P_D > 0` and `δ ∈ (0,1)`: peace requires `θ > 0` and `1 > R/(1+R) ω_O + 1/(1+R) λ_O`.
-/
theorem lem_od_outer_part1 {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) (hpeace : (p.contest (oligDem N P PD δ)).Peace) :
    0 < p.θ δ N P PD ∧
      p.relStrengthOD δ N P PD / (1 + p.relStrengthOD δ N P PD) * p.ωO N P PD +
        1 / (1 + p.relStrengthOD δ N P PD) * p.lamO δ N P < 1 := by
  obtain ⟨τ, hτ, hdet⟩ := (p.taxDeters_iff hN hNP hPD hδ).2.1 hpeace
  obtain ⟨hθ, -, hτ0⟩ := (p.taxDeters_props hN hNP hPD hδ).1 τ hτ hdet
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  obtain ⟨-, hanti, h0, -⟩ := p.π_props
  have hπ : p.π τ < 1 := h0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨hτ.1, hτ.2.trans hδ.2.le⟩ hτ0
  have hMO := hdet.1
  simp only [oligSlack] at hMO
  refine ⟨hθ, ?_⟩
  have hR1 : 0 < 1 + p.relStrengthOD δ N P PD := by linarith
  rw [show p.relStrengthOD δ N P PD / (1 + p.relStrengthOD δ N P PD) * p.ωO N P PD +
      1 / (1 + p.relStrengthOD δ N P PD) * p.lamO δ N P =
      (p.relStrengthOD δ N P PD * p.ωO N P PD + p.lamO δ N P) /
        (1 + p.relStrengthOD δ N P PD) by field_simp, div_lt_one hR1]
  nlinarith

/-- **RES-41** (auxiliary). `σ(τ) ≥ τ/δ` for `τ ∈ (0, δ]`, at every capacity `δ ∈ (0,1)`: by
RES-07 and RES-22 (`d/dτ ln σ = 1/τ − b(τ)` with `b ≥ 0`), `σ(τ)/τ` is weakly decreasing, and
`σ(δ) = 1`. -/
theorem σ_ge_div {δ τ : ℝ} (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Ioc 0 δ) : τ / δ ≤ p.σ δ τ := by
  have hsub : Icc τ δ ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨hτ.1.trans_le ht.1, ht.2.trans_lt hδ.2⟩
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < p.σ δ t := by
    intro t ht
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hψ := (p.ψ_bounds ⟨ht.1.le, ht.2.le⟩).1
    have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
    have := ht.1
    have := hδ.1
    rw [σ]; positivity
  -- `t ↦ ln σ(t) − ln t` has the derivative `−b(t) ≤ 0` on `(0,1)`
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ Real.log (p.σ δ t) - Real.log t)
      (1 / t - p.strengthBracket t - t⁻¹) t :=
    fun t ht ↦ (p.hasDerivAt_log_σ hδ ht).sub (Real.hasDerivAt_log ht.1.ne')
  have hanti : AntitoneOn (fun t ↦ Real.log (p.σ δ t) - Real.log t) (Icc τ δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc τ δ)
      (fun t ht ↦ (hder t (hsub ht)).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦
        (hder t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht' := hsub (Ioo_subset_Icc_self ht)
      rw [(hder t ht').deriv, one_div]
      linarith [p.strengthBracket_nonneg ⟨ht'.1.le, ht'.2⟩]
  have h := hanti ⟨le_rfl, hτ.2⟩ ⟨hτ.2, le_rfl⟩ hτ.2
  simp only [p.σ_self hδ, Real.log_one, zero_sub] at h
  have hστ := hpos τ (hsub ⟨le_rfl, hτ.2⟩)
  rw [← Real.log_le_log_iff (div_pos hτ.1 hδ.1) hστ, Real.log_div hτ.1.ne' hδ.1.ne']
  linarith

/-- **RES-41**, part 2. Assume A3 and `R(θ−1) > 1`. There is a unique `τ̃ ∈ (0, δ)` with
`σ(τ̃)R(θ−1) = 1`, and `τ̃ ≤ δ/(R(θ−1))`; `τ̃` deters iff `M_O(τ̃) ≥ 0`; there is peace if
`π(δ/(R(θ−1))) ≥ R/(1+R) ω_O + 1/(1+R) λ_O`; and in peace `τ̲^D ≤ τ̃` and
`σ(τ̲^D) ≤ 1/(R(θ−1))`. -/
theorem lem_od_outer_part2 {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs)
    (hRθ : 1 < p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1)) :
    ∃ τt ∈ Ioo 0 δ, p.σ δ τt * (p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1)) = 1 ∧
      (∀ τ ∈ Ioo 0 δ, p.σ δ τ * (p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1)) = 1 →
        τ = τt) ∧
      τt ≤ δ / (p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1)) ∧
      (p.TaxDeters δ N P PD τt ↔ 0 ≤ p.oligSlack δ N P PD τt) ∧
      (p.relStrengthOD δ N P PD / (1 + p.relStrengthOD δ N P PD) * p.ωO N P PD +
          1 / (1 + p.relStrengthOD δ N P PD) * p.lamO δ N P ≤
          p.π (δ / (p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1))) →
        (p.contest (oligDem N P PD δ)).Peace) ∧
      ((p.contest (oligDem N P PD δ)).Peace →
        p.τlowD δ N P PD ≤ τt ∧
          p.σ δ (p.τlowD δ N P PD) ≤
            1 / (p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1))) := by
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  obtain ⟨-, -, -, hcO, hantiO, -⟩ := p.taxDeters_props hN hNP hPD hδ
  obtain ⟨hσc, hσm, hσ0, hσ1, -⟩ := p.σ_props hδ hδs
  obtain ⟨K, hK⟩ : ∃ K, K = p.relStrengthOD δ N P PD * (p.θ δ N P PD - 1) := ⟨_, rfl⟩
  rw [← hK] at hRθ ⊢
  have hK0 : 0 < K := by linarith
  have hθ1 : 0 < p.θ δ N P PD - 1 := by
    rw [hK] at hK0; exact pos_of_mul_pos_right hK0 hR.le
  have hθ : 0 < p.θ δ N P PD := by linarith
  have hiK : 1 / K ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.2 hK0, (div_lt_one hK0).2 hRθ⟩
  -- `σ` rises continuously from `0` to `1`, so it takes the value `1/K` once
  obtain ⟨τt, hτI, hτv⟩ := intermediate_value_Icc hδ.1.le hσc
    (⟨by rw [hσ0]; exact hiK.1.le, by rw [hσ1]; exact hiK.2.le⟩ : 1 / K ∈ Icc (p.σ δ 0) (p.σ δ δ))
  have hτ0 : 0 < τt := by
    rcases hτI.1.eq_or_lt with h | h
    · rw [← h, hσ0] at hτv; exact absurd hτv hiK.1.ne
    · exact h
  have hτδ : τt < δ := by
    rcases hτI.2.eq_or_lt with h | h
    · rw [h, hσ1] at hτv; exact absurd hτv.symm hiK.2.ne
    · exact h
  have hσK : p.σ δ τt * K = 1 := by rw [hτv]; field_simp
  have hσt : 0 < p.σ δ τt := by rw [hτv]; exact hiK.1
  -- `τ̃ ≤ δσ(τ̃) = δ/K`, as `σ(τ) ≥ τ/δ`
  have hbound : τt ≤ δ / K := by
    have := p.σ_ge_div hδ ⟨hτ0, hτI.2⟩
    rw [hτv, div_le_iff₀ hδ.1] at this
    rw [div_eq_mul_one_div]; linarith
  have hxI : δ / K ∈ Icc 0 δ := ⟨(div_pos hδ.1 hK0).le, div_le_self hδ.1.le hRθ.le⟩
  -- at `τ̃`, `M_D = θσM_O`
  have hdetiff : p.TaxDeters δ N P PD τt ↔ 0 ≤ p.oligSlack δ N P PD τt := by
    have hMD : p.demSlack δ N P PD τt = p.θ δ N P PD * p.σ δ τt * p.oligSlack δ N P PD τt := by
      rw [(p.slack_identity δ N P PD τt).2]
      linear_combination (p.ωO N P PD - p.π τt) * (hσK - p.σ δ τt * hK)
    rw [TaxDeters, hMD]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mul_nonneg (mul_pos hθ hσt).le h⟩⟩
  have hpeace := (p.taxDeters_iff hN hNP hPD hδ).2
  have hτtI : τt ∈ Icc 0 δ := hτI
  refine ⟨τt, ⟨hτ0, hτδ⟩, hσK, fun τ hτ hτK ↦ ?_, hbound, hdetiff, fun hc ↦ ?_, fun hp ↦ ?_⟩
  · refine hσm.injOn (Ioo_subset_Icc_self hτ) hτtI ?_
    rw [← mul_right_cancel₀ hK0.ne' (hτK.trans hσK.symm)]
  · -- the displayed condition is `M_O(δ/K) ≥ 0`, and `M_O` falls
    have hMOx : 0 ≤ p.oligSlack δ N P PD (δ / K) := by
      have hR1 : 0 < 1 + p.relStrengthOD δ N P PD := by linarith
      rw [show p.relStrengthOD δ N P PD / (1 + p.relStrengthOD δ N P PD) * p.ωO N P PD +
          1 / (1 + p.relStrengthOD δ N P PD) * p.lamO δ N P =
          (p.relStrengthOD δ N P PD * p.ωO N P PD + p.lamO δ N P) /
            (1 + p.relStrengthOD δ N P PD) by field_simp, div_le_iff₀ hR1] at hc
      simp only [oligSlack]
      linarith
    exact hpeace.2 ⟨τt, hτtI, hdetiff.2 (hMOx.trans (hantiO.antitoneOn hτtI hxI hbound))⟩
  · -- some deterring tax is at most `τ̃`
    obtain ⟨τ', hτ', hdet'⟩ := hpeace.1 hp
    have hex : ∃ τ ∈ Icc 0 δ, τ ≤ τt ∧ p.TaxDeters δ N P PD τ := by
      rcases le_or_gt τ' τt with h | h
      · exact ⟨τ', hτ', h, hdet'⟩
      · exact ⟨τt, hτtI, le_rfl,
          hdetiff.2 (hdet'.1.trans (hantiO.antitoneOn hτtI hτ' h.le))⟩
    obtain ⟨τ, hτ, hle, hdet⟩ := hex
    obtain ⟨hmem, -, -, -, -⟩ := p.lem_od_floor hN hNP hPD hδ ⟨τ, hτ, hdet⟩
    obtain ⟨-, hleast, -⟩ := p.lem_od_floor hN hNP hPD hδ ⟨τ, hτ, hdet⟩
    have hlow : p.τlowD δ N P PD ≤ τt := (hleast.2 ⟨hτ, hdet⟩).trans hle
    refine ⟨hlow, ?_⟩
    rw [← hτv]
    exact hσm.monotoneOn ⟨hmem.1.le, hmem.2⟩ hτtI hlow

/-- **RES-42** (Appendix B.9, `appendix:od_tax`, equation (B.25), `eq:dem_cost`). If
`τ ∈ [0, δ]` deters and the democracy holds the least deterring budget share
`b = R(ω_O − π(τ))/(π(τ) − λ_O)`, it gives up the share
`1 − I^D(b B̄^D; P_D)/I^D(0) = (1 − w^D/I^D(0)) b` of its unarmed income, where
`1 − w^D/I^D(0) = δ/(1 − αη(1−δ)) ≥ δ`. -/
theorem dem_cost {N P PD δ τ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Icc 0 δ) (hdet : p.TaxDeters δ N P PD τ) :
    1 - p.demIncome δ (p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) /
          (p.π τ - p.lamO δ N P) * p.demFullBudget δ PD) PD / p.demIncomeZero δ =
        (1 - p.demWage δ / p.demIncomeZero δ) *
          (p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) / (p.π τ - p.lamO δ N P)) ∧
      1 - p.demWage δ / p.demIncomeZero δ = δ / (1 - p.α * p.η * (1 - δ)) ∧
      δ ≤ δ / (1 - p.α * p.η * (1 - δ)) := by
  have hBbar := p.demFullBudget_pos hδ hPD
  obtain ⟨⟨hL0, hL1⟩, -⟩ := (((p.taxDeters_iff hN hNP hPD hδ).1 τ hτ).2 hdet).1
  have hI0 := p.demIncomeZero_pos ⟨hδ.1.le, hδ.2⟩
  have hw := p.demWage_pos hδ.2
  have hd := p.one_sub_αη_pos
  have ha : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hD : 0 < 1 - p.α * p.η * (1 - δ) := by
    have : p.α * p.η * (1 - δ) ≤ p.α * p.η := mul_le_of_le_one_right ha.le (by linarith [hδ.1])
    linarith
  obtain ⟨hI, -⟩ := p.demIncome_eq hδ hPD (mul_nonneg hL0 hBbar.le)
    (mul_le_of_le_one_left hBbar.le hL1)
  rw [hI, mul_div_cancel_right₀ _ hBbar.ne']
  have e : 1 - p.demWage δ / p.demIncomeZero δ = δ / (1 - p.α * p.η * (1 - δ)) := by
    rw [demIncomeZero]
    generalize p.demWage δ = w at hw ⊢
    generalize p.α * p.η = a at hd hD ⊢
    have h1 : 0 < (1 - δ) * (1 - a) := mul_pos h1δ hd
    have e1 : 1 + δ / ((1 - δ) * (1 - a)) = (1 - a * (1 - δ)) / ((1 - δ) * (1 - a)) := by
      field_simp; ring
    rw [e1, eq_div_iff hD.ne']
    field_simp
    ring
  refine ⟨by field_simp; ring, e, ?_⟩
  rw [le_div_iff₀ hD]
  nlinarith [mul_pos ha (mul_pos h1δ hδ.1)]

/-- **STEP-19** (proof of Proposition 4, `prop:od_peace`, part 2). Assume A7. There is peace
wherever an oligarchy that taxes at capacity is at peace; and if (a) holds with a strict inequality
for `π(δ)`, or (b) holds strictly with `θ > 0`, then `τ̲^D < δ`. (POP), A3 and free exit are not
needed. -/
theorem prop_od_peace_step2 {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1) :
    (p.CapacityPeace δ N P P → (p.contest (oligDem N P P δ)).Peace) ∧
    ((1 ≤ p.relStrengthOD δ N P P * (p.θ δ N P P - 1) ∧
        p.relStrengthOD δ N P P / (1 + p.relStrengthOD δ N P P) * p.ωO N P P +
          1 / (1 + p.relStrengthOD δ N P P) * p.lamO δ N P < p.π δ) ∨
      (0 < p.θ δ N P P ∧ p.relStrengthOD δ N P P * (p.θ δ N P P - 1) < 1 ∧
        (1 + p.relStrengthOD δ N P P) /
            (1 + p.relStrengthOD δ N P P + p.θ δ N P P) * p.ωO N P P +
          p.θ δ N P P / (1 + p.relStrengthOD δ N P P + p.θ δ N P P) * p.lamO δ N P <
          p.π δ) →
      p.τlowD δ N P P < δ) := by
  have hP : 0 < P := hN.trans hNP
  have hδδ : δ ∈ Icc 0 δ := ⟨hδ.1.le, le_rfl⟩
  have hpeace := (p.taxDeters_iff hN hNP hP hδ).2
  refine ⟨fun h ↦ hpeace.2 ⟨δ, hδδ, (p.capacityPeace_iff_taxDeters hN hNP hP hδ).1 h⟩, fun h ↦ ?_⟩
  -- under the strict conditions both slacks are positive at `δ`
  have hR := p.relStrengthOD_pos hδ hN hNP hP
  have hω := (p.ωO_eq hN hNP hP).2
  have hπ1 : p.π δ ≤ 1 := p.π_le_one ⟨hδ.1.le, hδ.2.le⟩
  have hpos : 0 < p.oligSlack δ N P P δ ∧ 0 < p.demSlack δ N P P δ := by
    have hσ := p.σ_self hδ
    obtain ⟨R, hRd⟩ : ∃ R, R = p.relStrengthOD δ N P P := ⟨_, rfl⟩
    obtain ⟨θ, hθd⟩ : ∃ θ, θ = p.θ δ N P P := ⟨_, rfl⟩
    obtain ⟨ω, hωd⟩ : ∃ ω, ω = p.ωO N P P := ⟨_, rfl⟩
    obtain ⟨l, hld⟩ : ∃ l, l = p.lamO δ N P := ⟨_, rfl⟩
    obtain ⟨π, hπd⟩ : ∃ π, π = p.π δ := ⟨_, rfl⟩
    have hMO : p.oligSlack δ N P P δ = (1 + R) * π - R * ω - l := by
      rw [oligSlack, hRd, hωd, hld, hπd]
    have hMD : p.demSlack δ N P P δ = θ * (π - l) - (1 + R) * (ω - π) := by
      rw [demSlack, hσ, hRd, hωd, hld, hπd, hθd]; ring
    rw [hMO, hMD]
    rw [← hRd, ← hθd, ← hωd, ← hld, ← hπd] at h
    rw [← hRd] at hR
    rw [← hωd] at hω
    rw [← hπd] at hπ1
    have hR1 : 0 < 1 + R := by linarith
    have hid : θ * (π - l) - (1 + R) * (ω - π) =
        θ * ((1 + R) * π - R * ω - l) + (ω - π) * (R * (θ - 1) - 1) := by ring
    rcases h with ⟨h1, h2⟩ | ⟨hθ, h1, h2⟩
    · rw [show R / (1 + R) * ω + 1 / (1 + R) * l = (R * ω + l) / (1 + R) by field_simp,
        div_lt_iff₀ hR1] at h2
      have hO : 0 < (1 + R) * π - R * ω - l := by linarith
      have hθ : 0 < θ := by
        have : 0 < R * (θ - 1) := by linarith
        linarith [pos_of_mul_pos_right this hR.le]
      refine ⟨hO, ?_⟩
      rw [hid]
      nlinarith [mul_pos hθ hO, mul_nonneg (by linarith : (0 : ℝ) ≤ ω - π)
        (by linarith : (0 : ℝ) ≤ R * (θ - 1) - 1)]
    · have hd : 0 < 1 + R + θ := by linarith
      rw [show (1 + R) / (1 + R + θ) * ω + θ / (1 + R + θ) * l =
          ((1 + R) * ω + θ * l) / (1 + R + θ) by field_simp, div_lt_iff₀ hd] at h2
      have hD : 0 < θ * (π - l) - (1 + R) * (ω - π) := by linarith
      refine ⟨?_, hD⟩
      have : 0 < θ * ((1 + R) * π - R * ω - l) := by
        rw [hid] at hD
        nlinarith [mul_pos (by linarith : (0 : ℝ) < ω - π)
          (by linarith : (0 : ℝ) < 1 - R * (θ - 1))]
      exact pos_of_mul_pos_right this hθ.le
  -- by continuity both slacks are positive at some tax below `δ`
  obtain ⟨-, -, -, hcO, -, hcD⟩ := p.taxDeters_props hN hNP hP hδ
  have hev : ∀ᶠ τ in 𝓝[<] δ,
      τ ∈ Ico 0 δ ∧ 0 < p.oligSlack δ N P P τ ∧ 0 < p.demSlack δ N P P τ := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hδ.1]
    have hO := ((hcO δ hδδ).mono Ico_subset_Icc_self).eventually (Ioi_mem_nhds hpos.1)
    have hD := ((hcD δ hδδ).mono Ico_subset_Icc_self).eventually (Ioi_mem_nhds hpos.2)
    exact Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.and hO hD)
  obtain ⟨τ, hτ, hO, hD⟩ := hev.exists
  have hτI : τ ∈ Icc 0 δ := Ico_subset_Icc_self hτ
  obtain ⟨-, hleast, -⟩ := p.lem_od_floor hN hNP hP hδ ⟨τ, hτI, hO.le, hD.le⟩
  exact (hleast.2 ⟨hτI, hO.le, hD.le⟩).trans_lt hτ.2

/-- **STEP-20** (proof of Proposition 4, `prop:od_peace`, part 3). The constant
`c = (2^ρ − 1) ν^(ν^s) (1−ν)^(1−ν^s)` of the democracy's cost of peace. -/
noncomputable def demCostConst (ν : ℝ) : ℝ :=
  ((2 : ℝ) ^ p.ρ - 1) * ν ^ p.νbar * (1 - ν) ^ (1 - p.νbar)

/-- **STEP-20**. Assume A7, with elite share `ν ∈ (0, 1−ρ]` (which is free exit at a zero tax),
and let `δ` vary in `(0, τ^s]`; (POP) is not needed. Then `c > 0`;
at every `δ` with peace the democracy gives up at least `cδ` and at most `δ/(1−αη)` of its unarmed
income at the equilibrium armament; and there are `C > 0` and `δ̄ > 0`, chosen before `N`, `P`
and `δ` and so depending on `ν` and the parameters only, such that at every `δ ∈ (0, δ̄]` with
peace the elite gives up at most `Cδ²`, `1 − π(τ̲^D) ≤ Cδ²`. AUD-09. -/
theorem prop_od_peace_step3 :
    (∀ ν ∈ Ioc 0 (1 - p.ρ), 0 < p.demCostConst ν) ∧
    (∀ {N P δ : ℝ}, 0 < N → N < P → N / P ≤ 1 - p.ρ → δ ∈ Ioc 0 p.τs →
      (p.contest (oligDem N P P δ)).Peace →
      p.demCostConst (N / P) * δ ≤
          1 - p.demIncome δ ((p.contest (oligDem N P P δ)).equilibriumArmament 1) P /
            p.demIncomeZero δ ∧
        1 - p.demIncome δ ((p.contest (oligDem N P P δ)).equilibriumArmament 1) P /
            p.demIncomeZero δ ≤ δ / (1 - p.α * p.η)) ∧
    ∀ ν ∈ Ioc 0 (1 - p.ρ), ∃ C > 0, ∃ δbar > 0, ∀ {N P δ : ℝ}, 0 < N → N < P → N / P = ν →
      δ ∈ Ioc 0 δbar → δ ≤ p.τs → (p.contest (oligDem N P P δ)).Peace →
      1 - p.π (p.τlowD δ N P P) ≤ C * δ ^ 2 := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hνb := p.νbar_mem
  have hνb1 : 0 < 1 - p.νbar := by linarith [hνb.2]
  have h2ρ : 1 < (2 : ℝ) ^ p.ρ := Real.one_lt_rpow one_lt_two hρ
  have hd := p.one_sub_αη_pos
  have ha : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
  obtain ⟨hτs, -⟩ := p.τs_spec
  -- under A7, `R ≥ r₀ = ν^(ν^s) (1−ν)^(1−ν^s)`, as `ν^D, 1 − ν^D ≤ 1`
  have hRge : ∀ {N P δ : ℝ}, 0 < N → N < P → δ ∈ Ioo 0 1 →
      (N / P) ^ p.νbar * (1 - N / P) ^ (1 - p.νbar) ≤ p.relStrengthOD δ N P P := by
    intro N P δ hN hNP hδ
    have hP := hN.trans hNP
    have hν0 : 0 < N / P := div_pos hN hP
    have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
    obtain ⟨hD0, hD1⟩ := (p.νD_eq hδ hP).2.1
    rw [(p.oligDem_closed_forms_ν hN hNP hδ).2.1, mul_comm]
    apply mul_le_mul
    · exact Real.rpow_le_rpow hν1.le (le_div_self hν1.le (sub_pos.2 hD1) (by linarith))
        hνb1.le
    · exact Real.rpow_le_rpow hν0.le (le_div_self hν0.le hD0 hD1.le) hνb.1.le
    · positivity
    · positivity
  have hc : ∀ ν ∈ Ioc 0 (1 - p.ρ), 0 < p.demCostConst ν := by
    intro ν hν
    have : 0 < 1 - ν := by linarith [hν.2]
    have := hν.1
    have : 0 < (2 : ℝ) ^ p.ρ - 1 := by linarith
    rw [demCostConst]
    positivity
  refine ⟨hc, fun {N P δ} hN hNP hνρ hδ hpeace ↦ ?_, fun ν hν ↦ ?_⟩
  · -- the democracy: at the equilibrium armament it holds the least share `b^* ∈ [c, 1]`
    have hP := hN.trans hNP
    have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt hτs.2⟩
    have hNρ : N ≤ (1 - p.ρ) * P := by rwa [div_le_iff₀ hP] at hνρ
    have hA5 := p.freeExit_zero_of_le hN hNP hNρ
    obtain ⟨hl0, -, -, -, -, -, hωO⟩ :=
      p.oligDem_full_mobilisation hN hNP hP hδ1 ⟨le_rfl, one_pos⟩ hA5
    obtain ⟨hων, hω2⟩ := hωO le_rfl
    have hR := p.relStrengthOD_pos hδ1 hN hNP hP
    obtain ⟨hprops, -⟩ := p.taxDeters_props hN hNP hP hδ1
    obtain ⟨τ, hτ, hdet⟩ := (p.taxDeters_iff hN hNP hP hδ1).2.1 hpeace
    obtain ⟨t, ht⟩ : ∃ t, t = p.τlowD δ N P P := ⟨_, rfl⟩
    obtain ⟨-, ⟨⟨htI, htdet⟩, -⟩, -, -, heqarm⟩ := p.lem_od_floor hN hNP hP hδ1 ⟨τ, hτ, hdet⟩
    rw [← ht] at heqarm htI htdet
    have harm := theUnique_eq ⟨_, heqarm, fun y hy ↦
      (p.contest (oligDem N P P δ)).isEquilibriumArmament_unique hy heqarm⟩ heqarm
    have h1 : (p.contest (oligDem N P P δ)).equilibriumArmament 1 =
        p.relStrengthOD δ N P P * (p.ωO N P P - p.π t) / (p.π t - p.lamO δ N P) *
          p.demFullBudget δ P := by
      rw [Contest.equilibriumArmament, harm]; rfl
    obtain ⟨hcost, he, -⟩ := p.dem_cost hN hNP hP hδ1 htI htdet
    obtain ⟨⟨hL0, hL1⟩, -⟩ := (((p.taxDeters_iff hN hNP hP hδ1).1 t htI).2 htdet).1
    rw [h1, hcost, he]
    have hlt := (hprops t htI htdet).2.1
    have hπ1 : p.π t ≤ 1 := p.π_le_one ⟨htI.1, htI.2.trans hδ1.2.le⟩
    have hD : 0 < 1 - p.α * p.η * (1 - δ) := by
      have : p.α * p.η * (1 - δ) ≤ p.α * p.η :=
        mul_le_of_le_one_right ha.le (by linarith [hδ1.1])
      linarith
    have hDle : 1 - p.α * p.η ≤ 1 - p.α * p.η * (1 - δ) := by nlinarith [hδ1.1]
    constructor
    · -- `b^* ≥ R(ω_O − 1)/(1 − λ_O) ≥ R(ω_O − 1) ≥ r₀(2^ρ − 1) = c`
      have hb1 : p.relStrengthOD δ N P P * (p.ωO N P P - 1) / (1 - p.lamO δ N P) ≤
          p.relStrengthOD δ N P P * (p.ωO N P P - p.π t) / (p.π t - p.lamO δ N P) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg (mul_nonneg hR.le (sub_nonneg.2 hπ1))
          (by linarith : (0 : ℝ) ≤ p.ωO N P P - p.lamO δ N P)]
      have hb2 : p.relStrengthOD δ N P P * (p.ωO N P P - 1) ≤
          p.relStrengthOD δ N P P * (p.ωO N P P - 1) / (1 - p.lamO δ N P) :=
        le_div_self (mul_nonneg hR.le (by linarith)) (by linarith) (by linarith)
      have hb3 : (N / P) ^ p.νbar * (1 - N / P) ^ (1 - p.νbar) * ((2 : ℝ) ^ p.ρ - 1) ≤
          p.relStrengthOD δ N P P * (p.ωO N P P - 1) :=
        mul_le_mul (hRge hN hNP hδ1) (by linarith) (by linarith) hR.le
      have hcL : p.demCostConst (N / P) ≤
          p.relStrengthOD δ N P P * (p.ωO N P P - p.π t) / (p.π t - p.lamO δ N P) := by
        rw [demCostConst]; linarith
      have hδD : δ ≤ δ / (1 - p.α * p.η * (1 - δ)) := by
        rw [le_div_iff₀ hD]; nlinarith [mul_pos ha (mul_pos (sub_pos.2 hδ1.2) hδ1.1)]
      calc p.demCostConst (N / P) * δ ≤ δ * (p.relStrengthOD δ N P P * (p.ωO N P P - p.π t) /
            (p.π t - p.lamO δ N P)) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcL hδ.1.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hδD hL0
    · calc δ / (1 - p.α * p.η * (1 - δ)) *
            (p.relStrengthOD δ N P P * (p.ωO N P P - p.π t) / (p.π t - p.lamO δ N P)) ≤
            δ / (1 - p.α * p.η * (1 - δ)) :=
          mul_le_of_le_one_right (div_nonneg hδ.1.le hD.le) hL1
        _ ≤ δ / (1 - p.α * p.η) := div_le_div_of_nonneg_left hδ.1.le hd hDle
  · -- the elite: constants depending on `ν` and the parameters only
    obtain ⟨hν0, hνρ⟩ := hν
    have hν1 : 0 < 1 - ν := by linarith
    have h2ν : 0 < 2 - ν := by linarith
    obtain ⟨w2, hw2⟩ : ∃ w2, w2 = (p.ρ / (1 - p.ρ) * (ν / (2 - ν))) ^ (1 - p.ρ) := ⟨_, rfl⟩
    have hb0 : 0 ≤ p.ρ / (1 - p.ρ) * (ν / (2 - ν)) := by positivity
    have hb1 : p.ρ / (1 - p.ρ) * (ν / (2 - ν)) < 1 := by
      rw [div_mul_div_comm, div_lt_one (by positivity)]
      nlinarith
    have hw2lt : w2 < 1 := by rw [hw2]; exact Real.rpow_lt_one hb0 hb1 hρ1
    have hw2nn : 0 ≤ w2 := by rw [hw2]; positivity
    obtain ⟨k, hk⟩ : ∃ k, k = (1 - w2) / (1 + w2) := ⟨_, rfl⟩
    have hk0 : 0 < k := by rw [hk]; exact div_pos (by linarith) (by linarith)
    obtain ⟨r0, hr0⟩ : ∃ r0, r0 = ν ^ p.νbar * (1 - ν) ^ (1 - p.νbar) := ⟨_, rfl⟩
    have hr00 : 0 < r0 := by rw [hr0]; positivity
    obtain ⟨d, hdd⟩ : ∃ d, d = 1 - p.α * p.η := ⟨_, rfl⟩
    rw [← hdd] at hd
    have hrdk : 0 < r0 * d * k := by positivity
    obtain ⟨ψ0, hψ0⟩ : ∃ ψ0, ψ0 = (1 - p.α) * p.η := ⟨_, rfl⟩
    have hψ00 : 0 < ψ0 := by rw [hψ0]; exact mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
    have hc1 : 0 < p.c1 := by rw [c1]; exact add_pos (one_div_pos.2 p.one_sub_αη_pos) hρ
    have hs1 : 0 < 1 - p.τs := sub_pos.2 hτs.2
    obtain ⟨K, hK⟩ : ∃ K, K = p.c1 / (1 - p.τs) + p.ρ * |p.ψ'| / ψ0 := ⟨_, rfl⟩
    have hK0 : 0 < K := by
      rw [hK]
      exact add_pos_of_pos_of_nonneg (div_pos hc1 hs1)
        (div_nonneg (mul_nonneg hρ.le (abs_nonneg _)) hψ00.le)
    refine ⟨K * (2 / (r0 * d * k)), mul_pos hK0 (div_pos two_pos hrdk),
      min (min (d * (1 - w2) / 2) (1 / 2)) (r0 * d * k / 4),
      lt_min (lt_min (by nlinarith) (by norm_num)) (by positivity),
      fun {N P δ} hN hNP hNPν hδ hδs hpeace ↦ ?_⟩
    have hP := hN.trans hNP
    have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδs.trans_lt hτs.2⟩
    have hδa : δ ≤ d * (1 - w2) / 2 := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδb : δ ≤ 1 / 2 := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδc : δ ≤ r0 * d * k / 4 := hδ.2.trans (min_le_right _ _)
    -- `w^D ≥ (1 + w₂)/2` for `δ ≤ δ₁` (Bernoulli)
    have hwD : (1 + w2) / 2 ≤ p.demWage δ := by
      rw [demWage, ← hdd]
      have hs : (-1 : ℝ) ≤ -δ := by linarith [hδ1.2]
      have hB := one_add_mul_self_le_rpow_one_add hs (p := 1 / d)
        (by rw [le_div_iff₀ hd]; linarith)
      rw [← sub_eq_add_neg] at hB
      have : 1 / d * δ ≤ (1 - w2) / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]; linarith
      linarith
    have hwDpos : 0 < p.demWage δ := p.demWage_pos hδ1.2
    have hfrac : k ≤ 1 - w2 / p.demWage δ := by
      have h1 : w2 / p.demWage δ ≤ w2 / ((1 + w2) / 2) :=
        div_le_div_of_nonneg_left hw2nn (by positivity) hwD
      have e : k = 1 - w2 / ((1 + w2) / 2) := by rw [hk]; field_simp; ring
      linarith
    -- `R(θ−1) ≥ r₀(1−αη)(1−δ)k/δ`, so `2δR(θ−1) ≥ r₀(1−αη)k` and `R(θ−1) ≥ 2`
    have hw2eq : p.wage 0 N (P + P) = w2 := by
      rw [(p.oligDem_closed_forms_ν hN hNP hδ1).2.2.2, hNPν, hw2]
    have hθ1 := (p.θ_sub_one_eq (N := N) (P := P) (PD := P) hδ1).2
    rw [hw2eq, ← hdd] at hθ1
    have hR := hRge hN hNP hδ1
    rw [hNPν, ← hr0] at hR
    have hRpos := p.relStrengthOD_pos hδ1 hN hNP hP
    have hM : r0 * d * k ≤ 2 * δ * (p.relStrengthOD δ N P P * (p.θ δ N P P - 1)) := by
      rw [hθ1]
      have hδ0 : δ ≠ 0 := hδ.1.ne'
      have e : 2 * δ * (p.relStrengthOD δ N P P * (d * (1 - δ) / δ * (1 - w2 / p.demWage δ))) =
          (p.relStrengthOD δ N P P * (1 - w2 / p.demWage δ)) * (2 * d * (1 - δ)) := by
        field_simp
      rw [e]
      have h1 : r0 * k ≤ p.relStrengthOD δ N P P * (1 - w2 / p.demWage δ) :=
        mul_le_mul hR hfrac hk0.le hRpos.le
      have h2 : d ≤ 2 * d * (1 - δ) := by
        calc d = d * 1 := (mul_one d).symm
          _ ≤ d * (2 * (1 - δ)) := mul_le_mul_of_nonneg_left (by linarith) hd.le
          _ = 2 * d * (1 - δ) := by ring
      calc r0 * d * k = r0 * k * d := by ring
        _ ≤ _ := mul_le_mul h1 h2 hd.le (le_trans (by positivity) h1)
    have hM2 : 2 ≤ p.relStrengthOD δ N P P * (p.θ δ N P P - 1) := by
      have : 2 * δ * 2 ≤ 2 * δ * (p.relStrengthOD δ N P P * (p.θ δ N P P - 1)) := by linarith
      exact le_of_mul_le_mul_left this (by linarith [hδ.1])
    obtain ⟨τt, -, -, -, hτt, -, -, hpb⟩ :=
      p.lem_od_outer_part2 hN hNP hP hδ1 hδs
        (by linarith : (1 : ℝ) < p.relStrengthOD δ N P P * (p.θ δ N P P - 1))
    obtain ⟨hlow, -⟩ := hpb hpeace
    -- `τ̲^D ≤ δ/(R(θ−1)) ≤ C₁δ²`
    have hMpos : 0 < p.relStrengthOD δ N P P * (p.θ δ N P P - 1) := by linarith
    have hC1 : δ / (p.relStrengthOD δ N P P * (p.θ δ N P P - 1)) ≤ 2 / (r0 * d * k) * δ ^ 2 := by
      rw [div_le_iff₀ hMpos, show 2 / (r0 * d * k) * δ ^ 2 *
          (p.relStrengthOD δ N P P * (p.θ δ N P P - 1)) =
          δ * (2 * δ * (p.relStrengthOD δ N P P * (p.θ δ N P P - 1))) / (r0 * d * k) by
          field_simp, le_div_iff₀ hrdk]
      exact mul_le_mul_of_nonneg_left hM hδ.1.le
    -- `1 − π(t) ≤ −ln π(t) ≤ Kt` on `[0, τ^s]`
    obtain ⟨τ, hτ, hdet⟩ := (p.taxDeters_iff hN hNP hP hδ1).2.1 hpeace
    obtain ⟨hmem, -⟩ := p.lem_od_floor hN hNP hP hδ1 ⟨τ, hτ, hdet⟩
    obtain ⟨t, ht⟩ : ∃ t, t = p.τlowD δ N P P := ⟨_, rfl⟩
    rw [← ht] at hmem hlow ⊢
    have ht0 := hmem.1
    have hts : t ≤ p.τs := hmem.2.trans hδs
    have h1t : 0 < 1 - t := by linarith [hτs.2]
    have hπpos := p.π_pos ⟨ht0.le, by linarith⟩
    have hneg := p.neg_log_π_eq ⟨ht0.le, by linarith⟩
    rw [← hψ0] at hneg
    have hlog1 : Real.log (1 / (1 - t)) ≤ t / (1 - p.τs) := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.2 h1t)
      have e : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp; ring
      rw [e] at h
      exact h.trans (div_le_div_of_nonneg_left ht0.le hs1 (by linarith))
    have hψt := (p.ψ_bounds ⟨ht0.le, by linarith⟩).1
    have hlog2 : Real.log (p.ψ t / ψ0) ≤ t * |p.ψ'| / ψ0 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hψt hψ00)
      have e : p.ψ t / ψ0 - 1 = t * p.ψ' / ψ0 := by
        have hid := (p.ψ_identities t).2.2.1
        rw [← hψ0] at hid
        field_simp
        linarith
      rw [e] at h
      exact h.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le) hψ00.le)
    have hKt : 1 - p.π t ≤ K * t := by
      have h0 : 1 - p.π t ≤ -Real.log (p.π t) := by
        linarith [Real.log_le_sub_one_of_pos hπpos]
      rw [hneg] at h0
      have e : K * t = p.c1 * (t / (1 - p.τs)) + p.ρ * (t * |p.ψ'| / ψ0) := by
        rw [hK]; ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_left hlog1 hc1.le, mul_le_mul_of_nonneg_left hlog2 hρ.le]
    calc 1 - p.π t ≤ K * t := hKt
      _ ≤ K * (2 / (r0 * d * k) * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (hlow.trans (hτt.trans hC1)) hK0.le
      _ = K * (2 / (r0 * d * k)) * δ ^ 2 := by ring

/-- **RES-43** (Section 4.5, `subsec:dyads_compared`; proof of Proposition 5, `prop:od_vs_oo`,
part 1). Defeat by a democracy is milder:
`λ_O − w₂/Π(0,N;P) = θ (I^D(0) − w^D)/Π(0,N;P)`, where under A7 `w₂/Π(0,N;P) = λ` is the payoff
from defeat by an identical oligarchy. -/
theorem lamO_sub_lam {N P PD δ : ℝ} (hPD : 0 < PD) (hδ : δ ∈ Ioo 0 1) :
    p.lamO δ N P - p.wage 0 N (P + PD) / p.barrierProfit 0 N P =
      p.θ δ N P PD * (p.demIncomeZero δ - p.demWage δ) / p.barrierProfit 0 N P := by
  have hgap := (p.demIncome_eq hδ hPD (p.demFullBudget_pos hδ hPD).le le_rfl).2.2.1
  rw [lamO, θ, div_mul_cancel₀ _ hgap.ne', sub_div]

/-- **STEP-21** (proof of Proposition 4, `prop:od_peace`, part 2, the comparison of taxes, steps
1–3; equation (B.26), `eq:cn_contra`).
Assume (POP), A3, free exit and A7. Let two identical oligarchies, each identical to the given
oligarchy, be at peace, with the equilibrium tax `τ̲`. If `M_O(τ̲) ≥ 0`, then `M_D(τ̲) > 0`. -/
theorem prop_od_peace_taxes_step3 (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeace : (p.contest (identicalOligarchies N P δ)).Peace)
    (hMO : 0 ≤ p.oligSlack δ N P P (p.τlow N P δ)) :
    0 < p.demSlack δ N P P (p.τlow N P δ) := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have hρI : p.ρ ∈ Ico (4 / 5 : ℝ) 1 := ⟨hPOP, p.ρ_lt_one⟩
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  obtain ⟨hcond, hpart2⟩ := p.symmetric_peace_condition hPOP hN hNP hδ hδs hτ₀ hA5
  obtain ⟨hleast, -, -⟩ := p.τlow_spec hPOP hN hNP hδ hδs hτ₀ hA5 hpeace
  obtain ⟨τl, hτl, hS, hσeq, -⟩ := hpart2 hpeace
  have hτlS : τl ∈ {τ | τ ∈ Icc 0 δ ∧
      (p.contest (identicalOligarchies N P δ)).MutuallyDeterring fun _ ↦ τ} := by
    rw [hS]; exact ⟨le_rfl, hτl.2⟩
  have hlow : p.τlow N P δ = τl := hleast.unique (by rw [hS]; exact isLeast_Icc hτl.2)
  rw [hlow] at hMO ⊢
  -- step 1: the facts at `τ̲`
  obtain ⟨hπl, hiff⟩ := p.lem_symmetric1 hN hNP hδ hδs hτ₀ hA5 hτlS.1 0 (hτlS.2.2 0)
  have hlπ := (hiff.1 hπl).1
  obtain ⟨-, hσm, hσ0, -, -⟩ := p.σ_props hδ hδs
  have hσpos : 0 < p.σ δ τl := by
    rw [← hσ0]; exact hσm ⟨le_rfl, hδ.1.le⟩ ⟨hτl.1.le, hτl.2⟩ hτl.1
  have hσeq' : p.σ δ τl * (p.π τl - p.lam (N / P)) = p.ω (N / P) - p.π τl := by
    rw [hσeq, σstar, div_mul_cancel₀ _ (sub_pos.2 hlπ).ne']
  obtain ⟨hωO, -, -⟩ := p.oligDem_objects_eq hN hNP hδ
  obtain ⟨hW2, hL2, hPi2q, hw2q⟩ := p.ω_lam_eq hN hNP
  obtain ⟨-, -, -, -, -, hωl⟩ := p.ω_lam_props
  obtain ⟨hω2, hl0⟩ := hωl _ hν
  have hPi0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hI0 := (p.oligDem_full_mobilisation hN hNP hP hδ hτ₀ hA5).2.2.1
  have hgap := (p.demIncome_eq hδ hP (p.demFullBudget_pos hδ hP).le le_rfl).2.2.1
  have hmilder := p.lamO_sub_lam (N := N) (P := P) hP hδ
  rw [← two_mul] at hmilder
  -- step 2: bounds from peace between the oligarchies
  obtain ⟨hA1, hA2, hA3⟩ := prop_od_peace_taxes_step2_two_rpow hρI
  have e1 : (2 : ℝ) ^ (p.ρ - 1) = (2 : ℝ) ^ p.ρ / 2 := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  have e2 : (2 : ℝ) ^ (1 - p.ρ) = 2 / (2 : ℝ) ^ p.ρ := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  rw [e1] at hA2 hA3
  rw [e2] at hA1
  have hA0 : 0 < (2 : ℝ) ^ p.ρ := by positivity
  have hwD : p.π δ ≤ p.demWage δ := (p.π_decline ⟨hδ.1.le, hδ.2⟩).2.2.2.1
  have hπδ := hcond.1 hpeace
  obtain ⟨q, hq⟩ : ∃ q, q = p.lam (N / P) / p.ω (N / P) := ⟨_, rfl⟩
  have hω0 : 0 < p.ω (N / P) := by linarith
  have hq0 : 0 < q := by rw [hq]; exact div_pos hl0 hω0
  rw [← hq] at hPi2q hw2q
  have hlq : p.lam (N / P) = q * p.ω (N / P) := by rw [hq, div_mul_cancel₀ _ hω0.ne']
  have hwDlow : (2 : ℝ) ^ p.ρ / 2 * (1 + q) < p.demWage δ := by
    have : (2 : ℝ) ^ p.ρ / 2 * (1 + q) < p.ω (N / P) / 2 * (1 + q) := by
      have := mul_lt_mul_of_pos_right hω2 (by linarith : (0 : ℝ) < 1 + q)
      linarith
    rw [hlq] at hπδ
    linarith
  have hwD1 : p.demWage δ < 1 := by linarith
  have hq1 : q < 3 / 20 := by
    have : (2 : ℝ) ^ p.ρ * (1 + q) < 2 := by linarith
    have h2 : 1 + q < 2 / (2 : ℝ) ^ p.ρ := by rw [lt_div_iff₀ hA0]; linarith
    linarith
  have hwD87 : 0.87 < p.demWage δ := by nlinarith
  have hY : p.demIncomeZero δ - p.demWage δ < 0.13 := by linarith
  have hX : 5 / 4 < p.π τl * p.barrierProfit 0 N P - p.demIncomeZero δ := by
    have hprize := prop_od_peace_taxes_step2_prize ⟨hq0, hq1⟩ hPOP
    rw [← hPi2q] at hprize
    have hw2 : 0 < p.wage 0 N (2 * P) := by rw [hw2q]; positivity
    have hW2' : p.ω (N / P) * p.barrierProfit 0 N P = p.barrierProfit 0 N (2 * P) := by
      rw [← hW2, div_mul_cancel₀ _ hPi0.ne']
    have hL2' : p.lam (N / P) * p.barrierProfit 0 N P = p.wage 0 N (2 * P) := by
      rw [← hL2, div_mul_cancel₀ _ hPi0.ne']
    have := mul_le_mul_of_nonneg_right hπl hPi0.le
    have e : (p.ω (N / P) + p.lam (N / P)) / 2 * p.barrierProfit 0 N P =
        (p.barrierProfit 0 N (2 * P) + p.wage 0 N (2 * P)) / 2 := by
      rw [← hW2', ← hL2']; ring
    linarith
  -- step 3: the willingness to arm
  have hw2c : p.wage 0 N (2 * P) < (3 / 20 : ℝ) ^ (1 - p.ρ) := by
    rw [hw2q]; exact Real.rpow_lt_rpow hq0.le hq1 hρ1
  have hθ := prop_od_peace_taxes_step3_θ hρI
  rw [e1] at hθ
  have hθgt : 12 / 5 < p.θ δ N P P := by
    rw [θ, ← two_mul]
    have hc1 : 0 < 1 - (3 / 20 : ℝ) ^ (1 - p.ρ) := by linarith
    have hb1 : 0 < 1 - (2 : ℝ) ^ p.ρ / 2 := by linarith
    have hd1 : 0 < 1 - p.demWage δ := by linarith
    calc (12 : ℝ) / 5 < (1 - (3 / 20 : ℝ) ^ (1 - p.ρ)) / (1 - (2 : ℝ) ^ p.ρ / 2) := hθ
      _ < (1 - p.wage 0 N (2 * P)) / (1 - (2 : ℝ) ^ p.ρ / 2) :=
          div_lt_div_of_pos_right (by linarith) hb1
      _ < (1 - p.wage 0 N (2 * P)) / (1 - p.demWage δ) :=
          div_lt_div_of_pos_left (by linarith) hd1 (by linarith)
      _ ≤ (p.demIncomeZero δ - p.wage 0 N (2 * P)) / (p.demIncomeZero δ - p.demWage δ) := by
          rw [div_le_div_iff₀ hd1 hgap]
          nlinarith [mul_nonneg (sub_nonneg.2 hI0) (by linarith :
            (0 : ℝ) ≤ p.demWage δ - p.wage 0 N (2 * P))]
  -- the contradiction with (B.26) (`eq:cn_contra`)
  have hlO : p.lamO δ N P * p.barrierProfit 0 N P = p.demIncomeZero δ := by
    rw [lamO, div_mul_cancel₀ _ hPi0.ne']
  have hlam : (p.lamO δ N P - p.lam (N / P)) * p.barrierProfit 0 N P =
      p.θ δ N P P * (p.demIncomeZero δ - p.demWage δ) := by
    rw [← hL2, hmilder, div_mul_cancel₀ _ hPi0.ne']
  have hMO' := hMO
  simp only [oligSlack] at hMO'
  rw [hωO] at hMO'
  have key := prop_od_peace_taxes_step3_core hσpos hPi0 hσeq' hMO' hlO hlam hθgt hX hY
  rw [demSlack, hωO]
  exact key

/-- **STEP-22** (proof of Proposition 4, `prop:od_peace`, part 2, the comparison of taxes, step 4).
Under the hypotheses of STEP-21: if
the oligarchy is at peace both with the democracy and with an oligarchy identical to itself,
then `τ̲^D < τ̲`. -/
theorem prop_od_peace_taxes_step4 (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeaceD : (p.contest (oligDem N P P δ)).Peace)
    (hpeaceO : (p.contest (identicalOligarchies N P δ)).Peace) :
    p.τlowD δ N P P < p.τlow N P δ := by
  have hP : 0 < P := hN.trans hNP
  obtain ⟨-, -, -, -, hantiO, -⟩ := p.taxDeters_props hN hNP hP hδ
  obtain ⟨hmem, hleast, hMD0, hMO0, -⟩ :=
    p.lem_od_floor hN hNP hP hδ ((p.taxDeters_iff hN hNP hP hδ).2.1 hpeaceD)
  obtain ⟨-, htl, -⟩ := p.τlow_spec hPOP hN hNP hδ hδs hτ₀ hA5 hpeaceO
  by_contra! hle
  have hlI : p.τlow N P δ ∈ Icc 0 δ := ⟨htl.1.le, htl.2⟩
  have hMO : 0 ≤ p.oligSlack δ N P P (p.τlow N P δ) :=
    hMO0.trans (hantiO.antitoneOn hlI ⟨hmem.1.le, hmem.2⟩ hle)
  have hMD := p.prop_od_peace_taxes_step3 hPOP hN hNP hδ hδs hτ₀ hA5 hpeaceO hMO
  have heq : p.τlowD δ N P P = p.τlow N P δ := le_antisymm (hleast.2 ⟨hlI, hMO, hMD.le⟩) hle
  rw [← heq, hMD0] at hMD
  exact lt_irrefl 0 hMD

/-- **RES-39** (Sections 4.4.1 and 4.4.3, `subsubsec:od_peace`, `subsubsec:od_excess`,
Proposition 4, `prop:od_peace`), part 1. For every `P_D > 0` (AUD-12), let the oligarchy tax at
capacity. There is peace iff `θ > 0` and
`π(δ) ≥ max{(Rω_O + λ_O)/(1+R), ((1+R)ω_O + θλ_O)/(1+R+θ)}`. (POP), A3 and free exit are not
needed. -/
theorem prop_od_peace_part1 {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hPD : 0 < PD)
    (hδ : δ ∈ Ioo 0 1) :
    p.CapacityPeace δ N P PD ↔ 0 < p.θ δ N P PD ∧
      max ((p.relStrengthOD δ N P PD * p.ωO N P PD + p.lamO δ N P) /
            (1 + p.relStrengthOD δ N P PD))
          (((1 + p.relStrengthOD δ N P PD) * p.ωO N P PD + p.θ δ N P PD * p.lamO δ N P) /
            (1 + p.relStrengthOD δ N P PD + p.θ δ N P PD)) ≤ p.π δ := by
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hprops := (p.taxDeters_props hN hNP hPD hδ).1 δ ⟨hδ.1.le, le_rfl⟩
  have hsl := p.capacity_thresholds_iff_slacks hN hNP hPD hδ
  have wa : ∀ R ω l : ℝ, 0 < R → R / (1 + R) * ω + 1 / (1 + R) * l = (R * ω + l) / (1 + R) := by
    intro R ω l hR
    have hR1 : 0 < 1 + R := by linarith
    field_simp
  have wb : ∀ R θ ω l : ℝ, 0 < R → 0 < θ →
      (1 + R) / (1 + R + θ) * ω + θ / (1 + R + θ) * l =
        ((1 + R) * ω + θ * l) / (1 + R + θ) := by
    intro R θ ω l hR hθ
    have hd : 0 < 1 + R + θ := by linarith
    field_simp
  rw [p.capacityPeace_iff_taxDeters hN hNP hPD hδ, max_le_iff]
  constructor
  · intro h
    have hθ := (hprops h).1
    obtain ⟨hA, hB⟩ := hsl hθ
    exact ⟨hθ, by rw [← wa _ _ _ hR]; exact hA.2 h.1, by rw [← wb _ _ _ _ hR hθ]; exact hB.2 h.2⟩
  · rintro ⟨hθ, h1, h2⟩
    obtain ⟨hA, hB⟩ := hsl hθ
    exact ⟨hA.1 (by rw [wa _ _ _ hR]; exact h1), hB.1 (by rw [wb _ _ _ _ hR hθ]; exact h2)⟩

/-- **RES-39** (Proposition 4, `prop:od_peace`), part 2, first claim. Assume A7, and let the
oligarchy choose its tax given its firms. There is peace wherever an oligarchy that taxes at
capacity is at peace, and where the condition of part 1 holds strictly, the oligarchy taxes below
capacity. (POP), A3 and free exit are not needed. -/
theorem prop_od_peace_part2_1 {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1) :
    (p.CapacityPeace δ N P P → (p.contest (oligDem N P P δ)).Peace) ∧
    ((1 ≤ p.relStrengthOD δ N P P * (p.θ δ N P P - 1) ∧
        p.relStrengthOD δ N P P / (1 + p.relStrengthOD δ N P P) * p.ωO N P P +
          1 / (1 + p.relStrengthOD δ N P P) * p.lamO δ N P < p.π δ) ∨
      (0 < p.θ δ N P P ∧ p.relStrengthOD δ N P P * (p.θ δ N P P - 1) < 1 ∧
        (1 + p.relStrengthOD δ N P P) /
            (1 + p.relStrengthOD δ N P P + p.θ δ N P P) * p.ωO N P P +
          p.θ δ N P P / (1 + p.relStrengthOD δ N P P + p.θ δ N P P) * p.lamO δ N P <
          p.π δ) →
      p.τlowD δ N P P < δ) :=
  p.prop_od_peace_step2 hN hNP hδ

/-- **RES-39**, part 2, second claim. If the oligarchy is at peace both with the democracy and
with an oligarchy identical to itself, then `τ̲^D < τ̲`. -/
theorem prop_od_peace_part2_2 (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeaceD : (p.contest (oligDem N P P δ)).Peace)
    (hpeaceO : (p.contest (identicalOligarchies N P δ)).Peace) :
    p.τlowD δ N P P < p.τlow N P δ :=
  p.prop_od_peace_taxes_step4 hPOP hN hNP hδ hδs hτ₀ hA5 hpeaceD hpeaceO

/-- **RES-39**, part 3. With `c`, `C`, `δ̄` of STEP-20: at every `δ ∈ (0, δ̄]` (within
`(0, τ^s]`) at which there is peace, the democracy gives up at least `cδ` and at most `δ/(1−αη)`
of its unarmed income, and the elite at most `Cδ²` of its own. (POP) is not needed for this
part. -/
theorem prop_od_peace_part3 :
    ∀ ν ∈ Ioc 0 (1 - p.ρ), 0 < p.demCostConst ν ∧ ∃ C > 0, ∃ δbar > 0,
      ∀ {N P δ : ℝ}, 0 < N → N < P → N / P = ν → δ ∈ Ioc 0 δbar → δ ≤ p.τs →
      (p.contest (oligDem N P P δ)).Peace →
      p.demCostConst ν * δ ≤
          1 - p.demIncome δ ((p.contest (oligDem N P P δ)).equilibriumArmament 1) P /
            p.demIncomeZero δ ∧
        1 - p.demIncome δ ((p.contest (oligDem N P P δ)).equilibriumArmament 1) P /
            p.demIncomeZero δ ≤ δ / (1 - p.α * p.η) ∧
        1 - p.π (p.τlowD δ N P P) ≤ C * δ ^ 2 := by
  obtain ⟨hc, hdem, helite⟩ := p.prop_od_peace_step3
  intro ν hν
  obtain ⟨C, hC, δbar, hδbar, h⟩ := helite ν hν
  refine ⟨hc ν hν, C, hC, δbar, hδbar, fun {N P δ} hN hNP hNPν hδ hδs hpeace ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hdem hN hNP (hNPν ▸ hν.2) ⟨hδ.1, hδs⟩ hpeace
  rw [hNPν] at h1
  exact ⟨h1, h2, h hN hNP hNPν hδ hδs hpeace⟩

/-- **RES-61** (Appendix B.13, `subsubsec:od_size`, the lemma "Size of the democracy"), part 1.
For `0 < N < P`, `δ ∈ (0,1)` and a tax `τ ∈ [0, δ]` of the oligarchy with `π(τ) > λ_O`, the
budget share that deters its elite, `R(ω_O − π(τ))/(π(τ) − λ_O)` (equation (10),
`eq:od_budget`), is strictly decreasing in the democracy's population `P_D > 0`. (The paper
normalises `P = 1`.) -/
theorem lem_od_size_part1 {N P δ τ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    (hτ : τ ∈ Icc 0 δ) (hl : p.lamO δ N P < p.π τ) :
    StrictAntiOn (fun PD ↦ p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) /
      (p.π τ - p.lamO δ N P)) (Ioi 0) := by
  have hP : 0 < P := hN.trans hNP
  have hPN : 0 < P - N := sub_pos.2 hNP
  have hπ1 : p.π τ ≤ 1 := p.π_le_one ⟨hτ.1, hτ.2.trans hδ.2.le⟩
  have hR1 : 0 < p.relStrength δ N P := p.relStrengthOD_pos hδ hN hNP hP
  have hgap : 0 < p.π τ - p.lamO δ N P := sub_pos.2 hl
  have hf := od_size_ratio_strictAntiOn p.ρ_pos p.ρ_lt_one hπ1
  -- the share is `K f(P_D/(P−N))` with `K = P R₁/((π − λ_O)(P − N))`, `R = (P/P_D) R₁`
  have key : ∀ PD, 0 < PD → p.relStrengthOD δ N P PD * (p.ωO N P PD - p.π τ) /
      (p.π τ - p.lamO δ N P) = P * p.relStrength δ N P / ((p.π τ - p.lamO δ N P) * (P - N)) *
        (((1 + PD / (P - N)) ^ p.ρ - p.π τ) / (PD / (P - N))) := by
    intro PD hPD
    rw [(p.oligDem_objects_eq hN hNP hδ).2.2 PD hPD, (p.ωO_eq hN hNP hPD).1,
      show (P + PD - N) / (P - N) = 1 + PD / (P - N) by field_simp; ring]
    generalize (1 + PD / (P - N)) ^ p.ρ = A
    field_simp
  intro a ha b hb hab
  have ha0 : (0 : ℝ) < a := ha
  have hb0 : (0 : ℝ) < b := hb
  simp only
  rw [key a ha0, key b hb0]
  refine mul_lt_mul_of_pos_left (hf (div_pos ha0 hPN) (div_pos hb0 hPN) ?_) (by positivity)
  exact div_lt_div_of_pos_right hab hPN

/-- **RES-61**, part 2. For `0 < N < P` and `δ ∈ (0, τ^s]` (A3): a democracy of population
`P_D ≥ (P − N)[(2 + (1−αη)(1−δ)/δ)^(1/ρ) − 1]` prefers war to deterring the oligarchy, whatever
its tax: there is no peace. Indeed (10), `eq:od_budget`, requires
`ω_O − π(τ) < θ(π(τ) − λ_O)`, hence `ω_O < 1 + θ < 2 + (1−αη)(1−δ)/δ`, which fails at these
sizes. (The paper normalises `P = 1`, so that `P − N = 1 − ν`.) -/
theorem lem_od_size_part2 {N P PD δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    (hδs : δ ≤ p.τs)
    (hsize : (P - N) * ((2 + (1 - p.α * p.η) * (1 - δ) / δ) ^ (1 / p.ρ) - 1) ≤ PD) :
    ¬ (p.contest (oligDem N P PD δ)).Peace := by
  have hP : 0 < P := hN.trans hNP
  have hPN : 0 < P - N := sub_pos.2 hNP
  have hk := p.one_sub_αη_pos
  have hρ := p.ρ_pos
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hc : 0 < (1 - p.α * p.η) * (1 - δ) / δ := by have := hδ.1; positivity
  have hroot : 1 < (2 + (1 - p.α * p.η) * (1 - δ) / δ) ^ (1 / p.ρ) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hPD : 0 < PD := lt_of_lt_of_le (mul_pos hPN (by linarith)) hsize
  -- at these sizes `ω_O ≥ 2 + (1−αη)(1−δ)/δ`
  have hω : 2 + (1 - p.α * p.η) * (1 - δ) / δ ≤ p.ωO N P PD := by
    rw [(p.ωO_eq hN hNP hPD).1]
    have hbase : (2 + (1 - p.α * p.η) * (1 - δ) / δ) ^ (1 / p.ρ) ≤ (P + PD - N) / (P - N) := by
      rw [le_div_iff₀ hPN]; nlinarith
    calc 2 + (1 - p.α * p.η) * (1 - δ) / δ
        = ((2 + (1 - p.α * p.η) * (1 - δ) / δ) ^ (1 / p.ρ)) ^ p.ρ := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hρ.ne', Real.rpow_one]
      _ ≤ ((P + PD - N) / (P - N)) ^ p.ρ := Real.rpow_le_rpow (by positivity) hbase hρ.le
  -- `θ < 1 + (1−αη)(1−δ)/δ` (STEP-16)
  have hθc : p.θ δ N P PD < 1 + (1 - p.α * p.η) * (1 - δ) / δ := by
    have e := (p.θ_sub_one_eq (N := N) (P := P) (PD := PD) hδ).2
    have hw2 : 0 < p.wage 0 N (P + PD) := p.wage_zero_pos hN (by linarith)
    have hq := div_pos hw2 (p.demWage_pos hδ.2)
    have : (1 - p.α * p.η) * (1 - δ) / δ * (1 - p.wage 0 N (P + PD) / p.demWage δ) <
        (1 - p.α * p.η) * (1 - δ) / δ := by nlinarith
    linarith
  rintro ⟨a, ha⟩
  have ha' : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  rw [ha'] at ha
  obtain ⟨hτ, hO, hD⟩ := p.oligDem_taxDeters_of_mutuallyDeterring hN hNP hPD hδ ha
  have hτ01 : a 0 ∈ Ico 0 1 := ⟨hτ.1, hτ.2.trans_lt hδ.2⟩
  have hπ1 : p.π (a 0) ≤ 1 := p.π_le_one ⟨hτ01.1, hτ01.2.le⟩
  have hR := p.relStrengthOD_pos hδ hN hNP hPD
  have hω1 := (p.ωO_eq hN hNP hPD).2
  have hlam : 0 < p.lamO δ N P :=
    div_pos (p.demIncomeZero_pos ⟨hδ.1.le, hδ.2⟩) (p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP)
  -- `σ(τ) ∈ [0, 1]` (A3)
  have hσ0 : 0 ≤ p.σ δ (a 0) := by
    have h1τ : 0 < 1 - a 0 := sub_pos.2 hτ01.2
    have hψτ := (p.ψ_bounds ⟨hτ01.1, hτ01.2.le⟩).1
    have hψδ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
    have := hτ.1; have := hδ.1
    rw [σ]; positivity
  have hσ1 : p.σ δ (a 0) ≤ 1 := by
    obtain ⟨-, hm, -, h1, -⟩ := p.σ_props hδ hδs
    rw [← h1]; exact hm.monotoneOn hτ ⟨hδ.1.le, le_rfl⟩ hτ.2
  -- the two slacks: `π − λ_O ≥ R(ω_O − π) > 0` and `θσ(π − λ_O) ≥ (1 + σR)(ω_O − π)`
  rw [(p.slack_identity δ N P PD (a 0)).1] at hO
  simp only [demSlack] at hD
  have hgap : 0 < p.ωO N P PD - p.π (a 0) := by linarith
  have hpl : 0 < p.π (a 0) - p.lamO δ N P := by nlinarith
  -- `ω_O − π < θ(π − λ_O)`
  have h1 : p.ωO N P PD - p.π (a 0) < p.θ δ N P PD * (p.π (a 0) - p.lamO δ N P) := by
    have hpos : 0 < p.θ δ N P PD * p.σ δ (a 0) * (p.π (a 0) - p.lamO δ N P) := by
      nlinarith [mul_nonneg hσ0 hR.le]
    have hθ : 0 < p.θ δ N P PD := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg hσ0 hpl.le)]
    have hσ : 0 < p.σ δ (a 0) := by
      rcases hσ0.eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    have hle : p.θ δ N P PD * p.σ δ (a 0) * (p.π (a 0) - p.lamO δ N P) ≤
        p.θ δ N P PD * (p.π (a 0) - p.lamO δ N P) := by
      have := mul_pos hθ hpl
      nlinarith
    nlinarith [mul_pos (mul_pos hσ hR) hgap]
  -- hence `ω_O < π(1 + θ) ≤ 1 + θ < 2 + (1−αη)(1−δ)/δ`
  have hθ0 : 0 < p.θ δ N P PD := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hpl.le]
  have h2 : p.ωO N P PD < 1 + p.θ δ N P PD := by
    nlinarith [mul_pos hθ0 hlam, mul_le_mul_of_nonneg_left hπ1 hθ0.le]
  linarith

end Params

end DemOlig
