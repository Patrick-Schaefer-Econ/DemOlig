/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.DemDem
public import DemOlig.Contest.OligDem

/-!
# Tribute

Lemma B.19 (`lem:tribute`; Appendix B.15, `appendix:tribute`; discussed in Section 5.3,
`subsec:bargaining`): a nation pays the members of a neighbouring elite a tribute in every
period of peace, which they consume and which ends with a war. Populations are equal.

* A tribute is a parameter of the contest: for a given tribute, the pairing is an instance of
  the general `Contest` of `Contest/Setup.lean` whose peace incomes carry the transfer
  (`odTribute`, `ooTribute`); the payoffs after a war do not change. A pair is at peace with
  tribute if some tribute gives a mutually deterring pair of armaments.
* Next to a democracy, the democracy pays the elite `X ≥ 0` per period out of its revenue, and
  its budgets are restricted so that its transfers stay non-negative. Between identical
  oligarchies, the elite of nation 2 (index `1`) pays that of nation 1 (index `0`) the net
  tribute `x Π(0,N;P)` per member, of either sign.
* An oligarchy is *unarmed* if it taxes at zero: its armament is `0`.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

namespace Params

variable (p : Params)

/-! ### The two pairings with tribute -/

/-- **DEF-30** (Appendix B.15, `appendix:tribute`, "Setting"). An oligarchy with `N` firms
(index `0`) and a democracy (index `1`), both of population `P` and capacity `δ`, where the
democracy pays the elite the tribute `X` per period of peace out of its revenue: the elite earns
`Π(τ,N;P) + X/N`, each citizen `I^D(B;P) − X/P`, and the democracy's budgets are the
`B ∈ [0, B̄^D]` at which its transfers stay non-negative,
`(I^D(0) − w^D) B/B̄^D + X/P ≤ I^D(0) − w^D`. Strengths and the payoffs after a war are those of
`oligDem N P P δ`: the tribute ends with a war. -/
noncomputable def odTribute (N P δ X : ℝ) : Contest :=
  { p.contest (oligDem N P P δ) with
    arms := ![Icc 0 δ, {B | B ∈ Icc 0 (p.demFullBudget δ P) ∧
      (p.demIncomeZero δ - p.demWage δ) * (B / p.demFullBudget δ P) + X / P ≤
        p.demIncomeZero δ - p.demWage δ}]
    I := ![fun τ ↦ p.barrierProfit τ N P + X / N, fun B ↦ p.demIncome δ B P - X / P] }

/-- **DEF-31** (Appendix B.15, `appendix:tribute`, "Setting"). Two identical oligarchies with
`N` firms, population `P` and capacity `δ`, where the elite of nation 2 (index `1`) pays that of
nation 1 (index `0`) the net tribute `x Π(0,N;P)` per member, of either sign: the elites earn
`Π(τ₁,N;P) + xΠ(0,N;P)` and `Π(τ₂,N;P) − xΠ(0,N;P)`. Everything else is that of
`identicalOligarchies N P δ`. -/
noncomputable def ooTribute (N P δ x : ℝ) : Contest :=
  { p.contest (identicalOligarchies N P δ) with
    I := ![fun τ ↦ p.barrierProfit τ N P + x * p.barrierProfit 0 N P,
      fun τ ↦ p.barrierProfit τ N P - x * p.barrierProfit 0 N P] }

/-! ### The deterrence conditions -/

/-- **RES-62** (Appendix B.15, `appendix:tribute`, "Setting"). For `0 < N < P`, `δ ∈ (0,1)`,
`τ ∈ [0, δ]` and `B ∈ [0, B̄^D]`, with `b = B/B̄^D`: in the pairing with the tribute `X`, the elite
is deterred iff `Π(τ,N;P) + X/N ≥ (RΠ(0,N;2P) + b I^D(0))/(R + b)`, and the democracy iff
`(I^D(0) − w^D) b + X/P ≤ σ(τ)R/(1 + σ(τ)R) · (I^D(0) − w(0,N;2P))`. -/
theorem odTribute_deterred_iff {N P δ X τ B : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hτ : τ ∈ Icc 0 δ) (hB : B ∈ Icc 0 (p.demFullBudget δ P)) :
    ((p.odTribute N P δ X).Deterred 0 ![τ, B] ↔
      (p.relStrengthOD δ N P P * p.barrierProfit 0 N (P + P) +
          B / p.demFullBudget δ P * p.demIncomeZero δ) /
        (p.relStrengthOD δ N P P + B / p.demFullBudget δ P) ≤ p.barrierProfit τ N P + X / N) ∧
    ((p.odTribute N P δ X).Deterred 1 ![τ, B] ↔
      (p.demIncomeZero δ - p.demWage δ) * (B / p.demFullBudget δ P) + X / P ≤
        p.σ δ τ * p.relStrengthOD δ N P P / (1 + p.σ δ τ * p.relStrengthOD δ N P P) *
          (p.demIncomeZero δ - p.wage 0 N (P + P))) := by
  have hP : 0 < P := hN.trans hNP
  have hτ1 : τ ∈ Ico 0 1 := ⟨hτ.1, hτ.2.trans_lt hδ.2⟩
  have hBbar := p.demFullBudget_pos hδ hP
  have hsO : 0 < p.oligFullStrength δ N P := p.barrierStrength_pos hδ hN hNP
  have hsD := p.demFullStrength_pos hδ hP
  have hσ0 := p.σ_nonneg hδ hτ
  obtain ⟨hDS, -, -⟩ := p.demStrength_eq hδ hP hB.1 hB.2
  obtain ⟨hDI, -, hgap, -⟩ := p.demIncome_eq hδ hP hB.1 hB.2
  have hσ := p.barrierStrength_div_eq_σ hδ hτ1 hN hNP
  have hR : p.relStrengthOD δ N P P = p.oligFullStrength δ N P / p.demFullStrength δ P := rfl
  obtain ⟨b, hb⟩ : ∃ b, b = B / p.demFullBudget δ P := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; exact div_nonneg hB.1 hBbar.le
  rw [← hb] at hDS hDI ⊢
  constructor
  · change p.oligFullStrength δ N P / (p.oligFullStrength δ N P + p.demStrength δ B P) *
        p.barrierProfit 0 N (P + P) + (1 - p.oligFullStrength δ N P /
          (p.oligFullStrength δ N P + p.demStrength δ B P)) * p.demIncomeZero δ ≤
        p.barrierProfit τ N P + X / N ↔ _
    rw [hDS, hR]
    generalize p.barrierProfit 0 N (P + P) = W
    generalize p.demIncomeZero δ = I0
    generalize p.oligFullStrength δ N P = sO at hsO ⊢
    generalize p.demFullStrength δ P = sD at hsD ⊢
    have hd : 0 < sO + sD * b := by positivity
    have hd' : 0 < sO / sD + b := by positivity
    have e : sO / (sO + sD * b) * W + (1 - sO / (sO + sD * b)) * I0 =
        (sO / sD * W + b * I0) / (sO / sD + b) := by
      field_simp; ring
    rw [e]
  · change p.demFullStrength δ P / (p.demFullStrength δ P + p.barrierStrength τ N P) *
        p.demIncomeZero δ + (1 - p.demFullStrength δ P /
          (p.demFullStrength δ P + p.barrierStrength τ N P)) * p.wage 0 N (P + P) ≤
        p.demIncome δ B P - X / P ↔ _
    have hs : p.barrierStrength τ N P = p.σ δ τ * p.oligFullStrength δ N P := by
      rw [← hσ, div_mul_cancel₀ _ hsO.ne']
    rw [hs, hDI, hR]
    generalize p.wage 0 N (P + P) = w2
    generalize p.demIncomeZero δ = I0 at hgap ⊢
    generalize p.demWage δ = wD at hgap ⊢
    generalize p.σ δ τ = s at hσ0 ⊢
    generalize p.oligFullStrength δ N P = sO at hsO ⊢
    generalize p.demFullStrength δ P = sD at hsD ⊢
    have hD : 0 < 1 + s * (sO / sD) := by positivity
    have e : sD / (sD + s * sO) * I0 + (1 - sD / (sD + s * sO)) * w2 =
        I0 - s * (sO / sD) / (1 + s * (sO / sD)) * (I0 - w2) := by
      field_simp; ring
    rw [e]
    constructor <;> intro h <;> linarith

/-- **RES-62**. Without tribute, the pairing is that of Section 4.4, `subsec:olig_dem`, so that
the three conditions are (10), `eq:od_budget`: for `0 < N < P` and `δ ∈ (0,1)`, a pair of
armaments is mutually deterring in `odTribute N P δ 0` iff it is in `oligDem N P P δ`. -/
theorem odTribute_zero {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    (a : Fin 2 → ℝ) :
    (p.odTribute N P δ 0).MutuallyDeterring a ↔
      (p.contest (oligDem N P P δ)).MutuallyDeterring a := by
  have hP : 0 < P := hN.trans hNP
  have hBbar := p.demFullBudget_pos hδ hP
  have hgap : 0 < p.demIncomeZero δ - p.demWage δ :=
    (p.demIncome_eq hδ hP le_rfl hBbar.le).2.2.1
  have harms : ∀ i, (p.odTribute N P δ 0).arms i = (p.contest (oligDem N P P δ)).arms i := by
    intro i
    fin_cases i
    · rfl
    · ext B
      change (B ∈ Icc 0 (p.demFullBudget δ P) ∧ (p.demIncomeZero δ - p.demWage δ) *
          (B / p.demFullBudget δ P) + 0 / P ≤ p.demIncomeZero δ - p.demWage δ) ↔
        B ∈ Icc 0 (p.demFullBudget δ P)
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rw [zero_div, add_zero]
      exact mul_le_of_le_one_right hgap.le ((div_le_one hBbar).2 h.2)
  have hdet : ∀ i, (p.odTribute N P δ 0).Deterred i a ↔
      (p.contest (oligDem N P P δ)).Deterred i a := by
    intro i
    fin_cases i
    · change _ ≤ p.barrierProfit (a 0) N P + 0 / N ↔ _ ≤ p.barrierProfit (a 0) N P
      rw [zero_div, add_zero]
      exact Iff.rfl
    · change _ ≤ p.demIncome δ (a 1) P - 0 / P ↔ _ ≤ p.demIncome δ (a 1) P
      rw [zero_div, sub_zero]
      exact Iff.rfl
  simp only [Contest.MutuallyDeterring, harms, hdet]

/-- **RES-63** (Appendix B.15, `appendix:tribute`, "Setting", with equation (7),
`deterrence_condition`). For `0 < N < P`, `δ ∈ (0,1)` and armaments in `[0, δ]`, with
`ν = N/P`: in the pairing of identical oligarchies with the net tribute `x`, the elite of
nation 1 is deterred iff `π(τ₁) + x ≥ (ω + σ(τ₂)λ)/(1 + σ(τ₂))`, and that of nation 2 iff
`π(τ₂) − x ≥ (ω + σ(τ₁)λ)/(1 + σ(τ₁))`. -/
theorem ooTribute_deterred_iff {N P δ x : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    {a : Fin 2 → ℝ} (ha : ∀ k, a k ∈ Icc 0 δ) :
    ((p.ooTribute N P δ x).Deterred 0 a ↔
      (p.ω (N / P) + p.σ δ (a 1) * p.lam (N / P)) / (1 + p.σ δ (a 1)) ≤ p.π (a 0) + x) ∧
    ((p.ooTribute N P δ x).Deterred 1 a ↔
      (p.ω (N / P) + p.σ δ (a 0) * p.lam (N / P)) / (1 + p.σ δ (a 0)) ≤ p.π (a 1) - x) := by
  have hmem : ∀ k, a k ∈ Ico 0 1 := fun k ↦ ⟨(ha k).1, (ha k).2.trans_lt hδ.2⟩
  have hPi := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  obtain ⟨hW, hL, -, -⟩ := p.ω_lam_eq hN hNP
  rw [div_eq_iff hPi.ne'] at hW hL
  have hw0 : (p.contest (identicalOligarchies N P δ)).winProb 0 (a 1) =
      1 / (1 + p.σ δ (a 1)) := (p.deterred_identical_iff hN hNP hδ ha 0).1
  have hw1 : (p.contest (identicalOligarchies N P δ)).winProb 1 (a 0) =
      1 / (1 + p.σ δ (a 0)) := (p.deterred_identical_iff hN hNP hδ ha 1).1
  have hI0 := p.barrierProfit_div_eq_π (hmem 0) hN hNP
  have hI1 := p.barrierProfit_div_eq_π (hmem 1) hN hNP
  rw [div_eq_iff hPi.ne'] at hI0 hI1
  have hs0 := p.σ_nonneg hδ (ha 0)
  have hs1 := p.σ_nonneg hδ (ha 1)
  have key : ∀ s o l : ℝ, 0 ≤ s →
      1 / (1 + s) * (o * p.barrierProfit 0 N P) + (1 - 1 / (1 + s)) * (l * p.barrierProfit 0 N P)
        = (o + s * l) / (1 + s) * p.barrierProfit 0 N P := by
    intro s o l hs
    have : 0 < 1 + s := by linarith
    field_simp; ring
  constructor
  · change (p.contest (identicalOligarchies N P δ)).winProb 0 (a 1) * p.barrierProfit 0 N (P + P) +
        (1 - (p.contest (identicalOligarchies N P δ)).winProb 0 (a 1)) * p.wage 0 N (P + P) ≤
        p.barrierProfit (a 0) N P + x * p.barrierProfit 0 N P ↔ _
    rw [hw0, ← two_mul, hW, hL, hI0, key _ _ _ hs1, ← add_mul, mul_le_mul_iff_of_pos_right hPi]
  · change (p.contest (identicalOligarchies N P δ)).winProb 1 (a 0) * p.barrierProfit 0 N (P + P) +
        (1 - (p.contest (identicalOligarchies N P δ)).winProb 1 (a 0)) * p.wage 0 N (P + P) ≤
        p.barrierProfit (a 1) N P - x * p.barrierProfit 0 N P ↔ _
    rw [hw1, ← two_mul, hW, hL, hI1, key _ _ _ hs0, ← sub_mul, mul_le_mul_iff_of_pos_right hPi]

/-! ### The construction shared by parts 1 and 2 -/

/-- **STEP-55** (auxiliary; proof of Lemma B.19, `lem:tribute`, step `step:lem:tribute:buy`). Under
(POP), for
`0 < N < P` with `ν = N/P`: the prize costs each citizen at most `ν^(1−ρ)`,
`ν Π(0,N;2P) = ν^(1−ρ) [(1−ρ)(2−ν)/ρ]^ρ ≤ ν^(1−ρ)`, as `(2−ν)(1−η) ≤ 4(1−η) ≤ (1−α)η`. -/
theorem tribute_cost (hPOP : p.POP) {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    N / P * p.barrierProfit 0 N (P + P) ≤ (N / P) ^ (1 - p.ρ) := by
  have hP : 0 < P := hN.trans hNP
  have hu : 0 < N / P := div_pos hN hP
  have hu1 : N / P < 1 := (div_lt_one hP).2 hNP
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hψ0 := (p.ψ_identities 0).1
  have hψ0pos : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  obtain ⟨-, -, -, hr, -⟩ := p.ρ_identities
  -- under (POP), `ρ/(1−ρ) ≥ 4`, i.e. `(1−α)η ≥ 4(1−η)`
  have h4 : 4 * (1 - p.η) ≤ (1 - p.α) * p.η := by
    have h : 4 ≤ p.ρ / (1 - p.ρ) := by
      rw [le_div_iff₀ hρ1]; linarith [show (4 / 5 : ℝ) ≤ p.ρ from hPOP]
    rw [hr, le_div_iff₀ hη1] at h
    linarith
  rw [p.barrierProfit_eq ⟨le_rfl, one_pos⟩ hN (by linarith : N < P + P), sub_zero,
    Real.one_rpow, one_mul, mul_one, hψ0]
  obtain ⟨u, hu'⟩ : ∃ u, u = N / P := ⟨_, rfl⟩
  have e : (1 - N / (P + P)) / (N / (P + P)) * ((1 - p.η) / ((1 - p.α) * p.η)) =
      (2 - u) * (1 - p.η) / (u * ((1 - p.α) * p.η)) := by
    rw [hu']; field_simp; ring
  rw [e, ← hu']
  rw [← hu'] at hu hu1
  have hb0 : 0 ≤ (2 - u) * (1 - p.η) / (u * ((1 - p.α) * p.η)) := by
    have : 0 < 2 - u := by linarith
    positivity
  have hb : (2 - u) * (1 - p.η) / (u * ((1 - p.α) * p.η)) ≤ u⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, mul_div_cancel_left₀ _ hu.ne']
    nlinarith
  calc u * ((2 - u) * (1 - p.η) / (u * ((1 - p.α) * p.η))) ^ p.ρ ≤ u * u⁻¹ ^ p.ρ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb0 hb hρ.le) hu.le
    _ = u ^ (1 - p.ρ) := by
        rw [Real.inv_rpow hu.le, Real.rpow_sub hu, Real.rpow_one, div_eq_mul_inv]

/-- **STEP-55** (auxiliary; proof of Lemma B.19, `lem:tribute`, steps `step:lem:tribute:low` and
`step:lem:tribute:buy`). For
`0 < N < P` with `ν = N/P`, the wage after a conquest is at most a constant multiple of
`ν^(1−ρ)`: `w(0,N;2P) ≤ ν^(1−ρ) k` with `k = (ψ(0)/(1−η))^(1−ρ)`, from the closed form of the
wage (RES-04), as `N/(2P−N) ≤ ν`. -/
theorem wage_double_le {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    p.wage 0 N (P + P) ≤ (N / P) ^ (1 - p.ρ) * (p.ψ 0 / (1 - p.η)) ^ (1 - p.ρ) := by
  have hP : 0 < P := hN.trans hNP
  have hu : 0 < N / P := div_pos hN hP
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hk : 0 < p.ψ 0 / (1 - p.η) := by
    have := (p.ψ_bounds ⟨le_rfl, zero_le_one⟩).1
    positivity
  have h2 : 0 < 2 * P - N := by linarith
  have e : N / (P + P) / (1 - N / (P + P)) = N / (2 * P - N) := by field_simp; ring
  rw [p.wage_eq ⟨le_rfl, one_pos⟩ hN (by linarith : N < P + P), sub_zero, Real.one_rpow,
    one_mul, mul_one, e, ← Real.mul_rpow hu.le hk.le]
  have hq : N / (2 * P - N) ≤ N / P := div_le_div_of_nonneg_left hN.le hP (by linarith)
  exact Real.rpow_le_rpow (mul_pos (div_pos hN h2) hk).le
    (mul_le_mul_of_nonneg_right hq hk.le) hρ1.le

/-- **STEP-55** (proof of Lemma B.19, `lem:tribute`, the construction of step
`step:lem:tribute:buy`, which step `step:lem:tribute:unarmed` uses at every capacity). Assume (POP),
let `0 < N < P` with `ν = N/P ≤ 1/2`, and `δ ∈ (0,1)`. Let the oligarchy tax at `δ` and the
democracy hold no army and pay the elite its whole prize, `X/N = Π(0,N;2P) − Π(δ,N;P)`. This tribute
is non-negative, and the pair `(δ, 0)` is mutually deterring once `ν^(1−ρ) ≤ I^D(0) − w^D` (the
democracy can pay it), `ν^(1−ρ) ≤ ν^(ν^s) I^D(0)/8` and `w(0,N;2P) ≤ I^D(0)/2` (it is willing
to). -/
theorem tribute_construction (hPOP : p.POP) {N P δ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hν : N / P ≤ 1 / 2) (hδ : δ ∈ Ioo 0 1)
    (hpay : (N / P) ^ (1 - p.ρ) ≤ p.demIncomeZero δ - p.demWage δ)
    (hwill : (N / P) ^ (1 - p.ρ) ≤ (N / P) ^ p.νbar * p.demIncomeZero δ / 8)
    (hw2 : p.wage 0 N (P + P) ≤ p.demIncomeZero δ / 2) :
    0 ≤ N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P) ∧
      (p.odTribute N P δ
        (N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P))).MutuallyDeterring ![δ, 0] := by
  have hP : 0 < P := hN.trans hNP
  have hu : 0 < N / P := div_pos hN hP
  have hu1 : N / P < 1 := (div_lt_one hP).2 hNP
  obtain ⟨hnb0, hnb1⟩ := p.νbar_mem
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hBbar := p.demFullBudget_pos hδ hP
  have hI0 := p.demIncomeZero_pos ⟨hδ.1.le, hδ.2⟩
  -- (a) the tribute is non-negative: `Π(0,N;2P) = ωΠ(0,N;P) > Π(0,N;P) ≥ Π(δ,N;P)`
  have hPi0 := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hPiδ := p.barrierProfit_pos ⟨hδ.1.le, hδ.2⟩ hN hNP
  obtain ⟨hW, -, -, -⟩ := p.ω_lam_eq hN hNP
  rw [div_eq_iff hPi0.ne', two_mul] at hW
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  have hω1 : 1 < p.ω (N / P) := h1.trans (hωl _ ⟨hu, hu1⟩).1
  have hπ := p.barrierProfit_div_eq_π ⟨hδ.1.le, hδ.2⟩ hN hNP
  rw [div_eq_iff hPi0.ne'] at hπ
  have hπ1 := p.π_le_one ⟨hδ.1.le, hδ.2.le⟩
  have hgain : p.barrierProfit δ N P < p.barrierProfit 0 N (P + P) := by
    rw [hπ, hW]; nlinarith
  have hX0 : 0 ≤ N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P) :=
    mul_nonneg hN.le (by linarith)
  refine ⟨hX0, ?_⟩
  -- (b) the tribute costs each citizen at most `ν^(1−ρ)`
  have hXP : N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P) / P ≤
      (N / P) ^ (1 - p.ρ) := by
    have := p.tribute_cost hPOP hN hNP
    rw [mul_div_right_comm]
    nlinarith [mul_le_mul_of_nonneg_left hPiδ.le hu.le]
  have hXP0 : 0 ≤ N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P) / P :=
    div_nonneg hX0 hP.le
  -- (d) `R ≥ ν^(ν^s)/2`, as `ν^D ∈ (0,1)` and `1 − ν ≥ 1/2`
  have hR := p.relStrengthOD_pos hδ hN hNP hP
  have hRlow : (N / P) ^ p.νbar / 2 ≤ p.relStrengthOD δ N P P := by
    obtain ⟨-, hνD, -⟩ := p.νD_eq hδ hP
    rw [(p.oligDem_objects_eq hN hNP hδ).2.1, (p.relStrength_eq hδ hN hNP).1]
    have hA : 1 / 2 ≤ ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) := by
      have hb : 1 / 2 ≤ (1 - N / P) / (1 - p.νD δ) := by
        rw [le_div_iff₀ (by linarith [hνD.2])]; nlinarith [hνD.1]
      calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2) ^ (1 - p.νbar) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hb (by linarith)
    have hB : (N / P) ^ p.νbar ≤ (N / P / p.νD δ) ^ p.νbar :=
      Real.rpow_le_rpow hu.le (le_div_self hu.le hνD.1 hνD.2.le) hnb0.le
    have := Real.rpow_nonneg hu.le p.νbar
    nlinarith
  have hx1 : (N / P) ^ p.νbar ≤ 1 := Real.rpow_le_one hu.le hu1.le hnb0.le
  have hx0 : 0 < (N / P) ^ p.νbar := Real.rpow_pos_of_pos hu _
  have hshare : (N / P) ^ p.νbar / 4 ≤
      p.relStrengthOD δ N P P / (1 + p.relStrengthOD δ N P P) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hσ := p.σ_self hδ
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact ⟨hδ.1.le, le_rfl⟩
    · refine ⟨⟨le_rfl, hBbar.le⟩, ?_⟩
      change (p.demIncomeZero δ - p.demWage δ) * (0 / p.demFullBudget δ P) +
        N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P) / P ≤ _
      rw [zero_div, mul_zero, zero_add]
      exact hXP.trans hpay
  · obtain ⟨hO, hD⟩ := p.odTribute_deterred_iff
      (X := N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P)) hN hNP hδ
      ⟨hδ.1.le, le_rfl⟩ ⟨le_rfl, hBbar.le⟩
    fin_cases i
    · -- (c) the elite is deterred with equality
      refine hO.2 (le_of_eq ?_)
      rw [zero_div, zero_mul, add_zero, add_zero, mul_div_cancel_left₀ _ hR.ne',
        mul_div_cancel_left₀ _ hN.ne']
      ring
    · -- (d) the democracy is willing to pay
      refine hD.2 ?_
      rw [zero_div, mul_zero, zero_add, hσ, one_mul]
      calc N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P) / P
          ≤ (N / P) ^ p.νbar / 4 * (p.demIncomeZero δ / 2) := by linarith
        _ ≤ p.relStrengthOD δ N P P / (1 + p.relStrengthOD δ N P P) *
            (p.demIncomeZero δ - p.wage 0 N (P + P)) :=
          mul_le_mul hshare (by linarith) (by positivity) (by positivity)

/-- **STEP-55** (proof of Lemma B.19, `lem:tribute`, step `step:lem:tribute:buy`: the construction
made uniform). Assume (POP) and let `A, J > 0`. There is `ν₀ > 0`, depending on `A`, `J` and the
parameters only, such that for `0 < N < P` with `ν = N/P ≤ ν₀` and every capacity `δ ∈ (0,1)` with
`I^D(0) − w^D ≥ A` and `I^D(0) ≥ J`, the tribute of `tribute_construction` (the whole prize) is
non-negative and makes `(δ, 0)` mutually deterring: `ν₀` is the minimum of `1/2`, `A^(1/(1−ρ))`,
`(J/8)^(1/(1−ρ−ν^s))` and `(J/(2k))^(1/(1−ρ))`, `k = (ψ(0)/(1−η))^(1−ρ)`. -/
theorem tribute_narrow (hPOP : p.POP) {A J : ℝ} (hA : 0 < A) (hJ : 0 < J) :
    ∃ ν₀ > 0, ∀ {N P δ : ℝ}, 0 < N → N < P → N / P ≤ ν₀ → δ ∈ Ioo 0 1 →
      A ≤ p.demIncomeZero δ - p.demWage δ → J ≤ p.demIncomeZero δ →
      0 ≤ N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P) ∧
        (p.odTribute N P δ
          (N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P))).MutuallyDeterring
          ![δ, 0] := by
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  obtain ⟨-, hnb1⟩ := p.νbar_mem
  have he : 0 < 1 - p.ρ - p.νbar := by linarith
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hk : 0 < p.ψ 0 / (1 - p.η) := by
    have := (p.ψ_bounds ⟨le_rfl, zero_le_one⟩).1
    positivity
  obtain ⟨k, hkdef⟩ : ∃ k, k = (p.ψ 0 / (1 - p.η)) ^ (1 - p.ρ) := ⟨_, rfl⟩
  have hkpos : 0 < k := hkdef ▸ Real.rpow_pos_of_pos hk _
  -- `0 < x ≤ a^(1/e)` gives `x^e ≤ a`
  have key : ∀ {a e x : ℝ}, 0 < a → 0 < e → 0 < x → x ≤ a ^ (1 / e) → x ^ e ≤ a := by
    intro a e x ha he hx h
    calc x ^ e ≤ (a ^ (1 / e)) ^ e := Real.rpow_le_rpow hx.le h he.le
      _ = a := by rw [← Real.rpow_mul ha.le, one_div_mul_cancel he.ne', Real.rpow_one]
  have hJ8 : 0 < J / 8 := by positivity
  have hJ2 : 0 < J / (2 * k) := by positivity
  refine ⟨min (1 / 2) (min (A ^ (1 / (1 - p.ρ)))
    (min ((J / 8) ^ (1 / (1 - p.ρ - p.νbar))) ((J / (2 * k)) ^ (1 / (1 - p.ρ))))),
    lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos hA _)
      (lt_min (Real.rpow_pos_of_pos hJ8 _) (Real.rpow_pos_of_pos hJ2 _))), ?_⟩
  intro N P δ hN hNP hν hδ hAa hJI
  have hP : 0 < P := hN.trans hNP
  have hu : 0 < N / P := div_pos hN hP
  have hν1 : N / P ≤ 1 / 2 := hν.trans (min_le_left _ _)
  have hpay := (key hA hρ1 hu (hν.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans hAa
  have hwill' := key hJ8 he hu
    (hν.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hw' := key hJ2 hρ1 hu
    (hν.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- the democracy is willing: `ν^(1−ρ) = ν^(ν^s) ν^(1−ρ−ν^s) ≤ ν^(ν^s) I^D(0)/8`
  have hwill : (N / P) ^ (1 - p.ρ) ≤ (N / P) ^ p.νbar * p.demIncomeZero δ / 8 := by
    have e : (N / P) ^ (1 - p.ρ) = (N / P) ^ p.νbar * (N / P) ^ (1 - p.ρ - p.νbar) := by
      rw [← Real.rpow_add hu]; ring_nf
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hwill'.trans (by linarith)) (Real.rpow_nonneg hu.le _)
  -- `w(0,N;2P) ≤ k ν^(1−ρ) ≤ J/2`
  have hw2 : p.wage 0 N (P + P) ≤ p.demIncomeZero δ / 2 := by
    calc p.wage 0 N (P + P) ≤ (N / P) ^ (1 - p.ρ) * k := by
          rw [hkdef]; exact p.wage_double_le hN hNP
      _ ≤ J / (2 * k) * k := mul_le_mul_of_nonneg_right hw' hkpos.le
      _ = J / 2 := by field_simp
      _ ≤ p.demIncomeZero δ / 2 := by linarith
  exact p.tribute_construction hPOP hN hNP hν1 hδ hpay hwill hw2

/-! ### Between identical oligarchies: the slacks -/

/-- **STEP-55** (Lemma B.19, `lem:tribute`, step `step:lem:tribute:buy`). Assume (POP) and let
`δ^L ∈ (0, τ^s]`. There is `ν₀ > 0` such that for `0 < N < P` with `ν = N/P ≤ ν₀` and every
capacity `δ ∈ [δ^L, τ^s]`, a democracy that holds no army and pays the elite its whole prize,
`X/N = Π(0,N;2P) − Π(δ,N;P) ≥ 0`, makes `(δ, 0)` mutually deterring: `tribute_narrow` with the
bounds `I^D(0) − w^D ≥ A` and `I^D(0) ≥ I^D(0)|_{δ=τ^s}`, uniform on `[δ^L, τ^s]`. -/
theorem tribute_buy (hPOP : p.POP) {δ' : ℝ} (hδ' : δ' ∈ Ioc 0 p.τs) :
    ∃ ν₀ > 0, ∀ {N P δ : ℝ}, 0 < N → N < P → N / P ≤ ν₀ → δ ∈ Icc δ' p.τs →
      0 ≤ N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P) ∧
        (p.odTribute N P δ
          (N * (p.barrierProfit 0 N (P + P) - p.barrierProfit δ N P))).MutuallyDeterring
          ![δ, 0] := by
  have hτs := p.τs_spec.1
  have hd := p.one_sub_αη_pos
  have hk : 0 < p.α * p.η / (1 - p.α * p.η) := div_pos (mul_pos p.α_pos p.η_pos) hd
  have h1 : 0 < 1 - p.τs := sub_pos.2 hτs.2
  -- on `[δ^L, τ^s]`: `I^D(0) − w^D ≥ A`, and `I^D(0)` is at least its value at `τ^s`
  obtain ⟨A, hAdef⟩ : ∃ A, A = δ' / (1 - p.α * p.η) *
      (1 - p.τs) ^ (p.α * p.η / (1 - p.α * p.η)) := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; have := hδ'.1; positivity
  have hJ := p.demIncomeZero_pos ⟨hτs.1.le, hτs.2⟩
  obtain ⟨ν₀, hν₀, hhigh⟩ := p.tribute_narrow hPOP hA hJ
  refine ⟨ν₀, hν₀, fun {N P δ} hN hNP hν hδ ↦ ?_⟩
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ'.1.trans_le hδ.1, hδ.2.trans_lt hτs.2⟩
  have hAa : A ≤ p.demIncomeZero δ - p.demWage δ := by
    rw [p.demIncomeZero_sub_demWage.1 δ ⟨hδ1.1.le, hδ1.2⟩, hAdef]
    exact mul_le_mul (div_le_div_of_nonneg_right hδ.1 hd.le)
      (Real.rpow_le_rpow h1.le (by linarith [hδ.2]) hk.le) (Real.rpow_nonneg h1.le _)
      (div_nonneg hδ1.1.le hd.le)
  have hJI : p.demIncomeZero p.τs ≤ p.demIncomeZero δ :=
    p.demIncomeZero_deriv.2.2.1.antitoneOn ⟨hδ1.1.le, hδ1.2⟩ ⟨hτs.1.le, hτs.2⟩ hδ.2
  exact hhigh hN hNP hν hδ1 hAa hJI

/-- **STEP-57** (auxiliary; with RES-21, equation (7), `deterrence_condition`). For identical
oligarchies with `0 < N < P` and `δ ∈ (0,1)`, the common tax `τ ∈ [0, δ]` is mutually deterring
iff its slack `π(τ) − (ω + σ(τ)λ)/(1 + σ(τ))` is non-negative. -/
theorem commonTax_deters_iff {N P δ τ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    (hτ : τ ∈ Icc 0 δ) :
    (p.contest (identicalOligarchies N P δ)).MutuallyDeterring (fun _ ↦ τ) ↔
      (p.ω (N / P) + p.σ δ τ * p.lam (N / P)) / (1 + p.σ δ τ) ≤ p.π τ := by
  have hc : ∀ k, (fun _ : Fin 2 ↦ τ) k ∈ Icc 0 δ := fun _ ↦ hτ
  have hs := p.σ_nonneg hδ hτ
  have e : 1 / (1 + p.σ δ τ) * p.ω (N / P) + (1 - 1 / (1 + p.σ δ τ)) * p.lam (N / P) =
      (p.ω (N / P) + p.σ δ τ * p.lam (N / P)) / (1 + p.σ δ τ) := by
    have : 0 < 1 + p.σ δ τ := by linarith
    field_simp; ring
  constructor
  · rintro ⟨-, hdet⟩
    have h := (p.deterred_identical_iff hN hNP hδ hc 0).2.1 (hdet 0)
    rwa [e] at h
  · intro h
    refine ⟨hc, fun i ↦ (p.deterred_identical_iff hN hNP hδ hc i).2.2 ?_⟩
    rw [e]; exact h

/-- **STEP-57** (auxiliary; proof of Lemma B.19, `lem:tribute`, step `step:lem:tribute:slack`). For
identical
oligarchies with `0 < N < P` and `δ ∈ (0,1)`, a pair mutually deterring with the net tribute `x`
has taxes in `[0, δ]`, and adding the two conditions of RES-63 eliminates the tribute: the sum of
the slacks of the common taxes `τ₁` and `τ₂` is non-negative. -/
theorem ooTribute_slacks {N P δ x : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    {a : Fin 2 → ℝ} (ha : (p.ooTribute N P δ x).MutuallyDeterring a) :
    (∀ k, a k ∈ Icc 0 δ) ∧
      0 ≤ (p.π (a 0) - (p.ω (N / P) + p.σ δ (a 0) * p.lam (N / P)) / (1 + p.σ δ (a 0))) +
        (p.π (a 1) - (p.ω (N / P) + p.σ δ (a 1) * p.lam (N / P)) / (1 + p.σ δ (a 1))) := by
  have harm : ∀ k, a k ∈ Icc 0 δ := ha.1
  obtain ⟨h0, h1⟩ := p.ooTribute_deterred_iff (x := x) hN hNP hδ harm
  have e0 := h0.1 (ha.2 0)
  have e1 := h1.1 (ha.2 1)
  exact ⟨harm, by linarith⟩

/-- **STEP-57** (Lemma B.19, `lem:tribute`, step `step:lem:tribute:slack`). For identical
oligarchies with `0 < N < P` and `δ ∈ (0,1)`: they are at peace with some net tribute iff, at some
taxes `τ₁, τ₂ ∈ [0, δ]`, the slacks of the two taxes, each as a common tax, sum to at least zero.
A tribute that gives nation 1 exactly its condition leaves nation 2 the joint slack. -/
theorem ooTribute_peace_iff_slacks {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1) :
    (∃ x, (p.ooTribute N P δ x).Peace) ↔ ∃ a : Fin 2 → ℝ, (∀ k, a k ∈ Icc 0 δ) ∧
      0 ≤ (p.π (a 0) - (p.ω (N / P) + p.σ δ (a 0) * p.lam (N / P)) / (1 + p.σ δ (a 0))) +
        (p.π (a 1) - (p.ω (N / P) + p.σ δ (a 1) * p.lam (N / P)) / (1 + p.σ δ (a 1))) := by
  constructor
  · rintro ⟨x, a, ha⟩
    exact ⟨a, p.ooTribute_slacks hN hNP hδ ha⟩
  · rintro ⟨a, harm, hsum⟩
    obtain ⟨x, hx⟩ : ∃ x, x = (p.ω (N / P) + p.σ δ (a 1) * p.lam (N / P)) / (1 + p.σ δ (a 1)) -
        p.π (a 0) := ⟨_, rfl⟩
    obtain ⟨h0, h1⟩ := p.ooTribute_deterred_iff (x := x) hN hNP hδ harm
    refine ⟨x, a, harm, fun k ↦ ?_⟩
    fin_cases k
    · exact h0.2 (by linarith)
    · exact h1.2 (by linarith)

/-! ### Low capacity: peace without tribute -/

/-- **STEP-54** (auxiliary; proof of Lemma B.19, `lem:tribute`, step `step:lem:tribute:low`). The
inequalities of the low-capacity case over abstract reals: with `t = 2^ρ ∈ [1,2]`, the income
`I ≤ 1`, the transfer `a ∈ [0,1]`, `π ∈ [0,1]`, `ω − t ∈ [0, 1/16]`, `λ_O, w ∈ [0, 1/16]`,
`R ∈ [0, 1/8]` and `πI − a(t − π) ≥ 1/2`, the three conditions of (10), `eq:od_budget`, hold
at `σ = 1`: `λ_O < π`, `R(ω − π) ≤ π − λ_O` and `a(ω − π)(1 + R) ≤ (I − w)(π − λ_O)`. -/
theorem tribute_low_core {I a π ω l w R t : ℝ} (hI1 : I ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) (hω0 : t ≤ ω)
    (hω1 : ω ≤ t + 1 / 16) (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / 16) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 16)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1 / 8) (hD : 1 / 2 ≤ π * I - a * (t - π)) :
    l < π ∧ R * (ω - π) ≤ π - l ∧ a * (ω - π) * (1 + R) ≤ (I - w) * (π - l) := by
  have hat0 : 0 ≤ a * (t - π) := mul_nonneg ha0 (by linarith)
  have hπI : π * I ≤ π := mul_le_of_le_one_right hπ0 hI1
  have hπ : 1 / 2 ≤ π := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hR1 (by linarith : 0 ≤ ω - π)
    linarith
  · have hat : a * (t - π) ≤ 2 := by nlinarith
    have h1 : a * (t - π) * R ≤ 2 * R := mul_le_mul_of_nonneg_right hat hR0
    have haω : a * (ω - t) ≤ 1 / 16 := by nlinarith
    have h2 : a * (ω - t) * (1 + R) ≤ 1 / 16 * (9 / 8) :=
      mul_le_mul haω (by linarith) (by linarith) (by norm_num)
    have h3 : I * π - l - w ≤ (I - w) * (π - l) := by
      nlinarith [mul_le_mul_of_nonneg_right hI1 hl0, mul_le_mul_of_nonneg_left hπ1 hw0,
        mul_nonneg hw0 hl0]
    have e : a * (ω - π) * (1 + R) = a * (t - π) + a * (t - π) * R + a * (ω - t) * (1 + R) := by
      ring
    rw [e]
    linarith

/-- **STEP-54** (auxiliary; proof of Lemma B.19, `lem:tribute`, step `step:lem:tribute:low`). On
capacities up to
`d < 1`, `ν^D` stays away from zero and one, so that `R` is at most a constant multiple of
`ν^(ν^s)`: for `0 < N < P` and `δ ∈ (0, d]`, `R · (1−η)ψ(0)(1−d)²/4 ≤ ν^(ν^s)`. From the closed form
of RES-16, `R ≤ ν^(ν^s)/(ν^D(1−ν^D))`, and `ν^D(1−ν^D) = Aψ(δ)/(ψ(δ)+A)² ≥ Aψ(δ)/4` with
`A = (1−η)(1−δ)`. -/
theorem relStrength_le_of_le {N P δ d : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioc 0 d)
    (hd : d < 1) :
    p.relStrength δ N P * ((1 - p.η) * p.ψ 0 * (1 - d) ^ 2 / 4) ≤ (N / P) ^ p.νbar := by
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt hd⟩
  have hP : 0 < P := hN.trans hNP
  have hu : 0 < N / P := div_pos hN hP
  have hu1 : N / P < 1 := (div_lt_one hP).2 hNP
  obtain ⟨hnb0, hnb1⟩ := p.νbar_mem
  have hρ1 := p.ρ_lt_one
  have hρ0 := p.ρ_pos
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  obtain ⟨-, ⟨hD0, hD1⟩, -⟩ := p.νD_eq hδ1 hP
  rw [(p.relStrength_eq hδ1 hN hNP).1]
  -- `((1−ν)/(1−ν^D))^(1−ν^s) ≤ 1/(1−ν^D)` and `(ν/ν^D)^(ν^s) ≤ ν^(ν^s)/ν^D`
  have hA : ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) ≤ 1 / (1 - p.νD δ) := by
    have h1 : 1 ≤ 1 / (1 - p.νD δ) := by rw [le_div_iff₀ (by linarith)]; linarith
    calc ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar)
        ≤ (1 / (1 - p.νD δ)) ^ (1 - p.νbar) :=
          Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
            (div_le_div_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ ≤ (1 / (1 - p.νD δ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = 1 / (1 - p.νD δ) := Real.rpow_one _
  have hB : (N / P / p.νD δ) ^ p.νbar ≤ (N / P) ^ p.νbar / p.νD δ := by
    rw [Real.div_rpow hu.le hD0.le]
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) hD0
    calc p.νD δ = p.νD δ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ p.νD δ ^ p.νbar := Real.rpow_le_rpow_of_exponent_ge hD0 hD1.le (by linarith)
  -- `ν^D(1−ν^D) ≥ (1−η)ψ(0)(1−d)²/4`: `ν^D = A/(ψ+A)` with `A = (1−η)(1−δ)`
  have hC : (1 - p.η) * p.ψ 0 * (1 - d) ^ 2 / 4 ≤ p.νD δ * (1 - p.νD δ) := by
    obtain ⟨hψ, -, -, hψ0⟩ := p.ψ_bounds ⟨hδ1.1.le, hδ1.2.le⟩
    have hψ0' : 0 < p.ψ 0 := (p.ψ_bounds ⟨le_rfl, zero_le_one⟩).1
    have hψ1 : p.ψ δ ≤ 1 := by
      have h1 : (1 - p.α) * p.η ≤ 1 := by nlinarith [p.α_pos, p.η_pos, p.η_lt_one]
      have := p.γ_pos
      simp only [ψ]
      nlinarith [hδ1.1, hδ1.2]
    obtain ⟨A, hA⟩ : ∃ A, A = (1 - p.η) * (1 - δ) := ⟨_, rfl⟩
    have hA0 : 0 < A := by rw [hA]; exact mul_pos hη1 (by linarith [hδ1.2])
    have hA1 : A ≤ 1 := by rw [hA]; nlinarith [hδ1.1, p.η_pos]
    have hAd : (1 - p.η) * (1 - d) ≤ A := by
      rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith [hδ.2]) hη1.le
    have hψd : p.ψ 0 * (1 - d) ≤ p.ψ δ :=
      (mul_le_mul_of_nonneg_left (by linarith [hδ.2]) hψ0'.le).trans hψ0
    have hν : p.νD δ = A / (p.ψ δ + A) := by rw [νD, hA]
    have h1ν : 1 - p.νD δ = p.ψ δ / (p.ψ δ + A) := by
      rw [hν]; field_simp; ring
    rw [h1ν, hν, div_mul_div_comm]
    have hs : 0 < p.ψ δ + A := by linarith
    rw [le_div_iff₀ (mul_pos hs hs)]
    have h1d : 0 ≤ 1 - d := by linarith
    have hprod : (1 - p.η) * (1 - d) * (p.ψ 0 * (1 - d)) ≤ A * p.ψ δ :=
      mul_le_mul hAd hψd (by positivity) hA0.le
    have hs2 : (p.ψ δ + A) * (p.ψ δ + A) ≤ 4 := by nlinarith
    have hm0 : 0 ≤ (1 - p.η) * p.ψ 0 * (1 - d) ^ 2 / 4 := by positivity
    calc (1 - p.η) * p.ψ 0 * (1 - d) ^ 2 / 4 * ((p.ψ δ + A) * (p.ψ δ + A))
        ≤ (1 - p.η) * p.ψ 0 * (1 - d) ^ 2 / 4 * 4 := mul_le_mul_of_nonneg_left hs2 hm0
      _ = (1 - p.η) * (1 - d) * (p.ψ 0 * (1 - d)) := by ring
      _ ≤ A * p.ψ δ := hprod
  have hX0 : 0 ≤ ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) := Real.rpow_nonneg (by
    apply div_nonneg <;> linarith) _
  have hY0 : 0 ≤ (N / P / p.νD δ) ^ p.νbar := Real.rpow_nonneg (by positivity) _
  calc ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) * (N / P / p.νD δ) ^ p.νbar *
        ((1 - p.η) * p.ψ 0 * (1 - d) ^ 2 / 4)
      ≤ ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) * (N / P / p.νD δ) ^ p.νbar *
        (p.νD δ * (1 - p.νD δ)) := mul_le_mul_of_nonneg_left hC (mul_nonneg hX0 hY0)
    _ ≤ 1 / (1 - p.νD δ) * ((N / P) ^ p.νbar / p.νD δ) * (p.νD δ * (1 - p.νD δ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA hB hY0 (by
          apply div_nonneg <;> linarith)) (mul_nonneg hD0.le (by linarith))
    _ = (N / P) ^ p.νbar := by
        have : 1 - p.νD δ ≠ 0 := by linarith
        field_simp

/-- **STEP-54** (auxiliary; proof of Lemma B.19, `lem:tribute`, step `step:lem:tribute:low`). The
difference `π(δ)I^D(0) − (I^D(0) − w^D)(2^ρ − π(δ))` is continuous at `δ = 0`, where it equals
one, so it exceeds `1/2` on some interval `(0, δ^L]` with `0 < δ^L ≤ τ^s`. -/
theorem tribute_low_capacity_interval :
    ∃ δ' ∈ Ioc 0 p.τs, ∀ δ ∈ Ioc 0 δ', 1 / 2 < p.π δ * p.demIncomeZero δ -
      (p.demIncomeZero δ - p.demWage δ) * ((2 : ℝ) ^ p.ρ - p.π δ) := by
  have hd := p.one_sub_αη_pos
  have hρ := p.ρ_pos
  have hψ0 := (p.ψ_bounds ⟨le_rfl, zero_le_one⟩).1
  have hw : ContinuousAt p.demWage 0 := by
    change ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (1 / (1 - p.α * p.η))) 0
    exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by positivity))
  have hI : ContinuousAt p.demIncomeZero 0 := by
    change ContinuousAt (fun δ : ℝ ↦ p.demWage δ * (1 + δ / ((1 - δ) * (1 - p.α * p.η)))) 0
    exact hw.mul (continuousAt_const.add (continuousAt_id.div
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
      (by rw [sub_zero, one_mul]; exact hd.ne')))
  have hπ : ContinuousAt p.π 0 := by
    change ContinuousAt (fun τ : ℝ ↦ (1 - τ) ^ (1 / (1 - p.α * p.η)) *
      ((1 - p.α) * p.η * (1 - τ) / p.ψ τ) ^ p.ρ) 0
    exact ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by positivity))).mul
      (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (p.hasDerivAt_ψ 0).continuousAt hψ0.ne').rpow_const (Or.inr hρ.le))
  have hf : ContinuousAt (fun δ ↦ p.π δ * p.demIncomeZero δ -
      (p.demIncomeZero δ - p.demWage δ) * ((2 : ℝ) ^ p.ρ - p.π δ)) 0 :=
    (hπ.mul hI).sub ((hI.sub hw).mul (continuousAt_const.sub hπ))
  have h0 : p.π 0 * p.demIncomeZero 0 -
      (p.demIncomeZero 0 - p.demWage 0) * ((2 : ℝ) ^ p.ρ - p.π 0) = 1 := by
    rw [p.π_props.2.2.1, p.demIncomeZero_deriv.2.2.2.1, show p.demWage 0 = 1 by simp [demWage]]
    ring
  have hev := hf.tendsto.eventually_const_lt (by rw [h0]; norm_num : (1 / 2 : ℝ) < _)
  obtain ⟨u, hu, hsub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_nhdsWithin_of_eventually_nhds hev)
  have hτs := p.τs_spec.1
  have hu0 : 0 < u := hu
  refine ⟨min (u / 2) p.τs, ⟨lt_min (half_pos hu0) hτs.1, min_le_right _ _⟩,
    fun δ hδ ↦ hsub ⟨hδ.1, ?_⟩⟩
  linarith [hδ.2.trans (min_le_left _ _)]

/-- **STEP-54** (proof of Lemma B.19, `lem:tribute`, step `step:lem:tribute:low`). There are
`δ^L ∈ (0, τ^s]` and `ν₁ > 0` such that for `0 < N < P` with `ν = N/P ≤ ν₁` and every capacity
`δ ∈ (0, δ^L]`, an oligarchy and a democracy of equal size are at peace without tribute: at the tax
`δ`, the three conditions (10), `eq:od_budget`, hold. `δ^L` and `ν₁` depend on the parameters only.
-/
theorem tribute_low_capacity :
    ∃ δ' ∈ Ioc 0 p.τs, ∃ ν₁ > 0, ∀ {N P δ : ℝ}, 0 < N → N < P → N / P ≤ ν₁ → δ ∈ Ioc 0 δ' →
      (p.contest (oligDem N P P δ)).Peace := by
  obtain ⟨δ', hδ', hD⟩ := p.tribute_low_capacity_interval
  have hd1 : δ' < 1 := hδ'.2.trans_lt p.τs_spec.1.2
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hψ0 := (p.ψ_bounds ⟨le_rfl, zero_le_one⟩).1
  obtain ⟨hnb0, -⟩ := p.νbar_mem
  obtain ⟨-, -, -, -, h2ρ, hωl⟩ := p.ω_lam_props
  have h2ρ2 : (2 : ℝ) ^ p.ρ ≤ 2 := by
    calc (2 : ℝ) ^ p.ρ ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two p.ρ_lt_one.le
      _ = 2 := Real.rpow_one 2
  obtain ⟨c, hc⟩ : ∃ c, c = p.ψ 0 / (1 - p.η) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - p.η) * p.ψ 0 * (1 - δ') ^ 2 / 4 := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]; have : 0 < 1 - δ' := sub_pos.2 hd1; positivity
  -- the bounds on `λ_O`, `w(0,N;2P)`, `R` and `ω − 2^ρ` vanish as `ν → 0⁺`
  have t1 : Tendsto (fun ν : ℝ ↦ (ν / (1 - ν) * c) ^ p.ρ) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun ν : ℝ ↦ (ν / (1 - ν) * c) ^ p.ρ) 0 :=
      ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)).mul
        continuousAt_const).rpow_const (Or.inr hρ.le)
    convert h.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp [Real.zero_rpow hρ.ne']
  have t2 : Tendsto (fun ν : ℝ ↦ ν ^ (1 - p.ρ) * c ^ (1 - p.ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun ν : ℝ ↦ ν ^ (1 - p.ρ) * c ^ (1 - p.ρ)) 0 :=
      (continuousAt_id.rpow_const (Or.inr hρ1.le)).mul continuousAt_const
    convert h.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp [Real.zero_rpow hρ1.ne']
  have t3 : Tendsto (fun ν : ℝ ↦ ν ^ p.νbar / m) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun ν : ℝ ↦ ν ^ p.νbar / m) 0 :=
      (continuousAt_id.rpow_const (Or.inr hnb0.le)).div_const m
    convert h.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp [Real.zero_rpow hnb0.ne']
  have t4 := p.ω_lam_props.2.2.1
  have hev := (t1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)).and
    ((t2.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)).and
    ((t3.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)).and
    (t4.eventually_lt_const (by linarith : (2 : ℝ) ^ p.ρ < 2 ^ p.ρ + 1 / 16))))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu0 : 0 < u := hu
  refine ⟨δ', hδ', u / 2, half_pos hu0, fun {N P δ} hN hNP hν hδ ↦ ?_⟩
  have hP : 0 < P := hN.trans hNP
  have hν0 : 0 < N / P := div_pos hN hP
  have hν1 : N / P < 1 := (div_lt_one hP).2 hNP
  obtain ⟨b1, b2, b3, b4⟩ := hsub ⟨hν0, by linarith⟩
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt hd1⟩
  -- the objects at `δ`
  have hI0 := p.demIncomeZero_pos ⟨hδ1.1.le, hδ1.2⟩
  have hI1 := (p.demIncomeZero_deriv.2.2.2.2 δ hδ1).le
  have hwD := p.demWage_pos hδ1.2
  have hgap : 0 < p.demIncomeZero δ - p.demWage δ :=
    (p.demIncome_eq hδ1 one_pos le_rfl (p.demFullBudget_pos hδ1 one_pos).le).2.2.1
  have hπ0 := p.π_pos ⟨hδ1.1.le, hδ1.2⟩
  have hπ1 := p.π_le_one ⟨hδ1.1.le, hδ1.2.le⟩
  have hR := p.relStrengthOD_pos hδ1 hN hNP hP
  have hRle : p.relStrengthOD δ N P P ≤ 1 / 8 := by
    have h := p.relStrength_le_of_le hN hNP hδ hd1
    rw [← hm] at h
    have : p.relStrengthOD δ N P P = p.relStrength δ N P := rfl
    rw [this]
    have : p.relStrength δ N P ≤ (N / P) ^ p.νbar / m := by rw [le_div_iff₀ hm0]; exact h
    linarith
  have hlam : p.lamO δ N P ≤ 1 / 16 := by
    have h1ν : 0 < 1 - N / P := by linarith
    have hPi : p.barrierProfit 0 N P = ((N / P / (1 - N / P) * c) ^ p.ρ)⁻¹ := by
      rw [p.barrierProfit_eq ⟨le_rfl, one_pos⟩ hN hNP, sub_zero, Real.one_rpow, one_mul,
        mul_one, ← Real.inv_rpow (by positivity)]
      congr 1
      rw [hc]
      have : 1 - N / P ≠ 0 := by linarith
      field_simp
    rw [lamO, hPi, div_inv_eq_mul]
    have : 0 ≤ (N / P / (1 - N / P) * c) ^ p.ρ := Real.rpow_nonneg (by positivity) _
    nlinarith
  have hlam0 : 0 ≤ p.lamO δ N P :=
    div_nonneg hI0.le (p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP).le
  have hw2 : p.wage 0 N (P + P) ≤ 1 / 16 := by
    have := p.wage_double_le hN hNP
    rw [← hc] at this
    linarith
  have hw20 : 0 ≤ p.wage 0 N (P + P) :=
    (p.wage_zero_pos hN (by linarith : N < P + P)).le
  have hω := (hωl _ ⟨hν0, hν1⟩).1
  obtain ⟨hl, hRω, hkey⟩ := tribute_low_core (I := p.demIncomeZero δ)
    (a := p.demIncomeZero δ - p.demWage δ) (π := p.π δ) (ω := p.ω (N / P))
    (l := p.lamO δ N P) (w := p.wage 0 N (P + P)) (R := p.relStrengthOD δ N P P)
    (t := (2 : ℝ) ^ p.ρ) hI1 hgap.le (by linarith) hπ0.le hπ1 h2ρ.le h2ρ2 hω.le b4.le
    hlam0 hlam hw20 hw2 hR.le hRle (hD δ hδ).le
  -- the deterring budget share `b = R(ω − π)/(π − λ_O)`
  have hωO : p.ωO N P P = p.ω (N / P) := (p.oligDem_objects_eq hN hNP hδ1).1
  have hpl : 0 < p.π δ - p.lamO δ N P := sub_pos.2 hl
  have hωπ : 0 < p.ω (N / P) - p.π δ := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = p.relStrengthOD δ N P P * (p.ω (N / P) - p.π δ) /
      (p.π δ - p.lamO δ N P) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one hpl]; exact hRω
  refine ⟨_, (p.oligDem_mutuallyDeterring_iff hN hNP hP hδ1 ⟨hδ1.1.le, le_rfl⟩
    ⟨hb0, hb1⟩).2 ⟨hl, by rw [hωO, hb], le_min hb1 ?_⟩⟩
  rw [p.σ_self hδ1, mul_one, one_mul, θ, hb]
  have hd : (p.demIncomeZero δ - p.wage 0 N (P + P)) / (p.demIncomeZero δ - p.demWage δ) *
        p.relStrengthOD δ N P P / (1 + p.relStrengthOD δ N P P) -
      p.relStrengthOD δ N P P * (p.ω (N / P) - p.π δ) / (p.π δ - p.lamO δ N P) =
      p.relStrengthOD δ N P P * ((p.demIncomeZero δ - p.wage 0 N (P + P)) *
        (p.π δ - p.lamO δ N P) - (p.demIncomeZero δ - p.demWage δ) * (p.ω (N / P) - p.π δ) *
          (1 + p.relStrengthOD δ N P P)) /
        ((p.demIncomeZero δ - p.demWage δ) * (1 + p.relStrengthOD δ N P P) *
          (p.π δ - p.lamO δ N P)) := by
    have : 0 < 1 + p.relStrengthOD δ N P P := by linarith
    field_simp
  have : 0 ≤ p.relStrengthOD δ N P P * ((p.demIncomeZero δ - p.wage 0 N (P + P)) *
        (p.π δ - p.lamO δ N P) - (p.demIncomeZero δ - p.demWage δ) * (p.ω (N / P) - p.π δ) *
          (1 + p.relStrengthOD δ N P P)) /
        ((p.demIncomeZero δ - p.demWage δ) * (1 + p.relStrengthOD δ N P P) *
          (p.π δ - p.lamO δ N P)) := by
    apply div_nonneg (mul_nonneg hR.le (by linarith))
    have : 0 < 1 + p.relStrengthOD δ N P P := by linarith
    positivity
  linarith

/-! ### The lemma, `lem:tribute` -/

/-- **RES-65** (Appendix B.15, `appendix:tribute`, Lemma B.19, `lem:tribute`), part 1. Assume
(POP). There is `ν^P > 0` such that every oligarchy with `ν = N/P ≤ ν^P` is at peace with a
democracy of equal size at every capacity `δ ∈ (0, τ^s]`, with some tribute `X ≥ 0`. -/
theorem lem_tribute_part1 (hPOP : p.POP) :
    ∃ νP > 0, ∀ {N P δ : ℝ}, 0 < N → N < P → N / P ≤ νP → δ ∈ Ioc 0 p.τs →
      ∃ X, 0 ≤ X ∧ (p.odTribute N P δ X).Peace := by
  obtain ⟨δ', hδ', ν₁, hν₁, hlow⟩ := p.tribute_low_capacity
  have hτs := p.τs_spec.1
  obtain ⟨ν₀, hν₀, hhigh⟩ := p.tribute_buy hPOP hδ'
  refine ⟨min ν₁ ν₀, lt_min hν₁ hν₀, fun {N P δ} hN hNP hν hδ ↦ ?_⟩
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt hτs.2⟩
  rcases le_or_gt δ δ' with h | h
  · -- low capacity: peace without tribute (STEP-54)
    obtain ⟨a, ha⟩ := hlow hN hNP (hν.trans (min_le_left _ _)) ⟨hδ.1, h⟩
    exact ⟨0, le_rfl, a, (p.odTribute_zero hN hNP hδ1 a).2 ha⟩
  · -- high capacity: the whole prize as tribute (STEP-55), uniformly on `[δ^L, τ^s]`
    obtain ⟨hX, hdet⟩ := hhigh hN hNP (hν.trans (min_le_right _ _)) ⟨h.le, hδ.2⟩
    exact ⟨_, hX, _, hdet⟩

/-- **RES-65**, part 2, first claim. No peace between an oligarchy and a democracy has an unarmed
oligarchy, whatever tribute `X ≥ 0` the democracy pays: for `0 < N < P` and `δ ∈ (0,1)`, no pair
`(0, B)` is mutually deterring. -/
theorem lem_tribute_part2_1 {N P δ X B : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1)
    (hX : 0 ≤ X) : ¬ (p.odTribute N P δ X).MutuallyDeterring ![0, B] := by
  rintro ⟨harm, hdet⟩
  have hP : 0 < P := hN.trans hNP
  have hBbar := p.demFullBudget_pos hδ hP
  have hB : B ∈ Icc 0 (p.demFullBudget δ P) := (harm 1).1
  have hgap : 0 < p.demIncomeZero δ - p.demWage δ :=
    (p.demIncome_eq hδ hP le_rfl hBbar.le).2.2.1
  have hR := p.relStrengthOD_pos hδ hN hNP hP
  have hσ0 : p.σ δ 0 = 0 := by simp [σ]
  obtain ⟨hO, hD⟩ := p.odTribute_deterred_iff (X := X) hN hNP hδ ⟨le_rfl, hδ.1.le⟩ hB
  have hO' := hO.1 (hdet 0)
  have hD' := hD.1 (hdet 1)
  rw [hσ0, zero_mul, zero_div, zero_mul] at hD'
  -- the democracy is willing to pay nothing: `b = 0` and `X = 0`
  have hb0 : 0 ≤ B / p.demFullBudget δ P := div_nonneg hB.1 hBbar.le
  have hXP : 0 ≤ X / P := div_nonneg hX hP.le
  have hb : B / p.demFullBudget δ P = 0 := by nlinarith
  have hX0 : X = 0 := by
    have : X / P = 0 := by nlinarith
    rwa [div_eq_zero_iff, or_iff_left hP.ne'] at this
  rw [hb, hX0, zero_mul, add_zero, add_zero, zero_div, add_zero,
    mul_div_cancel_left₀ _ hR.ne'] at hO'
  -- the elite then prefers conquest, `Π(0,N;2P) > Π(0,N;P)` (Proposition 2, `prop:prize`)
  have hprize := (p.prop_prize_part1 (τ := 0) ⟨le_rfl, one_pos⟩ hN).1 hNP
    (show N < P + P by linarith) (by linarith)
  exact absurd hO' (not_le.2 hprize)

/-- **RES-65**, part 2, second claim. Assume (POP). At every capacity `δ ∈ (0,1)`, every
sufficiently narrow elite is at peace with a democracy that holds no army: there is `ν₀ > 0`,
depending on `δ`, such that for `ν = N/P ≤ ν₀` some tribute `X ≥ 0` and some tax `τ` make
`(τ, 0)` mutually deterring. AUD-20: the paper states it for `δ ∈ (0, τ^s]`; A3 is not needed. -/
theorem lem_tribute_part2_2 (hPOP : p.POP) {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    ∃ ν₀ > 0, ∀ {N P : ℝ}, 0 < N → N < P → N / P ≤ ν₀ →
      ∃ X, 0 ≤ X ∧ ∃ τ, (p.odTribute N P δ X).MutuallyDeterring ![τ, 0] := by
  have hgap : 0 < p.demIncomeZero δ - p.demWage δ :=
    (p.demIncome_eq hδ one_pos le_rfl (p.demFullBudget_pos hδ one_pos).le).2.2.1
  obtain ⟨ν₀, hν₀, h⟩ := p.tribute_narrow hPOP hgap (p.demIncomeZero_pos ⟨hδ.1.le, hδ.2⟩)
  refine ⟨ν₀, hν₀, fun hN hNP hν ↦ ?_⟩
  obtain ⟨hX, hdet⟩ := h hN hNP hν hδ le_rfl le_rfl
  exact ⟨_, hX, δ, hdet⟩

/-- **RES-65**, part 3, first claim. Between identical oligarchies (A8) with `0 < N < P` and
`δ ∈ (0,1)`, tribute creates no peace: they are at peace with some net tribute iff they are at
peace without. -/
theorem lem_tribute_part3_1 {N P δ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioo 0 1) :
    (∃ x, (p.ooTribute N P δ x).Peace) ↔ (p.contest (identicalOligarchies N P δ)).Peace := by
  constructor
  · rintro ⟨x, a, ha⟩
    obtain ⟨harm, hsum⟩ := p.ooTribute_slacks hN hNP hδ ha
    by_cases h0 : 0 ≤ p.π (a 0) -
        (p.ω (N / P) + p.σ δ (a 0) * p.lam (N / P)) / (1 + p.σ δ (a 0))
    · exact ⟨_, (p.commonTax_deters_iff hN hNP hδ (harm 0)).2 (by linarith)⟩
    · exact ⟨_, (p.commonTax_deters_iff hN hNP hδ (harm 1)).2 (by linarith)⟩
  · rintro ⟨a, ha, hdet⟩
    refine ⟨0, a, ha, fun i ↦ ?_⟩
    have h := hdet i
    fin_cases i
    · change _ ≤ p.barrierProfit (a 0) N P + 0 * p.barrierProfit 0 N P
      rw [zero_mul, add_zero]; exact h
    · change _ ≤ p.barrierProfit (a 1) N P - 0 * p.barrierProfit 0 N P
      rw [zero_mul, sub_zero]; exact h

/-- **RES-65**, part 3, second claim. Assume (POP), A3 (`0 < δ ≤ τ^s`) and free exit at some tax
(A5), and let two identical oligarchies with `0 < N < P` face each other. In every peace with a
net tribute `x`, one elite taxes at least `τ̲`, the smallest deterring common tax of
Proposition 3, `prop:symmetric_peace`, and neither is unarmed. -/
theorem lem_tribute_part3_2 (hPOP : p.POP) {N P δ τ₀ x : ℝ} (hN : 0 < N) (hNP : N < P)
    (hδ : δ ∈ Ioo 0 1) (hδs : δ ≤ p.τs) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) {a : Fin 2 → ℝ}
    (ha : (p.ooTribute N P δ x).MutuallyDeterring a) :
    (p.τlow N P δ ≤ a 0 ∨ p.τlow N P δ ≤ a 1) ∧ a 0 ≠ 0 ∧ a 1 ≠ 0 := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨harm, hsum⟩ := p.ooTribute_slacks hN hNP hδ ha
  obtain ⟨-, -, -, -, -, hωl⟩ := p.ω_lam_props
  obtain ⟨hω2, hl0⟩ := hωl _ hν
  obtain ⟨-, hσmono, hσ0, hσδ, -⟩ := p.σ_props hδ hδs
  -- `τ̲` is at most every deterring common tax
  have hlow : ∀ k, 0 ≤ p.π (a k) -
      (p.ω (N / P) + p.σ δ (a k) * p.lam (N / P)) / (1 + p.σ δ (a k)) → p.τlow N P δ ≤ a k := by
    intro k hk
    have hdet := (p.commonTax_deters_iff hN hNP hδ (harm k)).2 (by linarith)
    exact (p.τlow_spec hPOP hN hNP hδ hδs hτ₀ hA5 ⟨_, hdet⟩).1.2 ⟨harm k, hdet⟩
  -- an unarmed elite: its slack is `1 − ω`, the other's at most `1 − (ω + λ)/2`
  have h45 : (4 / 3 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) := by
    have h5 : ((2 : ℝ) ^ (4 / 5 : ℝ)) ^ 5 = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra h
    have := pow_le_pow_left₀ (by positivity) (not_lt.1 h) 5
    rw [h5] at this; norm_num at this
  have hω : (4 / 3 : ℝ) < p.ω (N / P) :=
    h45.trans_le ((Real.rpow_le_rpow_of_exponent_le one_le_two hPOP).trans hω2.le)
  have hlω : p.lam (N / P) < p.ω (N / P) := p.lam_lt_ω hτ₀ hN hNP hA5
  have hσle : ∀ k, 0 ≤ p.σ δ (a k) ∧ p.σ δ (a k) ≤ 1 := by
    intro k
    refine ⟨p.σ_nonneg hδ (harm k), ?_⟩
    rcases (harm k).2.eq_or_lt with h | h
    · rw [h, hσδ]
    · rw [← hσδ]; exact (hσmono (harm k) ⟨hδ.1.le, le_rfl⟩ h).le
  have hπ : ∀ k, p.π (a k) ≤ 1 := fun k ↦ p.π_le_one ⟨(harm k).1, (harm k).2.trans hδ.2.le⟩
  have hbound : ∀ k, p.π (a k) -
      (p.ω (N / P) + p.σ δ (a k) * p.lam (N / P)) / (1 + p.σ δ (a k)) ≤
        1 - (p.ω (N / P) + p.lam (N / P)) / 2 := by
    intro k
    obtain ⟨hs0, hs1⟩ := hσle k
    have hg : (p.ω (N / P) + p.lam (N / P)) / 2 ≤
        (p.ω (N / P) + p.σ δ (a k) * p.lam (N / P)) / (1 + p.σ δ (a k)) := by
      rw [div_le_div_iff₀ two_pos (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hlω.le)]
    linarith [hπ k]
  have hzero : ∀ k, a k = 0 → p.π (a k) -
      (p.ω (N / P) + p.σ δ (a k) * p.lam (N / P)) / (1 + p.σ δ (a k)) = 1 - p.ω (N / P) := by
    intro k hk
    rw [hk, hσ0, p.π_props.2.2.1]
    ring
  refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases h0 : 0 ≤ p.π (a 0) -
        (p.ω (N / P) + p.σ δ (a 0) * p.lam (N / P)) / (1 + p.σ δ (a 0))
    · exact Or.inl (hlow 0 h0)
    · exact Or.inr (hlow 1 (by linarith))
  · linarith [hzero 0 h, hbound 1]
  · linarith [hzero 1 h, hbound 0]

end Params

end DemOlig
