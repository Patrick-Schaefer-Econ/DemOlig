/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.Setup

/-!
# Democracy versus democracy

Section 4.2 (`subsec:dem_dem`) of the paper, Proposition 2 (`prop:prize`; proof in Appendix B.5,
`appendix:prize`): population is a prize behind an entry barrier and none under free entry, and
two democracies are at peace unarmed.
-/

@[expose] public section

namespace DemOlig

open Set

namespace Params

variable (p : Params)

/-- **RES-18** (Section 4.2, `subsec:dem_dem`, Proposition 2, `prop:prize`), part 1. For
`τ ∈ [0,1)` and `N > 0`, the profit `Π(τ,N;P)` is strictly increasing and the wage `w(τ,N;P)`
strictly decreasing in the population `P` on `(N, ∞)`. -/
theorem prop_prize_part1 {τ N : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) :
    StrictMonoOn (fun P ↦ p.barrierProfit τ N P) (Ioi N) ∧
      StrictAntiOn (fun P ↦ p.wage τ N P) (Ioi N) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have hc : 0 < (1 - τ) ^ (1 / (1 - p.α * p.η)) := Real.rpow_pos_of_pos h1τ _
  -- `(1−ν)/ν = P/N − 1 > 0`, which rises in `P`, and `ν/(1−ν) = (P/N − 1)⁻¹`
  have hx : ∀ P, N < P → (1 - N / P) / (N / P) = P / N - 1 ∧ 0 < P / N - 1 := by
    intro P hP
    have hP0 : 0 < P := hN.trans hP
    refine ⟨by field_simp, ?_⟩
    rw [sub_pos, one_lt_div hN]
    exact hP
  have hy : ∀ P, N < P → (N / P) / (1 - N / P) = (P / N - 1)⁻¹ := by
    intro P hP
    rw [← (hx P hP).1, inv_div]
  have hmono : ∀ P Q, P < Q → P / N - 1 < Q / N - 1 := by
    intro P Q hPQ
    have := div_lt_div_of_pos_right hPQ hN
    linarith
  constructor
  · intro P hP Q hQ hPQ
    have hk : 0 < (1 - p.η) * (1 - τ) / p.ψ τ := by positivity
    simp only
    rw [p.barrierProfit_eq hτ hN hP, p.barrierProfit_eq hτ hN hQ, (hx P hP).1, (hx Q hQ).1]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (mul_pos (hx P hP).2 hk).le
      (mul_lt_mul_of_pos_right (hmono P Q hPQ) hk) p.ρ_pos) hc
  · intro P hP Q hQ hPQ
    have hk : 0 < p.ψ τ / ((1 - p.η) * (1 - τ)) := by positivity
    have hρ : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
    have hQ0 := (hx Q hQ).2
    simp only
    rw [p.wage_eq hτ hN hP, p.wage_eq hτ hN hQ, hy P hP, hy Q hQ]
    refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity)
      (mul_lt_mul_of_pos_right ?_ hk) hρ) hc
    exact (inv_lt_inv₀ hQ0 (hx P hP).2).2 (hmono P Q hPQ)

/-- **RES-18**, part 2. Under free entry the wage at the tax `τ ∈ [0,1)` is
`(1−τ)^(1/(1−αη))` whatever the population and the budget (for `0 ≤ B < Pw/(1−γ)`), and an
unarmed democracy of any population pays every citizen `I^D(0)`. -/
theorem prop_prize_part2 :
    (∀ τ ∈ Ico (0 : ℝ) 1, ∀ B P : ℝ, 0 ≤ B →
      B < P * (1 - τ) ^ (1 / (1 - p.α * p.η)) / (1 - p.γ) →
      (p.freeEntryEq τ B P).1 = (1 - τ) ^ (1 / (1 - p.α * p.η))) ∧
    ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ P : ℝ, 0 < P → p.demIncome δ 0 P = p.demIncomeZero δ := by
  refine ⟨fun τ hτ B P hB hBP ↦ by rw [p.freeEntryEq_eq hτ hB hBP], fun δ hδ P hP ↦ ?_⟩
  rw [(p.demIncome_eq hδ hP le_rfl (p.demFullBudget_pos hδ hP).le).1, zero_div, mul_zero,
    sub_zero]

/-- **RES-18**, part 3. Two democracies, of any populations `P₁, P₂ > 0` and capacities
`δ₁, δ₂ ∈ (0,1)`, are at peace, and their equilibrium armament is `(0,0)`. AUD-13: any
sizes and any capacities, as in the paper. -/
theorem prop_prize_part3 {P₁ P₂ δ₁ δ₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hδ₁ : δ₁ ∈ Ioo 0 1)
    (hδ₂ : δ₂ ∈ Ioo 0 1) :
    (p.contest ![⟨.dem, P₁, δ₁⟩, ⟨.dem, P₂, δ₂⟩]).Peace ∧
      (p.contest ![⟨.dem, P₁, δ₁⟩, ⟨.dem, P₂, δ₂⟩]).IsEquilibriumArmament ![0, 0] := by
  obtain ⟨n, hn⟩ : ∃ n : Fin 2 → Nation, n = ![⟨.dem, P₁, δ₁⟩, ⟨.dem, P₂, δ₂⟩] := ⟨_, rfl⟩
  rw [← hn]
  have key : ∀ i, ∃ P δ, n i = ⟨.dem, P, δ⟩ ∧ 0 < P ∧ δ ∈ Ioo 0 1 := by
    intro i
    fin_cases i
    exacts [⟨P₁, δ₁, by rw [hn]; rfl, hP₁, hδ₁⟩, ⟨P₂, δ₂, by rw [hn]; rfl, hP₂, hδ₂⟩]
  have hadm : ∀ i, (n i).IsAdmissible := by
    intro i
    obtain ⟨P, δ, hi, hP, hδ⟩ := key i
    rw [hi]
    exact ⟨hP, hδ, trivial⟩
  -- an unarmed democracy has strength zero
  have hS : ∀ i, p.peaceStrength (n i) 0 = 0 := by
    intro i
    obtain ⟨P, δ, hi, hP, hδ⟩ := key i
    rw [hi]
    change p.demStrength δ 0 P = 0
    rw [(p.demStrength_eq hδ hP le_rfl (p.demFullBudget_pos hδ hP).le).1, zero_div, mul_zero]
  -- its peace income is its payoff after a war it wins, in any population
  have hI : ∀ i Q, p.winPayoff (n i) Q = p.peaceIncome (n i) 0 := by
    intro i Q
    obtain ⟨P, δ, hi, hP, hδ⟩ := key i
    rw [hi]
    exact ((p.prop_prize_part2).2 δ hδ P hP).symm
  have h0 : ∀ i, (![0, 0] : Fin 2 → ℝ) i = 0 := by
    intro i
    fin_cases i <;> rfl
  have hmd : (p.contest n).MutuallyDeterring ![0, 0] := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [h0]
      exact p.zero_mem_armaments (hadm i)
    · have hs := p.fullStrength_pos (hadm i)
      simp only [Contest.Deterred, Contest.winProb, contest, h0, hS, add_zero,
        div_self hs.ne', one_mul, sub_self, zero_mul, hI]
      rfl
  exact ⟨⟨_, hmd⟩, hmd, fun b hb i ↦ by rw [h0]; exact p.nonneg_of_mem_armaments (hb.1 i)⟩

end Params

end DemOlig
