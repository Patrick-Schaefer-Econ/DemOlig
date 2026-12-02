/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Economy
public import DemOlig.RealLemmas

/-!
# The regimes

Section 3 (`sec:regimes`) of the paper: the democracy (Section 3.1, `subsec:dem`), the oligarchy
and its firms over time (Section 3.2, `subsec:olig`, Lemma B.2, `lem:optimal_firms`), war payoffs
and full strength (Section 3.2.2, `subsubsec:max_strength_olig`, Lemma B.3, `lem:no_entrants`),
and the comparison of strength (Section 3.3, `subsec:comparison`, Proposition 1, `prop:strength`).

* The regimes' policies are definitions (AUD-02): a democracy taxes at its capacity `δ` with free
  entry, and its transfer is what the budget leaves of the revenue; an oligarchy sets `T = 0` and
  levies the smallest tax in `[0, δ]` that finances its budget.
* Objects the paper determines by a property (the oligarchy's tax `τ^O`, the elite-optimal firm
  number `N^O(B)`, the ends `N̲(B)`, `N̄(B)` of the interval of firm numbers that can finance `B`,
  the elite's firms over time) are defined by that property; quantities the paper introduces as
  explicit formulas (`w^D`, `N^D(B)`, `B̄^D`, `I^D(0)`, `ν^D`, `ε_τ`, `ε_N`, `Λ`, `δ^*`) are
  definitions by those formulas, and the theorems connect the two.
* The capacity `δ ∈ (0,1)` and the population `P > 0` are arguments of every regime object;
  the paper suppresses them.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

namespace Params

variable (p : Params)

/-! ### Democracy (Section 3.1) -/

/-- **RES-09** (Section 3.1, `subsec:dem`, equation (5), `eq:democracy`). The democratic wage
`w^D = (1−δ)^(1/(1−αη))`. -/
noncomputable def demWage (δ : ℝ) : ℝ := (1 - δ) ^ (1 / (1 - p.α * p.η))

/-- **RES-09**. The democratic number of firms at the budget `B`,
`N^D(B) = (1−ρ)(P − (1−γ)B/w^D)`. -/
noncomputable def demFirms (δ B P : ℝ) : ℝ := (1 - p.ρ) * (P - (1 - p.γ) * B / p.demWage δ)

/-- **DEF-11** (Section 3.1, `subsec:dem`). The democracy taxes at `τ = δ` with free entry; its
equilibrium at the budget `B` is the equilibrium with free entry at `(δ, B, P)`
(`freeEntryEq δ B P`, a pair `(w, N)`). The transfer is what the budget leaves of the revenue,
`T = (δY − B)/P`. AUD-02: the policy is a definition. -/
noncomputable def demTransfer (δ B P : ℝ) : ℝ :=
  (δ * p.firmSectorOutput δ (p.freeEntryEq δ B P).2 (p.freeEntryEq δ B P).1 - B) / P

/-- **DEF-11**. A democratic budget is feasible if `B ≥ 0`, the equilibrium with free entry at
`(δ, B, P)` exists, and the transfer is nonnegative. -/
def IsDemFeasible (δ B P : ℝ) : Prop :=
  0 ≤ B ∧ (∃ x, p.IsFreeEntryEq δ B P x) ∧ 0 ≤ p.demTransfer δ B P

/-- **DEF-11**. The common income flow `I^D(B;P)`, the wage plus the transfer. -/
noncomputable def demIncome (δ B P : ℝ) : ℝ := (p.freeEntryEq δ B P).1 + p.demTransfer δ B P

/-- **RES-10** (Section 3.1.2, `subsubsec:max_strength_dem`). The largest feasible democratic
budget, `B̄^D = δPw^D / ((1−αη)(1−δ) + δ(1−γ))`. -/
noncomputable def demFullBudget (δ P : ℝ) : ℝ :=
  δ * P * p.demWage δ / ((1 - p.α * p.η) * (1 - δ) + δ * (1 - p.γ))

/-- **RES-10**. The democratic income at a zero budget, `I^D(0) = w^D [1 + δ/((1−δ)(1−αη))]`;
it does not depend on the population. **DEF-16**: a victorious democracy, and whoever it
defeats, earns `I^D(0)` at the victor's capacity. -/
noncomputable def demIncomeZero (δ : ℝ) : ℝ :=
  p.demWage δ * (1 + δ / ((1 - δ) * (1 - p.α * p.η)))

/-- **RES-10**. The democratic elite share at the full budget,
`ν^D = (1−η)(1−δ) / (ψ(δ) + (1−η)(1−δ))`. -/
noncomputable def νD (δ : ℝ) : ℝ :=
  (1 - p.η) * (1 - δ) / (p.ψ δ + (1 - p.η) * (1 - δ))

/-- **RES-11** (Section 3.1.2, `subsubsec:max_strength_dem`). The democracy's strength at the
budget `B`, `s^D(B) = s(B, w)` at its equilibrium wage `w`. -/
noncomputable def demStrength (δ B P : ℝ) : ℝ := p.strength B (p.freeEntryEq δ B P).1

/-- **RES-11**. The democracy's full strength `s̄^D = s^D(B̄^D)`. -/
noncomputable def demFullStrength (δ P : ℝ) : ℝ := p.demStrength δ (p.demFullBudget δ P) P

/-- **RES-09** (Section 3.1, `subsec:dem`, equation (5), `eq:democracy`). For `δ ∈ (0,1)` and
`0 ≤ B < Pw^D/(1−γ)`, the democracy's equilibrium exists, is unique, and has the wage `w^D`
and `N^D(B)` firms. -/
theorem demEq_eq {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hB : 0 ≤ B)
    (hBP : B < P * p.demWage δ / (1 - p.γ)) :
    (∃! x, p.IsFreeEntryEq δ B P x) ∧ p.freeEntryEq δ B P = (p.demWage δ, p.demFirms δ B P) :=
  ⟨p.existsUnique_isFreeEntryEq ⟨hδ.1.le, hδ.2⟩ hB hBP, p.freeEntryEq_eq ⟨hδ.1.le, hδ.2⟩ hB hBP⟩

/-- **RES-09**. `w^D > 0` for `δ < 1`. -/
theorem demWage_pos {δ : ℝ} (hδ : δ < 1) : 0 < p.demWage δ := by
  have : 0 < 1 - δ := sub_pos.2 hδ
  rw [demWage]
  positivity

/-- **RES-09**. Each firm hires `l^D = ρ/(1−ρ)`, and an entrepreneur earns `Π(δ,w^D) = w^D`, so
that every agent earns `w^D + T`. -/
theorem demEq_firm {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    (p.firmChoice δ (p.demWage δ)).2 = p.ρ / (1 - p.ρ) ∧
      p.profit δ (p.demWage δ) = p.demWage δ :=
  ⟨p.firmChoice_free_entry ⟨hδ.1.le, hδ.2⟩,
    (p.profit_eq_self_iff ⟨hδ.1.le, hδ.2⟩ (p.demWage_pos hδ.2)).2 rfl⟩

/-- **RES-10** (auxiliary; Section 3.1.2, `subsubsec:max_strength_dem`). The denominator of `B̄^D`,
`(1−αη)(1−δ) + δ(1−γ)`, is positive for `δ ∈ (0,1)`, and it equals `ψ(δ) + (1−η)(1−δ)`. -/
theorem demDenom_pos_eq {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    0 < (1 - p.α * p.η) * (1 - δ) + δ * (1 - p.γ) ∧
      p.ψ δ + (1 - p.η) * (1 - δ) = (1 - p.α * p.η) * (1 - δ) + δ * (1 - p.γ) := by
  refine ⟨?_, by rw [ψ]; ring⟩
  have := p.one_sub_αη_pos
  have := sub_pos.2 p.γ_lt_one
  have := sub_pos.2 hδ.2
  have := hδ.1
  positivity

/-- **RES-10** (auxiliary; Section 3.1.2, `subsubsec:max_strength_dem`). For `δ ∈ (0,1)`, `P > 0`
and `0 ≤ B < Pw^D/(1−γ)`: the transfer is `T = (δPw^D − [(1−αη)(1−δ) + δ(1−γ)] B) / ((1−αη)(1−δ)P)`,
since output is `Y(B) = N^D(B) y = (Pw^D − (1−γ)B)/((1−αη)(1−δ))`. -/
theorem demTransfer_eq {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) (hB : 0 ≤ B)
    (hBP : B < P * p.demWage δ / (1 - p.γ)) :
    p.demTransfer δ B P = (δ * P * p.demWage δ -
      ((1 - p.α * p.η) * (1 - δ) + δ * (1 - p.γ)) * B) / ((1 - p.α * p.η) * (1 - δ) * P) := by
  have hδ' : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hw := p.demWage_pos hδ.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hd := p.one_sub_αη_pos
  have hy := (p.firmChoice_eq hδ' hw).2.2
  rw [(p.demEq_firm hδ).2] at hy
  rw [demTransfer, (p.demEq_eq hδ hB hBP).2, firmSectorOutput, demFirms, hy,
    p.ρ_identities.1]
  generalize p.α * p.η = a at hd ⊢
  field_simp
  ring

/-- **RES-10**, part 1. For `δ ∈ (0,1)` and `P > 0`, a budget is feasible iff
`0 ≤ B ≤ B̄^D`, and `B̄^D < Pw^D/(1−γ)`, so that RES-09 applies. -/
theorem demFeasible_iff {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    (∀ B, p.IsDemFeasible δ B P ↔ 0 ≤ B ∧ B ≤ p.demFullBudget δ P) ∧
      p.demFullBudget δ P < P * p.demWage δ / (1 - p.γ) := by
  have hδ' : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hw := p.demWage_pos hδ.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hg1 : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hd := p.one_sub_αη_pos
  have hD := (p.demDenom_pos_eq hδ).1
  -- `B̄^D < Pw^D/(1−γ)`, as `δ(1−γ) < (1−αη)(1−δ) + δ(1−γ)`
  have hfull : p.demFullBudget δ P < P * p.demWage δ / (1 - p.γ) := by
    rw [demFullBudget, div_lt_div_iff₀ hD hg1]
    have : 0 < P * p.demWage δ := mul_pos hP hw
    nlinarith [mul_pos (mul_pos this hd) h1δ]
  -- an equilibrium with free entry forces `(1−γ)B/w^D < P`
  have hlt : ∀ B, 0 ≤ B → (∃ x, p.IsFreeEntryEq δ B P x) → B < P * p.demWage δ / (1 - p.γ) := by
    rintro B hB ⟨⟨w, N⟩, hw0, hN, hV, hcl⟩
    have hwD : w = p.demWage δ := (p.profit_eq_self_iff hδ' hw0).1 hV
    subst hwD
    have hl := (p.demEq_firm hδ).1
    have hLm := (p.armyChoice_eq hB hw).2
    simp only [Clears] at hcl
    rw [hl] at hcl
    have hρ : 0 ≤ p.ρ / (1 - p.ρ) := div_nonneg p.ρ_pos.le (sub_pos.2 p.ρ_lt_one).le
    rw [lt_div_iff₀ hg1]
    nlinarith [mul_nonneg hN.le hρ]
  refine ⟨fun B ↦ ⟨fun ⟨hB, hex, hT⟩ ↦ ⟨hB, ?_⟩, fun ⟨hB, hBB⟩ ↦ ?_⟩, hfull⟩
  · have hBP := hlt B hB hex
    rw [p.demTransfer_eq hδ hP hB hBP] at hT
    have hT' := (div_nonneg_iff.1 hT).resolve_right (fun h ↦ by
      have : 0 < (1 - p.α * p.η) * (1 - δ) * P := by positivity
      linarith [h.2])
    rw [demFullBudget, le_div_iff₀ hD]
    linarith [hT'.1]
  · have hBP := hBB.trans_lt hfull
    refine ⟨hB, (p.demEq_eq hδ hB hBP).1.exists, ?_⟩
    rw [p.demTransfer_eq hδ hP hB hBP]
    rw [demFullBudget, le_div_iff₀ hD] at hBB
    apply div_nonneg (by linarith)
    positivity

/-- **RES-10**, part 2. For `0 ≤ B ≤ B̄^D`,
`I^D(B;P) = I^D(0) − (I^D(0) − w^D) B/B̄^D`; `I^D(0) − w^D = δ/((1−αη)(1−δ)) w^D > 0`, and
`I^D(B̄^D;P) = w^D`. -/
theorem demIncome_eq {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) (hB : 0 ≤ B)
    (hBB : B ≤ p.demFullBudget δ P) :
    p.demIncome δ B P =
        p.demIncomeZero δ - (p.demIncomeZero δ - p.demWage δ) * (B / p.demFullBudget δ P) ∧
      p.demIncomeZero δ - p.demWage δ = δ / ((1 - p.α * p.η) * (1 - δ)) * p.demWage δ ∧
      0 < p.demIncomeZero δ - p.demWage δ ∧
      p.demIncome δ (p.demFullBudget δ P) P = p.demWage δ := by
  have hw := p.demWage_pos hδ.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hd := p.one_sub_αη_pos
  have hD := (p.demDenom_pos_eq hδ).1
  have hfull := (p.demFeasible_iff hδ hP).2
  have hBbar : 0 < p.demFullBudget δ P := by
    have := hδ.1
    rw [demFullBudget]; positivity
  -- `I^D(B;P)` in closed form, for every feasible budget
  have hI : ∀ B, 0 ≤ B → B ≤ p.demFullBudget δ P →
      p.demIncome δ B P =
        p.demIncomeZero δ - (p.demIncomeZero δ - p.demWage δ) * (B / p.demFullBudget δ P) := by
    intro B hB hBB
    have hBP := hBB.trans_lt hfull
    rw [demIncome, p.demTransfer_eq hδ hP hB hBP, (p.demEq_eq hδ hB hBP).2, demIncomeZero,
      demFullBudget]
    have := hδ.1
    generalize p.α * p.η = a at hd hD ⊢
    field_simp
    ring
  have hdiff : p.demIncomeZero δ - p.demWage δ = δ / ((1 - p.α * p.η) * (1 - δ)) * p.demWage δ := by
    rw [demIncomeZero]; field_simp; ring
  refine ⟨hI B hB hBB, hdiff, ?_, ?_⟩
  · rw [hdiff]
    have := hδ.1
    positivity
  · rw [hI _ hBbar.le le_rfl, div_self hBbar.ne']
    ring

/-- **RES-10**, part 3. `ν^D = N^D(B̄^D)/P ∈ (0,1)` and `ν^D/(1−ν^D) = (1−η)(1−δ)/ψ(δ)`. -/
theorem νD_eq {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    p.demFirms δ (p.demFullBudget δ P) P / P = p.νD δ ∧ p.νD δ ∈ Ioo 0 1 ∧
      p.νD δ / (1 - p.νD δ) = (1 - p.η) * (1 - δ) / p.ψ δ := by
  have hw := p.demWage_pos hδ.2
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hd := p.one_sub_αη_pos
  obtain ⟨hD, hψD⟩ := p.demDenom_pos_eq hδ
  have hψ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  have hnum : 0 < (1 - p.η) * (1 - δ) := mul_pos hη1 h1δ
  -- the denominator `D = (1−αη)(1−δ) + δ(1−γ)` as an atom
  obtain ⟨D, hDdef⟩ : ∃ D, D = (1 - p.α * p.η) * (1 - δ) + δ * (1 - p.γ) := ⟨_, rfl⟩
  rw [← hDdef] at hD hψD
  have hν : p.νD δ = (1 - p.η) * (1 - δ) / D := by rw [νD, hψD]
  have h1ν : 1 - p.νD δ = p.ψ δ / D := by
    rw [hν]; field_simp; linear_combination -hψD
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hν, demFirms, demFullBudget, ← hDdef, p.ρ_identities.1]
    generalize p.α * p.η = a at hd hDdef ⊢
    field_simp
    rw [hDdef]
    ring
  · rw [hν]; positivity
  · rw [hν, div_lt_one hD, ← hψD]; linarith
  · rw [h1ν, hν]
    field_simp

/-- **RES-10**, part 4. The fully mobilised democracy is the equilibrium with restricted entry at
`(δ, N^D(B̄^D), P)`: `w(δ, N^D(B̄^D); P) = w^D` and `B(δ, N^D(B̄^D)) = B̄^D`. -/
theorem demFull_isRestrictedEq {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    p.IsRestrictedEq δ (p.demFirms δ (p.demFullBudget δ P) P) P (p.demWage δ) ∧
      p.wage δ (p.demFirms δ (p.demFullBudget δ P) P) P = p.demWage δ ∧
      p.budget δ (p.demFirms δ (p.demFullBudget δ P) P) P = p.demFullBudget δ P := by
  have hδ' : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hfull := (p.demFeasible_iff hδ hP).2
  have hBbar : 0 ≤ p.demFullBudget δ P := by
    have := hδ.1
    have := (p.demDenom_pos_eq hδ).1
    have := p.demWage_pos hδ.2
    rw [demFullBudget]; positivity
  obtain ⟨hEU, hfe⟩ := p.demEq_eq hδ hBbar hfull
  -- at `B̄^D` the transfer vanishes, so the whole revenue goes to the military
  have hT : p.demTransfer δ (p.demFullBudget δ P) P = 0 := by
    rw [p.demTransfer_eq hδ hP hBbar hfull, demFullBudget,
      mul_div_cancel₀ _ (p.demDenom_pos_eq hδ).1.ne', sub_self, zero_div]
  rw [demTransfer, hfe, div_eq_zero_iff, sub_eq_zero] at hT
  have hY : δ * p.firmSectorOutput δ (p.demFirms δ (p.demFullBudget δ P) P) (p.demWage δ) =
      p.demFullBudget δ P := hT.resolve_right hP.ne'
  have hspec := theUnique_spec hEU
  rw [← freeEntryEq, hfe] at hspec
  obtain ⟨hw, hN, -, hcl⟩ := hspec
  have hR : p.IsRestrictedEq δ (p.demFirms δ (p.demFullBudget δ P) P) P (p.demWage δ) :=
    ⟨hw, by rw [hY]; exact hcl⟩
  -- `N^D(B̄^D) < P`, from `ν^D < 1`
  have hNP : p.demFirms δ (p.demFullBudget δ P) P < P := by
    obtain ⟨h1, ⟨-, h2⟩, -⟩ := p.νD_eq hδ hP
    rw [← h1, div_lt_one hP] at h2
    exact h2
  have hwage : p.wage δ (p.demFirms δ (p.demFullBudget δ P) P) P = p.demWage δ :=
    theUnique_eq (p.existsUnique_isRestrictedEq hδ' hN hNP) hR
  exact ⟨hR, hwage, by rw [budget, hwage, hY]⟩

/-- **RES-11**. For `0 ≤ B ≤ B̄^D`, `s^D(B) = s̄^D B/B̄^D`; `s̄^D = s(δ, N^D(B̄^D))`, i.e. the
formula of RES-06 at `(δ, ν^D)`. -/
theorem demStrength_eq {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) (hB : 0 ≤ B)
    (hBB : B ≤ p.demFullBudget δ P) :
    p.demStrength δ B P = p.demFullStrength δ P * (B / p.demFullBudget δ P) ∧
      p.demFullStrength δ P = p.barrierStrength δ (p.demFirms δ (p.demFullBudget δ P) P) P ∧
      p.demFullStrength δ P = p.κ * P * p.νD δ ^ p.νbar * (1 - p.νD δ) ^ (1 - p.νbar) * δ *
        (1 - δ) ^ (p.γ * p.η / (1 - p.α * p.η)) * p.ψ δ ^ (-(1 - p.νbar)) := by
  have hδ' : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hw := p.demWage_pos hδ.2
  have hfull := (p.demFeasible_iff hδ hP).2
  have hBbar : 0 < p.demFullBudget δ P := by
    have := hδ.1
    have := (p.demDenom_pos_eq hδ).1
    rw [demFullBudget]; positivity
  -- at every feasible budget the wage is `w^D`, and `s(·, w^D)` is linear
  have hs : ∀ B, 0 ≤ B → B ≤ p.demFullBudget δ P →
      p.demStrength δ B P = B * p.γ ^ p.γ * ((1 - p.γ) / p.demWage δ) ^ (1 - p.γ) := by
    intro B hB hBB
    rw [demStrength, (p.demEq_eq hδ hB (hBB.trans_lt hfull)).2]
    exact (p.strength_eq hB hw).2
  have hbar : p.demFullStrength δ P =
      p.barrierStrength δ (p.demFirms δ (p.demFullBudget δ P) P) P := by
    obtain ⟨-, hwage, hbud⟩ := p.demFull_isRestrictedEq hδ hP
    rw [barrierStrength, hwage, hbud, demFullStrength, demStrength,
      (p.demEq_eq hδ hBbar.le hfull).2]
  refine ⟨?_, hbar, ?_⟩
  · rw [demFullStrength, hs B hB hBB, hs _ hBbar.le le_rfl]
    field_simp
  · obtain ⟨h1, h2, -⟩ := p.νD_eq hδ hP
    have hN : 0 < p.demFirms δ (p.demFullBudget δ P) P := by
      rw [← div_pos_iff_of_pos_right hP, h1]; exact h2.1
    have hNP : p.demFirms δ (p.demFullBudget δ P) P < P := by
      rw [← div_lt_one hP, h1]; exact h2.2
    rw [hbar, p.barrierStrength_eq hδ' hN hNP, h1]

/-- **RES-56** (auxiliary; the paragraph “Full mobilisation”, `par:full_mobilisation`), for part 1.
For `δ < 1`, `w^D = (1−δ)^(αη/(1−αη)) (1−δ)`, since `1/(1−αη) = αη/(1−αη) + 1`. -/
theorem demWage_eq_mul {δ : ℝ} (hδ : δ < 1) :
    p.demWage δ = (1 - δ) ^ (p.α * p.η / (1 - p.α * p.η)) * (1 - δ) := by
  have hd := p.one_sub_αη_pos
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  rw [demWage, ← Real.rpow_add_one h1δ.ne']
  congr 1
  field_simp
  ring

/-- **RES-56** (auxiliary; the paragraph “Full mobilisation”, `par:full_mobilisation`), for parts 1
and 3. For every `δ < 1`, `I^D(0) = (1−δ)^(αη/(1−αη)) (1 + αη/(1−αη) δ)` and
`I^D(0) − w^D = δ/(1−αη) (1−δ)^(αη/(1−αη))`. -/
theorem demIncomeZero_eq_of_lt_one {δ : ℝ} (hδ : δ < 1) :
    p.demIncomeZero δ = (1 - δ) ^ (p.α * p.η / (1 - p.α * p.η)) *
        (1 + p.α * p.η / (1 - p.α * p.η) * δ) ∧
      p.demIncomeZero δ - p.demWage δ =
        δ / (1 - p.α * p.η) * (1 - δ) ^ (p.α * p.η / (1 - p.α * p.η)) := by
  have hd := p.one_sub_αη_pos
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  rw [demIncomeZero, p.demWage_eq_mul hδ]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **RES-56** (auxiliary; the paragraph “Full mobilisation”, `par:full_mobilisation`), for part 2.
`I^D(0) > 0` for `0 ≤ δ < 1`. -/
theorem demIncomeZero_pos {δ : ℝ} (hδ : δ ∈ Ico 0 1) : 0 < p.demIncomeZero δ := by
  have hd := p.one_sub_αη_pos
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have := hδ.1
  rw [demIncomeZero]
  exact mul_pos (p.demWage_pos hδ.2) (by positivity)

/-- **RES-56** (Appendix B.1, `appendix:preliminaries`, paragraph "Full mobilisation"), part 1. On
`[0,1)`, `w^D` is strictly decreasing in `δ`, and
`I^D(0) = (1−δ)^(αη/(1−αη)) (1 + αη/(1−αη) δ)`. -/
theorem demWage_antitone_demIncomeZero_eq :
    StrictAntiOn p.demWage (Ico 0 1) ∧
      ∀ δ ∈ Ico (0 : ℝ) 1, p.demIncomeZero δ = (1 - δ) ^ (p.α * p.η / (1 - p.α * p.η)) *
        (1 + p.α * p.η / (1 - p.α * p.η) * δ) := by
  have hd := p.one_sub_αη_pos
  refine ⟨fun x _ y hy hxy ↦ ?_, fun δ hδ ↦ (p.demIncomeZero_eq_of_lt_one hδ.2).1⟩
  rw [demWage, demWage]
  exact Real.rpow_lt_rpow (by linarith [hy.2]) (by linarith) (by positivity)

/-- **RES-56**, part 2. For `δ ∈ [0,1)`,
`−d/dδ ln I^D(0) = 1/((1−αη)(1−δ)) · αηδ/(1−αη+αηδ)`, which lies in `(0, 1/((1−αη)(1−δ)))`
for `δ > 0`; `I^D(0)` is strictly decreasing on `[0,1)` from `I^D(0) = 1` at `δ = 0`, and
`I^D(0) < 1` for `δ > 0`. -/
theorem demIncomeZero_deriv :
    (∀ δ ∈ Ico (0 : ℝ) 1, HasDerivAt (fun d ↦ -Real.log (p.demIncomeZero d))
      (1 / ((1 - p.α * p.η) * (1 - δ)) * (p.α * p.η * δ / (1 - p.α * p.η + p.α * p.η * δ))) δ) ∧
    (∀ δ ∈ Ioo (0 : ℝ) 1,
      1 / ((1 - p.α * p.η) * (1 - δ)) * (p.α * p.η * δ / (1 - p.α * p.η + p.α * p.η * δ)) ∈
        Ioo 0 (1 / ((1 - p.α * p.η) * (1 - δ)))) ∧
    StrictAntiOn p.demIncomeZero (Ico 0 1) ∧ p.demIncomeZero 0 = 1 ∧
    ∀ δ ∈ Ioo (0 : ℝ) 1, p.demIncomeZero δ < 1 := by
  have hd := p.one_sub_αη_pos
  have ha : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
  have hk : 0 < p.α * p.η / (1 - p.α * p.η) := div_pos ha hd
  -- `1 − αη + αηδ > 0` (and so `1 + αη/(1−αη) δ > 0`) for `δ > −(1−αη)`
  have hlin : ∀ d, -(1 - p.α * p.η) < d → 0 < 1 - p.α * p.η + p.α * p.η * d := fun d hd' ↦ by
    nlinarith [mul_pos ha (show 0 < d + (1 - p.α * p.η) by linarith), mul_pos hd hd]
  have hlin' : ∀ d, -(1 - p.α * p.η) < d → 0 < 1 + p.α * p.η / (1 - p.α * p.η) * d :=
    fun d hd' ↦ by
      have h := div_pos (hlin d hd') hd
      rwa [add_div, div_self hd.ne', mul_div_right_comm] at h
  -- the derivative: `−ln I^D(0) = −(αη/(1−αη) ln(1−d) + ln(1 + αη/(1−αη) d))` near `δ`
  have hder : ∀ δ ∈ Ico (0 : ℝ) 1, HasDerivAt (fun d ↦ -Real.log (p.demIncomeZero d))
      (1 / ((1 - p.α * p.η) * (1 - δ)) *
        (p.α * p.η * δ / (1 - p.α * p.η + p.α * p.η * δ))) δ := by
    intro δ hδ
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hδl : -(1 - p.α * p.η) < δ := by linarith [hδ.1]
    have hpos := hlin δ hδl
    have hpos' := hlin' δ hδl
    have h1 : HasDerivAt (fun d ↦ Real.log (1 - d)) (-1 / (1 - δ)) δ :=
      ((hasDerivAt_id δ).const_sub 1).log h1δ.ne'
    have h2 : HasDerivAt (fun d ↦ Real.log (1 + p.α * p.η / (1 - p.α * p.η) * d))
        (p.α * p.η / (1 - p.α * p.η) * 1 / (1 + p.α * p.η / (1 - p.α * p.η) * δ)) δ :=
      (((hasDerivAt_id δ).const_mul (p.α * p.η / (1 - p.α * p.η))).const_add 1).log hpos'.ne'
    have h := ((h1.const_mul (p.α * p.η / (1 - p.α * p.η))).add h2).neg
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hδl hδ.2] with d hd'
      have h1d : 0 < 1 - d := sub_pos.2 hd'.2
      rw [(p.demIncomeZero_eq_of_lt_one hd'.2).1,
        Real.log_mul (Real.rpow_pos_of_pos h1d _).ne' (hlin' d hd'.1).ne', Real.log_rpow h1d]
      rfl
    · have e : 1 + p.α * p.η / (1 - p.α * p.η) * δ =
          (1 - p.α * p.η + p.α * p.η * δ) / (1 - p.α * p.η) := by
        field_simp
      rw [e]
      field_simp
      ring
  have hmem : ∀ δ ∈ Ioo (0 : ℝ) 1,
      1 / ((1 - p.α * p.η) * (1 - δ)) * (p.α * p.η * δ / (1 - p.α * p.η + p.α * p.η * δ)) ∈
        Ioo 0 (1 / ((1 - p.α * p.η) * (1 - δ))) := by
    intro δ hδ
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hpos := hlin δ (by linarith [hδ.1])
    have hc : 0 < 1 / ((1 - p.α * p.η) * (1 - δ)) := by positivity
    have hq : 0 < p.α * p.η * δ / (1 - p.α * p.η + p.α * p.η * δ) :=
      div_pos (mul_pos ha hδ.1) hpos
    exact ⟨mul_pos hc hq, mul_lt_of_lt_one_right hc ((div_lt_one hpos).2 (by linarith))⟩
  -- `−ln I^D(0)` strictly increases (ML-02), so `I^D(0)` strictly decreases
  have hL : StrictMonoOn (fun d ↦ -Real.log (p.demIncomeZero d)) (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    rw [interior_Ico]
    intro t ht
    rw [(hder t ⟨ht.1.le, ht.2⟩).deriv]
    exact (hmem t ht).1
  have hanti : StrictAntiOn p.demIncomeZero (Ico 0 1) := by
    intro x hx y hy hxy
    have := hL hx hy hxy
    exact (Real.log_lt_log_iff (p.demIncomeZero_pos hy) (p.demIncomeZero_pos hx)).1
      (by linarith)
  have h0 : p.demIncomeZero 0 = 1 := by simp [demIncomeZero, demWage]
  refine ⟨hder, hmem, hanti, h0, fun δ hδ ↦ ?_⟩
  rw [← h0]
  exact hanti ⟨le_rfl, zero_lt_one⟩ ⟨hδ.1.le, hδ.2⟩ hδ.1

/-- **RES-56**, parts 3 and 4. `I^D(0) − w^D = δ/(1−αη) (1−δ)^(αη/(1−αη))` for `δ ∈ [0,1)`,
strictly increasing on `[0, 1−αη]`; and `I^D(0)/(I^D(0) − w^D) = 1 + (1−αη)(1−δ)/δ` for
`δ ∈ (0,1)`. -/
theorem demIncomeZero_sub_demWage :
    (∀ δ ∈ Ico (0 : ℝ) 1, p.demIncomeZero δ - p.demWage δ =
      δ / (1 - p.α * p.η) * (1 - δ) ^ (p.α * p.η / (1 - p.α * p.η))) ∧
    StrictMonoOn (fun d ↦ p.demIncomeZero d - p.demWage d) (Icc 0 (1 - p.α * p.η)) ∧
    ∀ δ ∈ Ioo (0 : ℝ) 1, p.demIncomeZero δ / (p.demIncomeZero δ - p.demWage δ) =
      1 + (1 - p.α * p.η) * (1 - δ) / δ := by
  have hd := p.one_sub_αη_pos
  have ha : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
  have hk : 0 < p.α * p.η / (1 - p.α * p.η) := div_pos ha hd
  have hd1 : 1 - p.α * p.η < 1 := by linarith
  refine ⟨fun δ hδ ↦ (p.demIncomeZero_eq_of_lt_one hδ.2).2, ?_, fun δ hδ ↦ ?_⟩
  · -- `F(d) = d/(1−αη) (1−d)^k`, `k = αη/(1−αη)`, has
    -- `F'(d) = (1−d)^k (1−αη−d) / ((1−αη)²(1−d)) > 0` for `d < 1−αη`
    have hcont : ContinuousOn (fun d ↦ d / (1 - p.α * p.η) *
        (1 - d) ^ (p.α * p.η / (1 - p.α * p.η))) (Icc 0 (1 - p.α * p.η)) := by
      intro d hd'
      have h1d : 0 < 1 - d := by linarith [hd'.2]
      exact ((continuousAt_id.div_const _).mul ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl h1d.ne'))).continuousWithinAt
    have hF : StrictMonoOn (fun d ↦ d / (1 - p.α * p.η) *
        (1 - d) ^ (p.α * p.η / (1 - p.α * p.η))) (Icc 0 (1 - p.α * p.η)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 - p.α * p.η)) hcont
      rw [interior_Icc]
      intro d hd'
      have h1d : 0 < 1 - d := by linarith [hd'.2]
      have hD : HasDerivAt (fun d ↦ d / (1 - p.α * p.η) *
          (1 - d) ^ (p.α * p.η / (1 - p.α * p.η)))
          (1 / (1 - p.α * p.η) * (1 - d) ^ (p.α * p.η / (1 - p.α * p.η)) +
            d / (1 - p.α * p.η) * (-1 * (p.α * p.η / (1 - p.α * p.η)) *
              (1 - d) ^ (p.α * p.η / (1 - p.α * p.η) - 1))) d :=
        ((hasDerivAt_id d).div_const _).mul (((hasDerivAt_id d).const_sub 1).rpow_const
          (Or.inl h1d.ne'))
      rw [hD.deriv, Real.rpow_sub_one h1d.ne']
      have hr := Real.rpow_pos_of_pos h1d (p.α * p.η / (1 - p.α * p.η))
      have key : 1 / (1 - p.α * p.η) * (1 - d) ^ (p.α * p.η / (1 - p.α * p.η)) +
          d / (1 - p.α * p.η) * (-1 * (p.α * p.η / (1 - p.α * p.η)) *
            ((1 - d) ^ (p.α * p.η / (1 - p.α * p.η)) / (1 - d))) =
          (1 - d) ^ (p.α * p.η / (1 - p.α * p.η)) * (1 - p.α * p.η - d) /
            ((1 - p.α * p.η) ^ 2 * (1 - d)) := by
        field_simp
        ring
      rw [key]
      exact div_pos (mul_pos hr (by linarith [hd'.2])) (by positivity)
    intro x hx y hy hxy
    have hx1 : x < 1 := by linarith [hx.2]
    have hy1 : y < 1 := by linarith [hy.2]
    simp only
    rw [(p.demIncomeZero_eq_of_lt_one hx1).2, (p.demIncomeZero_eq_of_lt_one hy1).2]
    exact hF hx hy hxy
  · have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
    have hw := p.demWage_pos hδ.2
    have hδ0 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.1.ne'
    rw [demIncomeZero]
    field_simp
    linear_combination hδ0

/-! ### Oligarchy: tax and income (Section 3.2) -/

/-- **DEF-12** (Section 3.2, `subsec:olig`). An oligarchy with `N` incumbents sets `T = 0` and
finances the budget `B` with the smallest tax `τ^O(N,B) ∈ [0, δ]` with `B(τ^O, N) = B`, where such
a tax exists (STEP-02). AUD-02: the policy is a definition. -/
noncomputable def τO (δ N B P : ℝ) : ℝ :=
  theUnique (IsLeast {τ | τ ∈ Icc 0 δ ∧ p.budget τ N P = B})

/-- **DEF-12**. The elite's income `I^O(N,B) = Π(τ^O(N,B), N; P)`. -/
noncomputable def oligIncome (δ N B P : ℝ) : ℝ := p.barrierProfit (p.τO δ N B P) N P

/-- **DEF-12**. The firm numbers `N ∈ (0,P)` at which a tax in `[0, δ]` finances the budget
`B`. -/
def financingFirms (δ B P : ℝ) : Set ℝ :=
  {N | 0 < N ∧ N < P ∧ ∃ τ ∈ Icc 0 δ, p.budget τ N P = B}

/-- **RES-12** (proof of Lemma B.2, `lem:optimal_firms`, equation (B.13), `eq:pf_elast`). The
constant `c₁ = 1/(1−αη) + ρ`. -/
noncomputable def c1 : ℝ := 1 / (1 - p.α * p.η) + p.ρ

/-- **DEF-13** (Section 3.2, `subsec:olig`). The marginal cost of the tax,
`ε_τ(τ) = −∂ ln Π(τ,N;P)/∂ ln(τ/(1−τ))`, defined by its formula (B.13) (`eq:pf_elast`)
`ε_τ(τ) = c₁τ + ρ τ(1−τ)ψ'/ψ(τ)`, which defines it on `[0,1]`; that it is this derivative is
RES-12. AUD-21: the paper defines `ε_τ` and `ε_N` as derivatives. -/
noncomputable def ετ (τ : ℝ) : ℝ := p.c1 * τ + p.ρ * (τ * (1 - τ) * p.ψ' / p.ψ τ)

/-- **DEF-13**. The marginal cost of entry, `ε_N = −∂ ln Π(τ,N;P)/∂ ln N`, defined by its
formula `ρ/(1−ν)` as a function of the elite share `ν = N/P`; that it is this derivative is
RES-12. -/
noncomputable def εN (ν : ℝ) : ℝ := p.ρ / (1 - ν)

/-- **RES-12** (proof of Lemma B.2, `lem:optimal_firms`, equation (B.13), `eq:pf_elast`). For
`τ ∈ [0,1)` and `0 < N < P`, with `ν = N/P`:
`ln Π(τ,N;P) = c₁ ln(1−τ) − ρ ln ψ(τ) − ρ ln(ν/(1−ν)) + ρ ln(1−η)`. -/
theorem log_barrierProfit_eq {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    Real.log (p.barrierProfit τ N P) = p.c1 * Real.log (1 - τ) - p.ρ * Real.log (p.ψ τ) -
      p.ρ * Real.log ((N / P) / (1 - N / P)) + p.ρ * Real.log (1 - p.η) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hP : 0 < P := hN.trans hNP
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have e1 : Real.log ((1 - N / P) / (N / P) * ((1 - p.η) * (1 - τ) / p.ψ τ)) =
      Real.log (1 - N / P) - Real.log (N / P) + (Real.log (1 - p.η) + Real.log (1 - τ)) -
        Real.log (p.ψ τ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hν1.ne' hν.ne',
      Real.log_div (by positivity) hψ.ne', Real.log_mul hη1.ne' h1τ.ne']
    ring
  have e2 : Real.log ((N / P) / (1 - N / P)) = Real.log (N / P) - Real.log (1 - N / P) :=
    Real.log_div hν.ne' hν1.ne'
  rw [p.barrierProfit_eq hτ hN hNP, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h1τ, Real.log_rpow (by positivity), e1, e2, c1]
  ring

/-- **RES-12** (auxiliary). `Π(τ,N;P) > 0` for `τ ∈ [0,1)` and `0 < N < P` (RES-01, RES-04). -/
theorem barrierProfit_pos {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    0 < p.barrierProfit τ N P :=
  p.profit_pos hτ (p.wage_spec hτ hN hNP).2.2.1

/-- **RES-12** (auxiliary). `B(τ,N) > 0` for `τ ∈ (0,1)` and `0 < N < P` (RES-05). -/
theorem budget_pos {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    0 < p.budget τ N P := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have := p.barrierProfit_pos ⟨hτ.1.le, hτ.2⟩ hN hNP
  have := hτ.1
  rw [(p.budget_eq ⟨hτ.1.le, hτ.2⟩ hN hNP).1]
  positivity

/-- **RES-12** (auxiliary). For `τ ∈ (0,1)` and `0 < N < P`,
`ln B(τ,N) = ln(τ/(1−τ)) + ln(N/(1−η)) + ln Π(τ,N;P)` (RES-05). -/
theorem log_budget_eq {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    Real.log (p.budget τ N P) = Real.log (τ / (1 - τ)) + Real.log (N / (1 - p.η)) +
      Real.log (p.barrierProfit τ N P) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hPi := p.barrierProfit_pos ⟨hτ.1.le, hτ.2⟩ hN hNP
  have := hτ.1
  rw [(p.budget_eq ⟨hτ.1.le, hτ.2⟩ hN hNP).1, Real.log_mul (by positivity) hPi.ne',
    Real.log_mul (by positivity) (by positivity)]

/-- **RES-12**. For `τ ∈ (0,1)` and `0 < N < P`, `∂ ln Π(τ,N;P)/∂τ = −ε_τ(τ)/(τ(1−τ))`, i.e.
`ε_τ = −∂ ln Π/∂ ln(τ/(1−τ))`, and `∂ ln B(τ,N)/∂τ = (1 − ε_τ(τ))/(τ(1−τ))`, i.e.
`∂ ln B/∂ ln(τ/(1−τ)) = 1 − ε_τ`. -/
theorem hasDerivAt_log_barrierProfit_tax {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N)
    (hNP : N < P) :
    HasDerivAt (fun t ↦ Real.log (p.barrierProfit t N P)) (-(p.ετ τ / (τ * (1 - τ)))) τ ∧
      HasDerivAt (fun t ↦ Real.log (p.budget t N P)) ((1 - p.ετ τ) / (τ * (1 - τ))) τ := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hτ0 := hτ.1
  have hψ := (p.ψ_bounds ⟨hτ.1.le, hτ.2.le⟩).1
  -- `ln Π = c₁ ln(1−t) − ρ ln ψ(t) + const` on `(0,1)`
  have hPi : HasDerivAt (fun t ↦ Real.log (p.barrierProfit t N P))
      (-(p.ετ τ / (τ * (1 - τ)))) τ := by
    have h := ((((hasDerivAt_id τ).const_sub 1).log h1τ.ne').const_mul p.c1).sub
      (((p.hasDerivAt_ψ τ).log hψ.ne').const_mul p.ρ)
    have h' := (h.sub_const (p.ρ * Real.log ((N / P) / (1 - N / P)))).add_const
      (p.ρ * Real.log (1 - p.η))
    refine (h'.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
      rw [p.log_barrierProfit_eq ⟨ht.1.le, ht.2⟩ hN hNP]
      rfl
    · simp only [id]
      rw [ετ]
      field_simp
      ring
  refine ⟨hPi, ?_⟩
  -- `ln B = ln t − ln(1−t) + ln(N/(1−η)) + ln Π` on `(0,1)`
  have h := ((((hasDerivAt_id τ).log hτ0.ne').sub (((hasDerivAt_id τ).const_sub 1).log
    h1τ.ne')).add_const (Real.log (N / (1 - p.η)))).add hPi
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    rw [p.log_budget_eq ht hN hNP, Real.log_div ht.1.ne' h1t.ne']
    rfl
  · simp only [id]
    field_simp
    ring

/-- **RES-12**. For `0 < N < P`, `∂ ln Π(τ,N;P)/∂ ln N = −ε_N(ν)` for `τ ∈ [0,1)`, and
`∂ ln B(τ,N)/∂ ln N = 1 − ε_N(ν)` for `τ ∈ (0,1)`. -/
theorem hasDerivAt_log_barrierProfit_firms {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N)
    (hNP : N < P) :
    HasDerivAt (fun u ↦ Real.log (p.barrierProfit τ (Real.exp u) P)) (-p.εN (N / P))
        (Real.log N) ∧
      (0 < τ → HasDerivAt (fun u ↦ Real.log (p.budget τ (Real.exp u) P)) (1 - p.εN (N / P))
        (Real.log N)) := by
  have hP : 0 < P := hN.trans hNP
  have hPN : 0 < P - N := sub_pos.2 hNP
  have hlogN : Real.log N < Real.log P := Real.log_lt_log hN hNP
  -- near `ln N`, `ln(ν/(1−ν)) = u − ln(P − e^u)`
  have hL : HasDerivAt (fun u ↦ u - Real.log (P - Real.exp u)) (1 / (1 - N / P)) (Real.log N) := by
    have h := (hasDerivAt_id (Real.log N)).sub
      (((Real.hasDerivAt_exp (Real.log N)).const_sub P).log
        (by rw [Real.exp_log hN]; exact hPN.ne'))
    refine h.congr_deriv ?_
    rw [Real.exp_log hN]
    field_simp
    ring
  have hev : ∀ᶠ u in 𝓝 (Real.log N), Real.log ((Real.exp u / P) / (1 - Real.exp u / P)) =
      u - Real.log (P - Real.exp u) := by
    filter_upwards [Iio_mem_nhds hlogN] with u hu
    have he : Real.exp u < P := by
      rw [← Real.exp_log hP]; exact Real.exp_lt_exp.2 hu
    have hPe : 0 < P - Real.exp u := sub_pos.2 he
    rw [show (Real.exp u / P) / (1 - Real.exp u / P) = Real.exp u / (P - Real.exp u) by
      field_simp, Real.log_div (Real.exp_pos u).ne' hPe.ne', Real.log_exp]
  have hev' : ∀ᶠ u in 𝓝 (Real.log N), Real.exp u < P := by
    filter_upwards [Iio_mem_nhds hlogN] with u hu
    rw [← Real.exp_log hP]; exact Real.exp_lt_exp.2 hu
  have hPi : HasDerivAt (fun u ↦ Real.log (p.barrierProfit τ (Real.exp u) P)) (-p.εN (N / P))
      (Real.log N) := by
    have h := ((hL.const_mul p.ρ).const_sub (p.c1 * Real.log (1 - τ) -
      p.ρ * Real.log (p.ψ τ))).add_const (p.ρ * Real.log (1 - p.η))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev, hev'] with u hu hu'
      rw [p.log_barrierProfit_eq hτ (Real.exp_pos u) hu', hu]
    · rw [εN]
      ring
  refine ⟨hPi, fun hτ0 ↦ ?_⟩
  have h := (((hasDerivAt_id (Real.log N)).const_add (Real.log (τ / (1 - τ)))).sub_const
    (Real.log (1 - p.η))).add hPi
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [hev'] with u hu'
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  rw [p.log_budget_eq ⟨hτ0, hτ.2⟩ (Real.exp_pos u) hu',
    Real.log_div (Real.exp_pos u).ne' hη1.ne', Real.log_exp]
  simp only [Pi.add_apply, id]
  ring

/-- **RES-12** (auxiliary). For `0 < N < P`, `ln Π(·,N;P)` and `Π(·,N;P)` are continuous on
`[0,1)`, by the closed form of `ln Π`. -/
theorem continuousOn_barrierProfit {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    ContinuousOn (fun t ↦ Real.log (p.barrierProfit t N P)) (Ico 0 1) ∧
      ContinuousOn (fun t ↦ p.barrierProfit t N P) (Ico 0 1) := by
  have hlog : ContinuousOn (fun t ↦ Real.log (p.barrierProfit t N P)) (Ico 0 1) := by
    have hF : ContinuousOn (fun t ↦ p.c1 * Real.log (1 - t) - p.ρ * Real.log (p.ψ t) -
        p.ρ * Real.log ((N / P) / (1 - N / P)) + p.ρ * Real.log (1 - p.η)) (Ico 0 1) := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hψ := (p.ψ_bounds ⟨ht.1, ht.2.le⟩).1
      exact ((((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).log
        h1t.ne')).sub (continuousAt_const.mul ((p.hasDerivAt_ψ t).continuousAt.log
        hψ.ne'))).sub continuousAt_const).add continuousAt_const).continuousWithinAt
    exact hF.congr fun t ht ↦ p.log_barrierProfit_eq ht hN hNP
  refine ⟨hlog, (Real.continuous_exp.comp_continuousOn hlog).congr fun t ht ↦ ?_⟩
  exact (Real.exp_log (p.barrierProfit_pos ht hN hNP)).symm

/-- **STEP-01** (proof of Lemma B.2, `lem:optimal_firms`, step 1), part 1. `ε_N` is strictly
increasing in `ν` on `(0,1)`, tends to `ρ` as `ν → 0` and to `∞` as `ν → 1`, and
`ε_N(1−ρ) = 1`. -/
theorem lem_optimal_firms_step1_1 :
    StrictMonoOn p.εN (Ioo 0 1) ∧ Tendsto p.εN (𝓝[>] 0) (𝓝 p.ρ) ∧
      Tendsto p.εN (𝓝[<] 1) atTop ∧ p.εN (1 - p.ρ) = 1 := by
  have hρ := p.ρ_pos
  refine ⟨fun x _ y hy hxy ↦ ?_, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_left hρ (sub_pos.2 hy.2) (by linarith)
  · have h : ContinuousAt p.εN 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [εN] using h'
  · have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 (show t < 1 from ht)
    have h := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hρ
    refine h.congr fun t ↦ ?_
    simp [εN, div_eq_mul_inv]
  · rw [εN, sub_sub_cancel, div_self hρ.ne']

/-- **STEP-01** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:costs`), for part 2. The algebra
behind `ε_τ'`: with `ψ = ψ₀ + ψ'τ` and `1−γ = ψ₀ + ψ'`,
`(ρ/ψ₀ + ρ) + ρ [(1−2τ)ψ'ψ − τ(1−τ)ψ'²]/ψ² = ρ/ψ₀ + ρψ₀(1−γ)/ψ²`. -/
theorem ετ_deriv_identity (ρ : ℝ) {ψ₀ d g τ S : ℝ} (h0 : ψ₀ ≠ 0) (hS0 : S ≠ 0)
    (hS : S = ψ₀ + d * τ) (hg : g = ψ₀ + d) :
    (ρ / ψ₀ + ρ) * 1 + ρ * (((1 * (1 - τ) + τ * -1) * d * S - τ * (1 - τ) * d * d) / S ^ 2) =
      ρ / ψ₀ + ρ * ψ₀ * g / S ^ 2 := by
  field_simp
  subst hS hg
  ring

/-- **STEP-01**, part 2. On `[0,1]`,
`ε_τ'(τ) = ρ/((1−α)η) + ρ(1−α)η(1−γ)/ψ(τ)² > 1/(1−αη)`; `ε_τ(0) = 0` and
`ε_τ(1) = c₁ > 1`. -/
theorem lem_optimal_firms_step1_2 :
    (∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt p.ετ (p.ρ / ((1 - p.α) * p.η) +
        p.ρ * (1 - p.α) * p.η * (1 - p.γ) / p.ψ τ ^ 2) τ ∧
      1 / (1 - p.α * p.η) <
        p.ρ / ((1 - p.α) * p.η) + p.ρ * (1 - p.α) * p.η * (1 - p.γ) / p.ψ τ ^ 2) ∧
    p.ετ 0 = 0 ∧ p.ετ 1 = p.c1 ∧ 1 < p.c1 := by
  have hd := p.one_sub_αη_pos
  have ha : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
  have h1α : 0 < 1 - p.α := sub_pos.2 p.α_lt_one
  have hψ0 : 0 < (1 - p.α) * p.η := mul_pos h1α p.η_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hρ := p.ρ_pos
  -- `ρ/((1−α)η) = 1/(1−αη)`
  have hρψ : p.ρ / ((1 - p.α) * p.η) = 1 / (1 - p.α * p.η) := by
    have := p.η_pos.ne'
    rw [ρ]; field_simp
  refine ⟨fun τ hτ ↦ ⟨?_, ?_⟩, by simp [ετ], by simp [ετ], ?_⟩
  · have hψ := (p.ψ_bounds hτ).1
    have hq : HasDerivAt (fun t ↦ t * (1 - t)) (1 * (1 - id τ) + id τ * (-1)) τ :=
      (hasDerivAt_id τ).mul ((hasDerivAt_id τ).const_sub 1)
    have h := ((hasDerivAt_id τ).const_mul p.c1).add
      (((hq.mul_const p.ψ').div (p.hasDerivAt_ψ τ) hψ.ne').const_mul p.ρ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ rfl)).congr_deriv ?_
    simp only [id]
    have hS : p.ψ τ = (1 - p.α) * p.η + p.ψ' * τ := by
      linarith [(p.ψ_identities τ).2.2.1]
    have hg' : 1 - p.γ = (1 - p.α) * p.η + p.ψ' := by rw [ψ']; ring
    have key := ετ_deriv_identity p.ρ hψ0.ne' hψ.ne' hS hg'
    rw [c1, ← hρψ]
    linear_combination key
  · have hψ := (p.ψ_bounds hτ).1
    rw [hρψ]
    refine lt_add_of_pos_right _ (div_pos ?_ (pow_pos hψ 2))
    exact mul_pos (mul_pos (mul_pos hρ h1α) p.η_pos) hg
  · rw [c1]
    have : 1 < 1 / (1 - p.α * p.η) := by
      rw [lt_div_iff₀ hd]; linarith
    linarith

/-- **STEP-01** (auxiliary). `ε_τ` is continuous and strictly increasing on `[0,1]`, as
`ε_τ' > 1/(1−αη) > 0` there (part 2, ML-02). -/
theorem ετ_strictMonoOn : ContinuousOn p.ετ (Icc 0 1) ∧ StrictMonoOn p.ετ (Icc 0 1) := by
  have hder := p.lem_optimal_firms_step1_2.1
  have hcont : ContinuousOn p.ετ (Icc 0 1) :=
    fun t ht ↦ (hder t ht).1.continuousAt.continuousWithinAt
  refine ⟨hcont, strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont ?_⟩
  rw [interior_Icc]
  intro t ht
  have hd := p.one_sub_αη_pos
  have h := hder t ⟨ht.1.le, ht.2.le⟩
  rw [h.1.deriv]
  exact lt_trans (by positivity) h.2

/-- **STEP-01**, part 3. There is a unique `τ ∈ (0,1)` with `ε_τ(τ) = 1`; `ε_τ > 0` on `(0,1]`,
and for `0 < N < P` the profit `Π(·,N;P)` is strictly decreasing on `[0,1)`. -/
theorem lem_optimal_firms_step1_3 :
    (∃! τ, τ ∈ Ioo 0 1 ∧ p.ετ τ = 1) ∧ (∀ τ ∈ Ioc (0 : ℝ) 1, 0 < p.ετ τ) ∧
      ∀ N P : ℝ, 0 < N → N < P → StrictAntiOn (fun t ↦ p.barrierProfit t N P) (Ico 0 1) := by
  obtain ⟨-, h0, h1, hc1⟩ := p.lem_optimal_firms_step1_2
  obtain ⟨hcont, hmono⟩ := p.ετ_strictMonoOn
  have hpos : ∀ τ ∈ Ioc (0 : ℝ) 1, 0 < p.ετ τ := fun τ hτ ↦
    h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
  refine ⟨?_, hpos, fun N P hN hNP ↦ ?_⟩
  · -- the intermediate value theorem (ML-03) and strict monotonicity
    obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_Ioo zero_le_one hcont
      (show (1 : ℝ) ∈ Ioo (p.ετ 0) (p.ετ 1) by rw [h0, h1]; exact ⟨one_pos, hc1⟩)
    exact ⟨τ, ⟨hτ, hτeq⟩, fun y ⟨hy, hyeq⟩ ↦
      hmono.injOn ⟨hy.1.le, hy.2.le⟩ ⟨hτ.1.le, hτ.2.le⟩ (hyeq.trans hτeq.symm)⟩
  · -- `ln Π` has the derivative `−ε_τ/(τ(1−τ)) < 0` on `(0,1)`
    have hL : StrictAntiOn (fun t ↦ Real.log (p.barrierProfit t N P)) (Ico 0 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Ico 0 1) (p.continuousOn_barrierProfit hN hNP).1
      rw [interior_Ico]
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      rw [(p.hasDerivAt_log_barrierProfit_tax ht hN hNP).1.deriv, neg_lt_zero]
      exact div_pos (hpos t ⟨ht.1, ht.2.le⟩) (mul_pos ht.1 h1t)
    intro x hx y hy hxy
    exact (Real.log_lt_log_iff (p.barrierProfit_pos hy hN hNP)
      (p.barrierProfit_pos hx hN hNP)).1 (hL hx hy hxy)

/-- **DEF-14** (Section 2.3, `subsec:eq_policy`; proof of Lemma B.2, `lem:optimal_firms`, step 1).
The revenue-maximising tax `τ^R`, the unique `τ ∈ (0,1)` with `ε_τ(τ) = 1` (STEP-01); it depends
on the parameters only. -/
noncomputable def τR : ℝ := theUnique fun τ ↦ τ ∈ Ioo 0 1 ∧ p.ετ τ = 1

/-- **DEF-14**. `τ^R ∈ (0,1)` and `ε_τ(τ^R) = 1`. -/
theorem τR_spec : p.τR ∈ Ioo 0 1 ∧ p.ετ p.τR = 1 :=
  theUnique_spec p.lem_optimal_firms_step1_3.1

/-- **STEP-01**, part 4. For `0 < N < P`, `B(·,N)` is continuous on `[0,1)`, `B(0,N) = 0`, and
`B(·,N)` is strictly increasing on `[0, τ^R]` and strictly decreasing on `[τ^R, 1)`: `τ^R` is the
peak of the budget. -/
theorem lem_optimal_firms_step1_4 {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    ContinuousOn (fun t ↦ p.budget t N P) (Ico 0 1) ∧ p.budget 0 N P = 0 ∧
      StrictMonoOn (fun t ↦ p.budget t N P) (Icc 0 p.τR) ∧
      StrictAntiOn (fun t ↦ p.budget t N P) (Ico p.τR 1) := by
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  obtain ⟨hR, hR1⟩ := p.τR_spec
  have hmono := p.ετ_strictMonoOn.2
  -- `B = τ/(1−τ) · N/(1−η) · Π` is continuous on `[0,1)`
  have hcont : ContinuousOn (fun t ↦ p.budget t N P) (Ico 0 1) := by
    have h : ContinuousOn (fun t ↦ t / (1 - t) * (N / (1 - p.η)) * p.barrierProfit t N P)
        (Ico 0 1) :=
      ((continuousOn_id.div (continuousOn_const.sub continuousOn_id)
        (fun t ht ↦ (sub_pos.2 ht.2).ne')).mul continuousOn_const).mul
        (p.continuousOn_barrierProfit hN hNP).2
    exact h.congr fun t ht ↦ (p.budget_eq ht hN hNP).1
  -- on `(0,1)`, `B' = B · (1 − ε_τ)/(τ(1−τ))`
  have hder : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ p.budget t N P)
      (Real.exp (Real.log (p.budget τ N P)) * ((1 - p.ετ τ) / (τ * (1 - τ)))) τ := by
    intro τ hτ
    refine ((p.hasDerivAt_log_barrierProfit_tax hτ hN hNP).2.exp).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    exact (Real.exp_log (p.budget_pos ht hN hNP)).symm
  refine ⟨hcont, by simp [budget], ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 p.τR)
      (hcont.mono (Icc_subset_Ico_right hR.2))
    rw [interior_Icc]
    intro t ht
    have ht1 : t < 1 := ht.2.trans hR.2
    rw [(hder t ⟨ht.1, ht1⟩).deriv]
    have hlt : p.ετ t < 1 := hR1 ▸ hmono ⟨ht.1.le, ht1.le⟩ ⟨hR.1.le, hR.2.le⟩ ht.2
    exact mul_pos (Real.exp_pos _) (div_pos (by linarith) (mul_pos ht.1 (by linarith)))
  · apply strictAntiOn_of_deriv_neg (convex_Ico p.τR 1)
      (hcont.mono (Ico_subset_Ico_left hR.1.le))
    rw [interior_Ico]
    intro t ht
    have ht0 : 0 < t := hR.1.trans ht.1
    rw [(hder t ⟨ht0, ht.2⟩).deriv]
    have hgt : 1 < p.ετ t := hR1 ▸ hmono ⟨hR.1.le, hR.2.le⟩ ⟨ht0.le, ht.2.le⟩ ht.1
    exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (div_neg_of_neg_of_pos (by linarith) (mul_pos ht0 (by linarith [ht.2])))

/-- **STEP-47** (proof of Lemma B.2, `lem:optimal_firms`, step `step:lem:optimal_firms:tax`).
`τ̂ = min{δ, τ^R}`. -/
noncomputable def τhat (δ : ℝ) : ℝ := min δ p.τR

/-- **STEP-47**. `B̂(N) = B(τ̂, N)`, the largest budget a tax in `[0, δ]` raises with `N` firms. -/
noncomputable def maxBudget (δ N P : ℝ) : ℝ := p.budget (p.τhat δ) N P

/-- **STEP-02** (proof of Lemma B.2, `lem:optimal_firms`, step
`step:lem:optimal_firms:feasible`). `B^max = B̂((1−ρ)P)`; a budget `B` is feasible if
`0 < B ≤ B^max`. -/
noncomputable def maxFeasibleBudget (δ P : ℝ) : ℝ := p.maxBudget δ ((1 - p.ρ) * P) P

/-- **STEP-02**. `N̲(B)`, the smallest firm number that can finance `B`. -/
noncomputable def minFirms (δ B P : ℝ) : ℝ := theUnique (IsLeast (p.financingFirms δ B P))

/-- **STEP-02**. `N̄(B)`, the largest firm number that can finance `B`. -/
noncomputable def maxFirms (δ B P : ℝ) : ℝ := theUnique (IsGreatest (p.financingFirms δ B P))

/-- **STEP-02** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:feasible`), for part 4. The tax
part of the logarithm of the budget, `G(τ) = ln(τ/(1−τ)) + c₁ ln(1−τ) − ρ ln ψ(τ)`. -/
noncomputable def logBudgetTax (τ : ℝ) : ℝ :=
  Real.log (τ / (1 - τ)) + p.c1 * Real.log (1 - τ) - p.ρ * Real.log (p.ψ τ)

/-- **STEP-02** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:feasible`), for part 4. The firm
part of the logarithm of the budget, `Φ(N) = (1−ρ) ln N + ρ ln(P−N) + (ρ−1) ln(1−η)`. -/
noncomputable def logBudgetFirms (N P : ℝ) : ℝ :=
  (1 - p.ρ) * Real.log N + p.ρ * Real.log (P - N) + (p.ρ - 1) * Real.log (1 - p.η)

/-- **STEP-02** (auxiliary). For `τ ∈ (0,1)` and `0 < N < P` the logarithm of the budget
separates: `ln B(τ,N) = G(τ) + Φ(N)` (RES-05, RES-12). -/
theorem log_budget_sep {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    Real.log (p.budget τ N P) = p.logBudgetTax τ + p.logBudgetFirms N P := by
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hP : 0 < P := hN.trans hNP
  have hPN : 0 < P - N := sub_pos.2 hNP
  have e : (N / P) / (1 - N / P) = N / (P - N) := by field_simp
  rw [p.log_budget_eq hτ hN hNP, p.log_barrierProfit_eq ⟨hτ.1.le, hτ.2⟩ hN hNP, e,
    Real.log_div hN.ne' hPN.ne', Real.log_div hN.ne' hη1.ne', logBudgetTax, logBudgetFirms]
  ring

/-- **STEP-02** (auxiliary). `B(τ,N) = exp(G(τ) + Φ(N))` for `τ ∈ (0,1)` and `0 < N < P`. -/
theorem budget_eq_exp {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    p.budget τ N P = Real.exp (p.logBudgetTax τ + p.logBudgetFirms N P) := by
  rw [← p.log_budget_sep hτ hN hNP, Real.exp_log (p.budget_pos hτ hN hNP)]

/-- **STEP-47** (auxiliary). For `δ ∈ (0,1)`: `τ̂ ∈ (0, τ^R]`, `τ̂ ≤ δ` and `τ̂ < 1`. -/
theorem τhat_mem {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    p.τhat δ ∈ Ioc 0 p.τR ∧ p.τhat δ ≤ δ ∧ p.τhat δ < 1 := by
  have hR := p.τR_spec.1
  refine ⟨⟨lt_min hδ.1 hR.1, min_le_right _ _⟩, min_le_left _ _,
    (min_le_left _ _).trans_lt hδ.2⟩

/-- **STEP-02** (auxiliary). `G` is strictly increasing on `(0, τ^R]`, as `B(·,N)` is
(STEP-01, part 4) and `ln B = G + Φ(N)`. -/
theorem logBudgetTax_strictMonoOn : StrictMonoOn p.logBudgetTax (Ioc 0 p.τR) := by
  have hR := p.τR_spec.1
  have hmono := (p.lem_optimal_firms_step1_4 (N := 1) (P := 2) one_pos one_lt_two).2.2.1
  intro x hx y hy hxy
  have hx1 : x < 1 := hx.2.trans_lt hR.2
  have hy1 : y < 1 := hy.2.trans_lt hR.2
  have h := hmono ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  have h' := Real.log_lt_log (p.budget_pos ⟨hx.1, hx1⟩ one_pos one_lt_two) h
  rw [p.log_budget_sep ⟨hx.1, hx1⟩ one_pos one_lt_two,
    p.log_budget_sep ⟨hy.1, hy1⟩ one_pos one_lt_two] at h'
  linarith

/-- **STEP-02** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:feasible`), for part 2. For
`P > 0`, `Φ` is continuous on `(0,P)`, strictly increasing on `(0,(1−ρ)P]` and strictly decreasing
on `[(1−ρ)P, P)` (its derivative is `((1−ρ)P − N)/(N(P−N))`, that is `1 − ε_N` per unit of `ln N`),
and it tends to `−∞` as `N → 0` and as `N → P`. -/
theorem logBudgetFirms_props {P : ℝ} (hP : 0 < P) :
    ContinuousOn (fun N ↦ p.logBudgetFirms N P) (Ioo 0 P) ∧
    StrictMonoOn (fun N ↦ p.logBudgetFirms N P) (Ioc 0 ((1 - p.ρ) * P)) ∧
    StrictAntiOn (fun N ↦ p.logBudgetFirms N P) (Ico ((1 - p.ρ) * P) P) ∧
    Tendsto (fun N ↦ p.logBudgetFirms N P) (𝓝[>] 0) atBot ∧
    Tendsto (fun N ↦ p.logBudgetFirms N P) (𝓝[<] P) atBot := by
  have hρ := p.ρ_pos
  have hρ1 := p.ρ_lt_one
  have hm : 0 < (1 - p.ρ) * P := mul_pos (sub_pos.2 hρ1) hP
  have hmP : (1 - p.ρ) * P < P := by nlinarith
  have hder : ∀ N ∈ Ioo 0 P, HasDerivAt (fun N ↦ p.logBudgetFirms N P)
      (((1 - p.ρ) * P - N) / (N * (P - N))) N := by
    intro N hN
    have hPN : 0 < P - N := sub_pos.2 hN.2
    have h := ((((hasDerivAt_id N).log hN.1.ne').const_mul (1 - p.ρ)).add
      ((((hasDerivAt_id N).const_sub P).log hPN.ne').const_mul p.ρ)).add_const
      ((p.ρ - 1) * Real.log (1 - p.η))
    refine h.congr_deriv ?_
    have := hN.1.ne'
    simp only [id]
    field_simp
    ring
  have hcont : ContinuousOn (fun N ↦ p.logBudgetFirms N P) (Ioo 0 P) :=
    fun N hN ↦ (hder N hN).continuousAt.continuousWithinAt
  refine ⟨hcont, ?_, ?_, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc 0 _) (hcont.mono (Ioc_subset_Ioo_right hmP))
    rw [interior_Ioc]
    intro N hN
    have hNP : N < P := hN.2.trans hmP
    rw [(hder N ⟨hN.1, hNP⟩).deriv]
    exact div_pos (sub_pos.2 hN.2) (mul_pos hN.1 (sub_pos.2 hNP))
  · apply strictAntiOn_of_deriv_neg (convex_Ico _ P) (hcont.mono (Ico_subset_Ioo_left hm))
    rw [interior_Ico]
    intro N hN
    have hN0 : 0 < N := hm.trans hN.1
    rw [(hder N ⟨hN0, hN.2⟩).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.2 hN.1) (mul_pos hN0 (sub_pos.2 hN.2))
  · -- `(1−ρ) ln N → −∞` and `ρ ln(P−N) → ρ ln P`
    have h1 := Real.tendsto_log_nhdsGT_zero.const_mul_atBot (sub_pos.2 hρ1)
    have h2 : Tendsto (fun N ↦ p.ρ * Real.log (P - N) + (p.ρ - 1) * Real.log (1 - p.η))
        (𝓝[>] 0) (𝓝 (p.ρ * Real.log (P - 0) + (p.ρ - 1) * Real.log (1 - p.η))) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      exact (((continuousAt_const.sub continuousAt_id).log (by simpa using hP.ne')).const_mul
        _).add continuousAt_const
    refine (h1.atBot_add h2).congr fun N ↦ ?_
    simp only [logBudgetFirms]
    ring
  · have hsub : Tendsto (fun N ↦ P - N) (𝓝[<] P) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto' P 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with N hN
        exact sub_pos.2 (show N < P from hN)
    have h1 := (Real.tendsto_log_nhdsGT_zero.comp hsub).const_mul_atBot hρ
    have h2 : Tendsto (fun N ↦ (1 - p.ρ) * Real.log N + (p.ρ - 1) * Real.log (1 - p.η))
        (𝓝[<] P) (𝓝 ((1 - p.ρ) * Real.log P + (p.ρ - 1) * Real.log (1 - p.η))) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      exact ((continuousAt_id.log hP.ne').const_mul _).add continuousAt_const
    refine (h1.atBot_add h2).congr fun N ↦ ?_
    simp only [logBudgetFirms, Function.comp]
    ring

/-- **STEP-47** (Lemma B.2, `lem:optimal_firms`, step `step:lem:optimal_firms:tax`). For
`δ ∈ (0,1)`, `0 < N < P` and `B > 0`: a tax in `[0, δ]` finances `B` iff `B ≤ B̂(N)`; then
`τ^O(N,B)` is the least such tax, it is the unique `τ ∈ (0, τ̂]` with `B(τ,N) = B`,
`ε_τ(τ^O) ≤ 1`, and `τ^O = τ^R` only if `B = B̂(N)` and `τ^R ≤ δ`. -/
theorem lem_optimal_firms_step2_1 {δ N B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P)
    (hB : 0 < B) :
    ((∃ τ ∈ Icc 0 δ, p.budget τ N P = B) ↔ B ≤ p.maxBudget δ N P) ∧
    (B ≤ p.maxBudget δ N P →
      IsLeast {τ | τ ∈ Icc 0 δ ∧ p.budget τ N P = B} (p.τO δ N B P) ∧
      p.τO δ N B P ∈ Ioc 0 (p.τhat δ) ∧
      (∀ τ ∈ Ioc 0 (p.τhat δ), p.budget τ N P = B → τ = p.τO δ N B P) ∧
      p.ετ (p.τO δ N B P) ≤ 1 ∧
      (p.τO δ N B P = p.τR → B = p.maxBudget δ N P ∧ p.τR ≤ δ)) := by
  obtain ⟨hh0, hhδ, hh1⟩ := p.τhat_mem hδ
  obtain ⟨hR, hR1⟩ := p.τR_spec
  obtain ⟨hcont, hB0, hmono, hanti⟩ := p.lem_optimal_firms_step1_4 hN hNP
  have hsub : Icc 0 (p.τhat δ) ⊆ Icc 0 p.τR := Icc_subset_Icc_right hh0.2
  -- every tax in `[0, δ]` raises at most `B̂(N)`
  have hle : ∀ τ ∈ Icc 0 δ, p.budget τ N P ≤ p.maxBudget δ N P := by
    intro τ hτ
    rw [maxBudget]
    rcases le_or_gt τ (p.τhat δ) with h | h
    · exact hmono.monotoneOn (hsub ⟨hτ.1, h⟩) (hsub ⟨hh0.1.le, le_rfl⟩) h
    · have hRτ : p.τR < τ := by
        by_contra! hc
        exact absurd h (not_lt.2 (le_min hτ.2 hc))
      have he : p.τhat δ = p.τR := min_eq_right (hRτ.le.trans hτ.2)
      rw [he]
      exact hanti.antitoneOn ⟨le_rfl, hR.2⟩ ⟨hRτ.le, hτ.2.trans_lt hδ.2⟩ hRτ.le
  -- a budget up to `B̂(N)` has a preimage in `(0, τ̂]` (intermediate value theorem)
  have hex : B ≤ p.maxBudget δ N P → ∃ τ ∈ Ioc 0 (p.τhat δ), p.budget τ N P = B := by
    intro hBle
    obtain ⟨τ, hτ, hτB⟩ := intermediate_value_Icc hh0.1.le
      (hcont.mono (Icc_subset_Ico_right hh1)) ⟨by simp only [hB0]; exact hB.le, hBle⟩
    refine ⟨τ, ⟨lt_of_le_of_ne hτ.1 ?_, hτ.2⟩, hτB⟩
    rintro rfl
    exact hB.ne' (by simpa [hB0] using hτB.symm)
  refine ⟨⟨fun ⟨τ, hτ, hτB⟩ ↦ hτB ▸ hle τ hτ, fun h ↦ ?_⟩, fun hBle ↦ ?_⟩
  · obtain ⟨τ, hτ, hτB⟩ := hex h
    exact ⟨τ, ⟨hτ.1.le, hτ.2.trans hhδ⟩, hτB⟩
  · obtain ⟨τ₁, hτ₁, hτ₁B⟩ := hex hBle
    have hleast : IsLeast {τ | τ ∈ Icc 0 δ ∧ p.budget τ N P = B} τ₁ := by
      refine ⟨⟨⟨hτ₁.1.le, hτ₁.2.trans hhδ⟩, hτ₁B⟩, fun τ ⟨hτ, hτB⟩ ↦ ?_⟩
      by_contra! hlt
      have h := hmono (hsub ⟨hτ.1, (hlt.trans_le hτ₁.2).le⟩) (hsub ⟨hτ₁.1.le, hτ₁.2⟩) hlt
      simp only [hτB, hτ₁B, lt_irrefl] at h
    have hO : p.τO δ N B P = τ₁ :=
      theUnique_eq ⟨τ₁, hleast, fun y hy ↦ hy.unique hleast⟩ hleast
    rw [hO]
    refine ⟨hleast, hτ₁, fun τ hτ hτB ↦ hmono.injOn (hsub ⟨hτ.1.le, hτ.2⟩)
      (hsub ⟨hτ₁.1.le, hτ₁.2⟩) (hτB.trans hτ₁B.symm), ?_, fun he ↦ ?_⟩
    · rw [← hR1]
      exact p.ετ_strictMonoOn.2.monotoneOn ⟨hτ₁.1.le, (hτ₁.2.trans hh0.2).trans hR.2.le⟩
        ⟨hR.1.le, hR.2.le⟩ (hτ₁.2.trans hh0.2)
    · have hRδ : p.τR ≤ δ := he ▸ hτ₁.2.trans hhδ
      refine ⟨?_, hRδ⟩
      have hh : p.τhat δ = p.τR := min_eq_right hRδ
      rw [maxBudget, hh, ← he, hτ₁B]

/-- **STEP-47** (auxiliary). If `0 < B ≤ B̂(N)` and `0 < N < P`, then
`τ^O(N,B) ∈ (0, τ̂]` and `B(τ^O(N,B), N) = B`. -/
theorem τO_spec {δ N B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) (hB : 0 < B)
    (hBle : B ≤ p.maxBudget δ N P) :
    p.τO δ N B P ∈ Ioc 0 (p.τhat δ) ∧ p.budget (p.τO δ N B P) N P = B :=
  have h := (p.lem_optimal_firms_step2_1 hδ hN hNP hB).2 hBle
  ⟨h.2.1, h.1.1.2⟩

/-- **STEP-02** (auxiliary; from STEP-47). For `B > 0`, `N` can finance `B` iff `0 < N < P` and
`B ≤ B̂(N)`. -/
theorem mem_financingFirms_iff {δ B P N : ℝ} (hδ : δ ∈ Ioo 0 1) (hB : 0 < B) :
    N ∈ p.financingFirms δ B P ↔ N ∈ Ioo 0 P ∧ B ≤ p.maxBudget δ N P :=
  ⟨fun ⟨hN, hNP, h⟩ ↦ ⟨⟨hN, hNP⟩, (p.lem_optimal_firms_step2_1 hδ hN hNP hB).1.1 h⟩,
    fun ⟨⟨hN, hNP⟩, h⟩ ↦ ⟨hN, hNP, (p.lem_optimal_firms_step2_1 hδ hN hNP hB).1.2 h⟩⟩

/-- **STEP-02** (auxiliary; proof of part 2). On `(0,P)`, `B̂(N) = exp(G(τ̂) + Φ(N)) > 0`;
hence `B̂` is continuous, strictly increasing on `(0,(1−ρ)P]`, strictly decreasing on
`[(1−ρ)P, P)`, and tends to zero at both ends. -/
theorem maxBudget_props {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    (∀ N ∈ Ioo 0 P, p.maxBudget δ N P =
      Real.exp (p.logBudgetTax (p.τhat δ) + p.logBudgetFirms N P)) ∧
    (∀ N ∈ Ioo 0 P, 0 < p.maxBudget δ N P) ∧
    ContinuousOn (fun N ↦ p.maxBudget δ N P) (Ioo 0 P) ∧
    StrictMonoOn (fun N ↦ p.maxBudget δ N P) (Ioc 0 ((1 - p.ρ) * P)) ∧
    StrictAntiOn (fun N ↦ p.maxBudget δ N P) (Ico ((1 - p.ρ) * P) P) ∧
    Tendsto (fun N ↦ p.maxBudget δ N P) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun N ↦ p.maxBudget δ N P) (𝓝[<] P) (𝓝 0) := by
  obtain ⟨hh0, -, hh1⟩ := p.τhat_mem hδ
  obtain ⟨hΦc, hΦm, hΦa, hΦ0, hΦP⟩ := p.logBudgetFirms_props hP
  have hmP : (1 - p.ρ) * P < P := by nlinarith [p.ρ_pos]
  have hm : 0 < (1 - p.ρ) * P := mul_pos (sub_pos.2 p.ρ_lt_one) hP
  have hexp : ∀ N ∈ Ioo 0 P, p.maxBudget δ N P =
      Real.exp (p.logBudgetTax (p.τhat δ) + p.logBudgetFirms N P) :=
    fun N hN ↦ p.budget_eq_exp ⟨hh0.1, hh1⟩ hN.1 hN.2
  refine ⟨hexp, fun N hN ↦ p.budget_pos ⟨hh0.1, hh1⟩ hN.1 hN.2,
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.add hΦc)).congr hexp,
    fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · simp only
    rw [hexp x ⟨hx.1, hx.2.trans_lt hmP⟩, hexp y ⟨hy.1, hy.2.trans_lt hmP⟩]
    exact Real.exp_lt_exp.2 (by linarith [hΦm hx hy hxy])
  · simp only
    rw [hexp x ⟨hm.trans_le hx.1, hx.2⟩, hexp y ⟨hm.trans_le hy.1, hy.2⟩]
    exact Real.exp_lt_exp.2 (by linarith [hΦa hx hy hxy])
  · refine (Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left _ (p.logBudgetTax (p.τhat δ)) hΦ0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hP] with N hN
    exact (hexp N hN).symm
  · refine (Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left _ (p.logBudgetTax (p.τhat δ)) hΦP)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hP] with N hN
    exact (hexp N hN).symm

/-- **STEP-02** (auxiliary; proof of parts 2–4). For a feasible `B`, the firm numbers that
finance `B` form `[N̲(B), N̄(B)]`, with `N̲(B) ∈ (0,(1−ρ)P]`, `N̄(B) ∈ [(1−ρ)P, P)` and
`B̂(N̲(B)) = B̂(N̄(B)) = B` (the intermediate value theorem, ML-03, on each side of the peak). -/
theorem financingFirms_spec {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) :
    p.financingFirms δ B P = Icc (p.minFirms δ B P) (p.maxFirms δ B P) ∧
    p.minFirms δ B P ∈ Ioc 0 ((1 - p.ρ) * P) ∧ p.maxBudget δ (p.minFirms δ B P) P = B ∧
    p.maxFirms δ B P ∈ Ico ((1 - p.ρ) * P) P ∧ p.maxBudget δ (p.maxFirms δ B P) P = B := by
  obtain ⟨-, hpos, hcont, hmono, hanti, hlim0, hlimP⟩ := p.maxBudget_props hδ hP
  have hmP : (1 - p.ρ) * P < P := by nlinarith [p.ρ_pos]
  have hm : 0 < (1 - p.ρ) * P := mul_pos (sub_pos.2 p.ρ_lt_one) hP
  have hBm : B ≤ p.maxBudget δ ((1 - p.ρ) * P) P := hB.2
  -- `N₁ ∈ (0, (1−ρ)P]` with `B̂(N₁) = B`
  obtain ⟨a, haB, ha⟩ := ((tendsto_order.1 hlim0).2 B hB.1).and (Ioo_mem_nhdsGT hm) |>.exists
  obtain ⟨N₁, hN₁, hN₁B⟩ := intermediate_value_Icc ha.2.le
    (hcont.mono (Icc_subset_Ioo ha.1 hmP)) ⟨haB.le, hBm⟩
  -- `N₂ ∈ [(1−ρ)P, P)` with `B̂(N₂) = B`
  obtain ⟨b, hbB, hb⟩ := ((tendsto_order.1 hlimP).2 B hB.1).and (Ioo_mem_nhdsLT hmP) |>.exists
  obtain ⟨N₂, hN₂, hN₂B⟩ := intermediate_value_Icc' hb.1.le
    (hcont.mono (Icc_subset_Ioo hm hb.2)) ⟨hbB.le, hBm⟩
  simp only at hN₁B hN₂B
  have hN₁0 : 0 < N₁ := ha.1.trans_le hN₁.1
  have hN₂P : N₂ < P := hN₂.2.trans_lt hb.2
  have hS : p.financingFirms δ B P = Icc N₁ N₂ := by
    ext N
    rw [p.mem_financingFirms_iff hδ hB.1]
    constructor
    · rintro ⟨hN, hBN⟩
      constructor
      · by_contra! hlt
        have h := hmono ⟨hN.1, hlt.le.trans hN₁.2⟩ ⟨hN₁0, hN₁.2⟩ hlt
        simp only [hN₁B] at h
        linarith
      · by_contra! hlt
        have h := hanti ⟨hN₂.1, hN₂P⟩ ⟨hN₂.1.trans hlt.le, hN.2⟩ hlt
        simp only [hN₂B] at h
        linarith
    · rintro ⟨h1, h2⟩
      have hN : N ∈ Ioo 0 P := ⟨hN₁0.trans_le h1, h2.trans_lt hN₂P⟩
      refine ⟨hN, ?_⟩
      rcases le_or_gt N ((1 - p.ρ) * P) with h | h
      · rw [← hN₁B]
        exact hmono.monotoneOn ⟨hN₁0, hN₁.2⟩ ⟨hN.1, h⟩ h1
      · rw [← hN₂B]
        exact hanti.antitoneOn ⟨h.le, hN.2⟩ ⟨hN₂.1, hN₂P⟩ h2
  have hN₁₂ : N₁ ≤ N₂ := hN₁.2.trans hN₂.1
  have hmin : p.minFirms δ B P = N₁ := by
    have h : IsLeast (p.financingFirms δ B P) N₁ := hS ▸ isLeast_Icc hN₁₂
    exact theUnique_eq ⟨N₁, h, fun y hy ↦ hy.unique h⟩ h
  have hmax : p.maxFirms δ B P = N₂ := by
    have h : IsGreatest (p.financingFirms δ B P) N₂ := hS ▸ isGreatest_Icc hN₁₂
    exact theUnique_eq ⟨N₂, h, fun y hy ↦ hy.unique h⟩ h
  rw [hmin, hmax]
  exact ⟨hS, ⟨hN₁0, hN₁.2⟩, hN₁B, ⟨hN₂.1, hN₂P⟩, hN₂B⟩

/-- **STEP-02**, part 2. `B̂` is continuous on `(0,P)`, strictly increasing on `(0, (1−ρ)P]`,
strictly decreasing on `[(1−ρ)P, P)`, and tends to zero as `N → 0` and as `N → P`. For `B > 0`
some firm number can finance `B` iff `B ≤ B^max`; for a feasible `B` these firm numbers form an
interval `[N̲(B), N̄(B)] ⊆ (0,P)` containing `(1−ρ)P`. -/
theorem lem_optimal_firms_step2_2 {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    ContinuousOn (fun N ↦ p.maxBudget δ N P) (Ioo 0 P) ∧
    StrictMonoOn (fun N ↦ p.maxBudget δ N P) (Ioc 0 ((1 - p.ρ) * P)) ∧
    StrictAntiOn (fun N ↦ p.maxBudget δ N P) (Ico ((1 - p.ρ) * P) P) ∧
    Tendsto (fun N ↦ p.maxBudget δ N P) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun N ↦ p.maxBudget δ N P) (𝓝[<] P) (𝓝 0) ∧
    (∀ B, 0 < B → ((p.financingFirms δ B P).Nonempty ↔ B ≤ p.maxFeasibleBudget δ P)) ∧
    ∀ B ∈ Ioc 0 (p.maxFeasibleBudget δ P),
      p.financingFirms δ B P = Icc (p.minFirms δ B P) (p.maxFirms δ B P) ∧
      Icc (p.minFirms δ B P) (p.maxFirms δ B P) ⊆ Ioo 0 P ∧
      (1 - p.ρ) * P ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P) := by
  obtain ⟨-, -, hcont, hmono, hanti, hlim0, hlimP⟩ := p.maxBudget_props hδ hP
  have hmP : (1 - p.ρ) * P < P := by nlinarith [p.ρ_pos]
  have hm : 0 < (1 - p.ρ) * P := mul_pos (sub_pos.2 p.ρ_lt_one) hP
  refine ⟨hcont, hmono, hanti, hlim0, hlimP, fun B hB ↦ ⟨fun ⟨N, hN⟩ ↦ ?_, fun h ↦ ?_⟩,
    fun B hB ↦ ?_⟩
  · -- `B̂` peaks at `(1−ρ)P`
    obtain ⟨hN', hBN⟩ := (p.mem_financingFirms_iff hδ hB).1 hN
    refine hBN.trans ?_
    rcases le_or_gt N ((1 - p.ρ) * P) with h | h
    · exact hmono.monotoneOn ⟨hN'.1, h⟩ ⟨hm, le_rfl⟩ h
    · exact hanti.antitoneOn ⟨le_rfl, hmP⟩ ⟨h.le, hN'.2⟩ h.le
  · exact ⟨_, (p.mem_financingFirms_iff hδ hB).2 ⟨⟨hm, hmP⟩, h⟩⟩
  · obtain ⟨hS, h1, -, h2, -⟩ := p.financingFirms_spec hδ hP hB
    exact ⟨hS, Icc_subset_Ioo h1.1 h2.2, h1.2, h2.1⟩

/-- **STEP-02**, part 3. `N̲` is continuous and strictly increasing on `(0, B^max]`, and
`N̲(B) → 0` as `B → 0`. -/
theorem lem_optimal_firms_step2_3 {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    ContinuousOn (fun B ↦ p.minFirms δ B P) (Ioc 0 (p.maxFeasibleBudget δ P)) ∧
      StrictMonoOn (fun B ↦ p.minFirms δ B P) (Ioc 0 (p.maxFeasibleBudget δ P)) ∧
      Tendsto (fun B ↦ p.minFirms δ B P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨-, hpos, -, hmono, -⟩ := p.maxBudget_props hδ hP
  have hmP : (1 - p.ρ) * P < P := by nlinarith [p.ρ_pos]
  have hm : 0 < (1 - p.ρ) * P := mul_pos (sub_pos.2 p.ρ_lt_one) hP
  have hBmax : 0 < p.maxFeasibleBudget δ P := hpos _ ⟨hm, hmP⟩
  have hspec := fun B (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) ↦ p.financingFirms_spec hδ hP hB
  refine ⟨fun B hB ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
  · -- `N̲` is the inverse of the strictly increasing `B̂` on `(0, (1−ρ)P]`
    refine tendsto_of_strictMonoOn_comp ordConnected_Ioc hmono (hspec B hB).2.1
      (eventually_nhdsWithin_of_forall fun B' hB' ↦ (hspec B' hB').2.1) ?_
    rw [(hspec B hB).2.2.1]
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with B' hB'
    exact (hspec B' hB').2.2.1.symm
  · by_contra! hle
    have h := hmono.monotoneOn (hspec y hy).2.1 (hspec x hx).2.1 hle
    simp only [(hspec x hx).2.2.1, (hspec y hy).2.2.1] at h
    linarith
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hBmax] with B hB
      exact ha.trans (hspec B ⟨hB.1, hB.2.le⟩).2.1.1
    · have hc : min a ((1 - p.ρ) * P) ∈ Ioc 0 ((1 - p.ρ) * P) :=
        ⟨lt_min ha hm, min_le_right _ _⟩
      have hcpos := hpos _ ⟨hc.1, hc.2.trans_lt hmP⟩
      filter_upwards [Ioo_mem_nhdsGT (lt_min hcpos hBmax)] with B hB
      have h := hspec B ⟨hB.1, hB.2.le.trans (min_le_right _ _)⟩
      have hlt : p.minFirms δ B P < min a ((1 - p.ρ) * P) := by
        refine (hmono.lt_iff_lt h.2.1 hc).1 ?_
        simp only [h.2.2.1]
        exact hB.2.trans_le (min_le_left _ _)
      exact hlt.trans_le (min_le_left _ _)

/-- **STEP-02**, part 4. For a feasible `B`, `τ^O(N,B)` is continuous in `N` on `[N̲(B), N̄(B)]`
and strictly decreasing in `N` on `[N̲(B), min{N̄(B), (1−ρ)P}]`. For `0 < N < P`, `τ^O(N,B)` is
strictly increasing in `B` on `(0, B̂(N)]` and tends to zero as `B → 0`. -/
theorem lem_optimal_firms_step2_4 {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    (∀ B ∈ Ioc 0 (p.maxFeasibleBudget δ P),
      ContinuousOn (fun N ↦ p.τO δ N B P) (Icc (p.minFirms δ B P) (p.maxFirms δ B P)) ∧
      StrictAntiOn (fun N ↦ p.τO δ N B P)
        (Icc (p.minFirms δ B P) (min (p.maxFirms δ B P) ((1 - p.ρ) * P)))) ∧
    ∀ N ∈ Ioo 0 P,
      StrictMonoOn (fun B ↦ p.τO δ N B P) (Ioc 0 (p.maxBudget δ N P)) ∧
      Tendsto (fun B ↦ p.τO δ N B P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hh0, -, hh1⟩ := p.τhat_mem hδ
  obtain ⟨-, hpos, -⟩ := p.maxBudget_props hδ hP
  obtain ⟨hΦc, hΦm, -⟩ := p.logBudgetFirms_props hP
  have hR := p.τR_spec.1
  have hGm := p.logBudgetTax_strictMonoOn
  have hsubR : Ioc 0 (p.τhat δ) ⊆ Ioc 0 p.τR := Ioc_subset_Ioc_right hh0.2
  -- for a firm number that can finance `B`: `G(τ^O(N,B)) = ln B − Φ(N)`
  have hG : ∀ B, 0 < B → ∀ N ∈ p.financingFirms δ B P, p.τO δ N B P ∈ Ioc 0 p.τR ∧
      p.logBudgetTax (p.τO δ N B P) = Real.log B - p.logBudgetFirms N P := by
    intro B hB N hN
    obtain ⟨hN', hBN⟩ := (p.mem_financingFirms_iff hδ hB).1 hN
    obtain ⟨hO, hOB⟩ := p.τO_spec hδ hN'.1 hN'.2 hB hBN
    refine ⟨hsubR hO, ?_⟩
    have h := p.log_budget_sep ⟨hO.1, hO.2.trans_lt hh1⟩ hN'.1 hN'.2
    rw [hOB] at h
    linarith
  refine ⟨fun B hB ↦ ⟨fun N₀ hN₀ ↦ ?_, fun x hx y hy hxy ↦ ?_⟩, fun N hN ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hS, -⟩ := p.financingFirms_spec hδ hP hB
    rw [← hS] at hN₀ ⊢
    have hN₀' := ((p.mem_financingFirms_iff hδ hB.1).1 hN₀).1
    refine tendsto_of_strictMonoOn_comp ordConnected_Ioc hGm (hG B hB.1 N₀ hN₀).1
      (eventually_nhdsWithin_of_forall fun N hN ↦ (hG B hB.1 N hN).1) ?_
    rw [(hG B hB.1 N₀ hN₀).2]
    have hc : Tendsto (fun N ↦ Real.log B - p.logBudgetFirms N P) (𝓝 N₀)
        (𝓝 (Real.log B - p.logBudgetFirms N₀ P)) :=
      tendsto_const_nhds.sub ((hΦc.continuousAt (Ioo_mem_nhds hN₀'.1 hN₀'.2)).tendsto)
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with N hN
    exact (hG B hB.1 N hN).2.symm
  · obtain ⟨hS, h1, -, h2, -⟩ := p.financingFirms_spec hδ hP hB
    have hsub : Icc (p.minFirms δ B P) (min (p.maxFirms δ B P) ((1 - p.ρ) * P)) ⊆
        p.financingFirms δ B P := hS ▸ Icc_subset_Icc_right (min_le_left _ _)
    have hx0 : 0 < x := h1.1.trans_le hx.1
    have hΦ := hΦm ⟨hx0, hx.2.trans (min_le_right _ _)⟩
      ⟨hx0.trans hxy, hy.2.trans (min_le_right _ _)⟩ hxy
    obtain ⟨hxR, hxG⟩ := hG B hB.1 x (hsub hx)
    obtain ⟨hyR, hyG⟩ := hG B hB.1 y (hsub hy)
    refine (hGm.lt_iff_lt hyR hxR).1 ?_
    simp only at hΦ
    rw [hxG, hyG]
    linarith
  · obtain ⟨-, -, hmono, -⟩ := p.lem_optimal_firms_step1_4 hN.1 hN.2
    intro x hx y hy hxy
    obtain ⟨hxO, hxB⟩ := p.τO_spec hδ hN.1 hN.2 hx.1 hx.2
    obtain ⟨hyO, hyB⟩ := p.τO_spec hδ hN.1 hN.2 hy.1 hy.2
    refine (hmono.lt_iff_lt ⟨hxO.1.le, hxO.2.trans hh0.2⟩ ⟨hyO.1.le, hyO.2.trans hh0.2⟩).1 ?_
    simp only [hxB, hyB]
    exact hxy
  · obtain ⟨-, -, hmono, -⟩ := p.lem_optimal_firms_step1_4 hN.1 hN.2
    have hBN := hpos N hN
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hBN] with B hB
      exact ha.trans (p.τO_spec hδ hN.1 hN.2 hB.1 hB.2.le).1.1
    · -- below the budget raised at `c = min{a, τ̂}`, the tax is below `c`
      have hc : min a (p.τhat δ) ∈ Ioc 0 (p.τhat δ) := ⟨lt_min ha hh0.1, min_le_right _ _⟩
      have hcpos := p.budget_pos ⟨hc.1, hc.2.trans_lt hh1⟩ hN.1 hN.2
      filter_upwards [Ioo_mem_nhdsGT (lt_min hcpos hBN)] with B hB
      obtain ⟨hO, hOB⟩ := p.τO_spec hδ hN.1 hN.2 hB.1 (hB.2.le.trans (min_le_right _ _))
      have hlt : p.τO δ N B P < min a (p.τhat δ) := by
        refine (hmono.lt_iff_lt ⟨hO.1.le, hO.2.trans hh0.2⟩
          ⟨hc.1.le, hc.2.trans hh0.2⟩).1 ?_
        simp only [hOB]
        exact hB.2.trans_le (min_le_left _ _)
      exact hlt.trans_le (min_le_left _ _)

/-- **STEP-03** (proof of Lemma B.2, `lem:optimal_firms`, step 4). The numerator of (B.14)
(`eq:pf_foc`), `g(N) = ε_τ(τ^O(N,B)) − ε_N(N/P)`. -/
noncomputable def costGap (δ N B P : ℝ) : ℝ := p.ετ (p.τO δ N B P) - p.εN (N / P)

/-- **DEF-15** (Section 3.2, `subsec:olig`). `N` maximises the elite's income `I^O(·,B)` over
the firm numbers that can finance `B`. -/
def IsEliteOptimal (δ B P N : ℝ) : Prop :=
  N ∈ p.financingFirms δ B P ∧ IsMaxOn (fun M ↦ p.oligIncome δ M B P) (p.financingFirms δ B P) N

/-- **DEF-15**. The elite-optimal firm number `N^O(B)`, the unique maximiser of `I^O(·,B)`
(STEP-03). -/
noncomputable def optimalFirms (δ B P : ℝ) : ℝ := theUnique (p.IsEliteOptimal δ B P)

/-- **STEP-03** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:crossing`), for part 1. For a
feasible `B` and `N` strictly between `N̲(B)` and `N̄(B)`, `B < B̂(N)`: `B̂` rises up to `(1−ρ)P`
and falls after it, and `B̂(N̲(B)) = B̂(N̄(B)) = B` (STEP-02). -/
theorem lt_maxBudget_of_mem_Ioo {δ B P N : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P))
    (hN : N ∈ Ioo (p.minFirms δ B P) (p.maxFirms δ B P)) : B < p.maxBudget δ N P := by
  obtain ⟨-, -, -, hmono, hanti, -⟩ := p.maxBudget_props hδ hP
  obtain ⟨-, h1, h1B, h2, h2B⟩ := p.financingFirms_spec hδ hP hB
  rcases le_or_gt N ((1 - p.ρ) * P) with h | h
  · simpa only [h1B] using hmono ⟨h1.1, h1.2⟩ ⟨h1.1.trans hN.1, h⟩ hN.1
  · simpa only [h2B] using hanti ⟨h.le, hN.2.trans h2.2⟩ ⟨h2.1, h2.2⟩ hN.2

/-- **STEP-03** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:crossing`), for part 1. If
`0 < N < P` and `0 < B < B̂(N)`, then `τ^O(N,B) < τ^R`, hence `ε_τ(τ^O(N,B)) < 1` (STEP-47;
STEP-01). -/
theorem τO_lt_τR {δ N B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) (hB : 0 < B)
    (hBlt : B < p.maxBudget δ N P) : p.τO δ N B P < p.τR ∧ p.ετ (p.τO δ N B P) < 1 := by
  obtain ⟨-, hO, -, -, hR⟩ := (p.lem_optimal_firms_step2_1 hδ hN hNP hB).2 hBlt.le
  obtain ⟨hR0, hR1⟩ := p.τR_spec
  have hlt : p.τO δ N B P < p.τR :=
    lt_of_le_of_ne (hO.2.trans (p.τhat_mem hδ).1.2) fun h ↦ hBlt.ne (hR h).1
  refine ⟨hlt, ?_⟩
  rw [← hR1]
  exact p.ετ_strictMonoOn.2 ⟨hO.1.le, (hlt.trans hR0.2).le⟩ ⟨hR0.1.le, hR0.2.le⟩ hlt

/-- **STEP-03** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:feasible`), for part 4. For
`B > 0` and a firm number `N` that can finance `B`: `τ^O(N,B) ∈ (0, τ^R]`, `τ^O(N,B) < 1`,
`B(τ^O(N,B), N) = B`, and `G(τ^O(N,B)) = ln B − Φ(N)`. -/
theorem τO_financing {δ B P N : ℝ} (hδ : δ ∈ Ioo 0 1) (hB : 0 < B)
    (hN : N ∈ p.financingFirms δ B P) :
    p.τO δ N B P ∈ Ioc 0 p.τR ∧ p.τO δ N B P < 1 ∧ p.budget (p.τO δ N B P) N P = B ∧
      p.logBudgetTax (p.τO δ N B P) = Real.log B - p.logBudgetFirms N P := by
  obtain ⟨hh0, -, hh1⟩ := p.τhat_mem hδ
  obtain ⟨hN', hBN⟩ := (p.mem_financingFirms_iff hδ hB).1 hN
  obtain ⟨hO, hOB⟩ := p.τO_spec hδ hN'.1 hN'.2 hB hBN
  have h := p.log_budget_sep ⟨hO.1, hO.2.trans_lt hh1⟩ hN'.1 hN'.2
  rw [hOB] at h
  exact ⟨⟨hO.1, hO.2.trans hh0.2⟩, hO.2.trans_lt hh1, hOB, by linarith⟩

/-- **STEP-03** (auxiliary). For `B > 0` and a firm number `N` that can finance `B`:
`I^O(N,B) > 0` and `ln I^O(N,B) = ln B − ln(τ^O/(1−τ^O)) − ln N + ln(1−η)`, from
`B(τ^O(N,B), N) = B` and RES-05. -/
theorem log_oligIncome_eq {δ B P N : ℝ} (hδ : δ ∈ Ioo 0 1) (hB : 0 < B)
    (hN : N ∈ p.financingFirms δ B P) :
    0 < p.oligIncome δ N B P ∧ Real.log (p.oligIncome δ N B P) = Real.log B -
      Real.log (p.τO δ N B P / (1 - p.τO δ N B P)) - Real.log N + Real.log (1 - p.η) := by
  obtain ⟨hO, hO1, hOB, -⟩ := p.τO_financing hδ hB hN
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have h := p.log_budget_eq ⟨hO.1, hO1⟩ hN.1 hN.2.1
  rw [hOB, Real.log_div hN.1.ne' hη1.ne'] at h
  refine ⟨p.barrierProfit_pos ⟨hO.1.le, hO1⟩ hN.1 hN.2.1, ?_⟩
  rw [oligIncome]
  linarith

/-- **STEP-03** (auxiliary). For a feasible `B`, `ln I^O(·,B)` is continuous on
`[N̲(B), N̄(B)]`, as `τ^O(·,B)` is (STEP-02, part 4). -/
theorem continuousOn_log_oligIncome {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) :
    ContinuousOn (fun N ↦ Real.log (p.oligIncome δ N B P))
      (Icc (p.minFirms δ B P) (p.maxFirms δ B P)) := by
  obtain ⟨hS, -⟩ := p.financingFirms_spec hδ hP hB
  have hmem : ∀ M ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P), M ∈ p.financingFirms δ B P :=
    fun M hM ↦ by rw [hS]; exact hM
  have hτc := ((p.lem_optimal_firms_step2_4 hδ hP).1 B hB).1
  have hO := fun M hM ↦ p.τO_financing hδ hB.1 (hmem M hM)
  have h : ContinuousOn (fun N ↦ Real.log B - Real.log (p.τO δ N B P / (1 - p.τO δ N B P)) -
      Real.log N + Real.log (1 - p.η)) (Icc (p.minFirms δ B P) (p.maxFirms δ B P)) := by
    refine ((continuousOn_const.sub ((hτc.div (continuousOn_const.sub hτc) fun M hM ↦ ?_).log
      fun M hM ↦ ?_)).sub (continuousOn_id.log fun M hM ↦ ?_)).add continuousOn_const
    · exact (sub_pos.2 (hO M hM).2.1).ne'
    · exact (div_pos (hO M hM).1.1 (sub_pos.2 (hO M hM).2.1)).ne'
    · exact (hmem M hM).1.ne'
  exact h.congr fun M hM ↦ (p.log_oligIncome_eq hδ hB.1 (hmem M hM)).2

/-- **STEP-03** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:crossing`), for part 1. For a
feasible `B` and `N ∈ (N̲(B), N̄(B))`, `τ^O(·,B)` is differentiable in `u = ln N`, with
`dτ^O/du = −(1 − ε_N)/G'(τ^O)` and `G'(τ) = (1 − ε_τ(τ))/(τ(1−τ)) > 0` at `τ^O < τ^R`. Near
`ln N`, `τ^O(e^u, B) = G⁻¹(ln B − Φ(e^u))`, where `G⁻¹(y) = τ^O(N, e^(y + Φ(N)))` is a local
inverse of `G` (ML-09). -/
theorem hasDerivAt_τO_firms {δ B P N : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P))
    (hN : N ∈ Ioo (p.minFirms δ B P) (p.maxFirms δ B P)) :
    HasDerivAt (fun u ↦ p.τO δ (Real.exp u) B P)
      (((1 - p.ετ (p.τO δ N B P)) / (p.τO δ N B P * (1 - p.τO δ N B P)))⁻¹ *
        -(1 - p.εN (N / P))) (Real.log N) := by
  obtain ⟨hS, h1, -, h2, -⟩ := p.financingFirms_spec hδ hP hB
  have hmem : ∀ M ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P), M ∈ p.financingFirms δ B P :=
    fun M hM ↦ by rw [hS]; exact hM
  have hN0 : 0 < N := h1.1.trans hN.1
  have hNP : N < P := hN.2.trans h2.2
  have hBlt := p.lt_maxBudget_of_mem_Ioo hδ hP hB hN
  obtain ⟨-, hε⟩ := p.τO_lt_τR hδ hN0 hNP hB.1 hBlt
  obtain ⟨hO, hO1, -⟩ := p.τO_financing hδ hB.1 (hmem N ⟨hN.1.le, hN.2.le⟩)
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = p.τO δ N B P := ⟨_, rfl⟩
  rw [← ht₀] at hε hO hO1 ⊢
  -- `G'(t₀) = (1 − ε_τ(t₀))/(t₀(1−t₀)) ≠ 0`, from `G(t) = ln B(t,N) − Φ(N)`
  have hG : HasDerivAt p.logBudgetTax ((1 - p.ετ t₀) / (t₀ * (1 - t₀))) t₀ := by
    refine ((p.hasDerivAt_log_barrierProfit_tax ⟨hO.1, hO1⟩ hN0 hNP).2.sub_const
      (p.logBudgetFirms N P)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hO.1 hO1] with t ht
    rw [p.log_budget_sep ht hN0 hNP]
    ring
  have hG0 : (1 - p.ετ t₀) / (t₀ * (1 - t₀)) ≠ 0 :=
    (div_pos (sub_pos.2 hε) (mul_pos hO.1 (sub_pos.2 hO1))).ne'
  -- the local inverse `G⁻¹(y) = τ^O(N, e^(y + Φ(N)))` near `y₀ = ln B − Φ(N)`
  obtain ⟨Ginv, hGinv⟩ : ∃ f : ℝ → ℝ,
      f = fun y ↦ p.τO δ N (Real.exp (y + p.logBudgetFirms N P)) P := ⟨_, rfl⟩
  have hy₀ : Ginv (Real.log B - p.logBudgetFirms N P) = t₀ := by
    simp only [hGinv, ht₀, sub_add_cancel, Real.exp_log hB.1]
  have hev : ∀ᶠ y in 𝓝 (Real.log B - p.logBudgetFirms N P),
      Ginv y ∈ Ioc 0 p.τR ∧ p.logBudgetTax (Ginv y) = y := by
    have hc : Tendsto (fun y ↦ Real.exp (y + p.logBudgetFirms N P))
        (𝓝 (Real.log B - p.logBudgetFirms N P)) (𝓝 B) := by
      have h : Continuous fun y ↦ Real.exp (y + p.logBudgetFirms N P) :=
        Real.continuous_exp.comp (continuous_id.add continuous_const)
      simpa only [sub_add_cancel, Real.exp_log hB.1] using
        h.tendsto (Real.log B - p.logBudgetFirms N P)
    filter_upwards [hc.eventually (Iio_mem_nhds hBlt)] with y hy
    have hb := Real.exp_pos (y + p.logBudgetFirms N P)
    obtain ⟨hOy, -, -, hGy⟩ := p.τO_financing hδ hb
      ((p.mem_financingFirms_iff hδ hb).2 ⟨⟨hN0, hNP⟩, le_of_lt hy⟩)
    rw [Real.log_exp] at hGy
    simp only [hGinv]
    exact ⟨hOy, by linarith⟩
  have hcont : ContinuousAt Ginv (Real.log B - p.logBudgetFirms N P) := by
    have hlim : Tendsto (fun y ↦ p.logBudgetTax (Ginv y))
        (𝓝 (Real.log B - p.logBudgetFirms N P))
        (𝓝 (p.logBudgetTax (Ginv (Real.log B - p.logBudgetFirms N P)))) := by
      rw [hev.self_of_nhds.2]
      exact tendsto_id.congr' (hev.mono fun y hy ↦ hy.2.symm)
    exact tendsto_of_strictMonoOn_comp ordConnected_Ioc p.logBudgetTax_strictMonoOn
      hev.self_of_nhds.1 (hev.mono fun y hy ↦ hy.1) hlim
  have hinv : HasDerivAt Ginv ((1 - p.ετ t₀) / (t₀ * (1 - t₀)))⁻¹
      (Real.log B - p.logBudgetFirms N P) :=
    HasDerivAt.of_local_left_inverse hcont (by rw [hy₀]; exact hG) hG0 (hev.mono fun y hy ↦ hy.2)
  -- `H(u) = ln B − Φ(e^u)` has the derivative `−(1 − ε_N)` at `ln N`
  have hH : HasDerivAt (fun u ↦ Real.log B - p.logBudgetFirms (Real.exp u) P)
      (-(1 - p.εN (N / P))) (Real.log N) := by
    refine ((((p.hasDerivAt_log_barrierProfit_firms ⟨hO.1.le, hO1⟩ hN0 hNP).2 hO.1).sub_const
      (p.logBudgetTax t₀)).const_sub (Real.log B)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (Real.log_lt_log hN0 hNP)] with u hu
    have hu' : Real.exp u < P := by rw [← Real.exp_log hP]; exact Real.exp_lt_exp.2 hu
    rw [p.log_budget_sep ⟨hO.1, hO1⟩ (Real.exp_pos u) hu']
    ring
  have hHt : Tendsto (fun u ↦ Real.log B - p.logBudgetFirms (Real.exp u) P) (𝓝 (Real.log N))
      (𝓝 (Real.log B - p.logBudgetFirms N P)) := by
    simpa only [Real.exp_log hN0] using hH.continuousAt.tendsto
  -- `τ^O(e^u, B) = G⁻¹(H(u))` near `ln N`: both solve `G(τ) = H(u)` in `(0, τ^R]`
  have hevN : ∀ᶠ u in 𝓝 (Real.log N),
      Real.exp u ∈ Ioo (p.minFirms δ B P) (p.maxFirms δ B P) := by
    have h := Real.continuous_exp.continuousAt.tendsto (x := Real.log N)
    rw [Real.exp_log hN0] at h
    exact h.eventually (Ioo_mem_nhds hN.1 hN.2)
  have heq : (fun u ↦ p.τO δ (Real.exp u) B P) =ᶠ[𝓝 (Real.log N)]
      Ginv ∘ fun u ↦ Real.log B - p.logBudgetFirms (Real.exp u) P := by
    filter_upwards [hevN, hHt.eventually hev] with u hu hGu
    obtain ⟨hOu, -, -, hGOu⟩ := p.τO_financing hδ hB.1 (hmem _ ⟨hu.1.le, hu.2.le⟩)
    exact p.logBudgetTax_strictMonoOn.injOn hOu hGu.1 (hGOu.trans hGu.2.symm)
  exact (hinv.comp_of_eq (Real.log N) hH (by simp only [Real.exp_log hN0])).congr_of_eventuallyEq
    heq

/-- **STEP-03**, part 1. For a feasible `B` and `N ∈ (N̲(B), N̄(B))`: `τ^O < τ^R`, and
`d ln I^O(N,B)/d ln N = (ε_τ(τ^O(N)) − ε_N(N))/(1 − ε_τ(τ^O(N)))`, equation (B.14), `eq:pf_foc`.
AUD-03: the derivative is claimed in the open interval only. -/
theorem lem_optimal_firms_step3_1 {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) :
    ∀ N ∈ Ioo (p.minFirms δ B P) (p.maxFirms δ B P), p.τO δ N B P < p.τR ∧
      HasDerivAt (fun u ↦ Real.log (p.oligIncome δ (Real.exp u) B P))
        (p.costGap δ N B P / (1 - p.ετ (p.τO δ N B P))) (Real.log N) := by
  intro N hN
  obtain ⟨hS, h1, -, h2, -⟩ := p.financingFirms_spec hδ hP hB
  have hmem : ∀ M ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P), M ∈ p.financingFirms δ B P :=
    fun M hM ↦ by rw [hS]; exact hM
  have hN0 : 0 < N := h1.1.trans hN.1
  have hNP : N < P := hN.2.trans h2.2
  obtain ⟨hR, hε⟩ := p.τO_lt_τR hδ hN0 hNP hB.1 (p.lt_maxBudget_of_mem_Ioo hδ hP hB hN)
  have hT := p.hasDerivAt_τO_firms hδ hP hB hN
  obtain ⟨hO, hO1, -⟩ := p.τO_financing hδ hB.1 (hmem N ⟨hN.1.le, hN.2.le⟩)
  refine ⟨hR, ?_⟩
  have hevN : ∀ᶠ u in 𝓝 (Real.log N),
      Real.exp u ∈ Ioo (p.minFirms δ B P) (p.maxFirms δ B P) := by
    have h := Real.continuous_exp.continuousAt.tendsto (x := Real.log N)
    rw [Real.exp_log hN0] at h
    exact h.eventually (Ioo_mem_nhds hN.1 hN.2)
  rw [costGap]
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = p.τO δ N B P := ⟨_, rfl⟩
  rw [← ht₀] at hε hO hO1 hT ⊢
  -- `L(t) = ln(t/(1−t))` has the derivative `1/(t(1−t))`
  have h0 := hO.1.ne'
  have h10 := (sub_pos.2 hO1).ne'
  have hL : HasDerivAt (fun t ↦ Real.log (t / (1 - t))) (1 / (t₀ * (1 - t₀))) t₀ := by
    refine (((hasDerivAt_id t₀).div ((hasDerivAt_id t₀).const_sub 1) h10).log
      (div_pos hO.1 (sub_pos.2 hO1)).ne').congr_deriv ?_
    simp only [Pi.div_apply, id]
    field_simp
    ring
  -- `ln I^O(e^u, B) = ln B − L(τ^O(e^u, B)) − u + ln(1−η)` near `ln N`
  have hF := (((hL.comp_of_eq (Real.log N) hT (by simp only [Real.exp_log hN0, ht₀])).const_sub
    (Real.log B)).sub (hasDerivAt_id (Real.log N))).add_const (Real.log (1 - p.η))
  refine (hF.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hevN] with u hu
    rw [(p.log_oligIncome_eq hδ hB.1 (hmem _ ⟨hu.1.le, hu.2.le⟩)).2, Real.log_exp]
    rfl
  · have := (sub_pos.2 hε).ne'
    field_simp
    ring

/-- **STEP-03**, part 2. For a feasible `B`, `g` is continuous on `[N̲(B), N̄(B)]`, strictly
decreasing on `[N̲(B), min{N̄(B), (1−ρ)P}]`, negative on `((1−ρ)P, N̄(B)]`, and negative at
`(1−ρ)P` if this is not `N̲(B)`. -/
theorem lem_optimal_firms_step3_2 {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) :
    ContinuousOn (fun N ↦ p.costGap δ N B P) (Icc (p.minFirms δ B P) (p.maxFirms δ B P)) ∧
    StrictAntiOn (fun N ↦ p.costGap δ N B P)
      (Icc (p.minFirms δ B P) (min (p.maxFirms δ B P) ((1 - p.ρ) * P))) ∧
    (∀ N ∈ Ioc ((1 - p.ρ) * P) (p.maxFirms δ B P), p.costGap δ N B P < 0) ∧
    ((1 - p.ρ) * P ≠ p.minFirms δ B P → p.costGap δ ((1 - p.ρ) * P) B P < 0) := by
  obtain ⟨hS, h1, h1B, h2, -⟩ := p.financingFirms_spec hδ hP hB
  obtain ⟨hτc, hτa⟩ := (p.lem_optimal_firms_step2_4 hδ hP).1 B hB
  obtain ⟨hεN, -, -, hεN1⟩ := p.lem_optimal_firms_step1_1
  obtain ⟨hετc, hετm⟩ := p.ετ_strictMonoOn
  have hmem : ∀ M ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P), M ∈ p.financingFirms δ B P :=
    fun M hM ↦ by rw [hS]; exact hM
  have hOI : ∀ M ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P), p.τO δ M B P ∈ Icc 0 1 :=
    fun M hM ↦ have h := p.τO_financing hδ hB.1 (hmem M hM); ⟨h.1.1.le, h.2.1.le⟩
  have hν : ∀ M ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P), M / P ∈ Ioo 0 1 :=
    fun M hM ↦ ⟨div_pos (hmem M hM).1 hP, (div_lt_one hP).2 (hmem M hM).2.1⟩
  have hm : 0 < (1 - p.ρ) * P := mul_pos (sub_pos.2 p.ρ_lt_one) hP
  have hmP : (1 - p.ρ) * P / P = 1 - p.ρ := mul_div_cancel_right₀ _ hP.ne'
  have hρI : 1 - p.ρ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 p.ρ_lt_one, by linarith [p.ρ_pos]⟩
  -- `ε_τ(τ^O) ≤ 1` on the feasible interval (STEP-47)
  have hεle : ∀ M ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P), p.ετ (p.τO δ M B P) ≤ 1 := by
    intro M hM
    obtain ⟨hM', hBM⟩ := (p.mem_financingFirms_iff hδ hB.1).1 (hmem M hM)
    exact ((p.lem_optimal_firms_step2_1 hδ hM'.1 hM'.2 hB.1).2 hBM).2.2.2.1
  refine ⟨?_, fun x hx y hy hxy ↦ ?_, fun N hN ↦ ?_, fun hne ↦ ?_⟩
  · have hc1 : ContinuousOn (fun N ↦ p.ετ (p.τO δ N B P))
        (Icc (p.minFirms δ B P) (p.maxFirms δ B P)) := hετc.comp hτc fun M hM ↦ hOI M hM
    have hc2 : ContinuousOn (fun N ↦ p.εN (N / P))
        (Icc (p.minFirms δ B P) (p.maxFirms δ B P)) := by
      simp only [εN]
      exact continuousOn_const.div (continuousOn_const.sub (continuousOn_id.div_const P))
        fun M hM ↦ (sub_pos.2 (hν M hM).2).ne'
    exact hc1.sub hc2
  · -- `ε_τ(τ^O)` falls (STEP-02, part 4; STEP-01) and `ε_N` rises (STEP-01, part 1)
    have hsub : Icc (p.minFirms δ B P) (min (p.maxFirms δ B P) ((1 - p.ρ) * P)) ⊆
        Icc (p.minFirms δ B P) (p.maxFirms δ B P) := Icc_subset_Icc_right (min_le_left _ _)
    have h3 := hετm (hOI y (hsub hy)) (hOI x (hsub hx)) (hτa hx hy hxy)
    have h4 := hεN (hν x (hsub hx)) (hν y (hsub hy)) ((div_lt_div_iff_of_pos_right hP).2 hxy)
    simp only [costGap]
    linarith
  · -- beyond `(1−ρ)P`, `ε_N > 1 ≥ ε_τ(τ^O)`
    have hN' : N ∈ Icc (p.minFirms δ B P) (p.maxFirms δ B P) := ⟨h1.2.trans hN.1.le, hN.2⟩
    have h := hεN hρI (hν N hN') (by rw [lt_div_iff₀ hP]; exact hN.1)
    rw [hεN1] at h
    rw [costGap]
    linarith [hεle N hN']
  · -- at `(1−ρ)P > N̲(B)`, `B < B̂((1−ρ)P)`, so `ε_τ(τ^O) < 1 = ε_N`
    have hlt : p.minFirms δ B P < (1 - p.ρ) * P := lt_of_le_of_ne h1.2 (Ne.symm hne)
    obtain ⟨-, -, -, hmono, -⟩ := p.maxBudget_props hδ hP
    have hBlt : B < p.maxBudget δ ((1 - p.ρ) * P) P := by
      simpa only [h1B] using hmono ⟨h1.1, h1.2⟩ ⟨hm, le_rfl⟩ hlt
    obtain ⟨-, hε⟩ := p.τO_lt_τR hδ hm (by nlinarith [p.ρ_pos]) hB.1 hBlt
    rw [costGap, hmP, hεN1]
    linarith

/-- **STEP-03** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:crossing`), for part 3. For a
feasible `B` and `N̲(B) ≤ x ≤ y ≤ N̄(B)`: if `g > 0` on `(x,y)`, then `I^O(·,B)` is strictly
increasing on `[x,y]`; if `g < 0` on `(x,y)`, strictly decreasing. The derivative (B.14)
(`eq:pf_foc`) of part 1 is used on the open interval only, where its denominator is positive, and
continuity carries the monotonicity to the ends (ML-02; AUD-03). -/
theorem oligIncome_monotone_of_costGap {δ B P x y : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) (hx : p.minFirms δ B P ≤ x) (hxy : x ≤ y)
    (hy : y ≤ p.maxFirms δ B P) :
    ((∀ N ∈ Ioo x y, 0 < p.costGap δ N B P) →
      StrictMonoOn (fun N ↦ p.oligIncome δ N B P) (Icc x y)) ∧
    ((∀ N ∈ Ioo x y, p.costGap δ N B P < 0) →
      StrictAntiOn (fun N ↦ p.oligIncome δ N B P) (Icc x y)) := by
  obtain ⟨hS, h1, -⟩ := p.financingFirms_spec hδ hP hB
  have hx0 : 0 < x := h1.1.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hsub : Icc x y ⊆ Icc (p.minFirms δ B P) (p.maxFirms δ B P) := Icc_subset_Icc hx hy
  have hmem : ∀ M ∈ Icc x y, M ∈ p.financingFirms δ B P :=
    fun M hM ↦ by rw [hS]; exact hsub hM
  have hpos : ∀ M ∈ Icc x y, 0 < p.oligIncome δ M B P :=
    fun M hM ↦ (p.log_oligIncome_eq hδ hB.1 (hmem M hM)).1
  -- `F(u) = ln I^O(e^u, B)` on `[ln x, ln y]`
  have hexp : ∀ u ∈ Icc (Real.log x) (Real.log y), Real.exp u ∈ Icc x y := fun u hu ↦
    ⟨(Real.exp_log hx0).symm.le.trans (Real.exp_le_exp.2 hu.1),
      (Real.exp_le_exp.2 hu.2).trans (Real.exp_log hy0).le⟩
  have hFc : ContinuousOn (fun u ↦ Real.log (p.oligIncome δ (Real.exp u) B P))
      (Icc (Real.log x) (Real.log y)) :=
    (p.continuousOn_log_oligIncome hδ hP hB).comp Real.continuous_exp.continuousOn
      fun u hu ↦ hsub (hexp u hu)
  have hder : ∀ u ∈ interior (Icc (Real.log x) (Real.log y)),
      HasDerivAt (fun u ↦ Real.log (p.oligIncome δ (Real.exp u) B P))
        (p.costGap δ (Real.exp u) B P / (1 - p.ετ (p.τO δ (Real.exp u) B P))) u ∧
      0 < 1 - p.ετ (p.τO δ (Real.exp u) B P) ∧ Real.exp u ∈ Ioo x y := by
    intro u hu
    rw [interior_Icc] at hu
    have hu' : Real.exp u ∈ Ioo x y :=
      ⟨(Real.exp_log hx0).symm.trans_lt (Real.exp_lt_exp.2 hu.1),
        (Real.exp_lt_exp.2 hu.2).trans_eq (Real.exp_log hy0)⟩
    have hN : Real.exp u ∈ Ioo (p.minFirms δ B P) (p.maxFirms δ B P) :=
      ⟨hx.trans_lt hu'.1, hu'.2.trans_le hy⟩
    obtain ⟨-, hε⟩ := p.τO_lt_τR hδ (Real.exp_pos u) (hmem _ (Ioo_subset_Icc_self hu')).2.1
      hB.1 (p.lt_maxBudget_of_mem_Ioo hδ hP hB hN)
    have h := (p.lem_optimal_firms_step3_1 hδ hP hB _ hN).2
    rw [Real.log_exp] at h
    exact ⟨h, sub_pos.2 hε, hu'⟩
  have hlog : ∀ M ∈ Icc x y, Real.log M ∈ Icc (Real.log x) (Real.log y) := fun M hM ↦
    ⟨Real.log_le_log hx0 hM.1, Real.log_le_log (hx0.trans_le hM.1) hM.2⟩
  have hFlog : ∀ M ∈ Icc x y, Real.log (p.oligIncome δ (Real.exp (Real.log M)) B P) =
      Real.log (p.oligIncome δ M B P) := fun M hM ↦ by rw [Real.exp_log (hx0.trans_le hM.1)]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hF := strictMonoOn_of_deriv_pos (convex_Icc _ _) hFc fun u hu ↦ by
      obtain ⟨hd, hε, hu'⟩ := hder u hu
      rw [hd.deriv]
      exact div_pos (hg _ hu') hε
    intro M₁ h₁ M₂ h₂ h12
    have h := hF (hlog M₁ h₁) (hlog M₂ h₂) (Real.log_lt_log (hx0.trans_le h₁.1) h12)
    simp only [hFlog M₁ h₁, hFlog M₂ h₂] at h
    exact (Real.log_lt_log_iff (hpos M₁ h₁) (hpos M₂ h₂)).1 h
  · have hF := strictAntiOn_of_deriv_neg (convex_Icc _ _) hFc fun u hu ↦ by
      obtain ⟨hd, hε, hu'⟩ := hder u hu
      rw [hd.deriv]
      exact div_neg_of_neg_of_pos (hg _ hu') hε
    intro M₁ h₁ M₂ h₂ h12
    have h := hF (hlog M₁ h₁) (hlog M₂ h₂) (Real.log_lt_log (hx0.trans_le h₁.1) h12)
    simp only [hFlog M₁ h₁, hFlog M₂ h₂] at h
    exact (Real.log_lt_log_iff (hpos M₂ h₂) (hpos M₁ h₁)).1 h

/-- **STEP-03**, part 3. For a feasible `B`: `I^O(·,B)` has a unique maximiser `N^O(B)`; it is
`N̲(B)` if `g(N̲(B)) ≤ 0`, and otherwise the unique zero of `g` in `(N̲(B), (1−ρ)P]`; `I^O(·,B)`
is strictly increasing on `[N̲(B), N^O(B)]` and strictly decreasing on `[N^O(B), N̄(B)]`; and
`N^O(B) ≤ (1−ρ)P`. -/
theorem lem_optimal_firms_step3_3 {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) :
    (∃! N, p.IsEliteOptimal δ B P N) ∧
    (p.costGap δ (p.minFirms δ B P) B P ≤ 0 → p.optimalFirms δ B P = p.minFirms δ B P) ∧
    (0 < p.costGap δ (p.minFirms δ B P) B P →
      p.optimalFirms δ B P ∈ Ioc (p.minFirms δ B P) ((1 - p.ρ) * P) ∧
      p.costGap δ (p.optimalFirms δ B P) B P = 0 ∧
      ∀ N ∈ Ioc (p.minFirms δ B P) ((1 - p.ρ) * P),
        p.costGap δ N B P = 0 → N = p.optimalFirms δ B P) ∧
    StrictMonoOn (fun N ↦ p.oligIncome δ N B P) (Icc (p.minFirms δ B P) (p.optimalFirms δ B P)) ∧
    StrictAntiOn (fun N ↦ p.oligIncome δ N B P) (Icc (p.optimalFirms δ B P) (p.maxFirms δ B P)) ∧
    p.optimalFirms δ B P ≤ (1 - p.ρ) * P := by
  obtain ⟨hS, h1, -, h2, -⟩ := p.financingFirms_spec hδ hP hB
  obtain ⟨hgc, hga, hgneg, hgm⟩ := p.lem_optimal_firms_step3_2 hδ hP hB
  rw [min_eq_right h2.1] at hga
  have hab : p.minFirms δ B P ≤ p.maxFirms δ B P := h1.2.trans h2.1
  have hm : 0 < (1 - p.ρ) * P := mul_pos (sub_pos.2 p.ρ_lt_one) hP
  -- `g < 0` beyond any point of `[N̲(B), (1−ρ)P]` where `g ≤ 0` (part 2)
  have hneg : ∀ c ∈ Icc (p.minFirms δ B P) ((1 - p.ρ) * P), p.costGap δ c B P ≤ 0 →
      ∀ N ∈ Ioo c (p.maxFirms δ B P), p.costGap δ N B P < 0 := by
    intro c hc hgc0 N hN
    rcases le_or_gt N ((1 - p.ρ) * P) with h | h
    · exact (hga hc ⟨hc.1.trans hN.1.le, h⟩ hN.1).trans_le hgc0
    · exact hgneg N ⟨h, hN.2.le⟩
  -- `g((1−ρ)P) = ε_τ(τ^O) − 1 ≤ 0`
  have hgm_le : p.costGap δ ((1 - p.ρ) * P) B P ≤ 0 := by
    have h := ((p.lem_optimal_firms_step2_1 hδ hm (by nlinarith [p.ρ_pos]) hB.1).2
      hB.2).2.2.2.1
    rw [costGap, mul_div_cancel_right₀ _ hP.ne', p.lem_optimal_firms_step1_1.2.2.2]
    linarith
  -- the maximiser `N₀` and the two monotone pieces
  obtain ⟨N₀, hN₀, hinc, hdec, hA, hBc⟩ : ∃ N₀ ∈ Icc (p.minFirms δ B P) ((1 - p.ρ) * P),
      StrictMonoOn (fun N ↦ p.oligIncome δ N B P) (Icc (p.minFirms δ B P) N₀) ∧
      StrictAntiOn (fun N ↦ p.oligIncome δ N B P) (Icc N₀ (p.maxFirms δ B P)) ∧
      (p.costGap δ (p.minFirms δ B P) B P ≤ 0 → N₀ = p.minFirms δ B P) ∧
      (0 < p.costGap δ (p.minFirms δ B P) B P →
        N₀ ∈ Ioc (p.minFirms δ B P) ((1 - p.ρ) * P) ∧ p.costGap δ N₀ B P = 0) := by
    rcases le_or_gt (p.costGap δ (p.minFirms δ B P) B P) 0 with hg | hg
    · -- a corner: `I^O` falls on the whole feasible interval
      refine ⟨_, ⟨le_rfl, h1.2⟩, fun x hx y hy hxy ↦
        absurd ((hx.1.trans_lt hxy).trans_le hy.2) (lt_irrefl _),
        (p.oligIncome_monotone_of_costGap hδ hP hB le_rfl hab le_rfl).2
          (hneg _ ⟨le_rfl, h1.2⟩ hg), fun _ ↦ rfl, fun h ↦ absurd h (not_lt.2 hg)⟩
    · -- an interior zero of `g` in `(N̲(B), (1−ρ)P)` (ML-03)
      have hne : (1 - p.ρ) * P ≠ p.minFirms δ B P := by
        intro h
        rw [← h] at hg
        linarith
      have hlt : p.minFirms δ B P < (1 - p.ρ) * P := lt_of_le_of_ne h1.2 (Ne.symm hne)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hlt.le
        (hgc.mono (Icc_subset_Icc_right h2.1)) ⟨hgm hne, hg⟩
      simp only at hc0
      have hcI : c ∈ Icc (p.minFirms δ B P) ((1 - p.ρ) * P) := ⟨hc.1.le, hc.2.le⟩
      have hcb : c ≤ p.maxFirms δ B P := hc.2.le.trans h2.1
      refine ⟨c, hcI, (p.oligIncome_monotone_of_costGap hδ hP hB le_rfl hc.1.le hcb).1
        fun N hN ↦ ?_, (p.oligIncome_monotone_of_costGap hδ hP hB hc.1.le hcb le_rfl).2
          (hneg c hcI hc0.le), fun h ↦ absurd h (not_le.2 hg), fun _ ↦ ⟨⟨hc.1, hc.2.le⟩, hc0⟩⟩
      have := hga ⟨hN.1.le, hN.2.le.trans hc.2.le⟩ hcI hN.2
      linarith
  have hN₀b : N₀ ≤ p.maxFirms δ B P := hN₀.2.trans h2.1
  have hopt : p.IsEliteOptimal δ B P N₀ := by
    refine ⟨by rw [hS]; exact ⟨hN₀.1, hN₀b⟩, isMaxOn_iff.2 fun N hN ↦ ?_⟩
    rw [hS] at hN
    rcases le_total N N₀ with h | h
    · exact hinc.monotoneOn ⟨hN.1, h⟩ ⟨hN₀.1, le_rfl⟩ h
    · exact hdec.antitoneOn ⟨le_rfl, hN₀b⟩ ⟨h, hN.2⟩ h
  have huniq : ∀ N, p.IsEliteOptimal δ B P N → N = N₀ := by
    rintro N ⟨hN, hmax⟩
    have hle := isMaxOn_iff.1 hmax N₀ hopt.1
    rw [hS] at hN
    rcases lt_trichotomy N N₀ with h | h | h
    · exact absurd (hinc ⟨hN.1, h.le⟩ ⟨hN₀.1, le_rfl⟩ h) (not_lt.2 hle)
    · exact h
    · exact absurd (hdec ⟨le_rfl, hN₀b⟩ ⟨h.le, hN.2⟩ h) (not_lt.2 hle)
  have hE : ∃! N, p.IsEliteOptimal δ B P N := ⟨N₀, hopt, huniq⟩
  have hNO : p.optimalFirms δ B P = N₀ := theUnique_eq hE hopt
  rw [hNO]
  refine ⟨hE, hA, fun hpos ↦ ⟨(hBc hpos).1, (hBc hpos).2, fun N hN hgN ↦ ?_⟩, hinc, hdec,
    hN₀.2⟩
  exact hga.injOn ⟨hN.1.le, hN.2⟩ ⟨(hBc hpos).1.1.le, (hBc hpos).1.2⟩
    (hgN.trans (hBc hpos).2.symm)

/-- **STEP-36** (auxiliary; Lemma B.2, step `step:lem:optimal_firms:statics`). For a feasible `B`:
`N^O(B)` is elite-optimal and lies in `[N̲(B), (1−ρ)P]`; `g ≤ 0` on `[N^O(B), (1−ρ)P]`; and `g ≥ 0`
at every `N ∈ (N̲(B), (1−ρ)P]` with `N ≤ N^O(B)` (STEP-03, parts 2 and 3). -/
theorem optimalFirms_props {δ B P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) :
    p.IsEliteOptimal δ B P (p.optimalFirms δ B P) ∧
    p.optimalFirms δ B P ∈ Icc (p.minFirms δ B P) ((1 - p.ρ) * P) ∧
    (∀ N ∈ Icc (p.optimalFirms δ B P) ((1 - p.ρ) * P), p.costGap δ N B P ≤ 0) ∧
    ∀ N ∈ Ioc (p.minFirms δ B P) ((1 - p.ρ) * P), N ≤ p.optimalFirms δ B P →
      0 ≤ p.costGap δ N B P := by
  obtain ⟨hS, h1, -, h2, -⟩ := p.financingFirms_spec hδ hP hB
  obtain ⟨hE, hcorner, hint, -, -, hle⟩ := p.lem_optimal_firms_step3_3 hδ hP hB
  obtain ⟨-, hga, -, -⟩ := p.lem_optimal_firms_step3_2 hδ hP hB
  rw [min_eq_right h2.1] at hga
  have hopt := theUnique_spec hE
  have hmem : p.optimalFirms δ B P ∈ Icc (p.minFirms δ B P) ((1 - p.ρ) * P) := by
    have h := hopt.1
    rw [hS] at h
    exact ⟨h.1, hle⟩
  refine ⟨hopt, hmem, fun N hN ↦ ?_, fun N hN hNle ↦ ?_⟩
  · -- `g(N) ≤ g(N^O) ≤ 0`
    have hg0 : p.costGap δ (p.optimalFirms δ B P) B P ≤ 0 := by
      rcases le_or_gt (p.costGap δ (p.minFirms δ B P) B P) 0 with hg | hg
      · rw [hcorner hg]
        exact hg
      · exact (hint hg).2.1.le
    exact (hga.antitoneOn hmem ⟨hmem.1.trans hN.1, hN.2⟩ hN.1).trans hg0
  · -- `N > N̲` and `N ≤ N^O` exclude the corner, so `g(N) ≥ g(N^O) = 0`
    rcases le_or_gt (p.costGap δ (p.minFirms δ B P) B P) 0 with hg | hg
    · rw [hcorner hg] at hNle
      exact absurd hN.1 (not_lt.2 hNle)
    · rw [← (hint hg).2.1]
      exact hga.antitoneOn ⟨hN.1.le, hN.2⟩ hmem hNle

/-- **STEP-36** (proof of Lemma B.2, `lem:optimal_firms`, step 5). `N^O` is strictly increasing on
`(0, B^max]`, and `N^O(B) → 0` as `B → 0`. -/
theorem lem_optimal_firms_step4 {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    StrictMonoOn (fun B ↦ p.optimalFirms δ B P) (Ioc 0 (p.maxFeasibleBudget δ P)) ∧
      Tendsto (fun B ↦ p.optimalFirms δ B P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨-, hminm, hmin0⟩ := p.lem_optimal_firms_step2_3 hδ hP
  obtain ⟨-, hτB⟩ := p.lem_optimal_firms_step2_4 hδ hP
  obtain ⟨hετc, hετm⟩ := p.ετ_strictMonoOn
  obtain ⟨-, hpos, -⟩ := p.maxBudget_props hδ hP
  have hmP : (1 - p.ρ) * P < P := by nlinarith [p.ρ_pos]
  have hm : 0 < (1 - p.ρ) * P := mul_pos (sub_pos.2 p.ρ_lt_one) hP
  have hBmax : 0 < p.maxFeasibleBudget δ P := hpos _ ⟨hm, hmP⟩
  refine ⟨fun B₁ hB₁ B₂ hB₂ h12 ↦ ?_, ?_⟩
  · -- if `N^O(B₂) ≤ N^O(B₁) =: N₁`, then `g₁(N₁) ≥ 0 ≥ g₂(N₁)`, but `g₂ > g₁`
    simp only
    by_contra! hle
    obtain ⟨-, hm₁, -, hpos₁⟩ := p.optimalFirms_props hδ hP hB₁
    obtain ⟨hopt₂, hm₂, hneg₂, -⟩ := p.optimalFirms_props hδ hP hB₂
    obtain ⟨hS₂, -, -, h₂, -⟩ := p.financingFirms_spec hδ hP hB₂
    obtain ⟨hS₁, -, -, h₁, -⟩ := p.financingFirms_spec hδ hP hB₁
    obtain ⟨N₁, hN₁⟩ : ∃ N, N = p.optimalFirms δ B₁ P := ⟨_, rfl⟩
    rw [← hN₁] at hle hm₁ hpos₁
    have hlo : p.minFirms δ B₁ P < N₁ :=
      (hminm hB₁ hB₂ h12).trans_le (hm₂.1.trans hle)
    have hg₁ := hpos₁ N₁ ⟨hlo, hm₁.2⟩ le_rfl
    have hg₂ := hneg₂ N₁ ⟨hle, hm₁.2⟩
    have hf₁ : N₁ ∈ p.financingFirms δ B₁ P := by rw [hS₁]; exact ⟨hm₁.1, hm₁.2.trans h₁.1⟩
    have hf₂ : N₁ ∈ p.financingFirms δ B₂ P := by
      rw [hS₂]; exact ⟨hm₂.1.trans hle, hm₁.2.trans h₂.1⟩
    obtain ⟨hN₁P, hB₂N⟩ := (p.mem_financingFirms_iff hδ hB₂.1).1 hf₂
    have hτ : p.τO δ N₁ B₁ P < p.τO δ N₁ B₂ P :=
      (hτB N₁ hN₁P).1 ⟨hB₁.1, h12.le.trans hB₂N⟩ ⟨hB₂.1, hB₂N⟩ h12
    obtain ⟨hO₁, hO₁1, -⟩ := p.τO_financing hδ hB₁.1 hf₁
    obtain ⟨hO₂, hO₂1, -⟩ := p.τO_financing hδ hB₂.1 hf₂
    have hε := hετm ⟨hO₁.1.le, hO₁1.le⟩ ⟨hO₂.1.le, hO₂1.le⟩ hτ
    simp only [costGap] at hg₁ hg₂
    linarith
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · -- `N^O(B) ≥ N̲(B) > 0`
      filter_upwards [Ioo_mem_nhdsGT hBmax] with B hB
      have hB' : B ∈ Ioc 0 (p.maxFeasibleBudget δ P) := ⟨hB.1, hB.2.le⟩
      obtain ⟨-, hmem, -⟩ := p.optimalFirms_props hδ hP hB'
      exact ha.trans ((p.financingFirms_spec hδ hP hB').2.1.1.trans_le hmem.1)
    · -- at `N' = min{a, (1−ρ)P/2}`, eventually `N̲(B) < N'` and `ε_τ(τ^O(N',B)) < ρ < ε_N(N')`
      obtain ⟨N', hN'⟩ : ∃ N, N = min a ((1 - p.ρ) * P / 2) := ⟨_, rfl⟩
      have hN'0 : 0 < N' := by rw [hN']; exact lt_min ha (by linarith)
      have hN'm : N' < (1 - p.ρ) * P := by
        rw [hN']; exact (min_le_right _ _).trans_lt (by linarith)
      have hN'P : N' ∈ Ioo 0 P := ⟨hN'0, hN'm.trans hmP⟩
      have hBN' : 0 < p.maxBudget δ N' P := hpos N' hN'P
      obtain ⟨hh0, -, hh1⟩ := p.τhat_mem hδ
      have hτI : ∀ᶠ B in 𝓝[>] 0, p.τO δ N' B P ∈ Icc 0 1 := by
        filter_upwards [Ioo_mem_nhdsGT hBN'] with B hB
        have h := (p.τO_spec hδ hN'P.1 hN'P.2 hB.1 hB.2.le).1
        exact ⟨h.1.le, (h.2.trans_lt hh1).le⟩
      have hεlim : Tendsto (fun B ↦ p.ετ (p.τO δ N' B P)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : p.ετ 0 = 0 := by simp [ετ]
        have h := (hετc 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨(hτB N' hN'P).2, hτI⟩)
        rw [h0] at h
        exact h
      have hεN : p.ρ < p.εN (N' / P) := by
        have hν : N' / P < 1 := (div_lt_one hP).2 hN'P.2
        have hν0 : 0 < N' / P := div_pos hN'0 hP
        rw [εN, lt_div_iff₀ (sub_pos.2 hν)]
        nlinarith [p.ρ_pos]
      filter_upwards [Ioo_mem_nhdsGT (lt_min hBmax hBN'),
        (tendsto_order.1 hmin0).2 N' hN'0, hεlim.eventually (gt_mem_nhds p.ρ_pos)]
        with B hB hmin hε
      have hB' : B ∈ Ioc 0 (p.maxFeasibleBudget δ P) := ⟨hB.1, hB.2.le.trans (min_le_left _ _)⟩
      obtain ⟨-, -, -, hpos'⟩ := p.optimalFirms_props hδ hP hB'
      have hlt : p.optimalFirms δ B P < N' := by
        by_contra! hle
        have h := hpos' N' ⟨hmin, hN'm.le⟩ hle
        simp only [costGap] at h
        linarith
      exact hlt.trans_le (by rw [hN']; exact min_le_left _ _)

end Params

/-- **DEF-29** (Section 3.2, `subsec:olig`). The incumbents inherited in period `t` of a path
`N` of firm numbers: `N₋₁` (`Ninit`) in period `0`, `N_{t−1}` afterwards. -/
def inherited (Ninit : ℝ) (N : ℕ → ℝ) : ℕ → ℝ
  | 0 => Ninit
  | t + 1 => N t

namespace Params

variable (p : Params)

/-- **DEF-29** (Section 3.2, `subsec:olig`). The elite's firms over time: given the budgets
`(B_t)` and the incumbents `N₋₁` inherited before period `0`, in every period `t` the elite
chooses `N_t ≥ N_{t−1}` (incumbents do not exit and cannot be removed) to maximise `I^O(·, B_t)`
over the firm numbers at which `B_t` can be financed, treating `B_t` as permanent. -/
def IsEliteChoice (δ P : ℝ) (B : ℕ → ℝ) (Ninit : ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ t, N t ∈ {M | inherited Ninit N t ≤ M} ∩ p.financingFirms δ (B t) P ∧
    IsMaxOn (fun M ↦ p.oligIncome δ M (B t) P)
      ({M | inherited Ninit N t ≤ M} ∩ p.financingFirms δ (B t) P) (N t)

/-- **STEP-37** (auxiliary). One period of the inherited elite's choice. For a feasible
`B` and inherited incumbents `L ≤ (1−ρ)P`, the unique maximiser of `I^O(·,B)` over the firm
numbers `M ≥ L` that can finance `B` is `max{L, N^O(B)}` (STEP-03, part 3). -/
theorem isEliteChoice_step_iff {δ B P L : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : B ∈ Ioc 0 (p.maxFeasibleBudget δ P)) (hL : L ≤ (1 - p.ρ) * P) (M : ℝ) :
    (M ∈ {M | L ≤ M} ∩ p.financingFirms δ B P ∧
      IsMaxOn (fun M ↦ p.oligIncome δ M B P) ({M | L ≤ M} ∩ p.financingFirms δ B P) M) ↔
      M = max L (p.optimalFirms δ B P) := by
  obtain ⟨hS, -, -, h2, -⟩ := p.financingFirms_spec hδ hP hB
  obtain ⟨hE, -, -, -, hdec, -⟩ := p.lem_optimal_firms_step3_3 hδ hP hB
  obtain ⟨hopt, hmem, -⟩ := p.optimalFirms_props hδ hP hB
  obtain ⟨N₀, hN₀⟩ : ∃ N, N = p.optimalFirms δ B P := ⟨_, rfl⟩
  rw [← hN₀] at hopt hmem hdec ⊢
  have hM₀ : max L N₀ ∈ {M | L ≤ M} ∩ p.financingFirms δ B P := by
    refine ⟨(le_max_left _ _ : L ≤ max L N₀), ?_⟩
    rw [hS]
    exact ⟨hmem.1.trans (le_max_right _ _), (max_le hL hmem.2).trans h2.1⟩
  have hLb : L ≤ p.maxFirms δ B P := hL.trans h2.1
  -- `max{L, N₀}` is a maximiser over the choice set
  have hmax : ∀ M ∈ {M | L ≤ M} ∩ p.financingFirms δ B P,
      p.oligIncome δ M B P ≤ p.oligIncome δ (max L N₀) B P := by
    rintro M ⟨hLM, hM⟩
    rcases le_total L N₀ with h | h
    · rw [max_eq_right h]
      exact isMaxOn_iff.1 hopt.2 M hM
    · rw [max_eq_left h]
      rw [hS] at hM
      exact hdec.antitoneOn ⟨h, hLb⟩ ⟨h.trans hLM, hM.2⟩ hLM
  refine ⟨fun ⟨hM, hMmax⟩ ↦ ?_, fun h ↦ h ▸ ⟨hM₀, isMaxOn_iff.2 hmax⟩⟩
  have hge := isMaxOn_iff.1 hMmax _ hM₀
  rcases le_total L N₀ with h | h
  · -- `M` is then a maximiser over all feasible firm numbers, hence `N₀`
    rw [max_eq_right h] at hge ⊢
    refine hE.unique ⟨hM.2, isMaxOn_iff.2 fun K hK ↦ ?_⟩ hopt
    exact (isMaxOn_iff.1 hopt.2 K hK).trans hge
  · -- `I^O` falls strictly beyond `N₀`, so `M = L`
    rw [max_eq_left h] at hge ⊢
    have hM' := hM.2
    rw [hS] at hM'
    by_contra hne
    exact absurd (hdec ⟨h, hLb⟩ ⟨h.trans hM.1, hM'.2⟩ (lt_of_le_of_ne hM.1 (Ne.symm hne)))
      (not_lt.2 hge)

/-- **STEP-37** (proof of Lemma B.2, `lem:optimal_firms`, step 6). Let `(B_t)` be feasible
budgets and `0 < N₋₁ ≤ (1−ρ)P`. Then the elite's choices exist and are unique, and
`N_t = max{N_{t−1}, N^O(B_t)}`. AUD-19: the hypothesis `N₋₁ ≤ (1−ρ)P` is the paper's. -/
theorem lem_optimal_firms_step5 {δ P Ninit : ℝ} {B : ℕ → ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hB : ∀ t, B t ∈ Ioc 0 (p.maxFeasibleBudget δ P)) (hN : Ninit ∈ Ioc 0 ((1 - p.ρ) * P)) :
    (∃! N, p.IsEliteChoice δ P B Ninit N) ∧
    ∀ N, p.IsEliteChoice δ P B Ninit N →
      ∀ t, N t = max (inherited Ninit N t) (p.optimalFirms δ (B t) P) := by
  have hle : ∀ B' ∈ Ioc 0 (p.maxFeasibleBudget δ P), p.optimalFirms δ B' P ≤ (1 - p.ρ) * P :=
    fun B' hB' ↦ (p.optimalFirms_props hδ hP hB').2.1.2
  -- every choice follows `N_t = max{N_{t−1}, N^O(B_t)}`, and stays below `(1−ρ)P`
  have hrec : ∀ N, p.IsEliteChoice δ P B Ninit N → ∀ t,
      N t = max (inherited Ninit N t) (p.optimalFirms δ (B t) P) ∧ N t ≤ (1 - p.ρ) * P := by
    intro N hN'
    have key : ∀ t, inherited Ninit N t ≤ (1 - p.ρ) * P →
        N t = max (inherited Ninit N t) (p.optimalFirms δ (B t) P) ∧ N t ≤ (1 - p.ρ) * P := by
      intro t hL
      have h := (p.isEliteChoice_step_iff hδ hP (hB t) hL (N t)).1 (hN' t)
      exact ⟨h, h ▸ max_le hL (hle _ (hB t))⟩
    intro t
    induction t with
    | zero => exact key 0 hN.2
    | succ t ih => exact key (t + 1) ih.2
  -- the path `W_0 = max{N₋₁, N^O(B_0)}`, `W_{t+1} = max{W_t, N^O(B_{t+1})}`
  obtain ⟨W, hW0, hWs⟩ : ∃ W : ℕ → ℝ, W 0 = max Ninit (p.optimalFirms δ (B 0) P) ∧
      ∀ t, W (t + 1) = max (W t) (p.optimalFirms δ (B (t + 1)) P) :=
    ⟨fun t ↦ Nat.rec (max Ninit (p.optimalFirms δ (B 0) P))
      (fun s w ↦ max w (p.optimalFirms δ (B (s + 1)) P)) t, rfl, fun _ ↦ rfl⟩
  have hWrec : ∀ t, W t = max (inherited Ninit W t) (p.optimalFirms δ (B t) P) := by
    intro t
    cases t with
    | zero => exact hW0
    | succ t => exact hWs t
  have hWle : ∀ t, W t ≤ (1 - p.ρ) * P := by
    intro t
    induction t with
    | zero => rw [hW0]; exact max_le hN.2 (hle _ (hB 0))
    | succ t ih => rw [hWs]; exact max_le ih (hle _ (hB (t + 1)))
  have hall : ∀ N, p.IsEliteChoice δ P B Ninit N → ∀ t, N t = W t := by
    intro N hN' t
    induction t with
    | zero => rw [(hrec N hN' 0).1, hWrec 0]; rfl
    | succ t ih =>
      rw [(hrec N hN' (t + 1)).1, hWrec (t + 1)]
      change max (N t) _ = max (W t) _
      rw [ih]
  have hWc : p.IsEliteChoice δ P B Ninit W := by
    intro t
    have hL : inherited Ninit W t ≤ (1 - p.ρ) * P := by
      cases t with
      | zero => exact hN.2
      | succ t => exact hWle t
    exact (p.isEliteChoice_step_iff hδ hP (hB t) hL (W t)).2 (hWrec t)
  exact ⟨⟨W, hWc, fun N hN' ↦ funext (hall N hN')⟩, fun N hN' t ↦ (hrec N hN' t).1⟩

/-- **RES-13** (Section 3.2, `subsec:olig`, Lemma B.2, `lem:optimal_firms`; proof in Appendix B.2,
`proof:optimal_number_firms`). Optimal number of firms. For `δ ∈ (0,1)`, `P > 0`: for every
feasible budget `B`, `I^O(·,B)` has a unique maximiser `N^O(B) ≤ (1−ρ)P`, which is strictly
increasing in `B` and tends to zero as `B → 0`; and for feasible budgets `(B_t)` and
`0 < N₋₁ ≤ (1−ρ)P` the elite's choices exist, are unique and satisfy
`N_t = max{N_{t−1}, N^O(B_t)}`. AUD-19: the hypothesis `N₋₁ ≤ (1−ρ)P` of the third claim is
the paper's. -/
theorem lem_optimal_firms {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    (∀ B ∈ Ioc 0 (p.maxFeasibleBudget δ P),
      (∃! N, p.IsEliteOptimal δ B P N) ∧ p.optimalFirms δ B P ≤ (1 - p.ρ) * P) ∧
    StrictMonoOn (fun B ↦ p.optimalFirms δ B P) (Ioc 0 (p.maxFeasibleBudget δ P)) ∧
    Tendsto (fun B ↦ p.optimalFirms δ B P) (𝓝[>] 0) (𝓝 0) ∧
    ∀ (B : ℕ → ℝ) (Ninit : ℝ), (∀ t, B t ∈ Ioc 0 (p.maxFeasibleBudget δ P)) →
      Ninit ∈ Ioc 0 ((1 - p.ρ) * P) →
      (∃! N, p.IsEliteChoice δ P B Ninit N) ∧
      ∀ N, p.IsEliteChoice δ P B Ninit N →
        ∀ t, N t = max (inherited Ninit N t) (p.optimalFirms δ (B t) P) := by
  obtain ⟨hmono, hlim⟩ := p.lem_optimal_firms_step4 hδ hP
  refine ⟨fun B hB ↦ ?_, hmono, hlim, fun B Ninit hB hN ↦ p.lem_optimal_firms_step5 hδ hP hB hN⟩
  obtain ⟨hE, -, -, -, -, hle⟩ := p.lem_optimal_firms_step3_3 hδ hP hB
  exact ⟨hE, hle⟩

/-! ### War payoffs and full strength (Section 3.2.2, `subsubsec:max_strength_olig`) -/

/-- **DEF-16** (Section 4.1, `subsec:contest_setup`; Section 3.2.2,
`subsubsec:max_strength_olig`). After a war the winner's regime persists and absorbs the loser's
population as non-incumbents; the unified nation has no enemy, so its budget and tax are zero. A
victorious elite with `N` firms in the unified population `Q` earns `Π(0,N;Q)`. A victorious
democracy, and whoever it defeats, earns `I^D(0)` at the victor's capacity (`demIncomeZero`). -/
noncomputable def oligWinPayoff (N Q : ℝ) : ℝ := p.barrierProfit 0 N Q

/-- **DEF-16**. Whoever is defeated by an oligarchy with `N` firms earns the wage `w(0,N;Q)` in
the unified population `Q`. -/
noncomputable def oligDefeatPayoff (N Q : ℝ) : ℝ := p.wage 0 N Q

/-- **RES-14** (Section 3.2.2, `subsubsec:max_strength_olig`). For `0 < N < Q`,
`Π(0,N;Q) = [(1−ρ)/ρ · (Q−N)/N]^ρ`, `w(0,N;Q) = [ρ/(1−ρ) · N/(Q−N)]^(1−ρ)`, and hence
`Π(0,N;Q) = w(0,N;Q)^(−ρ/(1−ρ))`. -/
theorem warPayoff_eq {N Q : ℝ} (hN : 0 < N) (hNQ : N < Q) :
    p.oligWinPayoff N Q = ((1 - p.ρ) / p.ρ * ((Q - N) / N)) ^ p.ρ ∧
      p.oligDefeatPayoff N Q = (p.ρ / (1 - p.ρ) * (N / (Q - N))) ^ (1 - p.ρ) ∧
      p.oligWinPayoff N Q = p.oligDefeatPayoff N Q ^ (-(p.ρ / (1 - p.ρ))) := by
  have h0 : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, one_pos⟩
  have hQ : 0 < Q := hN.trans hNQ
  have hQN : 0 < Q - N := sub_pos.2 hNQ
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hψ0 : p.ψ 0 = (1 - p.α) * p.η := (p.ψ_identities 0).1
  -- `(1−η)/((1−α)η) = (1−ρ)/ρ`
  have hr : (1 - p.η) / ((1 - p.α) * p.η) = (1 - p.ρ) / p.ρ := by
    have h4 := p.ρ_identities.2.2.2.1
    rw [div_eq_div_iff ha.ne' hρ.ne']
    rw [div_eq_div_iff hρ1.ne' hη1.ne'] at h4
    linarith
  have hπ : p.oligWinPayoff N Q = ((1 - p.ρ) / p.ρ * ((Q - N) / N)) ^ p.ρ := by
    rw [oligWinPayoff, p.barrierProfit_eq h0 hN hNQ, sub_zero, Real.one_rpow, one_mul, hψ0,
      mul_one, hr]
    congr 1
    field_simp
  have hw : p.oligDefeatPayoff N Q = (p.ρ / (1 - p.ρ) * (N / (Q - N))) ^ (1 - p.ρ) := by
    rw [oligDefeatPayoff, p.wage_eq h0 hN hNQ, sub_zero, Real.one_rpow, one_mul, hψ0,
      mul_one, ← inv_div (1 - p.η), hr, inv_div]
    congr 1
    field_simp
  refine ⟨hπ, hw, ?_⟩
  rw [hπ, hw, ← Real.rpow_mul (by positivity),
    show (1 - p.ρ) * -(p.ρ / (1 - p.ρ)) = -p.ρ by field_simp, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity), mul_inv, inv_div, inv_div]

/-- **RES-14** (auxiliary). For `0 < N < Q`, the wage at the tax zero is positive,
`w(0,N;Q) > 0`. -/
theorem wage_zero_pos {N Q : ℝ} (hN : 0 < N) (hNQ : N < Q) : 0 < p.wage 0 N Q := by
  have hQN : 0 < Q - N := sub_pos.2 hNQ
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  rw [show p.wage 0 N Q = p.oligDefeatPayoff N Q from rfl, (p.warPayoff_eq hN hNQ).2.1]
  positivity

/-- **DEF-17** (Section 3.2.2, `subsubsec:max_strength_olig`). An attacking oligarchy raises its
tax to `δ` with its inherited firms (justified by RES-53, `lem:no_entrants`): its full budget is
`B̄^O(N) = B(δ,N)`. -/
noncomputable def oligFullBudget (δ N P : ℝ) : ℝ := p.budget δ N P

/-- **DEF-17**. The oligarchy's full strength `s̄^O(N) = s(δ,N)`. -/
noncomputable def oligFullStrength (δ N P : ℝ) : ℝ := p.barrierStrength δ N P

/-- **RES-15** (proof of Lemma B.3, `lem:no_entrants`, first paragraph). Let `0 < N < P` and
`Π(τ,N;P) ≥ w(τ,N;P)` for some `τ ∈ [0,1)` (free exit, A5). Then `N ≤ (1−ρ)P`,
`Π(0,N;P) ≥ 1 ≥ w(0,N;P)`, and `Π(0,N;P+P₂) > 1` for every `P₂ > 0`. Moreover, for
`0 < N₂ ≤ (1−ρ)P₂`, `w(0,N₂;P+P₂) < 1`. AUD-22: the contest results assume free exit in this
form, at some tax `τ₀ ∈ [0,1)`, and use it only through `N ≤ (1−ρ)P`. -/
theorem freeExit_bounds {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P)
    (hA5 : p.wage τ N P ≤ p.barrierProfit τ N P) :
    N ≤ (1 - p.ρ) * P ∧ 1 ≤ p.barrierProfit 0 N P ∧ p.wage 0 N P ≤ 1 ∧
      (∀ P₂, 0 < P₂ → 1 < p.barrierProfit 0 N (P + P₂)) ∧
      ∀ P₂ N₂, 0 < N₂ → N₂ ≤ (1 - p.ρ) * P₂ → p.wage 0 N₂ (P + P₂) < 1 := by
  have hP : 0 < P := hN.trans hNP
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hψ0 : p.ψ 0 = (1 - p.α) * p.η := (p.ψ_identities 0).1
  obtain ⟨hψ, -, -, hψτ⟩ := p.ψ_bounds ⟨hτ.1, hτ.2.le⟩
  rw [hψ0] at hψτ
  -- `(1−α)η · ρ⁻¹ = 1−αη` and `(1−η) = (1−ρ)(1−αη)`
  have i2 := p.ρ_identities.2.1
  have i3 := p.ρ_identities.2.2.1
  have hd := p.one_sub_αη_pos
  -- free exit: `1 ≤ Π/w = (1−ν)/ν · (1−η)(1−τ)/ψ(τ)`, so `νψ(τ) ≤ (1−ν)(1−η)(1−τ)`
  have hw := (p.wage_spec hτ hN hNP).2.2.1
  have hratio := p.barrierProfit_div_wage hτ hN hNP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have h1 : 1 ≤ p.barrierProfit τ N P / p.wage τ N P := by rwa [one_le_div hw]
  rw [hratio, div_mul_div_comm, one_le_div (by positivity)] at h1
  -- `ν ψ(τ) ≤ (1−ν)(1−η)(1−τ)`; with `ψ(0)(1−τ) ≤ ψ(τ)`: `ν ρ ≤ (1−ν)(1−ρ)`
  have hνle : N / P ≤ 1 - p.ρ := by
    have h2 : N / P * ((1 - p.α) * p.η) * (1 - τ) ≤ (1 - N / P) * (1 - p.η) * (1 - τ) := by
      nlinarith [mul_le_mul_of_nonneg_left hψτ hν.le]
    have h3 := le_of_mul_le_mul_right h2 h1τ
    rw [i2, ← i3] at h3
    have h4 := le_of_mul_le_mul_right (by linarith : N / P * p.ρ * (1 - p.α * p.η) ≤
      (1 - N / P) * (1 - p.ρ) * (1 - p.α * p.η)) hd
    linarith
  have hNle : N ≤ (1 - p.ρ) * P := by rwa [div_le_iff₀ hP] at hνle
  -- the bases of RES-14 against one
  have hbasePi : ∀ Q, N < Q → N ≤ (1 - p.ρ) * Q → 1 ≤ (1 - p.ρ) / p.ρ * ((Q - N) / N) := by
    intro Q hNQ hle
    rw [div_mul_div_comm, one_le_div (by positivity)]
    linarith
  refine ⟨hNle, ?_, ?_, fun P₂ hP₂ ↦ ?_, fun P₂ N₂ hN₂ hle ↦ ?_⟩
  · rw [← oligWinPayoff, (p.warPayoff_eq hN hNP).1]
    exact Real.one_le_rpow (hbasePi P hNP hNle) hρ.le
  · rw [← oligDefeatPayoff, (p.warPayoff_eq hN hNP).2.1]
    refine Real.rpow_le_one (by have := sub_pos.2 hNP; positivity) ?_ hρ1.le
    rw [div_mul_div_comm, div_le_one (by have := sub_pos.2 hNP; positivity)]
    linarith
  · have hNQ : N < P + P₂ := by linarith
    rw [← oligWinPayoff, (p.warPayoff_eq hN hNQ).1]
    refine Real.one_lt_rpow ?_ hρ
    rw [div_mul_div_comm, one_lt_div (by positivity)]
    nlinarith
  · have hP₂ : 0 < P₂ := by nlinarith
    have hNQ : N₂ < P + P₂ := by nlinarith
    rw [← oligDefeatPayoff, (p.warPayoff_eq hN₂ hNQ).2.1]
    refine Real.rpow_lt_one (by have := sub_pos.2 hNQ; positivity) ?_ hρ1
    rw [div_mul_div_comm, div_lt_one (by have := sub_pos.2 hNQ; positivity)]
    nlinarith

/-- **RES-53** (Lemma B.3, `lem:no_entrants`). The attack payoff of an oligarchy of population
`P` with `N` firms against a rival of population `P₂` whose peacetime strength is `s₂`:
`A(N) = p(N) Π(0,N;P+P₂) + (1 − p(N)) L`, where `p(N) = s̄^O(N)/(s̄^O(N) + s₂)` is the
probability of winning (DEF-19, written out here) and `L` the payoff from defeat, which does not
depend on `N`. -/
noncomputable def attackPayoff (δ P P₂ s₂ L N : ℝ) : ℝ :=
  p.oligFullStrength δ N P / (p.oligFullStrength δ N P + s₂) * p.oligWinPayoff N (P + P₂) +
    (1 - p.oligFullStrength δ N P / (p.oligFullStrength δ N P + s₂)) * L

/-- **RES-53** (auxiliary; proof of Lemma B.3, `lem:no_entrants`). The bracket of the proof, scaled
by `N`, is negative: with `a = ν^s/N − (1−ν^s)/(P−N)` (the derivative of `ln s̄^O` in `N`),
`b = −ρ/(Q−N) − ρ/N` (that of `ln Π(0,N;Q)`), `q = 1 − p ∈ [0,1]` and `0 ≤ L ≤ Π`, `Π > 0`:
`a q (Π − L) + Π b < 0` whenever `ν^s < ρ`. -/
theorem noEntrants_bracket_neg {νb ρ N P Q π L q : ℝ} (hN : 0 < N) (hNP : N < P) (hPQ : P < Q)
    (hb0 : 0 ≤ νb) (hb1 : νb ≤ 1) (hρ : 0 < ρ) (hbρ : νb < ρ) (hq : q ∈ Icc 0 1)
    (hL : 0 ≤ L) (hπL : L ≤ π) (hπ : 0 < π) :
    (νb / N - (1 - νb) / (P - N)) * q * (π - L) + π * (-ρ / (Q - N) - ρ / N) < 0 := by
  have hPN : 0 < P - N := sub_pos.2 hNP
  have hQN : 0 < Q - N := by linarith
  have ha : νb / N - (1 - νb) / (P - N) ≤ νb / N := by
    have : 0 ≤ (1 - νb) / (P - N) := div_nonneg (by linarith) hPN.le
    linarith
  have hqπ : 0 ≤ q * (π - L) := mul_nonneg hq.1 (by linarith)
  have h1 : (νb / N - (1 - νb) / (P - N)) * q * (π - L) ≤ νb / N * π := by
    rw [mul_assoc]
    calc (νb / N - (1 - νb) / (P - N)) * (q * (π - L)) ≤ νb / N * (q * (π - L)) :=
          mul_le_mul_of_nonneg_right ha hqπ
      _ ≤ νb / N * π := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hb0 hN.le)
          nlinarith [hq.2]
  have h2 : π * (-ρ / (Q - N) - ρ / N) = -(ρ * π / (Q - N)) - ρ / N * π := by ring
  have h3 : 0 < ρ * π / (Q - N) := by positivity
  have h4 : νb / N * π < ρ / N * π :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hbρ hN) hπ
  linarith

/-- **RES-53** (Section 3.2.2, `subsubsec:max_strength_olig`; Lemma B.3, `lem:no_entrants`, proof
in Appendix B.3, `proof:no_entrants`). Assume (POP). For `δ ∈ (0,1)`, `P, P₂ > 0`, `s₂ ≥ 0` and a
payoff from defeat `L ∈ [0,1]`, the attack payoff `A(N)` is strictly decreasing in `N` on
`(0, (1−ρ)P]`, which contains every `N` with free exit (RES-15): an attacker admits no entrants.
The payoff from defeat is `L = w(0,N₂;P+P₂)` against an oligarchy with `0 < N₂ ≤ (1−ρ)P₂`
(RES-15) and `L = I^D(0)` against a democracy (RES-56); both lie in `[0,1]`. -/
theorem lem_no_entrants (hPOP : p.POP) {δ P P₂ s₂ L : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P)
    (hP₂ : 0 < P₂) (hs₂ : 0 ≤ s₂) (hL : L ∈ Icc 0 1) :
    StrictAntiOn (p.attackPayoff δ P P₂ s₂ L) (Ioc 0 ((1 - p.ρ) * P)) := by
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hbρ : p.νbar < p.ρ := by unfold POP at hPOP; linarith
  have hδ' : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hψ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  -- the constant factor of the strength
  obtain ⟨K, hK⟩ : ∃ K, K = p.κ * P * δ * (1 - δ) ^ (p.γ * p.η / (1 - p.α * p.η)) *
      p.ψ δ ^ (-(1 - p.νbar)) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; have := p.κ_pos; have := hδ.1; positivity
  -- the logarithms of the strength and of the prize, and the attack payoff, on `(0,P)`
  obtain ⟨lS, hlS⟩ : ∃ lS : ℝ → ℝ, lS = fun N ↦ Real.log K + p.νbar * Real.log (N / P) +
      (1 - p.νbar) * Real.log (1 - N / P) := ⟨_, rfl⟩
  obtain ⟨lPi, hlPi⟩ : ∃ lPi : ℝ → ℝ, lPi = fun N ↦ p.ρ * Real.log ((1 - p.ρ) / p.ρ) +
      p.ρ * Real.log (P + P₂ - N) - p.ρ * Real.log N := ⟨_, rfl⟩
  obtain ⟨Af, hAf⟩ : ∃ Af : ℝ → ℝ, Af = fun N ↦
      Real.exp (lS N) / (Real.exp (lS N) + s₂) * Real.exp (lPi N) +
        (1 - Real.exp (lS N) / (Real.exp (lS N) + s₂)) * L := ⟨_, rfl⟩
  have hS : ∀ N ∈ Ioo 0 P, p.oligFullStrength δ N P = Real.exp (lS N) := by
    intro N hN
    have hν : 0 < N / P := div_pos hN.1 hP
    have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hN.2
    rw [oligFullStrength, p.barrierStrength_eq hδ' hN.1 hN.2, hlS, Real.exp_add, Real.exp_add,
      Real.exp_log hK0, mul_comm p.νbar, mul_comm (1 - p.νbar), ← Real.rpow_def_of_pos hν,
      ← Real.rpow_def_of_pos hν1, hK]
    ring
  have hPi : ∀ N ∈ Ioo 0 P, p.oligWinPayoff N (P + P₂) = Real.exp (lPi N) := by
    intro N hN
    have hQN : 0 < P + P₂ - N := by linarith [hN.2]
    have hr : 0 < (1 - p.ρ) / p.ρ := div_pos hρ1 hρ
    have hq : 0 < (P + P₂ - N) / N := div_pos hQN hN.1
    rw [(p.warPayoff_eq hN.1 (by linarith [hN.2])).1, Real.rpow_def_of_pos (mul_pos hr hq),
      hlPi, Real.log_mul hr.ne' hq.ne', Real.log_div hQN.ne' hN.1.ne']
    ring_nf
  have hAeq : EqOn (p.attackPayoff δ P P₂ s₂ L) Af (Ioc 0 ((1 - p.ρ) * P)) := by
    intro N hN
    have hN' : N ∈ Ioo 0 P := ⟨hN.1, by nlinarith [hN.2]⟩
    rw [attackPayoff, hS N hN', hPi N hN', hAf]
  -- the derivatives on `(0,P)`
  have hdS : ∀ N ∈ Ioo 0 P, HasDerivAt lS (p.νbar / N - (1 - p.νbar) / (P - N)) N := by
    intro N hN
    have hν : 0 < N / P := div_pos hN.1 hP
    have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hN.2
    have h1 := ((hasDerivAt_id' N).div_const P).log hν.ne'
    have h2 := (((hasDerivAt_id' N).div_const P).const_sub 1).log hν1.ne'
    have h := ((h1.const_mul p.νbar).const_add (Real.log K)).add (h2.const_mul (1 - p.νbar))
    rw [hlS]
    refine h.congr_deriv ?_
    have hPN : P - N ≠ 0 := (sub_pos.2 hN.2).ne'
    field_simp
    ring
  have hdPi : ∀ N ∈ Ioo 0 P, HasDerivAt lPi (-p.ρ / (P + P₂ - N) - p.ρ / N) N := by
    intro N hN
    have hQN : 0 < P + P₂ - N := by linarith [hN.2]
    have h1 := ((hasDerivAt_id' N).const_sub (P + P₂)).log hQN.ne'
    have h2 := (hasDerivAt_id' N).log hN.1.ne'
    have h := ((h1.const_mul p.ρ).const_add (p.ρ * Real.log ((1 - p.ρ) / p.ρ))).sub
      (h2.const_mul p.ρ)
    rw [hlPi]
    refine h.congr_deriv ?_
    field_simp
  -- the derivative of the attack payoff: `p · [a (1−p) (Π − L) + Π b]` in the notation of the paper
  have hdA : ∀ N ∈ Ioo 0 P, HasDerivAt Af
      (Real.exp (lS N) / (Real.exp (lS N) + s₂) *
        ((p.νbar / N - (1 - p.νbar) / (P - N)) * (s₂ / (Real.exp (lS N) + s₂)) *
          (Real.exp (lPi N) - L) + Real.exp (lPi N) * (-p.ρ / (P + P₂ - N) - p.ρ / N))) N := by
    intro N hN
    have hSd := (hdS N hN).exp
    have hPid := (hdPi N hN).exp
    have hden : Real.exp (lS N) + s₂ ≠ 0 := (add_pos_of_pos_of_nonneg (Real.exp_pos _) hs₂).ne'
    have hp := hSd.div (hSd.add_const s₂) hden
    have h := (hp.mul hPid).add ((hp.const_sub 1).mul_const L)
    rw [hAf]
    refine h.congr_deriv ?_
    simp only [Pi.div_apply]
    generalize Real.exp (lS N) = e at hden ⊢
    generalize Real.exp (lPi N) = π
    generalize p.νbar / N - (1 - p.νbar) / (P - N) = a
    generalize -p.ρ / (P + P₂ - N) - p.ρ / N = b
    field_simp
    ring
  have hc : (1 - p.ρ) * P < P := by nlinarith
  have hsub : Ioc 0 ((1 - p.ρ) * P) ⊆ Ioo 0 P := fun N hN ↦ ⟨hN.1, lt_of_le_of_lt hN.2 hc⟩
  refine StrictAntiOn.congr (strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun N hN ↦ (hdA N (hsub hN)).continuousAt.continuousWithinAt) ?_) hAeq.symm
  intro N hN
  rw [interior_Ioc] at hN
  have hN' := hsub ⟨hN.1, hN.2.le⟩
  rw [(hdA N hN').deriv]
  have hden : 0 < Real.exp (lS N) + s₂ := add_pos_of_pos_of_nonneg (Real.exp_pos _) hs₂
  -- the prize exceeds one, hence the payoff from defeat (RES-14)
  have hLPi : L ≤ Real.exp (lPi N) := by
    have hQN : 0 < P + P₂ - N := by linarith [hN'.2]
    rw [← hPi N hN', (p.warPayoff_eq hN'.1 (by linarith [hN'.2])).1]
    refine hL.2.trans (Real.one_le_rpow ?_ hρ.le)
    rw [div_mul_div_comm, one_le_div (mul_pos hρ hN'.1)]
    nlinarith [mul_pos hρ1 hP₂, hN.2]
  refine mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) hden) (noEntrants_bracket_neg hN.1 hN'.2
    (by linarith : P < P + P₂) hb0.le (by linarith) hρ hbρ
    ⟨div_nonneg hs₂ hden.le, by rw [div_le_one hden]; linarith [Real.exp_pos (lS N)]⟩ hL.1 hLPi
    (Real.exp_pos _))

/-! ### Strength compared (Section 3.3) -/

/-- **DEF-18** (Section 3.3, `subsec:comparison`; Proposition 1, `prop:strength`). The strength
loss of the elite share `x ∈ (0,1)`, `Λ(x) = (1−ν^s) ln((1−ν^s)/(1−x)) + ν^s ln(ν^s/x)`; the paper's
`Λ^D` is `Λ(ν^D)` and `Λ^O` is `Λ(ν)`. -/
noncomputable def Λ (x : ℝ) : ℝ :=
  (1 - p.νbar) * Real.log ((1 - p.νbar) / (1 - x)) + p.νbar * Real.log (p.νbar / x)

/-- **DEF-18**. The capacity `δ^* = (1−αη)/(1+γ−αη)`. -/
noncomputable def δstar : ℝ := (1 - p.α * p.η) / (1 + p.γ - p.α * p.η)

/-- **DEF-18**. `δ^* ∈ (0,1)`. -/
theorem δstar_mem : p.δstar ∈ Ioo 0 1 := by
  have hd := p.one_sub_αη_pos
  have hg := p.γ_pos
  rw [δstar]
  exact ⟨div_pos hd (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- **RES-16** (proof of Proposition 1, `prop:strength`). The oligarchy's relative strength at
equal populations, `R = s̄^O(N)/s̄^D`. AUD-04: one population `P` for both regimes. -/
noncomputable def relStrength (δ N P : ℝ) : ℝ := p.oligFullStrength δ N P / p.demFullStrength δ P

/-- **RES-16**. For `δ ∈ (0,1)` and `0 < N < P`, with `ν = N/P`:
`R = ((1−ν)/(1−ν^D))^(1−ν^s) (ν/ν^D)^(ν^s)` and `ln R = Λ^D − Λ^O`; so `R` depends on `N` and `P`
only through `ν`. -/
theorem relStrength_eq {δ N P : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    p.relStrength δ N P =
        ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) * ((N / P) / p.νD δ) ^ p.νbar ∧
      Real.log (p.relStrength δ N P) = p.Λ (p.νD δ) - p.Λ (N / P) := by
  have hδ' : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  have hP : 0 < P := hN.trans hNP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hDmem := (p.νD_eq hδ hP).2.1
  have hD : 0 < p.νD δ := hDmem.1
  have hD1 : 0 < 1 - p.νD δ := sub_pos.2 hDmem.2
  have hBbar : 0 ≤ p.demFullBudget δ P := by
    have := hδ.1
    have := (p.demDenom_pos_eq hδ).1
    have := p.demWage_pos hδ.2
    rw [demFullBudget]; positivity
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hb1' : 0 < 1 - p.νbar := by linarith [p.ρ_pos]
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hψ := (p.ψ_bounds ⟨hδ.1.le, hδ.2.le⟩).1
  -- the common factor `κ P δ (1−δ)^(γη/(1−αη)) ψ(δ)^(−(1−ν^s))`
  obtain ⟨X, hX⟩ : ∃ X, X = p.κ * P * δ * (1 - δ) ^ (p.γ * p.η / (1 - p.α * p.η)) *
      p.ψ δ ^ (-(1 - p.νbar)) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; have := p.κ_pos; have := hδ.1; positivity
  have hO : p.oligFullStrength δ N P = X * ((N / P) ^ p.νbar * (1 - N / P) ^ (1 - p.νbar)) := by
    rw [oligFullStrength, p.barrierStrength_eq hδ' hN hNP, hX]; ring
  have hDs : p.demFullStrength δ P =
      X * (p.νD δ ^ p.νbar * (1 - p.νD δ) ^ (1 - p.νbar)) := by
    rw [(p.demStrength_eq hδ hP le_rfl hBbar).2.2, hX]; ring
  have hR : p.relStrength δ N P =
      ((1 - N / P) / (1 - p.νD δ)) ^ (1 - p.νbar) * ((N / P) / p.νD δ) ^ p.νbar := by
    rw [relStrength, hO, hDs, Real.div_rpow hν1.le hD1.le, Real.div_rpow hν.le hD.le]
    field_simp
  refine ⟨hR, ?_⟩
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div hν1.ne' hD1.ne', Real.log_div hν.ne' hD.ne', Λ, Λ,
    Real.log_div hb1'.ne' hD1.ne', Real.log_div hb1'.ne' hν1.ne', Real.log_div hb0.ne' hD.ne',
    Real.log_div hb0.ne' hν.ne']
  ring

/-- **RES-17** (auxiliary; proof of Proposition 1, `prop:strength`, parts 3 and 5). For `δ < 1`,
`ν^D = (1−η)/((1−αη) + (1−γ)δ/(1−δ))`. -/
theorem νD_eq_div {δ : ℝ} (hδ : δ < 1) :
    p.νD δ = (1 - p.η) / ((1 - p.α * p.η) + (1 - p.γ) * (δ / (1 - δ))) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  rw [νD, ψ]
  field_simp
  ring

/-- **RES-17** (auxiliary). For `δ ∈ (0,1)` and `0 < N < P`, `R > 0`. -/
theorem relStrength_pos {δ N P : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    0 < p.relStrength δ N P := by
  have hP : 0 < P := hN.trans hNP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hDmem := (p.νD_eq hδ hP).2.1
  have hD1 : 0 < 1 - p.νD δ := sub_pos.2 hDmem.2
  rw [(p.relStrength_eq hδ hN hNP).1]
  have := hDmem.1
  positivity

/-- **RES-17** (auxiliary; proof of Proposition 1, `prop:strength`, part 2). For `x ∈ (0,1)`,
`Λ'(x) = (1−ν^s)/(1−x) − ν^s/x`. -/
theorem hasDerivAt_Λ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt p.Λ ((1 - p.νbar) / (1 - x) - p.νbar / x) x := by
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hb1' : 0 < 1 - p.νbar := by linarith [p.ρ_pos]
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have h1 := ((hasDerivAt_const x (1 - p.νbar)).div ((hasDerivAt_id' x).const_sub 1)
    hx1.ne').log (div_pos hb1' hx1).ne'
  have h2 := ((hasDerivAt_const x p.νbar).div (hasDerivAt_id' x) hx.1.ne').log
    (div_pos hb0 hx.1).ne'
  have h := (h1.const_mul (1 - p.νbar)).add (h2.const_mul p.νbar)
  have hΛ : p.Λ = fun y ↦ (1 - p.νbar) * Real.log ((1 - p.νbar) / (1 - y)) +
      p.νbar * Real.log (p.νbar / y) := rfl
  rw [hΛ]
  refine h.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- **RES-17** (Section 3.3, `subsec:comparison`, Proposition 1, `prop:strength`; proof in
Appendix B.4, `appendix:strength`), part 1. At equal populations (AUD-04), for `δ ∈ (0,1)` and
`0 < N < P`: `ln(s̄^O(N)/s̄^D) = Λ^D − Λ^O`. -/
theorem prop_strength_part1 {δ N P : ℝ} (hδ : δ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    Real.log (p.relStrength δ N P) = p.Λ (p.νD δ) - p.Λ (N / P) :=
  (p.relStrength_eq hδ hN hNP).2

/-- **RES-17**, part 2. `Λ` is strictly decreasing on `(0, ν^s]`, strictly increasing on
`[ν^s, 1)`, and `Λ(ν^s) = 0`; so `Λ ≥ 0` on `(0,1)` with equality only at `ν^s`. This applies to
`Λ^O = Λ(ν)` and to `Λ^D = Λ(ν^D)`, as `ν^D ∈ (0,1)` (RES-10). -/
theorem prop_strength_part2 :
    StrictAntiOn p.Λ (Ioc 0 p.νbar) ∧ StrictMonoOn p.Λ (Ico p.νbar 1) ∧ p.Λ p.νbar = 0 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ p.Λ x ∧ (p.Λ x = 0 ↔ x = p.νbar) := by
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hb1' : p.νbar < 1 := by linarith [p.ρ_pos]
  have hcont : ∀ s ⊆ Ioo (0 : ℝ) 1, ContinuousOn p.Λ s := fun s hs x hx ↦
    (p.hasDerivAt_Λ (hs hx)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn p.Λ (Ioc 0 p.νbar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (hcont _ fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb1'⟩) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    rw [(p.hasDerivAt_Λ ⟨hx.1, by linarith [hx.2]⟩).deriv, sub_neg,
      div_lt_div_iff₀ hx1 hx.1]
    nlinarith [hx.2, hx.1]
  have hmono : StrictMonoOn p.Λ (Ico p.νbar 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (hcont _ fun x hx ↦ ⟨hb0.trans_le hx.1, hx.2⟩) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx0 : 0 < x := hb0.trans hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    rw [(p.hasDerivAt_Λ ⟨hx0, hx.2⟩).deriv, sub_pos, div_lt_div_iff₀ hx0 hx1]
    nlinarith [hx.1]
  have h0 : p.Λ p.νbar = 0 := by
    rw [Λ, div_self (by linarith : 1 - p.νbar ≠ 0), div_self hb0.ne', Real.log_one]
    ring
  refine ⟨hanti, hmono, h0, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x p.νbar with hlt | heq | hgt
  · have := hanti ⟨hx.1, hlt.le⟩ ⟨hb0, le_rfl⟩ hlt
    rw [h0] at this
    exact ⟨this.le, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  · subst heq
    exact ⟨h0.ge, ⟨fun _ ↦ rfl, fun _ ↦ h0⟩⟩
  · have := hmono ⟨le_rfl, hb1'⟩ ⟨hgt.le, hx.2⟩ hgt
    rw [h0] at this
    exact ⟨this.le, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- **RES-17**, part 3. `ν^D` is strictly decreasing in `δ` on `(0,1)` and `ν^D(δ^*) = ν^s`; for
`0 < N < P`, `R` is strictly decreasing in `δ` on `(0, δ^*]` and strictly increasing on
`[δ^*, 1)`. -/
theorem prop_strength_part3 :
    StrictAntiOn p.νD (Ioo 0 1) ∧ p.νD p.δstar = p.νbar ∧
      ∀ N P : ℝ, 0 < N → N < P →
        StrictAntiOn (fun d ↦ p.relStrength d N P) (Ioc 0 p.δstar) ∧
          StrictMonoOn (fun d ↦ p.relStrength d N P) (Ico p.δstar 1) := by
  have hd := p.one_sub_αη_pos
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hg1 : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hγ := p.γ_pos
  have hst := p.δstar_mem
  have hanti : StrictAntiOn p.νD (Ioo 0 1) := by
    intro a ha b hb hab
    rw [p.νD_eq_div ha.2, p.νD_eq_div hb.2]
    have ha1 : 0 < 1 - a := sub_pos.2 ha.2
    have hb1 : 0 < 1 - b := sub_pos.2 hb.2
    have hab' : a / (1 - a) < b / (1 - b) := by
      rw [div_lt_div_iff₀ ha1 hb1]; nlinarith
    have h0 : 0 ≤ a / (1 - a) := div_nonneg ha.1.le ha1.le
    refine div_lt_div_of_pos_left hη1 (by have := mul_nonneg hg1.le h0; linarith) ?_
    have := mul_lt_mul_of_pos_left hab' hg1
    linarith
  have hstar : p.νD p.δstar = p.νbar := by
    rw [p.νD_eq_div hst.2]
    have hden : 0 < 1 + p.γ - p.α * p.η := by linarith
    have h1 : p.δstar / (1 - p.δstar) = (1 - p.α * p.η) / p.γ := by
      rw [δstar, one_sub_div hden.ne',
        show 1 + p.γ - p.α * p.η - (1 - p.α * p.η) = p.γ by ring,
        div_div_div_cancel_right₀ hden.ne']
    rw [h1, νbar, ← p.ρ_identities.2.2.1]
    generalize p.α * p.η = a at hd ⊢
    field_simp
    ring
  refine ⟨hanti, hstar, fun N P hN hNP ↦ ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩⟩
  · have hP : 0 < P := hN.trans hNP
    have ha' : a ∈ Ioo 0 1 := ⟨ha.1, ha.2.trans_lt hst.2⟩
    have hb' : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans_lt hst.2⟩
    simp only
    rw [← Real.log_lt_log_iff (p.relStrength_pos hb' hN hNP) (p.relStrength_pos ha' hN hNP),
      p.prop_strength_part1 hb' hN hNP, p.prop_strength_part1 ha' hN hNP, sub_lt_sub_iff_right]
    -- `ν^s ≤ ν^D(b) < ν^D(a)`, where `Λ` increases
    have hνb : p.νbar ≤ p.νD b := by
      rcases hb.2.eq_or_lt with h | h
      · rw [h, hstar]
      · rw [← hstar]; exact (hanti hb' hst h).le
    have hab' := hanti ha' hb' hab
    exact p.prop_strength_part2.2.1 ⟨hνb, (p.νD_eq hb' hP).2.1.2⟩
      ⟨hνb.trans hab'.le, (p.νD_eq ha' hP).2.1.2⟩ hab'
  · have hP : 0 < P := hN.trans hNP
    have ha' : a ∈ Ioo 0 1 := ⟨hst.1.trans_le ha.1, ha.2⟩
    have hb' : b ∈ Ioo 0 1 := ⟨hst.1.trans_le hb.1, hb.2⟩
    simp only
    rw [← Real.log_lt_log_iff (p.relStrength_pos ha' hN hNP) (p.relStrength_pos hb' hN hNP),
      p.prop_strength_part1 hb' hN hNP, p.prop_strength_part1 ha' hN hNP, sub_lt_sub_iff_right]
    -- `ν^D(b) < ν^D(a) ≤ ν^s`, where `Λ` decreases
    have hνa : p.νD a ≤ p.νbar := by
      rcases ha.1.eq_or_lt with h | h
      · rw [← h, hstar]
      · rw [← hstar]; exact (hanti hst ha' h).le
    have hab' := hanti ha' hb' hab
    exact p.prop_strength_part2.1 ⟨(p.νD_eq hb' hP).2.1.1, hab'.le.trans hνa⟩
      ⟨(p.νD_eq ha' hP).2.1.1, hνa⟩ hab'

/-- **RES-17**, part 4. For every capacity bound `δ' ∈ (0,1)` there is an elite share
`ν₀ ∈ (0, 1/2]`, chosen before `γ`, `δ`, `N`, `P` and so depending on `δ'`, `α`, `η` only, such
that for every `δ ∈ (0, δ']` and every `0 < N < P` with `N/P < ν₀`, `R` is strictly decreasing
in `γ` on `(0,1)` (at fixed `α, η`). The paper's claim, at a given capacity `δ < 1`, is the case
`δ' = δ`. AUD-16: the elite share is uniform in `γ`. -/
theorem prop_strength_part4 :
    ∀ δ' ∈ Ioo (0 : ℝ) 1, ∃ ν₀ ∈ Ioc (0 : ℝ) (1 / 2), ∀ δ ∈ Ioc 0 δ', ∀ N P : ℝ, 0 < N →
      N < P → N / P < ν₀ → ∀ (g₁ g₂ : ℝ) (h₁ : g₁ ∈ Ioo 0 1) (h₂ : g₂ ∈ Ioo 0 1), g₁ < g₂ →
        (p.withγ g₂ h₂).relStrength δ N P < (p.withγ g₁ h₁).relStrength δ N P := by
  intro δ' hδ'
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have ha1 : (1 - p.α) * p.η < 1 := by nlinarith [p.α_pos, p.η_lt_one, p.η_pos]
  have h1δ' : 0 < 1 - δ' := sub_pos.2 hδ'.2
  -- the bounds `ℓ ≤ (1−η)(1−δ)` and `δ/ψ(δ) ≤ K`, which involve neither `γ` nor `δ`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (1 - p.η) * (1 - δ') := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = δ' / ((1 - p.α) * p.η * (1 - δ')) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; have := hδ'.1; positivity
  refine ⟨min (1 / 2) (ℓ / 2 * Real.exp (-K)), ⟨lt_min (by norm_num) (by positivity),
    min_le_left _ _⟩, fun δ hδ N P hN hNP hν₀ ↦ ?_⟩
  have hP : 0 < P := hN.trans hNP
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt hδ'.2⟩
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1.2
  obtain ⟨ν, hν⟩ : ∃ ν, ν = N / P := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; exact div_pos hN hP
  have hν2 : ν < 1 / 2 := by rw [hν]; exact hν₀.trans_le (min_le_left _ _)
  have hνK : ν < ℓ / 2 * Real.exp (-K) := by rw [hν]; exact hν₀.trans_le (min_le_right _ _)
  -- `ψ_γ(δ) = A − γδ` and `(1−η)(1−δ) = c`
  obtain ⟨A, hA⟩ : ∃ A, A = (1 - p.α) * p.η * (1 - δ) + δ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - p.η) * (1 - δ) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hψpos : ∀ g ∈ Ioo (0 : ℝ) 1, 0 < A - g * δ := fun g hg ↦ by
    rw [hA]; nlinarith [mul_pos ha h1δ, mul_pos (sub_pos.2 hg.2) hδ1.1]
  obtain ⟨lR, hlR⟩ : ∃ lR : ℝ → ℝ, lR = fun g ↦ Real.log (A - g * δ + c) +
      g * (1 - p.ρ) * (Real.log ν - Real.log c) +
      (1 - g * (1 - p.ρ)) * (Real.log (1 - ν) - Real.log (A - g * δ)) := ⟨_, rfl⟩
  -- `ln R = lR(γ)`
  have hlog : ∀ g (hg : g ∈ Ioo (0 : ℝ) 1),
      Real.log ((p.withγ g hg).relStrength δ N P) = lR g := by
    intro g hg
    have hψ := hψpos g hg
    have hqψ : (p.withγ g hg).ψ δ = A - g * δ := by
      change (1 - p.α) * p.η * (1 - δ) + (1 - g) * δ = A - g * δ
      rw [hA]; ring
    have hqD : (p.withγ g hg).νD δ = c / (A - g * δ + c) := by
      change (1 - p.η) * (1 - δ) / ((p.withγ g hg).ψ δ + (1 - p.η) * (1 - δ)) = _
      rw [hqψ, hc]
    have hq1D : 1 - (p.withγ g hg).νD δ = (A - g * δ) / (A - g * δ + c) := by
      rw [hqD]; field_simp; ring
    have hqb : (p.withγ g hg).νbar = g * (1 - p.ρ) := rfl
    have hν1 : 0 < 1 - ν := by linarith
    rw [((p.withγ g hg).relStrength_eq hδ1 hN hNP).1, ← hν, hq1D, hqD, hqb,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_div hν1.ne' (by positivity),
      Real.log_div hν0.ne' (by positivity), Real.log_div hψ.ne' (by positivity),
      Real.log_div hc0.ne' (by positivity), hlR]
    ring
  -- the derivative of `lR` on `(0,1)`
  have hderiv : ∀ g ∈ Ioo (0 : ℝ) 1, HasDerivAt lR
      (-δ / (A - g * δ + c) + (1 - p.ρ) * (Real.log ν - Real.log c) -
        (1 - p.ρ) * (Real.log (1 - ν) - Real.log (A - g * δ)) +
        (1 - g * (1 - p.ρ)) * (δ / (A - g * δ))) g := by
    intro g hg
    have hψ := hψpos g hg
    have hlin := (hasDerivAt_id' g).mul_const δ
    have h1 := ((hlin.const_sub A).add_const c).log (add_pos hψ hc0).ne'
    have h2 := ((hasDerivAt_id' g).mul_const (1 - p.ρ)).mul_const (Real.log ν - Real.log c)
    have h3 := (((hasDerivAt_id' g).mul_const (1 - p.ρ)).const_sub 1).mul
      (((hlin.const_sub A).log hψ.ne').const_sub (Real.log (1 - ν)))
    have h := (h1.add h2).add h3
    rw [hlR]
    refine h.congr_deriv ?_
    field_simp
    ring
  -- its sign: `∂_γ ln R ≤ (1−ρ)[ln(2ν/ℓ) + K] < 0`
  have hneg : ∀ g ∈ Ioo (0 : ℝ) 1,
      -δ / (A - g * δ + c) + (1 - p.ρ) * (Real.log ν - Real.log c) -
        (1 - p.ρ) * (Real.log (1 - ν) - Real.log (A - g * δ)) +
        (1 - g * (1 - p.ρ)) * (δ / (A - g * δ)) < 0 := by
    intro g hg
    obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = A - g * δ := ⟨_, rfl⟩
    have hψ : 0 < ψ := by rw [hψdef]; exact hψpos g hg
    rw [← hψdef]
    have hψ1 : ψ ≤ 1 := by
      rw [hψdef, hA]; nlinarith [mul_pos hg.1 hδ1.1]
    have hψlow : (1 - p.α) * p.η * (1 - δ') ≤ ψ := by
      rw [hψdef, hA]; nlinarith [mul_pos (sub_pos.2 hg.2) hδ1.1, hδ.2]
    have hcℓ : ℓ ≤ c := by rw [hℓ, hc]; nlinarith [hδ.2]
    have hcfrac : c / (ψ + c) ≤ 1 - p.ρ := by
      rw [div_le_iff₀ (by positivity)]
      have hc' : c = (1 - p.ρ) * (1 - p.α * p.η) * (1 - δ) := by rw [hc, p.ρ_identities.2.2.1]
      have : (1 - p.α * p.η) * (1 - δ) ≤ ψ + c := by
        rw [hψdef, hA, hc]; nlinarith [mul_pos (sub_pos.2 hg.2) hδ1.1]
      rw [hc']
      nlinarith
    have hδψ : δ / ψ ≤ K := by
      rw [hK, div_le_div_iff₀ hψ (by positivity)]
      exact mul_le_mul hδ.2 hψlow (by positivity) hδ'.1.le
    -- the second term
    have e2 : δ / ψ - δ / (ψ + c) = δ / ψ * (c / (ψ + c)) := by field_simp; ring
    have h2 : δ / ψ * (c / (ψ + c)) ≤ K * (1 - p.ρ) :=
      mul_le_mul hδψ hcfrac (by positivity) hK0
    have h3 : 0 ≤ g * (1 - p.ρ) * (δ / ψ) := by have := hg.1; have := hδ1.1; positivity
    -- the first term
    have hl1 : Real.log ν < Real.log ℓ - Real.log 2 - K := by
      have := Real.log_lt_log hν0 hνK
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div hℓ0.ne' two_ne_zero,
        Real.log_exp, ← sub_eq_add_neg] at this
    have hl2 : -Real.log 2 ≤ Real.log (1 - ν) := by
      have := Real.log_le_log (by norm_num) (by linarith : (1 : ℝ) / 2 ≤ 1 - ν)
      rwa [one_div, Real.log_inv] at this
    have hl3 : Real.log ℓ ≤ Real.log c := Real.log_le_log hℓ0 hcℓ
    have hl4 : Real.log ψ ≤ 0 := Real.log_nonpos hψ.le hψ1
    have hX : Real.log ν - Real.log c - (Real.log (1 - ν) - Real.log ψ) < -K := by linarith
    have h1 := mul_lt_mul_of_pos_left hX hρ1
    have hD : -δ / (ψ + c) + (1 - p.ρ) * (Real.log ν - Real.log c) -
        (1 - p.ρ) * (Real.log (1 - ν) - Real.log ψ) + (1 - g * (1 - p.ρ)) * (δ / ψ) =
        (1 - p.ρ) * (Real.log ν - Real.log c - (Real.log (1 - ν) - Real.log ψ)) +
          ((δ / ψ - δ / (ψ + c)) - g * (1 - p.ρ) * (δ / ψ)) := by ring
    rw [hD, e2]
    linarith
  have hanti : StrictAntiOn lR (Ioo 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun g hg ↦ (hderiv g hg).continuousAt.continuousWithinAt)
      (fun g hg ↦ by rw [interior_Ioo] at hg; rw [(hderiv g hg).deriv]; exact hneg g hg)
  intro g₁ g₂ h₁ h₂ h12
  rw [← Real.log_lt_log_iff ((p.withγ g₂ h₂).relStrength_pos hδ1 hN hNP)
    ((p.withγ g₁ h₁).relStrength_pos hδ1 hN hNP), hlog g₂ h₂, hlog g₁ h₁]
  exact hanti h₁ h₂ h12

/-- **RES-17**, part 5. For `0 < N < P`, with `ν = N/P`: as `(δ, γ) → (0, 0)` within `(0,1)²`
(at fixed `α, η`), `R → (1−ν)/ρ`, which exceeds one iff `ν < 1−ρ`. -/
theorem prop_strength_part5 {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    (∀ ε > 0, ∃ θ > 0, ∀ (δ g : ℝ) (hg : g ∈ Ioo 0 1), δ ∈ Ioo 0 1 → δ < θ → g < θ →
      |(p.withγ g hg).relStrength δ N P - (1 - N / P) / p.ρ| < ε) ∧
    (1 < (1 - N / P) / p.ρ ↔ N / P < 1 - p.ρ) := by
  have hP : 0 < P := hN.trans hNP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hd := p.one_sub_αη_pos
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  refine ⟨fun ε hε ↦ ?_, by rw [one_lt_div hρ]; constructor <;> intro h <;> linarith⟩
  -- `R = F(ν^D, ν^s)` with `F` continuous at `(1−ρ, 0)`, where it equals `(1−ν)/ρ`
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun z ↦ ((1 - N / P) / (1 - z.1)) ^ (1 - z.2) *
      (N / P / z.1) ^ z.2 := ⟨_, rfl⟩
  have hF0 : F (1 - p.ρ, 0) = (1 - N / P) / p.ρ := by
    rw [hF]; simp
  have hFc : ContinuousAt F (1 - p.ρ, 0) := by
    rw [hF]
    refine ((continuousAt_const.div (continuousAt_const.sub continuousAt_fst) ?_).rpow
      (continuousAt_const.sub continuousAt_snd) (Or.inl ?_)).mul
      ((continuousAt_const.div continuousAt_fst ?_).rpow continuousAt_snd (Or.inl ?_))
    · change (1 : ℝ) - (1 - p.ρ) ≠ 0; rw [sub_sub_cancel]; exact hρ.ne'
    · change (1 - N / P) / ((1 : ℝ) - (1 - p.ρ)) ≠ 0; rw [sub_sub_cancel]
      exact (div_pos hν1 hρ).ne'
    · exact hρ1.ne'
    · exact (div_pos hν hρ1).ne'
  obtain ⟨η₀, hη₀, hcont⟩ := Metric.continuousAt_iff.1 hFc ε hε
  refine ⟨min (1 / 2) (min (η₀ * (1 - p.α * p.η) ^ 2 / 2) η₀), by positivity,
    fun δ g hg hδ hδθ hgθ ↦ ?_⟩
  have hδ2 : δ ≤ 1 / 2 := (hδθ.trans_le (min_le_left _ _)).le
  have hδη : δ < η₀ * (1 - p.α * p.η) ^ 2 / 2 :=
    hδθ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hgη : g < η₀ := hgθ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set q := p.withγ g hg with hq
  have hR : q.relStrength δ N P = F (q.νD δ, q.νbar) := by
    rw [(q.relStrength_eq hδ hN hNP).1, hF]
  have hqρ : q.ρ = p.ρ := rfl
  have hqb : q.νbar = g * (1 - p.ρ) := rfl
  have hqD : q.νD δ = (1 - p.η) / ((1 - p.α * p.η) + (1 - g) * (δ / (1 - δ))) :=
    q.νD_eq_div hδ.2
  rw [hR, ← hF0, ← Real.dist_eq]
  refine hcont ?_
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hqb, sub_zero]
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  obtain ⟨t, ht⟩ : ∃ t, t = (1 - g) * (δ / (1 - δ)) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; have := sub_pos.2 hg.2; have := hδ.1; positivity
  have ht2 : t ≤ 2 * δ := by
    rw [ht]
    have h1 : δ / (1 - δ) ≤ 2 * δ := by
      rw [div_le_iff₀ h1δ]; nlinarith [hδ.1]
    have h2 : 0 ≤ δ / (1 - δ) := div_nonneg hδ.1.le h1δ.le
    nlinarith [hg.1]
  refine ⟨?_, ?_⟩
  · rw [hqD, ← ht, p.ρ_identities.1]
    have e : (1 - p.η) / (1 - p.α * p.η + t) - (1 - p.η) / (1 - p.α * p.η) =
        -((1 - p.η) * t / ((1 - p.α * p.η + t) * (1 - p.α * p.η))) := by
      generalize p.α * p.η = a at hd ⊢
      have hdt : 0 < 1 - a + t := by linarith
      field_simp
      ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    calc (1 - p.η) * t / ((1 - p.α * p.η + t) * (1 - p.α * p.η)) ≤ t / (1 - p.α * p.η) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ t * (1 - p.α * p.η) ^ 2 * p.η := by have := p.η_pos; positivity
          nlinarith [mul_nonneg ht0 (mul_nonneg ht0 hd.le)]
      _ ≤ 2 * δ / (1 - p.α * p.η) ^ 2 := by gcongr
      _ < η₀ := by rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [abs_of_pos (mul_pos hg.1 hρ1)]
    nlinarith

/-! ### Strength at the revenue-maximising tax and at `δ^*` (Appendix B.4, `appendix:strength`)

Steps 3 and 4 of Lemma B.4, `lem:strength_tax`: the wage falls in the tax, so that
strength still rises at `τ^R` and `τ^R < τ^s`; and at `δ^*`, `h(δ^*) = 1 − γ + αη`, so that
strength rises at `δ^*`, and `δ^* < τ^s`, if and only if `γ > αη`. -/

/-- **RES-57** (Appendix B.4, `appendix:strength`; equation (3), `eq:olig_wage`). For `τ ∈ (0,1)`
and `0 < N < P`, `d/dτ ln w(τ,N;P) = −η/(1−αη) · 1/(1−τ) + (1−ρ) ψ'/ψ(τ)`, i.e. the paper's
`(1−τ) d/dτ ln w = −η/(1−αη) + (1−ρ)(1−τ)ψ'/ψ(τ)`. By (3) (RES-04),
`ln w = 1/(1−αη) · ln(1−τ) + (1−ρ)(ln K + ln ψ(τ) − ln(1−τ))` with `K = ν/((1−ν)(1−η))`, and
`1/(1−αη) − (1−ρ) = η/(1−αη)`. -/
theorem hasDerivAt_log_wage {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    HasDerivAt (fun t ↦ Real.log (p.wage t N P))
      (-(p.η / (1 - p.α * p.η)) / (1 - τ) + (1 - p.ρ) * (p.ψ' / p.ψ τ)) τ := by
  have hP : 0 < P := hN.trans hNP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  obtain ⟨K, hK⟩ : ∃ K, K = (N / P) / (1 - N / P) / (1 - p.η) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  -- `ln w = 1/(1−αη) · ln(1−t) + (1−ρ)(ln K + ln ψ(t) − ln(1−t))` on `(0,1)`
  have hs : ∀ t ∈ Ioo (0 : ℝ) 1, Real.log (p.wage t N P) =
      1 / (1 - p.α * p.η) * Real.log (1 - t) +
        (1 - p.ρ) * (Real.log K + Real.log (p.ψ t) - Real.log (1 - t)) := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hψ := (p.ψ_bounds ⟨ht.1.le, ht.2.le⟩).1
    have e : (N / P) / (1 - N / P) * (p.ψ t / ((1 - p.η) * (1 - t))) = K * p.ψ t / (1 - t) := by
      rw [hK]; field_simp
    rw [p.wage_eq ⟨ht.1.le, ht.2⟩ hN hNP, e, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow h1t, Real.log_rpow (by positivity), Real.log_div (by positivity) h1t.ne',
      Real.log_mul hK0.ne' hψ.ne']
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hψτ := (p.ψ_bounds ⟨hτ.1.le, hτ.2.le⟩).1
  have hd1 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - τ)) τ :=
    ((hasDerivAt_id τ).const_sub 1).log h1τ.ne'
  have hg := (hd1.const_mul (1 / (1 - p.α * p.η))).add
    ((((hasDerivAt_const τ (Real.log K)).add ((p.hasDerivAt_ψ τ).log hψτ.ne')).sub
      hd1).const_mul (1 - p.ρ))
  refine (hg.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    exact hs t ht
  · have hd := p.one_sub_αη_pos.ne'
    rw [p.ρ_identities.1]
    field_simp
    ring

/-- **RES-57**. Under (POP), for `τ ∈ [0,1)`, `−η/(1−αη) + (1−ρ)(1−τ)ψ'/ψ(τ) < 0`: the wage
falls in the tax. As in the paper, `ψ' < 1`, `ψ(τ) ≥ ρ(1−αη)(1−τ)` and `1−ρ ≤ ηρ` under (POP)
(the paper: `(1−ρ)/ρ < η`) bound the second term by `(1−ρ)/(ρ(1−αη)) ≤ η/(1−αη)`, strictly;
this holds for either sign of `ψ'`. -/
theorem wage_slope_neg (hPOP : p.POP) {τ : ℝ} (hτ : τ ∈ Ico 0 1) :
    -(p.η / (1 - p.α * p.η)) + (1 - p.ρ) * ((1 - τ) * (p.ψ' / p.ψ τ)) < 0 := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  obtain ⟨hψ, hψ1, -, -⟩ := p.ψ_bounds ⟨hτ.1, hτ.2.le⟩
  have hd := p.one_sub_αη_pos
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hη := p.η_pos
  have hid := p.ρ_identities.2.1
  have hψ'1 : p.ψ' < 1 := by
    simp only [ψ']; nlinarith [p.γ_pos, p.α_lt_one, p.η_pos]
  -- `ρ < η`, as `(η − ρ)(1−αη) = αη(1−η)`
  have hρη : p.ρ < p.η := by
    have e : (p.η - p.ρ) * (1 - p.α * p.η) = p.α * p.η * (1 - p.η) := by
      linear_combination hid
    have : 0 < (p.η - p.ρ) * (1 - p.α * p.η) := by
      rw [e]; have := sub_pos.2 p.η_lt_one; have := p.α_pos; positivity
    linarith [(mul_pos_iff_of_pos_right hd).mp this]
  rw [hid] at hψ1
  have a1 : (1 - p.ρ) * (1 - τ) * p.ψ' * (1 - p.α * p.η) <
      (1 - p.ρ) * (1 - τ) * (1 - p.α * p.η) := by
    have : 0 < (1 - p.ρ) * (1 - τ) * (1 - p.α * p.η) := by positivity
    nlinarith
  have a2 : 1 - p.ρ ≤ p.η * p.ρ := by
    unfold POP at hPOP
    nlinarith [mul_pos (sub_pos.2 hρη) hρ]
  have a3 : p.η * (p.ρ * (1 - p.α * p.η) * (1 - τ)) ≤ p.η * p.ψ τ :=
    mul_le_mul_of_nonneg_left hψ1 hη.le
  have a4 := mul_le_mul_of_nonneg_right a2 (mul_pos h1τ hd).le
  have key : (1 - p.ρ) * (1 - τ) * p.ψ' * (1 - p.α * p.η) < p.η * p.ψ τ := by nlinarith
  have e : -(p.η / (1 - p.α * p.η)) + (1 - p.ρ) * ((1 - τ) * (p.ψ' / p.ψ τ)) =
      ((1 - p.ρ) * (1 - τ) * p.ψ' * (1 - p.α * p.η) - p.η * p.ψ τ) /
        ((1 - p.α * p.η) * p.ψ τ) := by
    have hd' : 1 - p.η * p.α ≠ 0 := by rw [mul_comm]; exact hd.ne'
    field_simp
    ring
  rw [e]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- **RES-58** (Appendix B.4, `appendix:strength`). Strength falls in the wage at a given
budget: since `s(τ,N) = s(B(τ,N), w(τ,N;P)) = B γ^γ ((1−γ)/w)^(1−γ)` (RES-02), for `τ ∈ (0,1)` and
`0 < N < P`, `d/dτ ln s(τ,N) = d/dτ ln B(τ,N) − (1−γ) d/dτ ln w(τ,N;P)`, with
`d/dτ ln B = (1 − ε_τ(τ))/(τ(1−τ))` (RES-12) and `d/dτ ln w` of RES-57. -/
theorem hasDerivAt_log_barrierStrength_budget_wage {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N)
    (hNP : N < P) :
    HasDerivAt (fun t ↦ Real.log (p.barrierStrength t N P))
      ((1 - p.ετ τ) / (τ * (1 - τ)) -
        (1 - p.γ) * (-(p.η / (1 - p.α * p.η)) / (1 - τ) + (1 - p.ρ) * (p.ψ' / p.ψ τ))) τ := by
  have hγ1 : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hγ := p.γ_pos
  have hs : ∀ t ∈ Ioo (0 : ℝ) 1, Real.log (p.barrierStrength t N P) =
      Real.log (p.budget t N P) + Real.log (p.γ ^ p.γ) +
        (1 - p.γ) * (Real.log (1 - p.γ) - Real.log (p.wage t N P)) := by
    intro t ht
    have hw := (p.wage_spec ⟨ht.1.le, ht.2⟩ hN hNP).2.2.1
    have hB := p.budget_pos ht hN hNP
    rw [barrierStrength, (p.strength_eq hB.le hw).2, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hB.ne' (by positivity), Real.log_rpow hγ,
      Real.log_rpow (by positivity : (0 : ℝ) < (1 - p.γ) / p.wage t N P),
      Real.log_div hγ1.ne' hw.ne']
  have hg := (((p.hasDerivAt_log_barrierProfit_tax hτ hN hNP).2.add_const
    (Real.log (p.γ ^ p.γ))).add
    (((hasDerivAt_const τ (Real.log (1 - p.γ))).sub (p.hasDerivAt_log_wage hτ hN hNP)).const_mul
      (1 - p.γ)))
  refine (hg.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    exact hs t ht
  · ring

/-- **RES-58**. Under (POP), `1 − h(τ^R) > 0`. At `τ^R` the budget is flat (`ε_τ(τ^R) = 1`), so
`d/dτ ln s(τ^R,N) = −(1−γ) d/dτ ln w(τ^R,N;P) > 0` (RES-57); this derivative is also
`(1 − h(τ^R))/τ^R` (RES-07, RES-08). -/
theorem one_sub_scaledBracket_τR_pos (hPOP : p.POP) : 0 < 1 - p.scaledBracket p.τR := by
  obtain ⟨hR, hR1⟩ := p.τR_spec
  have heq := (p.hasDerivAt_log_barrierStrength hR one_pos one_lt_two).unique
    (p.hasDerivAt_log_barrierStrength_budget_wage hR one_pos one_lt_two)
  rw [hR1, sub_self, zero_div, zero_sub, p.one_div_sub_strengthBracket hR.1.ne'] at heq
  have hneg := p.wage_slope_neg hPOP ⟨hR.1.le, hR.2⟩
  have h1τ : 0 < 1 - p.τR := sub_pos.2 hR.2
  have hW : -(p.η / (1 - p.α * p.η)) / (1 - p.τR) + (1 - p.ρ) * (p.ψ' / p.ψ p.τR) =
      (-(p.η / (1 - p.α * p.η)) + (1 - p.ρ) * ((1 - p.τR) * (p.ψ' / p.ψ p.τR))) /
        (1 - p.τR) := by
    field_simp
  have hγ1 : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hpos : 0 < (1 - p.scaledBracket p.τR) / p.τR := by
    rw [heq, hW]
    have := div_neg_of_neg_of_pos hneg h1τ
    nlinarith
  exact (div_pos_iff_of_pos_right hR.1).mp hpos

/-- **RES-58** (Appendix B.4, `appendix:strength`). Under (POP), `τ^R < τ^s`: `h` is strictly
increasing on `[0,1)` with `h(τ^s) = 1` (RES-08), and `h(τ^R) < 1`. -/
theorem τR_lt_τs (hPOP : p.POP) : p.τR < p.τs := by
  obtain ⟨hR, -⟩ := p.τR_spec
  obtain ⟨hs, hs1⟩ := p.τs_spec
  rw [← p.scaledBracket_props.2.2.1.lt_iff_lt ⟨hR.1.le, hR.2⟩ ⟨hs.1.le, hs.2⟩, hs1]
  linarith [p.one_sub_scaledBracket_τR_pos hPOP]

/-- **RES-58**. Under (POP), for `0 < N < P`, strength still rises at the revenue-maximising
tax: `d/dτ s(τ^R,N) = s(τ^R,N)(1 − h(τ^R))/τ^R > 0` (RES-08). -/
theorem deriv_barrierStrength_τR_pos (hPOP : p.POP) {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    0 < deriv (fun t ↦ p.barrierStrength t N P) p.τR := by
  obtain ⟨hR, -⟩ := p.τR_spec
  rw [(p.hasDerivAt_barrierStrength hR hN hNP).deriv, p.one_div_sub_strengthBracket hR.1.ne']
  exact mul_pos (p.barrierStrength_pos hR hN hNP)
    (div_pos (p.one_sub_scaledBracket_τR_pos hPOP) hR.1)

/-- **RES-59** (Appendix B.4, `appendix:strength`). `δ^*` times the bracket of (B.4)
(`eq:dlogstrength`) is `h(δ^*) = 1 − γ + αη`. At `δ^*`, `γδ^* = (1−αη)(1−δ^*)`, hence
`ψ(δ^*) = (1−ν^s)δ^*`, so `h(δ^*) = γη/(1−αη) · δ^*/(1−δ^*) + ψ' = η + ψ'`. -/
theorem scaledBracket_δstar : p.scaledBracket p.δstar = 1 - p.γ + p.α * p.η := by
  have hd := p.one_sub_αη_pos
  have hg := p.γ_pos
  have hD : 0 < 1 + p.γ - p.α * p.η := by linarith
  have hid := p.ρ_identities.2.1
  have hνb : 0 < 1 - p.νbar := by linarith [p.νbar_mem.2, p.ρ_pos]
  have hδ := p.δstar_mem
  have h1δ : 1 - p.δstar = p.γ / (1 + p.γ - p.α * p.η) := by
    rw [δstar]; field_simp; ring
  have hψ : p.ψ p.δstar = (1 - p.νbar) * p.δstar := by
    have e : p.ψ p.δstar = (1 - p.α) * p.η * (1 - p.δstar) + (1 - p.γ) * p.δstar := rfl
    rw [e, h1δ, hid, νbar, δstar]
    field_simp
    ring
  rw [scaledBracket, strengthBracket, hψ, h1δ, δstar]
  field_simp
  simp only [ψ']
  ring

/-- **RES-59**. For `0 < N < P`, `d/dτ s(δ^*,N) = s(δ^*,N) (γ − αη)/δ^*`: the slope of
strength at `δ^*` has the sign of `γ − αη` (RES-08). -/
theorem hasDerivAt_barrierStrength_δstar {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    HasDerivAt (fun t ↦ p.barrierStrength t N P)
      (p.barrierStrength p.δstar N P * ((p.γ - p.α * p.η) / p.δstar)) p.δstar := by
  have h := p.hasDerivAt_barrierStrength p.δstar_mem hN hNP
  rwa [p.one_div_sub_strengthBracket p.δstar_mem.1.ne', p.scaledBracket_δstar,
    show 1 - (1 - p.γ + p.α * p.η) = p.γ - p.α * p.η by ring] at h

/-- **RES-59** (Appendix B.4, `appendix:strength`). For `0 < N < P`, strength rises at `δ^*` if
and only if `γ > αη`. -/
theorem deriv_barrierStrength_δstar_pos_iff {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    0 < deriv (fun t ↦ p.barrierStrength t N P) p.δstar ↔ p.α * p.η < p.γ := by
  have hδ := p.δstar_mem
  rw [(p.hasDerivAt_barrierStrength_δstar hN hNP).deriv,
    mul_pos_iff_of_pos_left (p.barrierStrength_pos hδ hN hNP), div_pos_iff_of_pos_right hδ.1,
    sub_pos]

/-- **RES-59** (Appendix B.4, `appendix:strength`; the footnote to Section 3.3,
`subsec:comparison`). `δ^* < τ^s` if and only if `γ > αη`: `h` is strictly increasing on `[0,1)`
with `h(τ^s) = 1` (RES-08), and `h(δ^*) = 1 − γ + αη`. -/
theorem δstar_lt_τs_iff : p.δstar < p.τs ↔ p.α * p.η < p.γ := by
  obtain ⟨hs, hs1⟩ := p.τs_spec
  have hδ := p.δstar_mem
  rw [← p.scaledBracket_props.2.2.1.lt_iff_lt ⟨hδ.1.le, hδ.2⟩ ⟨hs.1.le, hs.2⟩, hs1,
    p.scaledBracket_δstar]
  constructor <;> intro h <;> linarith

end Params

end DemOlig
