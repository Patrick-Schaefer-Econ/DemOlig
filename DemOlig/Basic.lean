/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameters, assumptions and conventions

The technology parameters `α, η, γ` of Section 2.1 (`subsec:technology`) and Section 2.2
(`subsubsec:military_budgets`) with assumption A1, the quantities derived from them alone, and
assumption (POP). The conventions that concern the reader of a statement are these.

* **Parameters.** A value `p : Params` is a choice of `α, η, γ` together with the proofs of
  A1, `α, η, γ ∈ (0,1)`. Every statement is about an arbitrary `p : Params`, so A1 never
  appears as a hypothesis. The discount factor `β` of A1 does not occur: peace is the limit
  condition as `β → 1` (A4, `eq:general_deterrence`), built into the definition of deterrence.
* **The other assumptions.** (POP) is a named predicate (`Params.POP` here), taken as a
  hypothesis exactly where a proof uses it. A3
  (`0 < δ ≤ τ^s`) and A5 (free exit, `w ≤ Π`) are written out as inequalities in the
  hypotheses. A7 and A8 (equal populations, identical oligarchies) are encoded by using one
  variable for the common population (and firm number), as the paper does.
* **Numbers.** Populations, firm numbers, taxes, wages and budgets are real numbers; periods are
  natural numbers.
* **Junk values.** Definitions are total: outside the paper's domain they return values that
  mean nothing (`x / 0 = 0`, `Real.log 0 = 0`, real powers of negative numbers). Every theorem
  carries the paper's domain as explicit hypotheses (`τ ∈ Set.Ico 0 1`, `0 < N`, `N < P`, ...),
  and no statement depends on a junk value.
* **Objects defined by a property.** An object the paper defines as "the unique `x` with ..."
  (an equilibrium wage, the value of a firm's problem, the peak `τ^s`) is defined with
  `theUnique` below, and its closed form is a theorem. A wrong closed form therefore fails to
  be proved instead of silently changing what later statements are about.
-/

@[expose] public section

namespace DemOlig

/-- The unique `x` with `q x` if there is exactly one, and the default value (`0` for `ℝ`)
otherwise. The default is a junk value: every theorem about `theUnique q` assumes or proves
that `q` has exactly one solution. -/
noncomputable def theUnique {X : Type*} [Inhabited X] (q : X → Prop) : X := by
  classical
  exact if h : ∃! x, q x then h.exists.choose else default

theorem theUnique_spec {X : Type*} [Inhabited X] {q : X → Prop} (h : ∃! x, q x) :
    q (theUnique q) := by
  classical
  simp only [theUnique, h, ↓reduceDIte]
  exact h.exists.choose_spec

theorem theUnique_eq {X : Type*} [Inhabited X] {q : X → Prop} (h : ∃! x, q x) {y : X}
    (hy : q y) : theUnique q = y :=
  h.unique (theUnique_spec h) hy

/-- **DEF-01** (Section 2.1, `subsec:technology`; Section 2.2, `subsubsec:military_budgets`).
The technology parameters `α` (capital share in the firm's input bundle), `η` (returns to
scale of the firm) and `γ` (capital share of the army), with assumption A1:
`α, η, γ ∈ (0,1)`. -/
structure Params where
  /-- capital share of the firm's input bundle -/
  α : ℝ
  /-- returns to scale of the firm -/
  η : ℝ
  /-- capital share of the army -/
  γ : ℝ
  α_pos : 0 < α
  α_lt_one : α < 1
  η_pos : 0 < η
  η_lt_one : η < 1
  γ_pos : 0 < γ
  γ_lt_one : γ < 1

namespace Params

variable (p : Params)

/-- **DEF-01** (Section 2.1, `subsec:technology`). The wage share
`ρ = (1−α)η / (1−αη)`. -/
noncomputable def ρ : ℝ := (1 - p.α) * p.η / (1 - p.α * p.η)

/-- **DEF-01**. The denominator of `ρ` is positive: `0 < 1−αη`. -/
theorem one_sub_αη_pos : 0 < 1 - p.α * p.η := by
  nlinarith [p.α_lt_one, p.η_lt_one, p.α_pos, p.η_pos]

/-- **DEF-01**. `ρ ∈ (0,1)`. -/
theorem ρ_pos : 0 < p.ρ :=
  div_pos (mul_pos (by linarith [p.α_lt_one]) p.η_pos) p.one_sub_αη_pos

/-- **DEF-01**. `ρ ∈ (0,1)`. -/
theorem ρ_lt_one : p.ρ < 1 := by
  rw [ρ, div_lt_one p.one_sub_αη_pos]
  linarith [p.η_lt_one]

/-- **DEF-01**. The identities that follow from the definition of `ρ`:
`1−ρ = (1−η)/(1−αη)`, `(1−α)η = ρ(1−αη)`, `(1−ρ)(1−αη) = 1−η`,
`ρ/(1−ρ) = (1−α)η/(1−η)` and `(1−ρ)/(1−η) = 1/(1−αη)`. -/
theorem ρ_identities :
    1 - p.ρ = (1 - p.η) / (1 - p.α * p.η) ∧
    (1 - p.α) * p.η = p.ρ * (1 - p.α * p.η) ∧
    (1 - p.ρ) * (1 - p.α * p.η) = 1 - p.η ∧
    p.ρ / (1 - p.ρ) = (1 - p.α) * p.η / (1 - p.η) ∧
    (1 - p.ρ) / (1 - p.η) = 1 / (1 - p.α * p.η) := by
  have hd := p.one_sub_αη_pos.ne'
  have hη : 1 - p.η ≠ 0 := (sub_pos.2 p.η_lt_one).ne'
  have h1 : 1 - p.ρ = (1 - p.η) / (1 - p.α * p.η) := by
    rw [ρ]; field_simp; ring
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [ρ]; field_simp
  · rw [h1, div_mul_cancel₀ _ hd]
  · rw [h1, ρ]; field_simp
  · rw [h1]; field_simp

/-- **DEF-06** (Section 2.3, `subsec:eq_policy`, equation (3), `eq:olig_wage`). The total
labour share `ψ(τ) = (1−α)η(1−τ) + (1−γ)τ`. -/
noncomputable def ψ (τ : ℝ) : ℝ := (1 - p.α) * p.η * (1 - τ) + (1 - p.γ) * τ

/-- **DEF-06**. The slope of `ψ`, `ψ' = (1−γ) − (1−α)η`. -/
noncomputable def ψ' : ℝ := (1 - p.γ) - (1 - p.α) * p.η

/-- **DEF-06**. On `[0,1]`: `ψ(τ) > 0`, `ψ(τ) ≥ (1−α)η(1−τ)` with equality only at `τ = 0`,
and `ψ(τ) ≥ ψ(0)(1−τ)`. -/
theorem ψ_bounds {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    0 < p.ψ τ ∧ (1 - p.α) * p.η * (1 - τ) ≤ p.ψ τ ∧
    ((1 - p.α) * p.η * (1 - τ) = p.ψ τ → τ = 0) ∧
    p.ψ 0 * (1 - τ) ≤ p.ψ τ := by
  obtain ⟨h0, h1⟩ := hτ
  have ha : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  simp only [ψ, mul_zero, add_zero, sub_zero, mul_one]
  refine ⟨?_, by nlinarith, fun h => ?_, by nlinarith⟩
  · rcases h0.eq_or_lt with rfl | h0
    · simpa using ha
    · nlinarith
  · exact (mul_eq_zero.1 (by linarith : (1 - p.γ) * τ = 0)).resolve_left hg.ne'

/-- **DEF-06**. For every `τ`: `ψ(0) = (1−α)η`, `ψ(τ) = ψ(0)(1−τ) + (1−γ)τ`,
`ψ(τ) − τψ' = (1−α)η` and `ψ(τ) + (1−τ)ψ' = 1−γ`. -/
theorem ψ_identities (τ : ℝ) :
    p.ψ 0 = (1 - p.α) * p.η ∧
    p.ψ τ = p.ψ 0 * (1 - τ) + (1 - p.γ) * τ ∧
    p.ψ τ - τ * p.ψ' = (1 - p.α) * p.η ∧
    p.ψ τ + (1 - τ) * p.ψ' = 1 - p.γ := by
  simp only [ψ, ψ']
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **DEF-07** (Section 2.3, `subsec:eq_policy`, equation (4), `eq:strength-scale`). The
strength-maximising elite share `ν^s = γ(1−ρ)`. -/
noncomputable def νbar : ℝ := p.γ * (1 - p.ρ)

/-- **DEF-07**. `ν^s ∈ (0, 1−ρ)`. -/
theorem νbar_mem : p.νbar ∈ Set.Ioo 0 (1 - p.ρ) := by
  have h := sub_pos.2 p.ρ_lt_one
  exact ⟨mul_pos p.γ_pos h, by rw [νbar]; nlinarith [p.γ_lt_one]⟩

/-- **DEF-09** (Section 2.4, `subsec:timing`, condition (POP)). Assumption A2:
`ρ ≥ 4/5`. -/
def POP : Prop := 4 / 5 ≤ p.ρ

/-- The parameters `p` with the army's capital share replaced by `g ∈ (0,1)`, `α` and `η`
unchanged. Used where the paper varies `γ` (Proposition 1, `prop:strength`); `ρ` does not
change. -/
def withγ (g : ℝ) (hg : g ∈ Set.Ioo 0 1) : Params :=
  { p with γ := g, γ_pos := hg.1, γ_lt_one := hg.2 }

/-- The parameters `p` with the firm's returns to scale replaced by `e ∈ (0,1)`, `α` and `γ`
unchanged. Used where the paper varies `η` (Proposition 3, `prop:symmetric_peace`, part 2);
`ρ` changes with `η`. -/
def withη (e : ℝ) (he : e ∈ Set.Ioo 0 1) : Params :=
  { p with η := e, η_pos := he.1, η_lt_one := he.2 }

end Params

end DemOlig
