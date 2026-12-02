/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Regimes

/-!
# The contest

Section 4.1 (`subsec:contest_setup`) of the paper: two nations, their armaments, strengths and
incomes, the probability of winning an attack, deterrence, peace and the equilibrium armament.

* A `Contest` holds, for each of the two nations `i : Fin 2`, its set of armaments, its
  peacetime strength and peace income as functions of its armament, its full strength, and its
  payoffs after a war it wins or loses. Deterrence, peace and the equilibrium armament are
  defined for every contest; `i.rev` is the other nation.
* Deterrence is the limit condition of (6) `eq:general_deterrence` as the discount factor tends
  to one (A4): nation `i` is deterred if its peace income is at least the expected payoff of an
  attack. That holding the equilibrium armament is an equilibrium of this limit game (Lemma
  B.5, `lem:equilibrium`, Appendix B.5, `appendix:prize`) is in `Contest/Equilibrium.lean`; the
  discounted game is not formalised (AUD-05).
* `Params.contest` builds the contest of the model from two nations, each given by its regime,
  population and capacity; every pairing of the paper is an instance.
-/

@[expose] public section

namespace DemOlig

open Set

/-- **DEF-19** (Section 4.1, `subsec:contest_setup`). A contest between two nations `i : Fin 2`.
Nation `i` chooses an armament in `arms i`; at the armament `a` its peacetime strength is
`S i a` and its peace income `I i a`; its full strength (at its largest armament) is `sbar i`;
after a war it wins it earns `W i`, after a war it loses `L i`. -/
structure Contest where
  /-- the armaments available to nation `i` -/
  arms : Fin 2 → Set ℝ
  /-- peacetime strength `S_i(a_i)` -/
  S : Fin 2 → ℝ → ℝ
  /-- full strength `s̄_i` -/
  sbar : Fin 2 → ℝ
  /-- peace income `I_i(a_i)` -/
  I : Fin 2 → ℝ → ℝ
  /-- payoff after a war nation `i` wins -/
  W : Fin 2 → ℝ
  /-- payoff after a war nation `i` loses -/
  L : Fin 2 → ℝ

namespace Contest

variable (C : Contest)

/-- **DEF-19**. The probability that nation `i` wins an attack against the armament `aⱼ` of the
other nation: `p_i(aⱼ) = s̄_i/(s̄_i + S_j(aⱼ))`. An attacker mobilises fully and meets the
defender's peacetime army. -/
noncomputable def winProb (i : Fin 2) (aj : ℝ) : ℝ := C.sbar i / (C.sbar i + C.S i.rev aj)

/-- **DEF-20** (Section 4.1, `subsec:contest_setup`, equation (6), `eq:general_deterrence`).
Nation `i` is deterred at the pair of armaments `a`:
`I_i(a_i) ≥ p_i(a_j) W_i + (1 − p_i(a_j)) L_i`. This is the limit of the comparison of peace
and war payoffs as the discount factor tends to one, with indifference resolved against
attacking (A4). AUD-05: the condition is the definition; the discounted game is not
formalised. -/
def Deterred (i : Fin 2) (a : Fin 2 → ℝ) : Prop :=
  C.winProb i (a i.rev) * C.W i + (1 - C.winProb i (a i.rev)) * C.L i ≤ C.I i (a i)

/-- **DEF-20**. A pair of armaments is mutually deterring if both are available and both
nations are deterred. -/
def MutuallyDeterring (a : Fin 2 → ℝ) : Prop := (∀ i, a i ∈ C.arms i) ∧ ∀ i, C.Deterred i a

/-- **DEF-20**. There is peace if a mutually deterring pair exists, and war otherwise. -/
def Peace : Prop := ∃ a, C.MutuallyDeterring a

/-- **DEF-20**. An equilibrium armament is a mutually deterring pair that is componentwise below
every mutually deterring pair. -/
def IsEquilibriumArmament (a : Fin 2 → ℝ) : Prop :=
  C.MutuallyDeterring a ∧ ∀ b, C.MutuallyDeterring b → ∀ i, a i ≤ b i

/-- **DEF-20**. The equilibrium armament is unique if it exists. -/
theorem isEquilibriumArmament_unique {a b : Fin 2 → ℝ} (ha : C.IsEquilibriumArmament a)
    (hb : C.IsEquilibriumArmament b) : a = b :=
  funext fun i ↦ le_antisymm (ha.2 b hb.1 i) (hb.2 a ha.1 i)

/-- **DEF-20**. The equilibrium armament, where it exists. -/
noncomputable def equilibriumArmament : Fin 2 → ℝ := theUnique C.IsEquilibriumArmament

end Contest

/-- **DEF-19**. The regime of a nation: a democracy, or an oligarchy with `N` firms. -/
inductive Regime where
  /-- a democracy -/
  | dem
  /-- an oligarchy with `N` firms -/
  | olig (N : ℝ)

/-- **DEF-19**. A nation: its regime, its population `P` and its capacity `δ`. -/
structure Nation where
  /-- the regime -/
  regime : Regime
  /-- the population -/
  P : ℝ
  /-- the capacity -/
  δ : ℝ

/-- **DEF-19**. The standing restrictions on a nation: `P > 0`, `δ ∈ (0,1)` and, for an
oligarchy, `N ∈ (0,P)`. Outside the capacity race (Lemma B.17, `lem:capacity_race`) both
nations have the same capacity; the contest is defined for any capacities. -/
def Nation.IsAdmissible (n : Nation) : Prop :=
  0 < n.P ∧ n.δ ∈ Ioo 0 1 ∧
    match n.regime with
    | .dem => True
    | .olig N => 0 < N ∧ N < n.P

namespace Params

variable (p : Params)

/-- **DEF-19**. The armaments of a nation: a budget `B ∈ [0, B̄^D]` for a democracy, a tax
`τ ∈ [0, δ]` for an oligarchy. -/
def armaments (n : Nation) : Set ℝ :=
  match n.regime with
  | .dem => Icc 0 (p.demFullBudget n.δ n.P)
  | .olig _ => Icc 0 n.δ

/-- **DEF-19**. Peacetime strength at the armament `a`: `s^D(B)` for a democracy,
`s(τ, N)` for an oligarchy. -/
noncomputable def peaceStrength (n : Nation) (a : ℝ) : ℝ :=
  match n.regime with
  | .dem => p.demStrength n.δ a n.P
  | .olig N => p.barrierStrength a N n.P

/-- **DEF-19**. Full strength: `s̄^D` for a democracy, `s̄^O(N)` for an oligarchy. -/
noncomputable def fullStrength (n : Nation) : ℝ :=
  match n.regime with
  | .dem => p.demFullStrength n.δ n.P
  | .olig N => p.oligFullStrength n.δ N n.P

/-- **DEF-19**. Peace income at the armament `a`: `I^D(B;P)` for a democracy (every citizen),
`Π(τ,N;P)` for an oligarchy (its elite). -/
noncomputable def peaceIncome (n : Nation) (a : ℝ) : ℝ :=
  match n.regime with
  | .dem => p.demIncome n.δ a n.P
  | .olig N => p.barrierProfit a N n.P

/-- **DEF-19**, with DEF-16. The payoff of a nation after a war it wins, in the unified
population `Q`: `I^D(0)` at its capacity for a democracy, `Π(0,N;Q)` for an oligarchy. -/
noncomputable def winPayoff (n : Nation) (Q : ℝ) : ℝ :=
  match n.regime with
  | .dem => p.demIncomeZero n.δ
  | .olig N => p.oligWinPayoff N Q

/-- **DEF-19**, with DEF-16. The payoff of a nation defeated by `victor`, in the unified
population `Q`: `I^D(0)` at the victor's capacity if the victor is a democracy, `w(0,N;Q)` if it
is an oligarchy with `N` firms. -/
noncomputable def defeatPayoff (victor : Nation) (Q : ℝ) : ℝ :=
  match victor.regime with
  | .dem => p.demIncomeZero victor.δ
  | .olig N => p.oligDefeatPayoff N Q

/-- **DEF-19**. The contest between the nations `n 0` and `n 1`: the payoffs after a war are
those of DEF-16 in the population `P₁ + P₂`. -/
noncomputable def contest (n : Fin 2 → Nation) : Contest where
  arms i := p.armaments (n i)
  S i := p.peaceStrength (n i)
  sbar i := p.fullStrength (n i)
  I i := p.peaceIncome (n i)
  W i := p.winPayoff (n i) ((n 0).P + (n 1).P)
  L i := p.defeatPayoff (n i.rev) ((n 0).P + (n 1).P)

/-- **DEF-19** (auxiliary). For `δ ∈ (0,1)` and `P > 0`, the full democratic budget is
positive: `B̄^D = δPw^D/((1−αη)(1−δ) + δ(1−γ)) > 0`. -/
theorem demFullBudget_pos {δ P : ℝ} (hδ : δ ∈ Ioo 0 1) (hP : 0 < P) :
    0 < p.demFullBudget δ P := by
  have hw := p.demWage_pos hδ.2
  have hD := (p.demDenom_pos_eq hδ).1
  have := hδ.1
  rw [demFullBudget]
  positivity

/-- **DEF-19** (auxiliary). The zero armament is available to an admissible nation. -/
theorem zero_mem_armaments {n : Nation} (hn : n.IsAdmissible) : 0 ∈ p.armaments n := by
  obtain ⟨r, P, δ⟩ := n
  obtain ⟨hP, hδ, -⟩ := hn
  cases r with
  | dem => exact ⟨le_rfl, (p.demFullBudget_pos hδ hP).le⟩
  | olig N => exact ⟨le_rfl, hδ.1.le⟩

/-- **DEF-19** (auxiliary). Every available armament is nonnegative, so the zero armament lies
below every armament. -/
theorem nonneg_of_mem_armaments {n : Nation} {a : ℝ} (ha : a ∈ p.armaments n) : 0 ≤ a := by
  obtain ⟨r, P, δ⟩ := n
  cases r with
  | dem => exact ha.1
  | olig N => exact ha.1

/-- **DEF-19**. The full strength of an admissible nation is positive. A democracy's is
`s̄^D = s(δ, N^D(B̄^D))` with `N^D(B̄^D)/P = ν^D ∈ (0,1)` (RES-11, RES-10); an oligarchy's is
`s(δ, N)` with `0 < N < P` (RES-07). -/
theorem fullStrength_pos {n : Nation} (hn : n.IsAdmissible) : 0 < p.fullStrength n := by
  obtain ⟨r, P, δ⟩ := n
  obtain ⟨hP, hδ, hr⟩ := hn
  cases r with
  | dem =>
    obtain ⟨h1, h2, -⟩ := p.νD_eq hδ hP
    have hN : 0 < p.demFirms δ (p.demFullBudget δ P) P := by
      rw [← div_pos_iff_of_pos_right hP, h1]; exact h2.1
    have hNP : p.demFirms δ (p.demFullBudget δ P) P < P := by
      rw [← div_lt_one hP, h1]; exact h2.2
    change 0 < p.demFullStrength δ P
    rw [(p.demStrength_eq hδ hP (p.demFullBudget_pos hδ hP).le le_rfl).2.1]
    exact p.barrierStrength_pos hδ hN hNP
  | olig N => exact p.barrierStrength_pos hδ hr.1 hr.2

end Params

end DemOlig
