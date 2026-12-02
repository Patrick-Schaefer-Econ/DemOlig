/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.Setup
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# The contest as a game: the limit game and its equilibria

Lemma B.5 (`lem:equilibrium`, Appendix B.5, `appendix:prize`) in the game of Section 4.1
(`subsec:contest_setup`) obtained as the discount factor tends to one, the *limit game*. This file
is abstract: it works on an arbitrary `Contest` (DEF-19) under the hypotheses (G1)–(G4), the claim
of step `step:lem:equilibrium:hyp`; `Contest/EquilibriumPairings.lean` instantiates it at the
pairings of the paper.

* **The game** (DEF-32). Nations alternate; nation `i` moves first, in period `0`. The *state* at
  a move is the armament the rival currently holds. The mover either holds an armament until its
  next move or attacks; an attack ends the game with the lottery of the war. A peace that never
  ends pays each nation the lim inf of its average peace income (in `EReal`, so that no junk
  value of a lim inf on `ℝ` enters).
* **Rules.** A rule of a nation gives its action at its `k`-th move as a function of the state.
  A Markov strategy is a rule that ignores `k`; a deviation, a sequence of actions, is a rule that
  ignores the state. As the game is deterministic before a war, a sequence of actions covers
  every strategy of the deviator, however it depends on the history.
* **Equilibrium** (DEF-33). No mover gains, from any state, by any sequence of its own actions.
  The claims about *every* equilibrium at peace are stated for peaceful paths on which no mover
  gains by attacking, so they cover Nash, subgame perfect and Markov perfect equilibria alike.
* **The steps** (STEP-41 to STEP-45) are steps 3 to 7 of the proof of Lemma B.5
  (`lem:equilibrium`); steps 1 and 2 (STEP-40 and STEP-46, the pairings satisfy the
  hypotheses) are in `Contest/EquilibriumPairings.lean`.
* **A test of the definitions.** In a small contest that satisfies (G1)–(G4) and has no
  mutually deterring pair, the profile "hold the full army and attack whenever (6) fails
  there" is not an equilibrium: a mover deterred by a rival's army
  below full strength waits, and is then attacked at worse odds than its own attack now.
-/

@[expose] public section

namespace DemOlig

open Set Filter

namespace Contest

/-! ### The limit game -/

/-- **DEF-32** (Section 4.1, `subsec:contest_setup`). An action of the mover: hold the armament
`x` from this period until its next move, or attack. -/
inductive Action where
  /-- hold the armament `x` until the next move -/
  | hold (x : ℝ)
  /-- attack: a war starts and ends the game -/
  | attack

/-- **DEF-32**. Whether an action is the attack. -/
def Action.isAttack : Action → Bool
  | .hold _ => false
  | .attack => true

/-- **DEF-32**. A rule of a nation: its action at its `k`-th move (`k = 0, 1, …`) as a function of
the state, the rival's current armament. A Markov strategy ignores `k`; a deviation, a sequence of
actions, ignores the state. -/
abbrev Rule := ℕ → ℝ → Action

/-- **DEF-32**. The mover of period `t` when nation `i` moves first: `i` in the even periods, the
other nation in the odd ones. -/
def mover (i : Fin 2) (t : ℕ) : Fin 2 := if t % 2 = 0 then i else i.rev

/-- **DEF-32**. The armament an action leaves the mover with; after an attack (the game is over)
the value is irrelevant and is taken to be `d`. -/
def Action.armOr : Action → ℝ → ℝ
  | .hold x, _ => x
  | .attack, d => d

/-- **DEF-32**. The state of period `t`, the armament held by the nation that does not move in
period `t`, when nation `i` moves first from the state `y` and the nations follow the rules `g`:
`y` in period `0`, then the armament chosen in the period before. -/
def state (g : Fin 2 → Rule) (i : Fin 2) (y : ℝ) : ℕ → ℝ
  | 0 => y
  | t + 1 => (g (mover i t) (t / 2) (state g i y t)).armOr (state g i y t)

/-- **DEF-32**. The action taken in period `t`: that of the mover of period `t` at its
`(t/2)`-th move, in the state of period `t`. -/
def action (g : Fin 2 → Rule) (i : Fin 2) (y : ℝ) (t : ℕ) : Action :=
  g (mover i t) (t / 2) (state g i y t)

/-- **DEF-32**. The armament nation `n` holds in period `t` while no war has started: the one the
mover has just chosen, and the state for the other nation. -/
def held (g : Fin 2 → Rule) (i : Fin 2) (y : ℝ) (n : Fin 2) (t : ℕ) : ℝ :=
  if mover i t = n then state g i y (t + 1) else state g i y t

/-- **DEF-32**. The long-run average of a sequence of incomes `u`: the lim inf, as `T → ∞`, of
the average over the first `T + 1` periods, in `EReal`. -/
noncomputable def longRunAverage (u : ℕ → ℝ) : EReal :=
  liminf (fun T : ℕ ↦ (((∑ t ∈ Finset.range (T + 1), u t) / (T + 1) : ℝ) : EReal)) atTop

variable (C : Contest)

/-- **DEF-32**. The lottery `ℓ_i(y) = p_i(y) W_i + (1 − p_i(y)) L_i` of an attack by nation `i`
on the armament `y` of the other nation: the left-hand side of (6), `eq:general_deterrence`. -/
noncomputable def lottery (i : Fin 2) (y : ℝ) : ℝ :=
  C.winProb i y * C.W i + (1 - C.winProb i y) * C.L i

/-- **DEF-32**. The lottery `d_i(x)` of nation `i` when the other nation attacks its armament `x`:
`i` wins with probability `1 − p_j(x) = S_i(x)/(S_i(x) + s̄_j)`. -/
noncomputable def defence (i : Fin 2) (x : ℝ) : ℝ :=
  C.winProb i.rev x * C.L i + (1 - C.winProb i.rev x) * C.W i

open Classical in
/-- **DEF-32**. The payoff of nation `n` when nation `i` moves first from the state `y` and the
nations follow the rules `g`. If a war starts, in the first period `t` with an attack, the
attacker earns its lottery against the state of period `t` and the defender its lottery as
defender; if no war ever starts, each nation earns the long-run average of its peace incomes. -/
noncomputable def payoff (g : Fin 2 → Rule) (i : Fin 2) (y : ℝ) (n : Fin 2) : EReal :=
  if h : ∃ t, (action g i y t).isAttack then
    if mover i (Nat.find h) = n then (C.lottery n (state g i y (Nat.find h)) : EReal)
    else (C.defence n (state g i y (Nat.find h)) : EReal)
  else longRunAverage fun t ↦ C.I n (held g i y n t)

/-- **DEF-32**. The actions available to nation `i`: an armament in its set, or the attack. -/
def Allowed (i : Fin 2) : Action → Prop
  | .hold x => x ∈ C.arms i
  | .attack => True

/-- **DEF-32**. A (pure) Markov strategy of nation `i`: a map from the states, the armaments of
the other nation, to the available actions. -/
def IsStrategy (i : Fin 2) (f : ℝ → Action) : Prop := ∀ y ∈ C.arms i.rev, C.Allowed i (f y)

/-- **DEF-32**. The rules of a profile of Markov strategies. -/
def markov (f : Fin 2 → ℝ → Action) : Fin 2 → Rule := fun n _ ↦ f n

/-- **DEF-32**. The rules when nation `i` deviates from the profile `f` by the sequence of actions
`z` (`z k` at its `k`-th move) and the other nation keeps its strategy. -/
def deviate (f : Fin 2 → ℝ → Action) (i : Fin 2) (z : ℕ → Action) : Fin 2 → Rule :=
  Function.update (markov f) i fun k _ ↦ z k

/-! ### Equilibrium -/

/-- **DEF-33** (Lemma B.5, `lem:equilibrium`). A profile of Markov strategies is an equilibrium
of the limit game if no mover gains by deviating in any state: for every nation `i`, every state
`y` in the armaments of the other nation and every sequence `z` of available actions of `i`,
`U_i(z, f_j | i, y) ≤ U_i(f | i, y)`. As the payoffs do not depend on any finite number of
periods, this is Markov perfection. -/
def IsEquilibrium (f : Fin 2 → ℝ → Action) : Prop :=
  (∀ i, C.IsStrategy i (f i)) ∧
    ∀ i, ∀ y ∈ C.arms i.rev, ∀ z : ℕ → Action, (∀ k, C.Allowed i (z k)) →
      C.payoff (deviate f i z) i y i ≤ C.payoff (markov f) i y i

/-- **DEF-33**. A peaceful path when nation `i` moves first: armaments `a t n ∈ A_n` in every
period, where from period `1` on the nation that does not move keeps its armament. -/
def IsPeacefulPath (i : Fin 2) (a : ℕ → Fin 2 → ℝ) : Prop :=
  (∀ t n, a t n ∈ C.arms n) ∧ ∀ t, a (t + 1) (mover i (t + 1)).rev = a t (mover i (t + 1)).rev

/-- **DEF-33**. On the peaceful path `a`, no mover gains by attacking: the lottery of an attack
on the rival's armament in any period at which it moves is at most its long-run average on the
path. -/
def NoGainByAttacking (i : Fin 2) (a : ℕ → Fin 2 → ℝ) : Prop :=
  ∀ t, (C.lottery (mover i t) (a t (mover i t).rev) : EReal) ≤
    longRunAverage fun s ↦ C.I (mover i t) (a s (mover i t))

/-- **DEF-33**. The pair of armaments in which nation `i` holds `x` and the other nation `y`. -/
def pair (i : Fin 2) (x y : ℝ) : Fin 2 → ℝ := fun n ↦ if n = i then x else y

open Classical in
/-- **DEF-33**. The profile of part 1 of Lemma B.5 (`lem:equilibrium`) at the pair `a`: facing
the armament `y`, nation `i` holds `a i` if it is deterred at `(a i, y)`, and attacks otherwise.
At the full armaments it is the profile "hold the full army and attack whenever (6) fails
there". -/
noncomputable def peaceProfile (a : Fin 2 → ℝ) : Fin 2 → ℝ → Action :=
  fun i y ↦ if C.Deterred i (pair i (a i) y) then .hold (a i) else .attack

/-- **DEF-33**. The profile of part 3 of Lemma B.5 (`lem:equilibrium`): each nation attacks at
every move. -/
def attackProfile : Fin 2 → ℝ → Action := fun _ _ ↦ .attack

/-- **DEF-33**. The infimum of the armaments that nation `n` chooses at its moves on the path
`a` from the first mover `i`. -/
noncomputable def pathInf (i : Fin 2) (a : ℕ → Fin 2 → ℝ) (n : Fin 2) : ℝ :=
  sInf {x | ∃ t, mover i t = n ∧ a t n = x}

/-- **DEF-33**. Deterrence (DEF-20) in terms of the lottery: `I_i(a_i) ≥ ℓ_i(a_j)`. -/
theorem deterred_iff (i : Fin 2) (a : Fin 2 → ℝ) :
    C.Deterred i a ↔ C.lottery i (a i.rev) ≤ C.I i (a i) := Iff.rfl

/-! ### The hypotheses (G1)–(G4) -/

/-- **DEF-32**. The hypotheses (G1)–(G3) on a contest (step `step:lem:equilibrium:hyp` of Lemma
B.5, `lem:equilibrium`): (G1) the armament sets are nonempty and compact; (G2) the peace income
is continuous and weakly decreasing on them; (G3) the peacetime strength is continuous on them
and lies in `[0, s̄_i]`, and `s̄_i > 0`. (G4), victory pays at least as much as defeat, is
`C.L i ≤ C.W i`, a hypothesis of its own. -/
structure IsRegular : Prop where
  arms_nonempty : ∀ i, (C.arms i).Nonempty
  arms_compact : ∀ i, IsCompact (C.arms i)
  I_continuousOn : ∀ i, ContinuousOn (C.I i) (C.arms i)
  I_antitoneOn : ∀ i, AntitoneOn (C.I i) (C.arms i)
  S_continuousOn : ∀ i, ContinuousOn (C.S i) (C.arms i)
  sbar_pos : ∀ i, 0 < C.sbar i
  S_nonneg : ∀ i, ∀ x ∈ C.arms i, 0 ≤ C.S i x
  S_le_sbar : ∀ i, ∀ x ∈ C.arms i, C.S i x ≤ C.sbar i

/-! ### Facts about the play -/

/-- **DEF-32**. The other nation of `Fin 2` is not the nation itself. -/
theorem rev_ne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide

/-- **DEF-32**. A nation other than `i` is `i.rev`. -/
theorem eq_rev_of_ne {i n : Fin 2} (h : n ≠ i) : n = i.rev := by
  revert h; fin_cases i <;> fin_cases n <;> decide

/-- **DEF-32**. A nation whose other nation is not `i` is `i`. -/
theorem eq_of_rev_ne {i m : Fin 2} (h : m.rev ≠ i) : m = i := by
  by_contra h'
  exact h (by rw [eq_rev_of_ne h', Fin.rev_rev])

/-- **DEF-32**. A statement about both nations follows from the statements about `i` and
`i.rev`. -/
theorem forall_of_rev {P : Fin 2 → Prop} (i : Fin 2) (h₁ : P i) (h₂ : P i.rev) : ∀ k, P k := by
  intro k
  by_cases hk : k = i
  · rw [hk]; exact h₁
  · rw [eq_rev_of_ne hk]; exact h₂

/-- **DEF-32**. The first mover moves in period `0`. -/
theorem mover_zero (i : Fin 2) : mover i 0 = i := by simp [mover]

/-- **DEF-32**. The other nation moves in period `1`. -/
theorem mover_one (i : Fin 2) : mover i 1 = i.rev := by simp [mover]

/-- **DEF-32**. The nations alternate. -/
theorem mover_succ (i : Fin 2) (t : ℕ) : mover i (t + 1) = (mover i t).rev := by
  unfold mover
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have h' : (t + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (t + 1) % 2 = 0 := by omega
    simp [h, h', Fin.rev_rev]

/-- **DEF-32**. Every nation moves in some period. -/
theorem exists_mover (i n : Fin 2) : ∃ t, mover i t = n := by
  by_cases h : n = i
  · exact ⟨0, by rw [mover_zero, h]⟩
  · exact ⟨1, by rw [mover_one, eq_rev_of_ne h]⟩

/-- **DEF-32**. The state after period `t` is the armament the action of period `t` leaves. -/
theorem state_succ (g : Fin 2 → Rule) (i : Fin 2) (y : ℝ) (t : ℕ) :
    state g i y (t + 1) = (action g i y t).armOr (state g i y t) := rfl

/-- **DEF-32**. After the mover holds `x`, the state is `x`. -/
theorem state_succ_of_hold {g : Fin 2 → Rule} {i : Fin 2} {y x : ℝ} {t : ℕ}
    (h : action g i y t = .hold x) : state g i y (t + 1) = x := by
  rw [state_succ, h]; rfl

/-- **DEF-32**. An action that is not the attack holds some armament. -/
theorem Action.exists_hold {a : Action} (h : ¬ a.isAttack) : ∃ x, a = .hold x := by
  cases a with
  | hold x => exact ⟨x, rfl⟩
  | attack => exact absurd rfl h

/-- **DEF-32**. Holding an armament is not the attack. -/
theorem Action.not_isAttack_hold (x : ℝ) : ¬ (Action.hold x).isAttack := by
  simp [Action.isAttack]

/-- **DEF-32**. Under a deviation, the deviator's action at a period at which it moves is the
action of its sequence. -/
theorem action_deviate_self (f : Fin 2 → ℝ → Action) (i : Fin 2) (z : ℕ → Action) (y : ℝ)
    {t : ℕ} (ht : mover i t = i) : action (deviate f i z) i y t = z (t / 2) := by
  simp only [action, deviate, ht, Function.update_self]

/-- **DEF-32**. Under a deviation, the other nation plays its Markov strategy. -/
theorem action_deviate_other (f : Fin 2 → ℝ → Action) (i : Fin 2) (z : ℕ → Action) (y : ℝ)
    {t : ℕ} (ht : mover i t ≠ i) :
    action (deviate f i z) i y t = f (mover i t) (state (deviate f i z) i y t) := by
  simp only [action, deviate, Function.update_of_ne ht, markov]

/-- **DEF-32**. The armament nation `i` holds in a period is one it chose at a move. -/
theorem held_self (g : Fin 2 → Rule) (i : Fin 2) (y : ℝ) (t : ℕ) :
    ∃ s, mover i s = i ∧ held g i y i t = state g i y (s + 1) := by
  unfold held
  split_ifs with hm
  · exact ⟨t, hm, rfl⟩
  · cases t with
    | zero => exact absurd (mover_zero i) hm
    | succ s => exact ⟨s, eq_of_rev_ne (by rwa [← mover_succ]), rfl⟩

/-- **DEF-32**. The payoff when the first attack is in period `t`. -/
theorem payoff_of_first {g : Fin 2 → Rule} {i : Fin 2} {y : ℝ} {t : ℕ}
    (ht : (action g i y t).isAttack) (hlt : ∀ s < t, ¬ (action g i y s).isAttack) (n : Fin 2) :
    C.payoff g i y n = if mover i t = n then (C.lottery n (state g i y t) : EReal)
      else (C.defence n (state g i y t) : EReal) := by
  have hex : ∃ t, (action g i y t).isAttack := ⟨t, ht⟩
  have hf : Nat.find hex = t := (Nat.find_eq_iff hex).2 ⟨ht, hlt⟩
  simp only [payoff, hex, ↓reduceDIte, hf]

/-- **DEF-32**. The payoff of a play without war. -/
theorem payoff_of_noAttack {g : Fin 2 → Rule} {i : Fin 2} {y : ℝ}
    (h : ∀ t, ¬ (action g i y t).isAttack) (n : Fin 2) :
    C.payoff g i y n = longRunAverage fun t ↦ C.I n (held g i y n t) := by
  have hex : ¬ ∃ t, (action g i y t).isAttack := fun ⟨t, ht⟩ ↦ h t ht
  simp only [payoff, hex, ↓reduceDIte]

/-- **DEF-32**. If the first mover attacks at once, it earns the lottery of its attack on the
state. -/
theorem payoff_of_attack_zero (g : Fin 2 → Rule) (i : Fin 2) (y : ℝ)
    (h : action g i y 0 = .attack) : C.payoff g i y i = C.lottery i y := by
  have hex : ∃ t, (action g i y t).isAttack := ⟨0, by rw [h]; rfl⟩
  have h0 : Nat.find hex = 0 := (Nat.find_eq_zero hex).2 (by rw [h]; rfl)
  simp only [payoff, hex, ↓reduceDIte, h0, mover, Nat.zero_mod, ↓reduceIte]
  rfl

/-- **DEF-32**. If the first mover holds `x` and the other nation then attacks, the first mover
earns its lottery as defender at `x`. -/
theorem payoff_of_hold_attack (g : Fin 2 → Rule) (i : Fin 2) (y x : ℝ)
    (h0 : action g i y 0 = .hold x) (h1 : action g i y 1 = .attack) :
    C.payoff g i y i = C.defence i x := by
  have hex : ∃ t, (action g i y t).isAttack := ⟨1, by rw [h1]; rfl⟩
  have hf : Nat.find hex = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by rw [h1]; rfl, fun n hn ↦ ?_⟩
    obtain rfl : n = 0 := by omega
    rw [h0]; simp [Action.isAttack]
  have hs : state g i y 1 = x := by
    change (action g i y 0).armOr y = x
    rw [h0]; rfl
  have hm : mover i 1 ≠ i := by simp only [mover]; exact rev_ne i
  simp only [payoff, hex, ↓reduceDIte, hf, hs, hm, ↓reduceIte]

/-! ### The long-run average -/

/-- **DEF-32**. A constant income `c` has the long-run average `c`. -/
theorem longRunAverage_const {u : ℕ → ℝ} {c : ℝ} (hu : ∀ t, u t = c) :
    longRunAverage u = c := by
  have h : (fun T : ℕ ↦ (((∑ t ∈ Finset.range (T + 1), u t) / (T + 1) : ℝ) : EReal)) =
      fun _ ↦ (c : EReal) := by
    funext T
    congr 1
    have hT : (T : ℝ) + 1 ≠ 0 := by positivity
    simp only [hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact mul_div_cancel_left₀ c hT
  rw [longRunAverage, h, liminf_const]

/-- **DEF-32**. An income that is at most `c` from period `1` on has a long-run average of at
most `c`: a single period has no weight. -/
theorem longRunAverage_le {u : ℕ → ℝ} {c : ℝ} (hu : ∀ t, 1 ≤ t → u t ≤ c) :
    longRunAverage u ≤ c := by
  have hlim : Tendsto (fun T : ℕ ↦ ((c + (u 0 - c) * (1 / ((T : ℝ) + 1)) : ℝ) : EReal)) atTop
      (nhds (c : EReal)) := by
    apply EReal.tendsto_coe.2
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (u 0 - c)).const_add c
    simpa only [mul_zero, add_zero] using this
  rw [longRunAverage, ← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun T ↦ ?_)
  rw [EReal.coe_le_coe_iff]
  have hsum : ∑ t ∈ Finset.range (T + 1), u t ≤ u 0 + T * c := by
    rw [Finset.sum_range_succ']
    have h : ∑ t ∈ Finset.range T, u (t + 1) ≤ ∑ _t ∈ Finset.range T, c :=
      Finset.sum_le_sum fun t _ ↦ hu (t + 1) (by omega)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    linarith
  have hT : (0 : ℝ) < T + 1 := by positivity
  have h1 : 1 / ((T : ℝ) + 1) * (T + 1) = 1 := one_div_mul_cancel hT.ne'
  rw [div_le_iff₀ hT]
  calc ∑ t ∈ Finset.range (T + 1), u t ≤ u 0 + T * c := hsum
    _ = c * (T + 1) + (u 0 - c) * (1 / ((T : ℝ) + 1) * (T + 1)) := by rw [h1]; ring
    _ = (c + (u 0 - c) * (1 / ((T : ℝ) + 1))) * (T + 1) := by ring

/-! ### Deterrence at pairs -/

/-- **DEF-33**. The pair `(x, y)` gives nation `i` the armament `x`. -/
theorem pair_self (i : Fin 2) (x y : ℝ) : pair i x y i = x := by simp [pair]

/-- **DEF-33**. The pair `(x, y)` gives the other nation the armament `y`. -/
theorem pair_rev (i : Fin 2) (x y : ℝ) : pair i x y i.rev = y := by simp [pair, rev_ne]

/-- **DEF-33**. Nation `i` is deterred at `(x, y)` iff `ℓ_i(y) ≤ I_i(x)`. -/
theorem deterred_pair (i : Fin 2) (x y : ℝ) :
    C.Deterred i (pair i x y) ↔ C.lottery i y ≤ C.I i x := by
  rw [deterred_iff, pair_self, pair_rev]

/-- **DEF-32**. Under (G3) the odds of an attack have a positive denominator. -/
theorem winProb_den_pos (hC : C.IsRegular) {i : Fin 2} {y : ℝ} (hy : y ∈ C.arms i.rev) :
    0 < C.sbar i + C.S i.rev y := by
  have := hC.S_nonneg i.rev y hy
  have := hC.sbar_pos i
  linarith

/-- **DEF-32**. Under (G3) the lottery of an attack is continuous in the rival's armament. -/
theorem lottery_continuousOn (hC : C.IsRegular) (i : Fin 2) :
    ContinuousOn (C.lottery i) (C.arms i.rev) := by
  have hp : ContinuousOn (C.winProb i) (C.arms i.rev) := by
    change ContinuousOn (fun y ↦ C.sbar i / (C.sbar i + C.S i.rev y)) _
    exact continuousOn_const.div (continuousOn_const.add (hC.S_continuousOn i.rev))
      fun y hy ↦ (C.winProb_den_pos hC hy).ne'
  change ContinuousOn (fun y ↦ C.winProb i y * C.W i + (1 - C.winProb i y) * C.L i) _
  exact (hp.mul continuousOn_const).add ((continuousOn_const.sub hp).mul continuousOn_const)

/-- **STEP-41**. Under (G2), the componentwise minimum of two mutually deterring pairs is
mutually deterring. -/
theorem mutuallyDeterring_min (hC : C.IsRegular) {a b : Fin 2 → ℝ} (ha : C.MutuallyDeterring a)
    (hb : C.MutuallyDeterring b) : C.MutuallyDeterring fun k ↦ min (a k) (b k) := by
  have hm : ∀ k, min (a k) (b k) ∈ C.arms k := fun k ↦ by
    rcases min_choice (a k) (b k) with h | h <;> rw [h]
    exacts [ha.1 k, hb.1 k]
  refine ⟨hm, fun i ↦ ?_⟩
  rw [deterred_iff]
  have hai := (C.deterred_iff i a).1 (ha.2 i)
  have hbi := (C.deterred_iff i b).1 (hb.2 i)
  rcases le_total (a i.rev) (b i.rev) with h | h
  · calc C.lottery i (min (a i.rev) (b i.rev)) = C.lottery i (a i.rev) := by rw [min_eq_left h]
      _ ≤ C.I i (a i) := hai
      _ ≤ C.I i (min (a i) (b i)) := hC.I_antitoneOn i (hm i) (ha.1 i) (min_le_left _ _)
  · calc C.lottery i (min (a i.rev) (b i.rev)) = C.lottery i (b i.rev) := by rw [min_eq_right h]
      _ ≤ C.I i (b i) := hbi
      _ ≤ C.I i (min (a i) (b i)) := hC.I_antitoneOn i (hm i) (hb.1 i) (min_le_right _ _)

/-- **STEP-43**. Under (G2), if the other nation is deterred at its armament in the equilibrium
armament `a` against the armament `x ∈ A_i`, then `x ≥ a_i`: otherwise `(x, a_j)` would be a
mutually deterring pair below `a`. -/
theorem le_of_deterred_rev (hC : C.IsRegular) {a : Fin 2 → ℝ} (ha : C.IsEquilibriumArmament a)
    {i : Fin 2} {x : ℝ} (hx : x ∈ C.arms i) (hd : C.lottery i.rev x ≤ C.I i.rev (a i.rev)) :
    a i ≤ x := by
  rcases le_total (a i) x with h | h
  · exact h
  have hai := (C.deterred_iff i a).1 (ha.1.2 i)
  have hb : C.MutuallyDeterring (pair i x (a i.rev)) := by
    refine ⟨forall_of_rev i ?_ ?_, forall_of_rev i ?_ ?_⟩
    · rw [pair_self]; exact hx
    · rw [pair_rev]; exact ha.1.1 i.rev
    · rw [deterred_pair]
      exact hai.trans (hC.I_antitoneOn i hx (ha.1.1 i) h)
    · rw [deterred_iff, Fin.rev_rev, pair_self, pair_rev]
      exact hd
  have := ha.2 _ hb i
  rwa [pair_self] at this

/-! ### Steps 3 to 7 of the proof of Lemma B.5 (`lem:equilibrium`) -/

/-- **STEP-41** (Lemma B.5, `lem:equilibrium`, step 3 of the proof: the smallest pair). Under
(G1)–(G3), if some pair is mutually deterring, there is a smallest one, the equilibrium armament
(DEF-20). -/
theorem lem_equilibrium_step2 (hC : C.IsRegular) (h : C.Peace) :
    ∃ a, C.IsEquilibriumArmament a := by
  set K : Set (Fin 2 → ℝ) := Set.pi univ C.arms with hK
  have hKc : IsCompact K := isCompact_univ_pi hC.arms_compact
  have hmemK : ∀ a : Fin 2 → ℝ, a ∈ K ↔ ∀ k, a k ∈ C.arms k := fun a ↦
    ⟨fun h k ↦ h k (mem_univ k), fun h k _ ↦ h k⟩
  have hmap : ∀ k, MapsTo (fun a : Fin 2 → ℝ ↦ a k) K (C.arms k) := fun k a ha ↦ (hmemK a).1 ha k
  have hg : ∀ k, ContinuousOn (fun a : Fin 2 → ℝ ↦ C.I k (a k) - C.lottery k (a k.rev)) K :=
    fun k ↦ ((hC.I_continuousOn k).comp (continuous_apply k).continuousOn (hmap k)).sub
      ((C.lottery_continuousOn hC k).comp (continuous_apply k.rev).continuousOn (hmap k.rev))
  have hD : {a | C.MutuallyDeterring a} =
      (K ∩ (fun a : Fin 2 → ℝ ↦ C.I 0 (a 0) - C.lottery 0 (a (0 : Fin 2).rev)) ⁻¹' Ici 0) ∩
        (K ∩ (fun a : Fin 2 → ℝ ↦ C.I 1 (a 1) - C.lottery 1 (a (1 : Fin 2).rev)) ⁻¹' Ici 0) := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg, hmemK]
    constructor
    · rintro ⟨harms, hdet⟩
      exact ⟨⟨harms, hdet 0⟩, harms, hdet 1⟩
    · rintro ⟨⟨harms, h0⟩, -, h1⟩
      refine ⟨harms, fun i ↦ ?_⟩
      fin_cases i
      exacts [h0, h1]
  have hDc : IsCompact {a | C.MutuallyDeterring a} := by
    rw [hD]
    exact hKc.of_isClosed_subset
      (((hg 0).preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici).inter
        ((hg 1).preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici)) fun a ha ↦ ha.1.1
  obtain ⟨a, haD, hamin⟩ := hDc.exists_isMinOn h (continuous_apply 0).continuousOn
  obtain ⟨b, hbD, hbmin⟩ := hDc.exists_isMinOn h (continuous_apply 1).continuousOn
  refine ⟨fun k ↦ min (a k) (b k), C.mutuallyDeterring_min hC haD hbD, fun e he i ↦ ?_⟩
  fin_cases i
  · exact (min_le_left _ _).trans (hamin he)
  · exact (min_le_right _ _).trans (hbmin he)

/-- **STEP-42** (Lemma B.5, `lem:equilibrium`, step 4 of the proof: the defence bound). Under
(G3), for `x ∈ A_i` and `y ∈ A_j`, a nation that is attacked at `x` wins with a probability no
higher than in its own attack on `y`, `1 − p_j(x) ≤ p_i(y)`; where victory pays it at least as
much as defeat (G4), being attacked pays at most the lottery of its attack, `d_i(x) ≤ ℓ_i(y)`. -/
theorem lem_equilibrium_step3 (hC : C.IsRegular) {i : Fin 2} {x y : ℝ} (hx : x ∈ C.arms i)
    (hy : y ∈ C.arms i.rev) :
    1 - C.winProb i.rev x ≤ C.winProb i y ∧ (C.L i ≤ C.W i → C.defence i x ≤ C.lottery i y) := by
  have hq : 1 - C.winProb i.rev x ≤ C.winProb i y := by
    have hSx := hC.S_nonneg i x hx
    have hSx' := hC.S_le_sbar i x hx
    have hSy := hC.S_nonneg i.rev y hy
    have hSy' := hC.S_le_sbar i.rev y hy
    have hsi := hC.sbar_pos i
    have hsj := hC.sbar_pos i.rev
    simp only [winProb, Fin.rev_rev]
    rw [one_sub_div (by linarith : C.sbar i.rev + C.S i x ≠ 0),
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul hSx' hSy' hSy hsi.le]
  refine ⟨hq, fun hW ↦ ?_⟩
  simp only [defence, lottery]
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hW)]

/-- **STEP-43**. The profile of part 1 holds `a_i` where nation `i` is deterred at `(a_i, y)`. -/
theorem peaceProfile_of_deterred {a : Fin 2 → ℝ} {i : Fin 2} {y : ℝ}
    (h : C.Deterred i (pair i (a i) y)) : C.peaceProfile a i y = .hold (a i) := by
  simp [peaceProfile, h]

/-- **STEP-43**. The profile of part 1 attacks where nation `i` is not deterred at `(a_i, y)`. -/
theorem peaceProfile_of_not_deterred {a : Fin 2 → ℝ} {i : Fin 2} {y : ℝ}
    (h : ¬ C.Deterred i (pair i (a i) y)) : C.peaceProfile a i y = .attack := by
  simp [peaceProfile, h]

/-- **STEP-43**. Where the profile of part 1 does not attack, the mover is deterred and holds its
armament in `a`. -/
theorem peaceProfile_of_not_isAttack {a : Fin 2 → ℝ} {i : Fin 2} {y : ℝ}
    (h : ¬ (C.peaceProfile a i y).isAttack) :
    C.Deterred i (pair i (a i) y) ∧ C.peaceProfile a i y = .hold (a i) := by
  by_cases hd : C.Deterred i (pair i (a i) y)
  · exact ⟨hd, C.peaceProfile_of_deterred hd⟩
  · rw [C.peaceProfile_of_not_deterred hd] at h
    exact absurd rfl h

/-- **STEP-43**. From a state at which the mover `i` is deterred at `(a_i, y)`, every mover holds
its armament in the mutually deterring pair `a`. -/
theorem peaceProfile_play {a : Fin 2 → ℝ} (ha : C.MutuallyDeterring a) {i : Fin 2} {y : ℝ}
    (hd : C.Deterred i (pair i (a i) y)) :
    ∀ t, action (markov (C.peaceProfile a)) i y t = .hold (a (mover i t)) := by
  intro t
  induction t with
  | zero =>
    change C.peaceProfile a (mover i 0) y = _
    rw [mover_zero]
    exact C.peaceProfile_of_deterred hd
  | succ t ih =>
    have hs : state (markov (C.peaceProfile a)) i y (t + 1) = a (mover i t) :=
      state_succ_of_hold ih
    change C.peaceProfile a (mover i (t + 1)) (state (markov (C.peaceProfile a)) i y (t + 1)) = _
    rw [hs, mover_succ]
    apply C.peaceProfile_of_deterred
    rw [deterred_pair]
    have := (C.deterred_iff _ a).1 (ha.2 (mover i t).rev)
    rwa [Fin.rev_rev] at this

/-- **STEP-43**. No deviation of a mover from the profile of part 1 pays more than
`max(I_i(a_i), ℓ_i(y))`. Its play ends in one of three ways: (a) no war, and every armament `i`
chooses is at least `a_i`; (b) `i` attacks, at once (`ℓ_i(y)`) or later, when the rival holds
`a_j` (`ℓ_i(a_j) ≤ I_i(a_i)`); (c) the rival attacks an armament `x` of `i` (`d_i(x) ≤ ℓ_i(y)`). -/
theorem peaceProfile_deviation (hC : C.IsRegular) (hW : ∀ i, C.L i ≤ C.W i) {a : Fin 2 → ℝ}
    (ha : C.IsEquilibriumArmament a) {i : Fin 2} {y : ℝ} (hy : y ∈ C.arms i.rev)
    {z : ℕ → Action} (hz : ∀ k, C.Allowed i (z k)) :
    C.payoff (deviate (C.peaceProfile a) i z) i y i ≤ C.I i (a i) ∨
      C.payoff (deviate (C.peaceProfile a) i z) i y i ≤ C.lottery i y := by
  set g := deviate (C.peaceProfile a) i z with hg
  have hai := (C.deterred_iff i a).1 (ha.1.2 i)
  -- a move of `i` that is not an attack holds an armament of `i`
  have hmove : ∀ s, mover i s = i → ¬ (action g i y s).isAttack →
      state g i y (s + 1) ∈ C.arms i ∧ action g i y s = .hold (state g i y (s + 1)) := by
    intro s hs hna
    obtain ⟨x, hx⟩ := Action.exists_hold hna
    have hzx : z (s / 2) = .hold x :=
      (action_deviate_self (C.peaceProfile a) i z y hs).symm.trans hx
    have hmem : x ∈ C.arms i := by have := hz (s / 2); rw [hzx] at this; exact this
    rw [state_succ_of_hold hx]
    exact ⟨hmem, hx⟩
  -- a move of the other nation that is not an attack holds `a_j`
  have hother : ∀ s, mover i s = i.rev → ¬ (action g i y s).isAttack →
      C.Deterred i.rev (pair i.rev (a i.rev) (state g i y s)) ∧
        action g i y s = .hold (a i.rev) := by
    intro s hs hna
    have hact : action g i y s = C.peaceProfile a i.rev (state g i y s) := by
      rw [action_deviate_other _ _ _ _ (by rw [hs]; exact rev_ne i), hs]
    rw [hact] at hna ⊢
    exact C.peaceProfile_of_not_isAttack hna
  by_cases hex : ∃ t, (action g i y t).isAttack
  · obtain ⟨t, ht, hlt⟩ : ∃ t, (action g i y t).isAttack ∧ ∀ s < t, ¬ (action g i y s).isAttack :=
      ⟨Nat.find hex, Nat.find_spec hex, fun s hs ↦ Nat.find_min hex hs⟩
    rw [C.payoff_of_first ht hlt]
    split_ifs with hm
    · -- (b) `i` attacks
      cases t with
      | zero => exact Or.inr le_rfl
      | succ s =>
        have hms : mover i s = i.rev := by
          rw [← Fin.rev_rev (mover i s), ← mover_succ, hm]
        have hs := (hother s hms (hlt s (Nat.lt_succ_self s))).2
        left
        rw [state_succ_of_hold hs, EReal.coe_le_coe_iff]
        exact hai
    · -- (c) the other nation attacks
      cases t with
      | zero => exact absurd (mover_zero i) hm
      | succ s =>
        have hms : mover i s = i := eq_of_rev_ne (by rwa [← mover_succ])
        have hx := (hmove s hms (hlt s (Nat.lt_succ_self s))).1
        right
        rw [EReal.coe_le_coe_iff]
        exact ((C.lem_equilibrium_step3 hC hx hy).2 (hW i))
  · -- (a) no war
    have hna : ∀ t, ¬ (action g i y t).isAttack := fun t h ↦ hex ⟨t, h⟩
    left
    rw [C.payoff_of_noAttack hna]
    refine longRunAverage_le fun t _ ↦ ?_
    obtain ⟨s, hs, hheld⟩ := held_self g i y t
    rw [hheld]
    obtain ⟨hx, hact⟩ := hmove s hs (hna s)
    have hms : mover i (s + 1) = i.rev := by rw [mover_succ, hs]
    have hd := (hother (s + 1) hms (hna (s + 1))).1
    rw [deterred_pair] at hd
    exact hC.I_antitoneOn i (ha.1.1 i) hx (C.le_of_deterred_rev hC ha hx hd)

/-- **STEP-43** (Lemma B.5, `lem:equilibrium`, step 5 of the proof: the peace profile). Under
(G1)–(G4), with the equilibrium armament `a`, the profile of part 1 is an equilibrium of the limit
game. From a state `y` at which the mover `i` is deterred at `(a i, y)` its play is the peace at
`a`: every mover holds its armament in `a`; from every other state the mover attacks at once. -/
theorem lem_equilibrium_step4 (hC : C.IsRegular) (hW : ∀ i, C.L i ≤ C.W i) {a : Fin 2 → ℝ}
    (ha : C.IsEquilibriumArmament a) :
    C.IsEquilibrium (C.peaceProfile a) ∧
      ∀ i y, (C.Deterred i (pair i (a i) y) →
          ∀ t, action (markov (C.peaceProfile a)) i y t = .hold (a (mover i t))) ∧
        (¬ C.Deterred i (pair i (a i) y) → action (markov (C.peaceProfile a)) i y 0 = .attack) := by
  have hnot : ∀ i y, ¬ C.Deterred i (pair i (a i) y) →
      action (markov (C.peaceProfile a)) i y 0 = .attack := fun i y hd ↦ by
    change C.peaceProfile a (mover i 0) y = _
    rw [mover_zero]
    exact C.peaceProfile_of_not_deterred hd
  refine ⟨⟨fun i y _ ↦ ?_, fun i y hy z hz ↦ ?_⟩, fun i y ↦ ⟨C.peaceProfile_play ha.1, hnot i y⟩⟩
  · by_cases hd : C.Deterred i (pair i (a i) y)
    · rw [C.peaceProfile_of_deterred hd]; exact ha.1.1 i
    · rw [C.peaceProfile_of_not_deterred hd]; trivial
  · -- the profile pays `max(I_i(a_i), ℓ_i(y))`
    have hU : (C.I i (a i) : EReal) ≤ C.payoff (markov (C.peaceProfile a)) i y i ∧
        (C.lottery i y : EReal) ≤ C.payoff (markov (C.peaceProfile a)) i y i := by
      by_cases hd : C.Deterred i (pair i (a i) y)
      · have hplay := C.peaceProfile_play ha.1 hd
        have hna : ∀ t, ¬ (action (markov (C.peaceProfile a)) i y t).isAttack := fun t ↦ by
          rw [hplay t]; exact Action.not_isAttack_hold _
        have hheld : ∀ t, C.I i (held (markov (C.peaceProfile a)) i y i t) = C.I i (a i) := by
          intro t
          obtain ⟨s, hs, h⟩ := held_self (markov (C.peaceProfile a)) i y t
          rw [h, state_succ_of_hold (hplay s), hs]
        rw [C.payoff_of_noAttack hna, longRunAverage_const hheld, EReal.coe_le_coe_iff,
          EReal.coe_le_coe_iff]
        exact ⟨le_rfl, (C.deterred_pair i _ _).1 hd⟩
      · rw [C.payoff_of_attack_zero _ _ _ (hnot i y hd), EReal.coe_le_coe_iff,
          EReal.coe_le_coe_iff]
        rw [deterred_pair, not_le] at hd
        exact ⟨hd.le, le_rfl⟩
    rcases C.peaceProfile_deviation hC hW ha hy hz with h | h
    exacts [h.trans hU.1, h.trans hU.2]

/-- **STEP-44** (Lemma B.5, `lem:equilibrium`, step 6 of the proof: no better peace). Under
(G1)–(G3), on a peaceful path on which no mover gains by attacking, the pair of the infima of the
armaments each nation chooses at its moves is mutually deterring. Hence there is peace, and every
armament a nation chooses at a move is at least its armament in the equilibrium armament. -/
theorem lem_equilibrium_step5 (hC : C.IsRegular) {i : Fin 2} {a : ℕ → Fin 2 → ℝ}
    (hpath : C.IsPeacefulPath i a) (hno : C.NoGainByAttacking i a) :
    C.MutuallyDeterring (pathInf i a) ∧ C.Peace ∧
      ∀ e, C.IsEquilibriumArmament e → ∀ t, e (mover i t) ≤ a t (mover i t) := by
  -- `X n`: the armaments `n` chooses at its moves; `pathInf i a n` is its infimum
  set X : Fin 2 → Set ℝ := fun n ↦ {x | ∃ t, mover i t = n ∧ a t n = x} with hX
  have hc : ∀ n, pathInf i a n = sInf (X n) := fun _ ↦ rfl
  have hXsub : ∀ n, X n ⊆ C.arms n := fun n x ⟨t, _, hx⟩ ↦ hx ▸ hpath.1 t n
  have hXne : ∀ n, (X n).Nonempty := fun n ↦ by
    obtain ⟨t, ht⟩ := exists_mover i n
    exact ⟨a t n, t, ht, rfl⟩
  have hXbdd : ∀ n, BddBelow (X n) := fun n ↦ (hC.arms_compact n).bddBelow.mono (hXsub n)
  have hcl : ∀ n, pathInf i a n ∈ closure (X n) := fun n ↦ by
    rw [hc]; exact csInf_mem_closure (hXne n) (hXbdd n)
  have hcarms : ∀ n, pathInf i a n ∈ C.arms n := fun n ↦
    closure_minimal (hXsub n) (hC.arms_compact n).isClosed (hcl n)
  have hle : ∀ n, ∀ x ∈ X n, pathInf i a n ≤ x := fun n x hx ↦ by
    rw [hc]; exact csInf_le (hXbdd n) hx
  -- from period `1` on, a nation holds an armament it chose
  have hheldX : ∀ n s, 1 ≤ s → a s n ∈ X n := by
    intro n s hs
    by_cases hm : mover i s = n
    · exact ⟨s, hm, rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
      have hn : (mover i (r + 1)).rev = n := by
        rw [eq_rev_of_ne hm, Fin.rev_rev]
      have hkeep := hpath.2 r
      rw [hn] at hkeep
      have hmr : mover i r = n := by rw [← hn, mover_succ, Fin.rev_rev]
      exact ⟨r, hmr, hkeep.symm⟩
  -- the long-run average of `n` is at most `I_n(c_n)`
  have hU : ∀ n, longRunAverage (fun s ↦ C.I n (a s n)) ≤ C.I n (pathInf i a n) := fun n ↦
    longRunAverage_le fun s hs ↦ hC.I_antitoneOn n (hcarms n) (hXsub n (hheldX n s hs))
      (hle n _ (hheldX n s hs))
  -- every armament the other nation chooses is a state at a move of `n`
  have hlot : ∀ n, ∀ x ∈ X n.rev, C.lottery n x ≤ C.I n (pathInf i a n) := by
    rintro n x ⟨s, hs, rfl⟩
    have hm : mover i (s + 1) = n := by rw [mover_succ, hs, Fin.rev_rev]
    have hgain := hno (s + 1)
    have hkeep := hpath.2 s
    rw [hm] at hgain hkeep
    rw [hkeep] at hgain
    exact EReal.coe_le_coe_iff.1 (hgain.trans (hU n))
  have hmd : C.MutuallyDeterring (pathInf i a) := by
    refine ⟨hcarms, fun n ↦ (C.deterred_iff n _).2 ?_⟩
    have hT : IsClosed (C.arms n.rev ∩ C.lottery n ⁻¹' Iic (C.I n (pathInf i a n))) :=
      (C.lottery_continuousOn hC n).preimage_isClosed_of_isClosed
        (hC.arms_compact n.rev).isClosed isClosed_Iic
    have hsub : X n.rev ⊆ C.arms n.rev ∩ C.lottery n ⁻¹' Iic (C.I n (pathInf i a n)) :=
      fun x hx ↦ ⟨hXsub n.rev hx, hlot n x hx⟩
    exact (closure_minimal hsub hT (hcl n.rev)).2
  refine ⟨hmd, ⟨_, hmd⟩, fun e he t ↦ ?_⟩
  exact (he.2 _ hmd (mover i t)).trans (hle _ _ ⟨t, rfl, rfl⟩)

/-- **STEP-45** (Lemma B.5, `lem:equilibrium`, step 7 of the proof: attacking at every move).
Under (G1)–(G4), the profile in which each nation attacks at every move is an equilibrium of the
limit game, whatever the deterrence conditions. -/
theorem lem_equilibrium_step6 (hC : C.IsRegular) (hW : ∀ i, C.L i ≤ C.W i) :
    C.IsEquilibrium attackProfile := by
  refine ⟨fun _ _ _ ↦ trivial, fun i y hy z hz ↦ ?_⟩
  have hA : action (markov attackProfile) i y 0 = .attack := rfl
  rw [C.payoff_of_attack_zero _ _ _ hA]
  have h0 : action (deviate attackProfile i z) i y 0 = z 0 :=
    action_deviate_self _ _ _ _ (mover_zero i)
  cases hz0 : z 0 with
  | attack => exact (C.payoff_of_attack_zero _ _ _ (h0.trans hz0)).le
  | hold x =>
    have h1 : action (deviate attackProfile i z) i y 1 = .attack := by
      rw [action_deviate_other _ _ _ _ (by rw [mover_one]; exact rev_ne i)]
      rfl
    rw [C.payoff_of_hold_attack _ _ _ _ (h0.trans hz0) h1, EReal.coe_le_coe_iff]
    have hx : x ∈ C.arms i := by have := hz 0; rw [hz0] at this; exact this
    exact (C.lem_equilibrium_step3 hC hx hy).2 (hW i)

/-! ### A test of the definitions -/

/-- **DEF-33** (a test of the definitions). A contest that satisfies (G1)–(G4) and has no mutually
deterring pair: both nations choose armaments in `[0,1]` with the strength `S(x) = x` and the
full strength `1`; victory pays `1` and defeat `0`; nation `0` (index `0`) earns `9/10` in peace,
nation `1` earns `0`. -/
noncomputable def testContest : Contest where
  arms _ := Icc 0 1
  S _ x := x
  sbar _ := 1
  I := ![fun _ ↦ 9 / 10, fun _ ↦ 0]
  W _ := 1
  L _ := 0

open Classical in
/-- **DEF-33** (a test of the definitions). The test contest satisfies (G1)–(G4) and has no
mutually deterring pair, and the profile "hold the full army and attack whenever (6) fails
there" (`peaceProfile` at the full armaments `1`) is not an equilibrium: facing the army
`1/2`, nation `0` is deterred at its full army and holds it, nation `1` attacks at its next
move, and nation `0` earns `1/2` as defender, whereas attacking at once pays it `2/3`. -/
theorem testContest_props :
    testContest.IsRegular ∧ (∀ i, testContest.L i ≤ testContest.W i) ∧ ¬ testContest.Peace ∧
      ¬ testContest.IsEquilibrium (testContest.peaceProfile fun _ ↦ 1) := by
  refine ⟨⟨fun _ ↦ nonempty_Icc.2 zero_le_one, fun _ ↦ isCompact_Icc,
    fun i ↦ by fin_cases i <;> exact continuousOn_const,
    fun i ↦ by fin_cases i <;> exact antitoneOn_const, fun _ ↦ continuousOn_id,
    fun _ ↦ one_pos, fun _ _ hx ↦ hx.1, fun _ _ hx ↦ hx.2⟩, fun _ ↦ zero_le_one, ?_, ?_⟩
  · rintro ⟨a, ha, hd⟩
    have h1 := hd 1
    have h0 := (ha 0).1
    simp only [Deterred, winProb, testContest, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    change 1 / (1 + a 0) * 1 + (1 - 1 / (1 + a 0)) * 0 ≤ 0 at h1
    have : 0 < 1 / (1 + a 0) := by positivity
    linarith
  · rintro ⟨-, h⟩
    have hy : (1 / 2 : ℝ) ∈ testContest.arms (0 : Fin 2).rev := ⟨by norm_num, by norm_num⟩
    have hdev := h 0 (1 / 2) hy (fun _ ↦ .attack) fun _ ↦ trivial
    have hd0 : testContest.Deterred 0 (pair 0 1 (1 / 2)) := by
      change 1 / (1 + 1 / 2) * 1 + (1 - 1 / (1 + 1 / 2)) * 0 ≤ (9 / 10 : ℝ)
      norm_num
    have hd1 : ¬ testContest.Deterred 1 (pair 1 1 1) := by
      change ¬ 1 / (1 + 1) * 1 + (1 - 1 / (1 + 1)) * 0 ≤ (0 : ℝ)
      norm_num
    have hA : action (deviate (testContest.peaceProfile fun _ ↦ 1) 0 fun _ ↦ .attack) 0
        (1 / 2) 0 = .attack := by
      simp [action, deviate, mover]
    have hP0 : action (markov (testContest.peaceProfile fun _ ↦ 1)) 0 (1 / 2) 0 = .hold 1 := by
      simp only [action, markov, mover, Nat.zero_mod, ite_true, state, peaceProfile]
      exact ite_eq_left_iff.2 fun h ↦ absurd hd0 h
    have hP1 : action (markov (testContest.peaceProfile fun _ ↦ 1)) 0 (1 / 2) 1 = .attack := by
      have hs : state (markov (testContest.peaceProfile fun _ ↦ 1)) 0 (1 / 2) 1 = 1 := by
        change (action (markov (testContest.peaceProfile fun _ ↦ 1)) 0 (1 / 2) 0).armOr _ = 1
        rw [hP0]; rfl
      have hm : mover 0 1 = 1 := rfl
      change testContest.peaceProfile (fun _ ↦ 1) (mover 0 1)
        (state (markov (testContest.peaceProfile fun _ ↦ 1)) 0 (1 / 2) 1) = .attack
      rw [hs, hm]
      exact ite_eq_right_iff.2 fun h ↦ absurd h hd1
    rw [testContest.payoff_of_attack_zero _ _ _ hA,
      testContest.payoff_of_hold_attack _ _ _ _ hP0 hP1, EReal.coe_le_coe_iff] at hdev
    change 1 / (1 + 1 / 2) * 1 + (1 - 1 / (1 + 1 / 2)) * 0 ≤
      1 / (1 + 1) * 0 + (1 - 1 / (1 + 1)) * (1 : ℝ) at hdev
    norm_num at hdev

end Contest

end DemOlig
