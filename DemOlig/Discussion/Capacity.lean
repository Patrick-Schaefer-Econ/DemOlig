/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.DemDem
public import DemOlig.Contest.OligDem
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The capacity race

Lemma B.17 (`lem:capacity_race`; Appendix B.12, `appendix:capacity`; discussed in Section 5.2,
`subsec:army`): two nations of equal size choose capacities in `[0, τ^s]` and then play the
contest at these capacities. AUD-17: the race is made explicit.

* The contest is the general `Contest` of `Contest/Setup.lean` at the chosen capacities, with
  one change for the race: a nation with zero full strength (zero capacity) cannot attack and
  counts as deterred (`RaceDeterred`). A nation with positive capacity facing a peacetime army
  of strength zero wins an attack for sure, as the winning probability already gives.
* The payoff of a capacity profile is the decisive group's income in the outcome of the contest:
  at peace, its peace income at the equilibrium armament; at war, its war lottery with both
  nations fully mobilised.
* An equilibrium is a pure-strategy Nash equilibrium of the choice of capacities; it is strict
  if every unilateral deviation lowers the deviator's payoff strictly.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

namespace Contest

variable (C : Contest)

/-- **DEF-27** (Section 5.2, `subsec:army`, "Revenue"; Lemma B.17, `lem:capacity_race`). In the
race, a nation with zero full strength cannot attack: it counts as deterred. AUD-17. -/
def RaceDeterred (i : Fin 2) (a : Fin 2 → ℝ) : Prop := C.sbar i = 0 ∨ C.Deterred i a

/-- **DEF-27**. Mutual deterrence in the race. -/
def RaceMutuallyDeterring (a : Fin 2 → ℝ) : Prop :=
  (∀ i, a i ∈ C.arms i) ∧ ∀ i, C.RaceDeterred i a

/-- **DEF-27**. Peace in the race: some pair of armaments is mutually deterring. -/
def RacePeace : Prop := ∃ a, C.RaceMutuallyDeterring a

/-- **DEF-27**. The equilibrium armament of the race's contest: mutually deterring and
componentwise below every mutually deterring pair. -/
def IsRaceEquilibriumArmament (a : Fin 2 → ℝ) : Prop :=
  C.RaceMutuallyDeterring a ∧ ∀ b, C.RaceMutuallyDeterring b → ∀ i, a i ≤ b i

/-- **DEF-27**. The equilibrium armament of the race's contest, where it exists. -/
noncomputable def raceEquilibriumArmament : Fin 2 → ℝ := theUnique C.IsRaceEquilibriumArmament

/-- **DEF-27**. The war lottery with both nations fully mobilised,
`p_i W_i + (1 − p_i) L_i` with `p_i = s̄_i/(s̄_i + s̄_j)`; `p_i = 0` if `s̄_i = 0 < s̄_j`. (If both
full strengths are zero both nations are deterred and the lottery is not used.) -/
noncomputable def warLottery (i : Fin 2) : ℝ :=
  C.sbar i / (C.sbar i + C.sbar i.rev) * C.W i +
    (1 - C.sbar i / (C.sbar i + C.sbar i.rev)) * C.L i

/-- **DEF-27**. The payoff of nation `i`: at peace its peace income at the equilibrium armament,
at war its war lottery. -/
noncomputable def racePayoff (i : Fin 2) : ℝ := by
  classical
  exact if C.RacePeace then C.I i (C.raceEquilibriumArmament i) else C.warLottery i

/-- **DEF-27** (auxiliary). The equilibrium armament of the race is unique. -/
theorem isRaceEquilibriumArmament_unique {a b : Fin 2 → ℝ} (ha : C.IsRaceEquilibriumArmament a)
    (hb : C.IsRaceEquilibriumArmament b) : a = b :=
  funext fun i ↦ le_antisymm (ha.2 b hb.1 i) (hb.2 a ha.1 i)

/-- **DEF-27** (auxiliary). At peace with the equilibrium armament `a`, nation `i` earns its peace
income at `a`. -/
theorem racePayoff_of_isEquilibrium {a : Fin 2 → ℝ} (ha : C.IsRaceEquilibriumArmament a)
    (i : Fin 2) : C.racePayoff i = C.I i (a i) := by
  have hu : ∃! a, C.IsRaceEquilibriumArmament a :=
    ⟨a, ha, fun b hb ↦ C.isRaceEquilibriumArmament_unique hb ha⟩
  have hv : C.raceEquilibriumArmament = a := theUnique_eq hu ha
  have hp : C.RacePeace := ⟨a, ha.1⟩
  rw [racePayoff, ite_eq_left hp, hv]

/-- **DEF-27** (auxiliary). At war, nation `i` earns its war lottery. -/
theorem racePayoff_of_war (h : ¬ C.RacePeace) (i : Fin 2) : C.racePayoff i = C.warLottery i := by
  rw [racePayoff, ite_eq_right h]

/-- **DEF-27** (auxiliary; proof of Lemma B.17, `lem:capacity_race`: the equilibrium armament of the
race, by the argument of step `step:lem:equilibrium:smallest`). If the armaments are
compact, strength and income are continuous on them, strength is nonnegative and income falls in
the own armament, then wherever there is peace an equilibrium armament exists: the mutually
deterring pairs are compact and closed under componentwise minima, as each nation's condition
involves the rival's armament on one side and its own, through a falling income, on the other. -/
theorem exists_isRaceEquilibriumArmament (hcomp : ∀ i, IsCompact (C.arms i))
    (hS0 : ∀ i, ∀ a ∈ C.arms i, 0 ≤ C.S i a) (hSc : ∀ i, ContinuousOn (C.S i) (C.arms i))
    (hIc : ∀ i, ContinuousOn (C.I i) (C.arms i)) (hIa : ∀ i, AntitoneOn (C.I i) (C.arms i))
    (hsbar : ∀ i, 0 ≤ C.sbar i) (hp : C.RacePeace) : ∃ a, C.IsRaceEquilibriumArmament a := by
  obtain ⟨K, hK⟩ : ∃ K : Set (Fin 2 → ℝ), K = Set.pi univ C.arms := ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ isCompact_univ_pi hcomp
  have hKcl : IsClosed K := hKc.isClosed
  have hmem : ∀ a : Fin 2 → ℝ, a ∈ K ↔ ∀ k, a k ∈ C.arms k := fun a ↦ by
    rw [hK]
    exact ⟨fun h k ↦ h k (mem_univ k), fun h k _ ↦ h k⟩
  have hmaps : ∀ k, MapsTo (fun a : Fin 2 → ℝ ↦ a k) K (C.arms k) :=
    fun k a ha ↦ (hmem a).1 ha k
  have hset : ∀ i, IsClosed {a | a ∈ K ∧ C.RaceDeterred i a} := by
    intro i
    by_cases h0 : C.sbar i = 0
    · have e : {a | a ∈ K ∧ C.RaceDeterred i a} = K := by
        ext a
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h0⟩⟩
      rwa [e]
    · have hpos : 0 < C.sbar i := lt_of_le_of_ne (hsbar i) (Ne.symm h0)
      have hSj : ContinuousOn (fun a : Fin 2 → ℝ ↦ C.S i.rev (a i.rev)) K :=
        (hSc i.rev).comp (continuous_apply _).continuousOn (hmaps _)
      have hIi : ContinuousOn (fun a : Fin 2 → ℝ ↦ C.I i (a i)) K :=
        (hIc i).comp (continuous_apply _).continuousOn (hmaps _)
      have hw : ContinuousOn (fun a : Fin 2 → ℝ ↦ C.winProb i (a i.rev)) K := by
        refine continuousOn_const.div (continuousOn_const.add hSj) fun a ha ↦ ?_
        have := hS0 _ _ (hmaps i.rev ha)
        positivity
      have hm : ContinuousOn (fun a : Fin 2 → ℝ ↦ C.I i (a i) -
          (C.winProb i (a i.rev) * C.W i + (1 - C.winProb i (a i.rev)) * C.L i)) K :=
        hIi.sub ((hw.mul continuousOn_const).add
          ((continuousOn_const.sub hw).mul continuousOn_const))
      have hcl := hm.preimage_isClosed_of_isClosed hKcl (isClosed_Ici (a := (0 : ℝ)))
      convert hcl using 1
      ext a
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg, RaceDeterred,
        Deterred, h0, false_or]
  have hMc : IsCompact {a | C.RaceMutuallyDeterring a} := by
    have e : {a | C.RaceMutuallyDeterring a} =
        {a | a ∈ K ∧ C.RaceDeterred 0 a} ∩ {a | a ∈ K ∧ C.RaceDeterred 1 a} := by
      ext a
      constructor
      · rintro ⟨harms, hdet⟩
        exact ⟨⟨(hmem a).2 harms, hdet 0⟩, ⟨(hmem a).2 harms, hdet 1⟩⟩
      · rintro ⟨⟨hK0, h0⟩, -, h1⟩
        exact ⟨(hmem a).1 hK0, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩
    rw [e]
    exact hKc.of_isClosed_subset ((hset 0).inter (hset 1)) fun a ha ↦ ha.1.1
  obtain ⟨a, haS, hamin⟩ := hMc.exists_isMinOn hp (continuous_apply 0).continuousOn
  obtain ⟨b, hbS, hbmin⟩ := hMc.exists_isMinOn hp (continuous_apply 1).continuousOn
  have hle0 : ∀ e, C.RaceMutuallyDeterring e → a 0 ≤ e 0 := fun e he ↦ hamin he
  have hle1 : ∀ e, C.RaceMutuallyDeterring e → b 1 ≤ e 1 := fun e he ↦ hbmin he
  have hc0 : (![a 0, b 1] : Fin 2 → ℝ) 0 = a 0 := rfl
  have hc1 : (![a 0, b 1] : Fin 2 → ℝ) 1 = b 1 := rfl
  refine ⟨![a 0, b 1], ⟨Fin.forall_fin_two.2 ⟨haS.1 0, hbS.1 1⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩,
    fun e he ↦ Fin.forall_fin_two.2 ⟨hle0 e he, hle1 e he⟩⟩
  · -- nation 0 keeps the rival's armament of `b` and its own income can only rise
    rcases hbS.2 0 with h | h
    · exact Or.inl h
    · refine Or.inr (le_trans h ?_)
      exact hIa 0 (haS.1 0) (hbS.1 0) (hle0 b hbS)
  · rcases haS.2 1 with h | h
    · exact Or.inl h
    · refine Or.inr (le_trans h ?_)
      exact hIa 1 (hbS.1 1) (haS.1 1) (hle1 a haS)

end Contest

/-- **RES-47** (Lemma B.16, `lem:capacity_floor`, the last sentence of the proof). For
`ρ ∈ [4/5, 1)`: `e(1 − 2^(ρ−1)) < 2^ρ − 1`. With `a = 2^(ρ−1) > 0.87055` and `2^ρ = 2a` this is
`e + 1 < (e + 2)a`, from `e < 2.7182818286`. -/
theorem lem_capacity_floor_const {ρ : ℝ} (hρ : ρ ∈ Ico (4 / 5 : ℝ) 1) :
    Real.exp 1 * (1 - (2 : ℝ) ^ (ρ - 1)) < (2 : ℝ) ^ ρ - 1 := by
  obtain ⟨h1, h2⟩ := hρ
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hl : (2 : ℝ) ^ (-1 / 5 : ℝ) ≤ (2 : ℝ) ^ (ρ - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ha := two_rpow_neg_one_fifth_gt
  have e2 : (2 : ℝ) ^ ρ = 2 * (2 : ℝ) ^ (ρ - 1) := by
    rw [Real.rpow_sub_one (by norm_num)]; ring
  rw [e2]
  nlinarith

/-- **RES-47** (auxiliary; Lemma B.16, `lem:capacity_floor`, “the bracket increases”). For
`a ∈ (0,1]`, `T ∈ [0,1]`: `(1−T)/2 ≤ (ln(1+a) − ln(1+aT))/a`, as `ln x ≥ 1 − 1/x`. -/
theorem capFloor_log_a {a T : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (1 - T) / 2 ≤ 1 / a * (Real.log (1 + a) - Real.log (1 + a * T)) := by
  have hA : 0 < 1 + a * T := by positivity
  have hB : 0 < 1 + a := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hB hA)
  rw [Real.log_div hB.ne' hA.ne', inv_div] at h
  have e : 1 - (1 + a * T) / (1 + a) = a * (1 - T) / (1 + a) := by
    field_simp
    ring
  rw [e] at h
  have h2 : (1 - T) / 2 ≤ (1 - T) / (1 + a) :=
    div_le_div_of_nonneg_left (by linarith) hB (by linarith)
  have h3 : (1 - T) / (1 + a) = 1 / a * (a * (1 - T) / (1 + a)) := by
    field_simp
  have h4 : 1 / a * (a * (1 - T) / (1 + a)) ≤
      1 / a * (Real.log (1 + a) - Real.log (1 + a * T)) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  linarith

/-- **RES-47** (auxiliary; Lemma B.16, `lem:capacity_floor`, “the bracket increases”). For `l ≥ 0`,
`T ∈ [0,1]`: `ln(1+l) − ln(1+lT) ≤ l(1−T)`, as `ln x ≤ x − 1`. -/
theorem capFloor_log_l {l T : ℝ} (hl : 0 ≤ l) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    Real.log (1 + l) - Real.log (1 + l * T) ≤ l * (1 - T) := by
  have hA : 0 < 1 + l * T := by positivity
  have hB : 0 < 1 + l := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hB hA)
  rw [Real.log_div hB.ne' hA.ne'] at h
  have e : (1 + l) / (1 + l * T) - 1 = l * (1 - T) / (1 + l * T) := by
    field_simp
    ring
  rw [e] at h
  refine h.trans (div_le_self (mul_nonneg hl (by linarith)) ?_)
  nlinarith [mul_nonneg hl hT0]

/-- **RES-47** (auxiliary; Lemma B.16, `lem:capacity_floor`, the claim on `(1+T)(1+lT)^ρ`). If
`π = (1+aT)^(−1/a) (1+lT)^(−ρ) ≥ 2^(ρ−1)` with `a ∈ (0,1]`, `l ≥ 0`, `ρ ∈ (0,1)`, `T > 0`, then
`T < 1` and `χTπ ≤ 1 − π` for `χ = (1+l)^ρ`. By Bernoulli, `(1+T)(1+lT)^ρ ≤ 1/π`; and as `x ↦ x^ρ`
is concave, `(1+lT)^ρ ≥ 1 + T(χ−1)` on `[0,1]`, so `(1+T)(1+lT)^ρ ≥ 1 + χT`. -/
theorem capFloor_core {π T a l ρ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hl : 0 ≤ l) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hT : 0 < T)
    (hπ : π = (1 + a * T) ^ (-(1 / a)) * (1 + l * T) ^ (-ρ))
    (hle : (2 : ℝ) ^ (ρ - 1) ≤ π) : T < 1 ∧ (1 + l) ^ ρ * T * π ≤ 1 - π := by
  have hA : 0 < 1 + a * T := by positivity
  have hB : 1 ≤ 1 + l * T := by nlinarith [mul_nonneg hl hT.le]
  have hB0 : 0 < 1 + l * T := by linarith
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (ρ - 1) := by positivity
  have hπ0 : 0 < π := h2.trans_le hle
  have hX : 0 < (1 + a * T) ^ (1 / a) := by positivity
  have hY : 1 ≤ (1 + l * T) ^ ρ := Real.one_le_rpow hB hρ0.le
  have hBern : 1 + T ≤ (1 + a * T) ^ (1 / a) := by
    have := one_add_mul_self_le_rpow_one_add (s := a * T) (by nlinarith [mul_pos ha0 hT])
      (p := 1 / a) ((one_le_div ha0).2 ha1)
    have e : 1 + 1 / a * (a * T) = 1 + T := by
      field_simp
    rwa [e] at this
  -- `π(1+T)(1+lT)^ρ ≤ 1`
  have hkey : π * ((1 + T) * (1 + l * T) ^ ρ) ≤ 1 := by
    have hYp : 0 < (1 + l * T) ^ ρ := by linarith
    have e : π * ((1 + T) * (1 + l * T) ^ ρ) = (1 + T) / (1 + a * T) ^ (1 / a) := by
      rw [hπ, Real.rpow_neg hA.le, Real.rpow_neg hB0.le]
      field_simp
    rw [e]
    exact (div_le_one hX).2 hBern
  have hhalf : (1 / 2 : ℝ) < (2 : ℝ) ^ (ρ - 1) := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (-1 : ℝ) < ρ - 1)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hT1 : T < 1 := by
    by_contra! h
    have h3 : 2 ≤ (1 + T) * (1 + l * T) ^ ρ := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hπ0.le
    linarith
  have hχ : 1 ≤ (1 + l) ^ ρ := Real.one_le_rpow (by linarith) hρ0.le
  -- the chord of the concave function `x ↦ x^ρ` between `1` and `1 + l`
  have hchord : (1 - T) + T * (1 + l) ^ ρ ≤ (1 + l * T) ^ ρ := by
    have h := (Real.concaveOn_rpow hρ0.le hρ1.le).2 (show (1 : ℝ) ∈ Ici (0 : ℝ) from
      mem_Ici.2 zero_le_one) (show 1 + l ∈ Ici (0 : ℝ) from mem_Ici.2 (by linarith))
      (show 0 ≤ 1 - T by linarith) hT.le (by ring)
    have e : (1 - T) • (1 : ℝ) + T • (1 + l) = 1 + l * T := by
      simp only [smul_eq_mul]
      ring
    rw [e] at h
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at h
    exact h
  refine ⟨hT1, ?_⟩
  have h5 : 1 + (1 + l) ^ ρ * T ≤ (1 + T) * (1 + l * T) ^ ρ := by
    have h6 : (1 + T) * ((1 - T) + T * (1 + l) ^ ρ) ≤ (1 + T) * (1 + l * T) ^ ρ :=
      mul_le_mul_of_nonneg_left hchord (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hT.le hT.le) (sub_nonneg.2 hχ)]
  have h7 := mul_le_mul_of_nonneg_left h5 hπ0.le
  nlinarith

/-- **STEP-52** (auxiliary; the war payoff). The war lottery, normalised by `K > 0`:
`S/(S+t)·oK + (1−S/(S+t))·lK ≤ πK` iff `S(o−π) ≤ t(π−l)`. -/
theorem race_lottery_le_iff {S t o l π K : ℝ} (hS : 0 < S) (ht : 0 ≤ t) (hK : 0 < K) :
    S / (S + t) * (o * K) + (1 - S / (S + t)) * (l * K) ≤ π * K ↔ S * (o - π) ≤ t * (π - l) := by
  have h0 : 0 < S + t := by linarith
  have e : S / (S + t) * (o * K) + (1 - S / (S + t)) * (l * K) =
      (S * o + t * l) / (S + t) * K := by
    field_simp
    ring
  rw [e, mul_le_mul_iff_of_pos_right hK, div_le_iff₀ h0]
  constructor <;> intro h <;> linarith

/-- **STEP-52** (auxiliary). Strict form of `race_lottery_le_iff`. -/
theorem race_lottery_lt_iff {S t o l π K : ℝ} (hS : 0 < S) (ht : 0 ≤ t) (hK : 0 < K) :
    S / (S + t) * (o * K) + (1 - S / (S + t)) * (l * K) < π * K ↔ S * (o - π) < t * (π - l) := by
  have h0 : 0 < S + t := by linarith
  have e : S / (S + t) * (o * K) + (1 - S / (S + t)) * (l * K) =
      (S * o + t * l) / (S + t) * K := by
    field_simp
    ring
  rw [e, mul_lt_mul_iff_of_pos_right hK, div_lt_iff₀ h0]
  constructor <;> intro h <;> linarith

/-- **STEP-31** (auxiliary; Lemma B.17, step `step:lem:capacity_race:oligarchies`, the odds). The
lottery rises strictly in the own strength against a rival of positive strength, when winning pays
more than losing. -/
theorem race_lottery_lt {x X t W L : ℝ} (hx : 0 ≤ x) (hxX : x < X) (ht : 0 < t) (hLW : L < W) :
    x / (x + t) * W + (1 - x / (x + t)) * L < X / (X + t) * W + (1 - X / (X + t)) * L := by
  have h1 : 0 < x + t := by linarith
  have h2 : 0 < X + t := by linarith
  have hp : x / (x + t) < X / (X + t) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 hLW)]

/-- **STEP-52** (auxiliary; Lemma B.17, step `step:lem:capacity_race:floor`). Below the floor the
attacker at full strength `S` is not deterred: if `s(1−l) < S(o−1)`, `π ≤ 1 < o` and the
rival's army is `t ∈ [0, s]`, then `t(π−l) < S(o−π)`. -/
theorem race_floor_not_deterred {o l π S s t : ℝ} (ho : 1 < o) (hπ : π ≤ 1)
    (hS : 0 < S) (ht : 0 ≤ t) (hts : t ≤ s) (hFl : s * (1 - l) < S * (o - 1)) :
    t * (π - l) < S * (o - π) := by
  have hR : 0 < S * (o - π) := mul_pos hS (by linarith)
  rcases le_or_gt π l with h | h
  · have : t * (π - l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
    linarith
  · have hl1 : 0 < 1 - l := by linarith
    have hpl : 0 < π - l := by linarith
    have h1 : (o - 1) * (π - l) ≤ (o - π) * (1 - l) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ o - l) (by linarith : 0 ≤ 1 - π)]
    have h2 := mul_lt_mul_of_pos_right hFl hpl
    have h3 := mul_le_mul_of_nonneg_left h1 hS.le
    by_contra hc
    push Not at hc
    have h4 : t * (π - l) ≤ s * (π - l) := mul_le_mul_of_nonneg_right hts hpl.le
    have h5 := mul_le_mul_of_nonneg_right (hc.trans h4) hl1.le
    nlinarith

/-- **STEP-53** (auxiliary; Lemma B.17, step `step:lem:capacity_race:above_floor`). The arithmetic
of two deterred nations whose capacities both reach the floor. With `a`, `b` the two nations'
incomes `π_a ≥ π_b`, full strengths `sX`, `sY` and armies `sa ≤ sX`, `sb ≤ sY`, the conditions imply
`l < 1`, positive armies, `π_a, π_b > l`, `σ^*(a) ≤ 1`, and `σ^*(a)·((o−1)/(1−l))·S ≤ sa`. -/
theorem race_above_floor_core {S o l πa πb sX sY sa sb : ℝ} (hS : 0 < S) (ho : 1 < o)
    (hπa : πa ≤ 1) (hab : πb ≤ πa) (hsa0 : 0 ≤ sa) (hsb0 : 0 ≤ sb) (hsaX : sa ≤ sX) (hsbY : sb ≤ sY)
    (hFX : S * (o - 1) ≤ sX * (1 - l)) (hFY : S * (o - 1) ≤ sY * (1 - l))
    (hDa : sX * (o - πa) ≤ sb * (πa - l)) (hDb : sY * (o - πb) ≤ sa * (πb - l)) :
    l < 1 ∧ 0 < sa ∧ l < πa ∧ o - πa ≤ πa - l ∧
      (o - πa) / (πa - l) * ((o - 1) / (1 - l) * S) ≤ sa := by
  have hL : 0 < S * (o - 1) := mul_pos hS (by linarith)
  have hsX0 : 0 ≤ sX := hsa0.trans hsaX
  have hsY0 : 0 ≤ sY := hsb0.trans hsbY
  have hl1 : 0 < 1 - l := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hsX0 h
    linarith
  have hsX : 0 < sX := by
    by_contra h
    have : sX = 0 := le_antisymm (not_lt.1 h) hsX0
    rw [this, zero_mul] at hFX
    linarith
  have hsY : 0 < sY := by
    by_contra h
    have : sY = 0 := le_antisymm (not_lt.1 h) hsY0
    rw [this, zero_mul] at hFY
    linarith
  have hna : 0 < o - πa := by linarith
  have hnb : 0 < o - πb := by linarith
  have hLa : 0 < sb * (πa - l) := lt_of_lt_of_le (mul_pos hsX hna) hDa
  have hLb : 0 < sa * (πb - l) := lt_of_lt_of_le (mul_pos hsY hnb) hDb
  have hpa : 0 < πa - l := pos_of_mul_pos_right hLa hsb0
  have hpb : 0 < πb - l := pos_of_mul_pos_right hLb hsa0
  have hsa : 0 < sa := pos_of_mul_pos_left hLb hpb.le
  have hσ : (o - πa) / (πa - l) ≤ (o - πb) / (πb - l) :=
    div_le_div₀ hnb.le (by linarith) hpb (by linarith)
  obtain ⟨σa, hσa⟩ : ∃ σa, σa = (o - πa) / (πa - l) := ⟨_, rfl⟩
  obtain ⟨σb, hσb⟩ : ∃ σb, σb = (o - πb) / (πb - l) := ⟨_, rfl⟩
  rw [← hσa, ← hσb] at hσ
  have hσa0 : 0 < σa := by rw [hσa]; exact div_pos hna hpa
  have hA : sX * σa ≤ sb := by
    rw [hσa, ← mul_div_assoc, div_le_iff₀ hpa]
    exact hDa
  have hB : sY * σb ≤ sa := by
    rw [hσb, ← mul_div_assoc, div_le_iff₀ hpb]
    exact hDb
  have hσa1 : σa ≤ 1 := by
    by_contra h
    push Not at h
    have hb1 : 1 < σb := h.trans_le hσ
    have h1 : sX < sX * σa := by nlinarith
    have h2 : sY < sY * σb := by nlinarith
    linarith
  have hfrac : (o - πa) ≤ πa - l := by
    rw [hσa, div_le_one hpa] at hσa1
    exact hσa1
  refine ⟨by linarith, hsa, by linarith, hfrac, ?_⟩
  rw [← hσa]
  have hc : (o - 1) / (1 - l) * S ≤ sY := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl1]
    linarith
  calc σa * ((o - 1) / (1 - l) * S) ≤ σb * sY :=
        mul_le_mul hσ hc (by
          have : 0 < o - 1 := by linarith
          positivity) (hσa0.le.trans hσ)
    _ = sY * σb := mul_comm _ _
    _ ≤ sa := hB

namespace Params

variable (p : Params)

/-- **DEF-27**. The contest of the race at the capacity profile `d`, for regimes `reg` and the
common population `P`. -/
noncomputable def raceContest (reg : Fin 2 → Regime) (P : ℝ) (d : Fin 2 → ℝ) : Contest :=
  p.contest fun i ↦ ⟨reg i, P, d i⟩

/-- **DEF-27**. Nation `i`'s payoff at the capacity profile `d`. -/
noncomputable def racePayoff (reg : Fin 2 → Regime) (P : ℝ) (d : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (p.raceContest reg P d).racePayoff i

/-- **DEF-27**. An equilibrium of the race: capacities in `[0, τ^s]` from which no nation gains by
a unilateral deviation within `[0, τ^s]`. -/
def IsRaceEquilibrium (reg : Fin 2 → Regime) (P : ℝ) (d : Fin 2 → ℝ) : Prop :=
  (∀ i, d i ∈ Icc 0 p.τs) ∧
    ∀ i, ∀ x ∈ Icc 0 p.τs, p.racePayoff reg P (Function.update d i x) i ≤ p.racePayoff reg P d i

/-- **DEF-27**. A strict equilibrium: every unilateral deviation lowers the deviator's payoff
strictly. -/
def IsStrictRaceEquilibrium (reg : Fin 2 → Regime) (P : ℝ) (d : Fin 2 → ℝ) : Prop :=
  (∀ i, d i ∈ Icc 0 p.τs) ∧
    ∀ i, ∀ x ∈ Icc 0 p.τs, x ≠ d i →
      p.racePayoff reg P (Function.update d i x) i < p.racePayoff reg P d i

/-- **DEF-27** (auxiliary). An unarmed democracy has strength zero, at every capacity in
`[0,1)`. -/
theorem demStrength_zero {δ P : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hP : 0 < P) :
    p.demStrength δ 0 P = 0 := by
  have hw : 0 < (1 - δ) ^ (1 / (1 - p.α * p.η)) := Real.rpow_pos_of_pos (sub_pos.2 hδ.2) _
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  rw [demStrength, p.freeEntryEq_eq hδ le_rfl (by positivity)]
  rw [show p.strength 0 _ = 0 by
    rw [(p.strength_eq le_rfl hw).2, zero_mul, zero_mul]]

/-- **DEF-27** (auxiliary). The income of an unarmed democracy is `I^D(0)`, at every capacity in
`[0,1)`. -/
theorem demIncome_zero_budget {δ P : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hP : 0 < P) :
    p.demIncome δ 0 P = p.demIncomeZero δ := by
  rcases hδ.1.eq_or_lt with h | h
  · rw [← h]
    have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
    have hBP : (0 : ℝ) < P * (1 - 0) ^ (1 / (1 - p.α * p.η)) / (1 - p.γ) := by
      rw [sub_zero, Real.one_rpow, mul_one]
      positivity
    rw [demIncome, demTransfer, p.freeEntryEq_eq (τ := 0) ⟨le_rfl, one_pos⟩ le_rfl hBP]
    simp [demIncomeZero, demWage]
  · exact p.prop_prize_part2.2 δ ⟨h, hδ.2⟩ P hP

/-- **DEF-27** (auxiliary). The full democratic budget is nonnegative on `[0,1)`. -/
theorem demFullBudget_nonneg {δ P : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hP : 0 < P) :
    0 ≤ p.demFullBudget δ P := by
  have hw := p.demWage_pos hδ.2
  have hd := p.one_sub_αη_pos
  have h1 : 0 < 1 - δ := sub_pos.2 hδ.2
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have h0 := hδ.1
  rw [demFullBudget]
  positivity

/-- **DEF-27**. At zero capacity a democracy has `w^D = I^D(0) = 1` and `B̄^D = s̄^D = 0`, and an
oligarchy, whose only tax is zero, has zero full strength. -/
theorem zero_capacity {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    p.demWage 0 = 1 ∧ p.demIncomeZero 0 = 1 ∧ p.demFullBudget 0 P = 0 ∧
      p.demFullStrength 0 P = 0 ∧ p.oligFullStrength 0 N P = 0 := by
  have h0 : p.demFullBudget 0 P = 0 := by simp [demFullBudget]
  refine ⟨by simp [demWage], by simp [demIncomeZero, demWage], h0, ?_, ?_⟩
  · rw [demFullStrength, h0]
    exact p.demStrength_zero ⟨le_rfl, one_pos⟩ (hN.trans hNP)
  · exact (p.barrierStrength_peak hN hNP).2.1

/-- **RES-47** (auxiliary; Lemma B.16, `lem:capacity_floor`).
`β(T) = (1+(1−αη)T)^(1/(1−αη)) (1+(1−γ)T/ρ)^(−(1−ρ))`. -/
noncomputable def βcap (T : ℝ) : ℝ :=
  (1 + (1 - p.α * p.η) * T) ^ (1 / (1 - p.α * p.η)) *
    (1 + (1 - p.γ) / p.ρ * T) ^ (-(1 - p.ρ))

/-- **RES-47** (auxiliary; Lemma B.16, `lem:capacity_floor`). The constant `c` of
`s(τ,N) = c 𝒯 π β(𝒯)^(1−γ)`; it does not depend on the tax. -/
noncomputable def capConst (N P : ℝ) : ℝ :=
  p.κ * P * (N / P) ^ p.νbar * (1 - N / P) ^ (1 - p.νbar) *
    ((1 - p.α) * p.η) ^ (-(1 - p.νbar)) * (1 - p.α * p.η)

/-- **RES-47** (auxiliary). The constant `c` is positive. -/
theorem capConst_pos {N P : ℝ} (hN : 0 < N) (hNP : N < P) : 0 < p.capConst N P := by
  have hP : 0 < P := hN.trans hNP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hd := p.one_sub_αη_pos
  have hγ := p.γ_pos
  have hγ1 : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hη := p.η_pos
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hα1 : 0 < 1 - p.α := sub_pos.2 p.α_lt_one
  rw [capConst, κ]
  positivity

/-- **RES-47** (Lemma B.16, `lem:capacity_floor`, RES-06, RES-30). For `τ ∈ (0,1)` and `0 < N < P`:
`s(τ,N) = c 𝒯 π(τ) β(𝒯)^(1−γ)`, with `𝒯 = 𝒯(τ)` and `c` independent of `τ`. -/
theorem barrierStrength_T {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    p.barrierStrength τ N P =
      p.capConst N P * p.taxRatio τ * p.π τ * p.βcap (p.taxRatio τ) ^ (1 - p.γ) := by
  obtain ⟨h1, hψ, hπ, -⟩ := p.elasticities_eq hτ
  have hd := p.one_sub_αη_pos
  have hρ := p.ρ_pos
  have hu : 0 < 1 - τ := sub_pos.2 hτ.2
  have hτ0 := hτ.1
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hk : 0 < (1 - p.α) * p.η := mul_pos (sub_pos.2 p.α_lt_one) p.η_pos
  have hT : 0 < p.taxRatio τ := by rw [taxRatio]; positivity
  have hτe : τ = (1 - p.α * p.η) * p.taxRatio τ * (1 - τ) := by
    rw [taxRatio]
    field_simp
  have hνe : p.νbar = p.γ * (1 - p.η) / (1 - p.α * p.η) := by
    rw [νbar, p.ρ_identities.1]
    ring
  rw [p.barrierStrength_eq ⟨hτ.1.le, hτ.2⟩ hN hNP, hπ, hψ, βcap, capConst]
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + (1 - p.α * p.η) * p.taxRatio τ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + (1 - p.γ) / p.ρ * p.taxRatio τ := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  rw [← hB]
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hAu : A = (1 - τ)⁻¹ := by rw [← h1, one_div]
  have e2 : ((1 - p.α) * p.η * (1 - τ) * B) ^ (-(1 - p.νbar)) =
      ((1 - p.α) * p.η) ^ (-(1 - p.νbar)) * (1 - τ) ^ (-(1 - p.νbar)) *
        B ^ (-(1 - p.νbar)) := by
    rw [Real.mul_rpow (by positivity) hB0.le, Real.mul_rpow hk.le hu.le]
  have e3 : (A ^ (1 / (1 - p.α * p.η)) * B ^ (-(1 - p.ρ))) ^ (1 - p.γ) =
      A ^ (1 / (1 - p.α * p.η) * (1 - p.γ)) * B ^ (-(1 - p.ρ) * (1 - p.γ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA0.le,
      ← Real.rpow_mul hB0.le]
  have e4 : A ^ (-(1 / (1 - p.α * p.η))) * A ^ (1 / (1 - p.α * p.η) * (1 - p.γ)) =
      (1 - τ) ^ (p.γ / (1 - p.α * p.η)) := by
    rw [← Real.rpow_add hA0, hAu, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    congr 1
    field_simp
    ring
  have e5 : B ^ (-p.ρ) * B ^ (-(1 - p.ρ) * (1 - p.γ)) = B ^ (-(1 - p.νbar)) := by
    rw [← Real.rpow_add hB0]
    congr 1
    rw [νbar]
    ring
  have e6 : (1 - τ) * (1 - τ) ^ (p.γ * p.η / (1 - p.α * p.η)) * (1 - τ) ^ (-(1 - p.νbar)) =
      (1 - τ) ^ (p.γ / (1 - p.α * p.η)) := by
    have h : (1 - τ) * (1 - τ) ^ (p.γ * p.η / (1 - p.α * p.η)) * (1 - τ) ^ (-(1 - p.νbar)) =
        (1 - τ) ^ (p.γ * p.η / (1 - p.α * p.η) + 1 + -(1 - p.νbar)) := by
      rw [Real.rpow_add hu, Real.rpow_add_one hu.ne']
      ring
    rw [h, hνe]
    congr 1
    field_simp
    ring
  rw [e2, e3]
  have key : τ * (1 - τ) ^ (p.γ * p.η / (1 - p.α * p.η)) * (1 - τ) ^ (-(1 - p.νbar)) =
      (1 - p.α * p.η) * p.taxRatio τ * (1 - τ) ^ (p.γ / (1 - p.α * p.η)) := by
    linear_combination ((1 - τ) ^ (p.γ * p.η / (1 - p.α * p.η)) * (1 - τ) ^ (-(1 - p.νbar))) * hτe +
      (1 - p.α * p.η) * p.taxRatio τ * e6
  obtain ⟨K, hK⟩ : ∃ K, K = p.κ * P * (N / P) ^ p.νbar * (1 - N / P) ^ (1 - p.νbar) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = ((1 - p.α) * p.η) ^ (-(1 - p.νbar)) := ⟨_, rfl⟩
  rw [← hK, ← hK2]
  linear_combination (K * K2 * B ^ (-(1 - p.νbar))) * key -
    (K * K2 * (1 - p.α * p.η) * p.taxRatio τ * B ^ (-(1 - p.νbar))) * e4 -
    (K * K2 * (1 - p.α * p.η) * p.taxRatio τ * (A ^ (-(1 / (1 - p.α * p.η))) *
      A ^ (1 / (1 - p.α * p.η) * (1 - p.γ)))) * e5

/-- **RES-47** (auxiliary; Lemma B.16, `lem:capacity_floor`, “the bracket increases on `[0,1]`”).
Assume (POP): `β(T) ≤ β(1)` for `T ∈ [0,1]`: `ln β(1) − ln β(T) ≥ (1−T)/2 − (1−ρ)(1−γ)(1−T)/ρ ≥ 0`.
-/
theorem βcap_le (hPOP : p.POP) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) : p.βcap T ≤ p.βcap 1 := by
  have hd := p.one_sub_αη_pos
  have hρ := p.ρ_pos
  have hρ1 := p.ρ_lt_one
  have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hg1 : 1 - p.γ ≤ 1 := by linarith [p.γ_pos]
  have hα : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
  have hl : 0 ≤ (1 - p.γ) / p.ρ := by positivity
  have hA : ∀ t : ℝ, 0 ≤ t → 0 < 1 + (1 - p.α * p.η) * t := fun t ht ↦ by positivity
  have hB : ∀ t : ℝ, 0 ≤ t → 0 < 1 + (1 - p.γ) / p.ρ * t := fun t ht ↦ by positivity
  have hx : ∀ t : ℝ, 0 ≤ t → 0 < p.βcap t := fun t ht ↦ by
    have := hA t ht
    have := hB t ht
    rw [βcap]
    positivity
  have h1 := capFloor_log_a hd (by linarith : 1 - p.α * p.η ≤ 1) hT0 hT1
  have h2 := capFloor_log_l hl hT0 hT1
  have hρ14 : 4 / 5 ≤ p.ρ := hPOP
  have h3 : (1 - p.ρ) * ((1 - p.γ) / p.ρ) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hρ]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - p.ρ)
  have h5 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ 1 - T)
  refine (Real.log_le_log_iff (hx T hT0) (hx 1 zero_le_one)).1 ?_
  have hA1 := hA 1 zero_le_one
  have hB1 := hB 1 zero_le_one
  rw [mul_one] at hA1 hB1
  rw [βcap, βcap, mul_one, mul_one, Real.log_mul (by have := hA T hT0; positivity)
    (by have := hB T hT0; positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (hA T hT0), Real.log_rpow (hB T hT0), Real.log_rpow hA1, Real.log_rpow hB1]
  nlinarith

/-- **RES-47** (Appendix B.12, `appendix:capacity`, Lemma B.16, `lem:capacity_floor`). Assume (POP).
Every `τ ∈ [0,1)` with `π(τ) ≥ 2^(ρ−1)` satisfies, for `0 < N < P`,
`s(τ,N) ≤ e(1 − π(τ)) s(τ^s,N) < (2^ρ − 1) s(τ^s,N)`. -/
theorem lem_capacity_floor (hPOP : p.POP) {τ N P : ℝ} (hτ : τ ∈ Ico 0 1)
    (hπ : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π τ) (hN : 0 < N) (hNP : N < P) :
    p.barrierStrength τ N P ≤ Real.exp 1 * (1 - p.π τ) * p.barrierStrength p.τs N P ∧
      Real.exp 1 * (1 - p.π τ) * p.barrierStrength p.τs N P <
        ((2 : ℝ) ^ p.ρ - 1) * p.barrierStrength p.τs N P := by
  have hτsm := p.τs_spec.1
  obtain ⟨-, h0, hmono, hanti⟩ := p.barrierStrength_peak hN hNP
  have hsmax : ∀ t ∈ Ico (0 : ℝ) 1, p.barrierStrength t N P ≤ p.barrierStrength p.τs N P := by
    intro t ht
    rcases le_total t p.τs with h | h
    · exact hmono.monotoneOn ⟨ht.1, h⟩ ⟨hτsm.1.le, le_rfl⟩ h
    · exact hanti.antitoneOn ⟨le_rfl, hτsm.2⟩ ⟨h, ht.2⟩ h
  have hspos := p.barrierStrength_pos hτsm hN hNP
  have he := Real.exp_pos 1
  have hπle : p.π τ ≤ 1 := p.π_le_one ⟨hτ.1, hτ.2.le⟩
  have hπ0' : 0 ≤ 1 - p.π τ := by linarith
  constructor
  · rcases hτ.1.eq_or_lt with h | h
    · rw [← h, h0, p.π_props.2.2.1]
      simp
    · have hτ1 : τ ∈ Ioo (0 : ℝ) 1 := ⟨h, hτ.2⟩
      have hd := p.one_sub_αη_pos
      have hα : 0 < p.α * p.η := mul_pos p.α_pos p.η_pos
      have hd1 : 1 - p.α * p.η ≤ 1 := by linarith
      have hρ0 := p.ρ_pos
      have hρ1 := p.ρ_lt_one
      have hg : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
      have hl : 0 ≤ (1 - p.γ) / p.ρ := by positivity
      have hu := sub_pos.2 hτ.2
      have hT : 0 < p.taxRatio τ := by rw [taxRatio]; positivity
      obtain ⟨-, -, hπe, -⟩ := p.elasticities_eq hτ1
      obtain ⟨hT1, hcore⟩ := capFloor_core hd hd1 hl hρ0 hρ1 hT hπe hπ
      -- the tax with `𝒯 = 1`
      obtain ⟨t₁, ht₁⟩ : ∃ t, t = (1 - p.α * p.η) / (1 + (1 - p.α * p.η)) := ⟨_, rfl⟩
      have ht₁0 : 0 < t₁ := by rw [ht₁]; positivity
      have ht₁1 : t₁ < 1 := by
        rw [ht₁, div_lt_one (by positivity)]
        linarith
      have ht₁m : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨ht₁0, ht₁1⟩
      have hT₁ : p.taxRatio t₁ = 1 := by
        rw [taxRatio, ht₁]
        field_simp
        ring
      obtain ⟨-, -, hπ₁, -⟩ := p.elasticities_eq ht₁m
      rw [hT₁, mul_one, mul_one] at hπ₁
      have hs₁ := p.barrierStrength_T ht₁m hN hNP
      rw [hT₁, mul_one] at hs₁
      have hsτ := p.barrierStrength_T hτ1 hN hNP
      -- `e π(τ₁) χ ≥ 1`
      have ha1 : 0 < 1 + (1 - p.α * p.η) := by positivity
      have hl1 : 0 < 1 + (1 - p.γ) / p.ρ := by positivity
      have hχ : 0 < (1 + (1 - p.γ) / p.ρ) ^ p.ρ := by positivity
      have hX0 : 0 < (1 + (1 - p.α * p.η)) ^ (1 / (1 - p.α * p.η)) := by positivity
      have hX : (1 + (1 - p.α * p.η)) ^ (1 / (1 - p.α * p.η)) ≤ Real.exp 1 := by
        have h1 := Real.rpow_le_rpow ha1.le (by linarith [Real.add_one_le_exp (1 - p.α * p.η)] :
          1 + (1 - p.α * p.η) ≤ Real.exp (1 - p.α * p.η)) (by positivity :
          0 ≤ 1 / (1 - p.α * p.η))
        rwa [← Real.exp_mul, mul_one_div_cancel hd.ne'] at h1
      have hπ₁0 : 0 < p.π t₁ := by rw [hπ₁]; positivity
      have hone : 1 ≤ Real.exp 1 * p.π t₁ * (1 + (1 - p.γ) / p.ρ) ^ p.ρ := by
        have e : Real.exp 1 * p.π t₁ * (1 + (1 - p.γ) / p.ρ) ^ p.ρ =
            Real.exp 1 / (1 + (1 - p.α * p.η)) ^ (1 / (1 - p.α * p.η)) := by
          rw [hπ₁, Real.rpow_neg ha1.le, Real.rpow_neg hl1.le]
          field_simp
        rw [e, le_div_iff₀ hX0, one_mul]
        exact hX
      have hTπ : p.taxRatio τ * p.π τ ≤ (1 - p.π τ) * (Real.exp 1 * p.π t₁) := by
        have hπ0 : 0 < p.π τ := lt_of_lt_of_le (by positivity) hπ
        have hb : 0 ≤ p.taxRatio τ * p.π τ := by positivity
        have h1 := mul_le_mul_of_nonneg_left hone hb
        have h2 := mul_le_mul_of_nonneg_right hcore (by positivity : 0 ≤ Real.exp 1 * p.π t₁)
        nlinarith
      have hc := p.capConst_pos hN hNP
      have hβ : p.βcap (p.taxRatio τ) ^ (1 - p.γ) ≤ p.βcap 1 ^ (1 - p.γ) := by
        have hβ0 : 0 ≤ p.βcap (p.taxRatio τ) := by
          have hA : 0 < 1 + (1 - p.α * p.η) * p.taxRatio τ := by positivity
          have hB : 0 < 1 + (1 - p.γ) / p.ρ * p.taxRatio τ := by positivity
          rw [βcap]
          positivity
        exact Real.rpow_le_rpow hβ0 (p.βcap_le hPOP hT.le hT1.le) hg.le
      have hβ1 : 0 ≤ p.βcap 1 ^ (1 - p.γ) := by
        have hA : 0 < 1 + (1 - p.α * p.η) * (1 : ℝ) := by positivity
        have hB : 0 < 1 + (1 - p.γ) / p.ρ * (1 : ℝ) := by positivity
        rw [βcap]
        positivity
      calc p.barrierStrength τ N P
          = p.capConst N P * (p.taxRatio τ * p.π τ) * p.βcap (p.taxRatio τ) ^ (1 - p.γ) := by
            rw [hsτ]; ring
        _ ≤ p.capConst N P * ((1 - p.π τ) * (Real.exp 1 * p.π t₁)) * p.βcap 1 ^ (1 - p.γ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hTπ hc.le) hβ ?_ ?_
            · have hπ0 : 0 < p.π τ := lt_of_lt_of_le (by positivity) hπ
              rw [βcap]
              have hA : 0 < 1 + (1 - p.α * p.η) * p.taxRatio τ := by positivity
              have hB : 0 < 1 + (1 - p.γ) / p.ρ * p.taxRatio τ := by positivity
              positivity
            · have : 0 ≤ (1 - p.π τ) * (Real.exp 1 * p.π t₁) := by positivity
              positivity
        _ = Real.exp 1 * (1 - p.π τ) * p.barrierStrength t₁ N P := by
            rw [hs₁]; ring
        _ ≤ Real.exp 1 * (1 - p.π τ) * p.barrierStrength p.τs N P :=
            mul_le_mul_of_nonneg_left (hsmax t₁ ⟨ht₁0.le, ht₁1⟩) (by positivity)
  · have h1 := lem_capacity_floor_const ⟨hPOP, p.ρ_lt_one⟩
    have h2 : Real.exp 1 * (1 - p.π τ) ≤ Real.exp 1 * (1 - (2 : ℝ) ^ (p.ρ - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) he.le
    exact mul_lt_mul_of_pos_right (h2.trans_lt h1) hspos

/-- **STEP-30** (auxiliary; Lemma B.17, step `step:lem:capacity_race:democracies`). Between two
democracies, at any capacities in `[0,1)`, the unarmed pair is the equilibrium armament of the race,
so each earns `I^D(0)` at its own capacity. -/
theorem race_dem_payoff {P : ℝ} (hP : 0 < P) {d : Fin 2 → ℝ} (hd : ∀ i, d i ∈ Ico (0 : ℝ) 1)
    (i : Fin 2) : p.racePayoff (fun _ ↦ .dem) P d i = p.demIncomeZero (d i) := by
  obtain ⟨C, hC⟩ : ∃ C, C = p.raceContest (fun _ ↦ .dem) P d := ⟨_, rfl⟩
  have hS : ∀ j, C.S j 0 = 0 := by
    intro j
    rw [hC]
    exact p.demStrength_zero (hd j) hP
  have hI : ∀ j, C.I j 0 = p.demIncomeZero (d j) := by
    intro j
    rw [hC]
    exact p.demIncome_zero_budget (hd j) hP
  have hW : ∀ j, C.W j = p.demIncomeZero (d j) := by
    intro j
    rw [hC]
    rfl
  have harm : ∀ j, (0 : ℝ) ∈ C.arms j := by
    intro j
    rw [hC]
    exact ⟨le_rfl, p.demFullBudget_nonneg (hd j) hP⟩
  have hnn : ∀ j (a : ℝ), a ∈ C.arms j → 0 ≤ a := by
    intro j a ha
    rw [hC] at ha
    exact p.nonneg_of_mem_armaments (n := ⟨.dem, P, d j⟩) ha
  have hdet : ∀ j, C.RaceDeterred j (fun _ ↦ 0) := by
    intro j
    by_cases h0 : C.sbar j = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      simp only [Contest.Deterred, Contest.winProb, hS, add_zero, div_self h0, one_mul, sub_self,
        zero_mul, hI, hW, le_refl]
  have heq : C.IsRaceEquilibriumArmament (fun _ ↦ 0) :=
    ⟨⟨harm, hdet⟩, fun b hb j ↦ hnn j _ (hb.1 j)⟩
  have hu : ∃! a, C.IsRaceEquilibriumArmament a :=
    ⟨_, heq, fun b hb ↦ funext fun j ↦ le_antisymm (hb.2 _ heq.1 j) (heq.2 b hb.1 j)⟩
  have hpeace : C.RacePeace := ⟨_, heq.1⟩
  have hv : C.raceEquilibriumArmament = fun _ ↦ 0 := theUnique_eq hu heq
  rw [racePayoff, ← hC, Contest.racePayoff, ite_eq_left hpeace, hv]
  exact hI i

/-- **STEP-30** (proof of Lemma B.17, `lem:capacity_race`, part 1). Between two democracies of
population `P > 0` the unique equilibrium is `(0,0)`, and it is strict. -/
theorem lem_capacity_race_step1 {P : ℝ} (hP : 0 < P) :
    (∀ d, p.IsRaceEquilibrium (fun _ ↦ .dem) P d ↔ d = fun _ ↦ 0) ∧
      p.IsStrictRaceEquilibrium (fun _ ↦ .dem) P (fun _ ↦ 0) := by
  have hτs := p.τs_spec.1
  have hsub : ∀ {d : Fin 2 → ℝ}, (∀ i, d i ∈ Icc 0 p.τs) → ∀ i, d i ∈ Ico (0 : ℝ) 1 :=
    fun hd i ↦ ⟨(hd i).1, (hd i).2.trans_lt hτs.2⟩
  have hup : ∀ {d : Fin 2 → ℝ}, (∀ i, d i ∈ Icc 0 p.τs) → ∀ (i : Fin 2) (x : ℝ),
      x ∈ Icc 0 p.τs → ∀ j, Function.update d i x j ∈ Icc 0 p.τs := by
    intro d hd i x hx j
    rw [Function.update_apply]
    split_ifs
    exacts [hx, hd j]
  have hanti := p.demIncomeZero_deriv.2.2.1
  have h0 : ∀ i : Fin 2, (fun _ : Fin 2 ↦ (0 : ℝ)) i ∈ Icc 0 p.τs := fun _ ↦ ⟨le_rfl, hτs.1.le⟩
  have hstrict : p.IsStrictRaceEquilibrium (fun _ ↦ .dem) P (fun _ ↦ 0) := by
    refine ⟨h0, fun i x hx hne ↦ ?_⟩
    rw [p.race_dem_payoff hP (hsub (hup h0 i x hx)) i, p.race_dem_payoff hP (hsub h0) i,
      Function.update_self]
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
    exact hanti ⟨le_rfl, one_pos⟩ ⟨hx.1, hx.2.trans_lt hτs.2⟩ hx0
  refine ⟨fun d ↦ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩, hstrict⟩
  · funext i
    by_contra hne
    have h1 := hd.2 i 0 ⟨le_rfl, hτs.1.le⟩
    rw [p.race_dem_payoff hP (hsub (hup hd.1 i 0 ⟨le_rfl, hτs.1.le⟩)) i,
      p.race_dem_payoff hP (hsub hd.1) i, Function.update_self] at h1
    have hpos : 0 < d i := lt_of_le_of_ne (hd.1 i).1 (Ne.symm hne)
    exact absurd h1 (not_le.2 (hanti ⟨le_rfl, one_pos⟩ (hsub hd.1 i) hpos))
  · subst hd
    refine ⟨h0, fun i x hx ↦ ?_⟩
    rw [p.race_dem_payoff hP (hsub (hup h0 i x hx)) i, p.race_dem_payoff hP (hsub h0) i,
      Function.update_self]
    exact hanti.antitoneOn ⟨le_rfl, one_pos⟩ ⟨hx.1, hx.2.trans_lt hτs.2⟩ hx.1

/-- **STEP-31** (auxiliary). `s(τ,N) ≥ 0` for `τ ∈ [0,1)`. -/
theorem barrierStrength_nonneg {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    0 ≤ p.barrierStrength τ N P := by
  rcases hτ.1.eq_or_lt with h | h
  · rw [← h, (p.barrierStrength_peak hN hNP).2.1]
  · exact (p.barrierStrength_pos ⟨h, hτ.2⟩ hN hNP).le

/-- **STEP-31** (auxiliary). `Π(τ,N;P)` is continuous and strictly decreasing in `τ` on `[0,1)`. -/
theorem barrierProfit_cont_anti {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    ContinuousOn (fun t ↦ p.barrierProfit t N P) (Ico 0 1) ∧
      StrictAntiOn (fun t ↦ p.barrierProfit t N P) (Ico 0 1) := by
  have hK := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hsub : Ico (0 : ℝ) 1 ⊆ Icc 0 1 := Ico_subset_Icc_self
  have he : ∀ t ∈ Ico (0 : ℝ) 1, p.barrierProfit t N P = p.π t * p.barrierProfit 0 N P := by
    intro t ht
    rw [← p.barrierProfit_div_eq_π ht hN hNP, div_mul_cancel₀ _ hK.ne']
  constructor
  · exact ((p.π_props.1.mono hsub).mul continuousOn_const).congr he
  · intro x hx y hy hxy
    simp only [he x hx, he y hy]
    exact mul_lt_mul_of_pos_right (p.π_props.2.1 (hsub hx) (hsub hy) hxy) hK

/-- **STEP-52** (Lemma B.17, step `step:lem:capacity_race:floor`, the common setup). A nation `i`
of positive strength, at capacities in `[0,τ^s]` and armaments below them, counts as deterred in
the race between two oligarchies iff `s(δ_i)(ω − π(τ_i)) ≤ s(τ_j)(π(τ_i) − λ)`: equation (B.30),
`eq:cap_deterrence`, multiplied out. -/
theorem race_oo_deterred_iff {N P : ℝ} (hN : 0 < N) (hNP : N < P) {d a : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs) (ha : ∀ k, a k ∈ Icc 0 (d k)) (i : Fin 2)
    (hs : 0 < p.barrierStrength (d i) N P) :
    (p.raceContest (fun _ ↦ .olig N) P d).RaceDeterred i a ↔
      p.barrierStrength (d i) N P * (p.ω (N / P) - p.π (a i)) ≤
        p.barrierStrength (a i.rev) N P * (p.π (a i) - p.lam (N / P)) := by
  have hτ := p.τs_spec.1
  have hmem : ∀ k, a k ∈ Ico (0 : ℝ) 1 := fun k ↦
    ⟨(ha k).1, ((ha k).2.trans (hd k).2).trans_lt hτ.2⟩
  have hK := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  obtain ⟨hW, hL, -, -⟩ := p.ω_lam_eq hN hNP
  have hI := p.barrierProfit_div_eq_π (hmem i) hN hNP
  rw [div_eq_iff hK.ne'] at hW hL hI
  have ht := p.barrierStrength_nonneg (hmem i.rev) hN hNP
  rw [← race_lottery_le_iff hs ht hK, ← hW, ← hL, ← hI, two_mul]
  constructor
  · rintro (h | h)
    · exact absurd h hs.ne'
    · exact h
  · exact Or.inr

/-- **STEP-53** (auxiliary; Lemma B.17, step `step:lem:capacity_race:above_floor`). No peace above
the floor: if both capacities satisfy `s(δ)(1−λ) ≥ s(τ^s)(ω−1)`, no pair of
taxes deters both oligarchies. -/
theorem race_oo_above_floor (hPOP : p.POP) {N P τ₀ X Y a b : ℝ} (hN : 0 < N) (hNP : N < P)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hX : X ∈ Icc 0 p.τs) (hY : Y ∈ Icc 0 p.τs) (ha : a ∈ Icc 0 X) (hb : b ∈ Icc 0 Y) (hab : a ≤ b)
    (hFX : p.barrierStrength p.τs N P * (p.ω (N / P) - 1) ≤
      p.barrierStrength X N P * (1 - p.lam (N / P)))
    (hFY : p.barrierStrength p.τs N P * (p.ω (N / P) - 1) ≤
      p.barrierStrength Y N P * (1 - p.lam (N / P)))
    (hDa : p.barrierStrength X N P * (p.ω (N / P) - p.π a) ≤
      p.barrierStrength b N P * (p.π a - p.lam (N / P)))
    (hDb : p.barrierStrength Y N P * (p.ω (N / P) - p.π b) ≤
      p.barrierStrength a N P * (p.π b - p.lam (N / P))) : False := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have hτs := p.τs_spec.1
  obtain ⟨-, h00, hmono, -⟩ := p.barrierStrength_peak hN hNP
  obtain ⟨hπc, hπa, hπ0, -⟩ := p.π_props
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  obtain ⟨hω2, hl0⟩ := hωl _ hν
  have hω1 : 1 < p.ω (N / P) := h1.trans hω2
  have hS := p.barrierStrength_pos hτs hN hNP
  have ha1 : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, (ha.2.trans hX.2).trans_lt hτs.2⟩
  have hb1 : b ∈ Ico (0 : ℝ) 1 := ⟨hb.1, (hb.2.trans hY.2).trans_lt hτs.2⟩
  have hX1 : X ∈ Ico (0 : ℝ) 1 := ⟨hX.1, hX.2.trans_lt hτs.2⟩
  have hY1 : Y ∈ Ico (0 : ℝ) 1 := ⟨hY.1, hY.2.trans_lt hτs.2⟩
  have hsle : ∀ {u v : ℝ}, u ∈ Icc 0 v → v ∈ Icc 0 p.τs →
      p.barrierStrength u N P ≤ p.barrierStrength v N P := fun hu hv ↦
    hmono.monotoneOn ⟨hu.1, hu.2.trans hv.2⟩ hv hu.2
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha1.1, ha1.2.le⟩
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hb1.1, hb1.2.le⟩
  have hπab : p.π b ≤ p.π a := hπa.antitoneOn ha01 hb01 hab
  obtain ⟨hl1, hsa, hpa, hfrac, hmain⟩ := race_above_floor_core hS hω1 (p.π_le_one ha01) hπab
    (p.barrierStrength_nonneg ha1 hN hNP) (p.barrierStrength_nonneg hb1 hN hNP) (hsle ha hX)
    (hsle hb hY) hFX hFY hDa hDb
  -- the smaller tax is positive
  have ha0 : 0 < a := by
    rcases ha.1.eq_or_lt with h | h
    · rw [← h, h00] at hsa
      exact absurd hsa (lt_irrefl _)
    · exact h
  have hπa1 : p.π a < 1 := hπ0 ▸ hπa ⟨le_rfl, zero_le_one⟩ ha01 ha0
  have hsum : p.ω (N / P) + p.lam (N / P) < 2 := by linarith
  obtain ⟨htb, hπtb, hfac⟩ := p.tbar_facts hN hNP hτ₀ hA5 hsum
  have htb01 : p.tbar (N / P) ∈ Icc (0 : ℝ) 1 := ⟨htb.1.le, htb.2.le⟩
  have hatb : a ≤ p.tbar (N / P) := by
    refine (hπa.le_iff_ge htb01 ha01).1 ?_
    rw [hπtb]
    linarith
  obtain ⟨-, -, -, -, -, -, -, hσtb, -, -⟩ :=
    (p.deterring_common_taxes hN hNP hτs le_rfl hτ₀ hA5).2 hsum
  -- `Δ = ln σ − ln σ^*` rises on `(0, τ̄]` (RES-28)
  have hΔ : StrictMonoOn (fun t ↦ Real.log (p.σ p.τs t) -
      Real.log (p.σstar (p.ω (N / P)) (p.lam (N / P)) t)) (Ioc 0 (p.tbar (N / P))) := by
    have hd := fun t (ht : t ∈ Ioc 0 (p.tbar (N / P))) ↦
      p.lem_symmetric2 hPOP hN hNP hτs hτ₀ hA5 hsum ht
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
    · intro t ht
      obtain ⟨d, hd', -⟩ := hd t ht
      exact hd'.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      obtain ⟨d, hd', hpos⟩ := hd t ⟨ht.1, ht.2.le⟩
      rw [hd'.deriv]
      exact hpos
  have htbm : p.tbar (N / P) ∈ Ioc 0 (p.tbar (N / P)) := ⟨htb.1, le_rfl⟩
  have hle := hΔ.monotoneOn (⟨ha0, hatb⟩ : a ∈ Ioc 0 (p.tbar (N / P))) htbm hatb
  simp only [hσtb, Real.log_one, sub_zero] at hle
  have hσe : ∀ t ∈ Ico (0 : ℝ) 1, p.σ p.τs t =
      p.barrierStrength t N P / p.barrierStrength p.τs N P := fun t ht ↦
    (p.barrierStrength_div_eq_σ hτs ht hN hNP).symm
  have htb1 : p.tbar (N / P) ∈ Ico (0 : ℝ) 1 := ⟨htb.1.le, htb.2⟩
  have hstb := p.barrierStrength_pos htb hN hNP
  obtain ⟨σa, hσa⟩ : ∃ σa, σa = p.σstar (p.ω (N / P)) (p.lam (N / P)) a := ⟨_, rfl⟩
  have hσae : (p.ω (N / P) - p.π a) / (p.π a - p.lam (N / P)) = σa := by rw [hσa, σstar]
  rw [hσae] at hmain
  have hσa0 : 0 < σa := by
    rw [← hσae]
    exact div_pos (by linarith [p.π_le_one ha01]) (by linarith)
  rw [← hσa, hσe a ha1, hσe _ htb1, ← Real.log_div (by positivity) hσa0.ne',
    Real.log_le_log_iff (by positivity) (by positivity), div_div, div_le_div_iff₀
      (by positivity) hS] at hle
  -- `s(τ̄) < (2^ρ − 1) s(τ^s)` (RES-47) and `(ω−1)/(1−λ) > 2^ρ − 1`
  have h2 : (2 : ℝ) ^ (p.ρ - 1) ≤ p.π (p.tbar (N / P)) := (hfac _ htbm).2.2.1.le
  obtain ⟨hf1, hf2⟩ := p.lem_capacity_floor hPOP htb1 h2 hN hNP
  have hc : (2 : ℝ) ^ p.ρ - 1 < (p.ω (N / P) - 1) / (1 - p.lam (N / P)) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_pos (by linarith : 0 < p.ω (N / P) - 1) hl0]
  have hfin : p.barrierStrength (p.tbar (N / P)) N P <
      (p.ω (N / P) - 1) / (1 - p.lam (N / P)) * p.barrierStrength p.τs N P :=
    (hf1.trans_lt hf2).trans (mul_lt_mul_of_pos_right hc hS)
  have h3 := mul_lt_mul_of_pos_left hfin (mul_pos hσa0 hS)
  nlinarith

/-- **DEF-27** (auxiliary). A strict equilibrium of the race is an equilibrium. -/
theorem IsStrictRaceEquilibrium.isRaceEquilibrium {p : Params} {reg : Fin 2 → Regime} {P : ℝ}
    {d : Fin 2 → ℝ} (h : p.IsStrictRaceEquilibrium reg P d) : p.IsRaceEquilibrium reg P d := by
  refine ⟨h.1, fun i x hx ↦ ?_⟩
  by_cases hxi : x = d i
  · rw [hxi, Function.update_eq_self]
  · exact (h.2 i x hx hxi).le

/-- **DEF-27** (auxiliary). A unilateral deviation within `[0,τ^s]` stays in `[0,τ^s]`. -/
theorem update_mem_race {T : ℝ} {d : Fin 2 → ℝ} (hd : ∀ i, d i ∈ Icc 0 T) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Icc 0 T) : ∀ j, Function.update d i x j ∈ Icc 0 T := by
  intro j
  rw [Function.update_apply]
  split_ifs
  exacts [hx, hd j]

/-- **STEP-53** (Lemma B.17, step `step:lem:capacity_race:above_floor`, its second claim). If both
capacities reach the floor there is war. -/
theorem race_oo_no_peace_above_floor (hPOP : p.POP) {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) {d : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs)
    (hF : ∀ k, p.barrierStrength p.τs N P * (p.ω (N / P) - 1) ≤
      p.barrierStrength (d k) N P * (1 - p.lam (N / P))) :
    ¬ (p.raceContest (fun _ ↦ .olig N) P d).RacePeace := by
  rintro ⟨a, harms, hdet⟩
  have ha : ∀ k, a k ∈ Icc 0 (d k) := harms
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  have hω1 : 1 < p.ω (N / P) := h1.trans (hωl _ hν).1
  have hS := p.barrierStrength_pos p.τs_spec.1 hN hNP
  have hL : 0 < p.barrierStrength p.τs N P * (p.ω (N / P) - 1) := mul_pos hS (by linarith)
  have hspos : ∀ k, 0 < p.barrierStrength (d k) N P := by
    intro k
    have h0 := p.barrierStrength_nonneg ⟨(hd k).1, (hd k).2.trans_lt p.τs_spec.1.2⟩ hN hNP
    rcases h0.eq_or_lt with h | h
    · have h2 := hF k
      rw [← h, zero_mul] at h2
      linarith
    · exact h
  have hD := fun k ↦ (p.race_oo_deterred_iff hN hNP hd ha k (hspos k)).1 (hdet k)
  rcases le_total (a 0) (a 1) with h | h
  · exact p.race_oo_above_floor hPOP hN hNP hτ₀ hA5 (hd 0) (hd 1) (ha 0) (ha 1) h (hF 0) (hF 1)
      (hD 0) (hD 1)
  · exact p.race_oo_above_floor hPOP hN hNP hτ₀ hA5 (hd 1) (hd 0) (ha 1) (ha 0) h (hF 1) (hF 0)
      (hD 1) (hD 0)

/-- **STEP-52** (Lemma B.17, `lem:capacity_race`, step `step:lem:capacity_race:floor`). Between two
oligarchies with `N` firms and population `P`, at capacities in `[0, τ^s]`: against a rival that
falls short of the floor, `s(δ_j)(1−λ) < s(τ^s)(ω−1)` (for `λ < 1`: `s(δ_j) < σ^*(0) s(τ^s)`), a
nation `i` that builds `τ^s` is not deterred by any armament of the rival (so there is no peace),
and its war payoff exceeds `Π(0,N;P)`, the income of an unarmed peace and the most that any peace
pays (`π ≤ 1`). For `λ ≥ 1` the floor condition holds at every capacity. AUD-20: without
`λ < 1`, (POP) and free exit. -/
theorem race_oo_floor {N P : ℝ} (hN : 0 < N) (hNP : N < P) {d : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs) {i : Fin 2} (hi : d i = p.τs)
    (hFl : p.barrierStrength (d i.rev) N P * (1 - p.lam (N / P)) <
      p.barrierStrength p.τs N P * (p.ω (N / P) - 1)) :
    (∀ a, (∀ k, a k ∈ (p.raceContest (fun _ ↦ .olig N) P d).arms k) →
      ¬ (p.raceContest (fun _ ↦ .olig N) P d).RaceDeterred i a) ∧
    ¬ (p.raceContest (fun _ ↦ .olig N) P d).RacePeace ∧
      p.barrierProfit 0 N P < p.racePayoff (fun _ ↦ .olig N) P d i := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have hτs := p.τs_spec.1
  obtain ⟨-, -, hmono, -⟩ := p.barrierStrength_peak hN hNP
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  have hω1 : 1 < p.ω (N / P) := h1.trans (hωl _ hν).1
  have hS := p.barrierStrength_pos hτs hN hNP
  have hK := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hsr0 := p.barrierStrength_nonneg ⟨(hd i.rev).1, (hd i.rev).2.trans_lt hτs.2⟩ hN hNP
  -- no pair of taxes deters `i`
  have hnot : ∀ a, (∀ k, a k ∈ (p.raceContest (fun _ ↦ .olig N) P d).arms k) →
      ¬ (p.raceContest (fun _ ↦ .olig N) P d).RaceDeterred i a := by
    intro a harms hdeti
    have ha : ∀ k, a k ∈ Icc 0 (d k) := harms
    have hsi : 0 < p.barrierStrength (d i) N P := by rw [hi]; exact hS
    have hD := (p.race_oo_deterred_iff hN hNP hd ha i hsi).1 hdeti
    rw [hi] at hD
    have hai1 : a i ∈ Icc (0 : ℝ) 1 := ⟨(ha i).1, ((ha i).2.trans (hd i).2).trans hτs.2.le⟩
    have hmem : a i.rev ∈ Ico (0 : ℝ) 1 :=
      ⟨(ha i.rev).1, ((ha i.rev).2.trans (hd i.rev).2).trans_lt hτs.2⟩
    have hle : p.barrierStrength (a i.rev) N P ≤ p.barrierStrength (d i.rev) N P :=
      hmono.monotoneOn ⟨(ha i.rev).1, (ha i.rev).2.trans (hd i.rev).2⟩ (hd i.rev) (ha i.rev).2
    have := race_floor_not_deterred hω1 (p.π_le_one hai1) hS
      (p.barrierStrength_nonneg hmem hN hNP) hle hFl
    linarith
  have hwar : ¬ (p.raceContest (fun _ ↦ .olig N) P d).RacePeace := by
    rintro ⟨a, harms, hdet⟩
    exact hnot a harms (hdet i)
  refine ⟨hnot, hwar, ?_⟩
  -- the war payoff of `i`, at odds above `1/(1 + σ^*(0))`
  obtain ⟨hW, hL, -, -⟩ := p.ω_lam_eq hN hNP
  rw [div_eq_iff hK.ne', two_mul] at hW hL
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, ∀ x y, G x y =
      p.barrierStrength x N P / (p.barrierStrength x N P + p.barrierStrength y N P) *
          (p.ω (N / P) * p.barrierProfit 0 N P) +
        (1 - p.barrierStrength x N P / (p.barrierStrength x N P + p.barrierStrength y N P)) *
          (p.lam (N / P) * p.barrierProfit 0 N P) := ⟨_, fun _ _ ↦ rfl⟩
  have hpay : p.racePayoff (fun _ ↦ .olig N) P d i = G (d i) (d i.rev) := by
    rw [racePayoff, Contest.racePayoff_of_war _ hwar, hG, ← hW, ← hL]
    rfl
  rw [hpay, hi]
  by_contra hc
  push Not at hc
  rw [hG, ← one_mul (p.barrierProfit 0 N P)] at hc
  rw [one_mul] at hc
  have h1 := (race_lottery_le_iff hS hsr0 hK (o := p.ω (N / P)) (l := p.lam (N / P))
    (π := 1)).1 (by rw [one_mul]; exact hc)
  linarith

/-- **STEP-53** (auxiliary). The arithmetic of two deterred nations with full strengths
`Sa, Sb > 0`, armies `0 ≤ sa ≤ Sa`, `0 ≤ sb ≤ Sb` and peace incomes `πa, πb < 1 < o`: the two
deterrence conditions `Sa(o−πa) ≤ sb(πa−l)` and `Sb(o−πb) ≤ sa(πb−l)` multiply to
`(o−πa)(o−πb) ≤ (πa−l)(πb−l)`, which forces `o + l < 2`. -/
theorem race_peace_core {o l πa πb Sa Sb sa sb : ℝ} (ho : 1 < o) (hπa : πa < 1) (hπb : πb < 1)
    (hSa : 0 < Sa) (hSb : 0 < Sb) (hsa0 : 0 ≤ sa) (hsb0 : 0 ≤ sb) (hsa : sa ≤ Sa)
    (hsb : sb ≤ Sb) (hDa : Sa * (o - πa) ≤ sb * (πa - l)) (hDb : Sb * (o - πb) ≤ sa * (πb - l)) :
    o + l < 2 := by
  have hA : 0 < Sa * (o - πa) := mul_pos hSa (by linarith)
  have hB : 0 < Sb * (o - πb) := mul_pos hSb (by linarith)
  have hpa : 0 < πa - l := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hsb0 h]
  have hpb : 0 < πb - l := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hsa0 h]
  have hprod : Sa * (o - πa) * (Sb * (o - πb)) ≤ sb * (πa - l) * (sa * (πb - l)) :=
    mul_le_mul hDa hDb hB.le (mul_nonneg hsb0 hpa.le)
  have hup : sb * (πa - l) * (sa * (πb - l)) ≤ Sb * (πa - l) * (Sa * (πb - l)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hsb hpa.le) (mul_le_mul_of_nonneg_right hsa hpb.le)
      (mul_nonneg hsa0 hpb.le) (mul_nonneg hSb.le hpa.le)
  have hkey : (o - πa) * (o - πb) ≤ (πa - l) * (πb - l) := by
    have e1 : Sa * Sb * ((o - πa) * (o - πb)) = Sa * (o - πa) * (Sb * (o - πb)) := by ring
    have e2 : Sa * Sb * ((πa - l) * (πb - l)) = Sb * (πa - l) * (Sa * (πb - l)) := by ring
    have h : Sa * Sb * ((o - πa) * (o - πb)) ≤ Sa * Sb * ((πa - l) * (πb - l)) := by
      rw [e1, e2]
      exact hprod.trans hup
    exact le_of_mul_le_mul_left h (mul_pos hSa hSb)
  have h1 : (o - 1) * (o - 1) < (o - πa) * (o - πb) :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : (πa - l) * (πb - l) < (1 - l) * (1 - l) :=
    mul_lt_mul'' (by linarith) (by linarith) hpa.le hpb.le
  by_contra! h
  have h3 : (1 - l) * (1 - l) ≤ (o - 1) * (o - 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- **STEP-53** (Lemma B.17, `lem:capacity_race`, step `step:lem:capacity_race:above_floor`).
Assume (POP) and free exit. If a pair of taxes deters both oligarchies at positive capacities in
`(0, τ^s]`, then `ω + λ < 2`, that is `σ^*(0) = (ω−1)/(1−λ) < 1`, and at least one capacity
falls short of the floor, `s(δ_j)(1−λ) < s(τ^s)(ω−1)`. -/
theorem race_oo_peace_below_floor (hPOP : p.POP) {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) {d : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Ioc 0 p.τs) (hpc : (p.raceContest (fun _ ↦ .olig N) P d).RacePeace) :
    p.ω (N / P) + p.lam (N / P) < 2 ∧ ∃ k, p.barrierStrength (d k) N P * (1 - p.lam (N / P)) <
      p.barrierStrength p.τs N P * (p.ω (N / P) - 1) := by
  have hd' : ∀ i, d i ∈ Icc 0 p.τs := fun i ↦ ⟨(hd i).1.le, (hd i).2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨a, harms, hdet⟩ := hpc
    have ha : ∀ k, a k ∈ Icc 0 (d k) := harms
    have hP : 0 < P := hN.trans hNP
    have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
    have hτs := p.τs_spec.1
    obtain ⟨-, h00, hmono, -⟩ := p.barrierStrength_peak hN hNP
    obtain ⟨-, hanti, hπ0, -⟩ := p.π_props
    obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
    have hω1 : 1 < p.ω (N / P) := h1.trans (hωl _ hν).1
    have hSpos : ∀ k, 0 < p.barrierStrength (d k) N P := fun k ↦
      p.barrierStrength_pos ⟨(hd k).1, (hd k).2.trans_lt hτs.2⟩ hN hNP
    have ha1 : ∀ k, a k ∈ Icc (0 : ℝ) 1 := fun k ↦
      ⟨(ha k).1, ((ha k).2.trans (hd k).2).trans hτs.2.le⟩
    have hsa0 : ∀ k, 0 ≤ p.barrierStrength (a k) N P := fun k ↦
      p.barrierStrength_nonneg ⟨(ha k).1, ((ha k).2.trans (hd k).2).trans_lt hτs.2⟩ hN hNP
    have hsa : ∀ k, p.barrierStrength (a k) N P ≤ p.barrierStrength (d k) N P := fun k ↦
      hmono.monotoneOn ⟨(ha k).1, (ha k).2.trans (hd k).2⟩ (hd' k) (ha k).2
    have hD : ∀ k, p.barrierStrength (d k) N P * (p.ω (N / P) - p.π (a k)) ≤
        p.barrierStrength (a k.rev) N P * (p.π (a k) - p.lam (N / P)) := fun k ↦
      (p.race_oo_deterred_iff hN hNP hd' ha k (hSpos k)).1 (hdet k)
    -- both taxes are positive, so both peace incomes lie below one
    have hπlt : ∀ k, p.π (a k) < 1 := by
      intro k
      rcases (ha k).1.eq_or_lt with h | h
      · exfalso
        have hk := hD k.rev
        rw [Fin.rev_rev, ← h, h00, zero_mul] at hk
        have := mul_pos (hSpos k.rev) (by linarith [p.π_le_one (ha1 k.rev)] :
          0 < p.ω (N / P) - p.π (a k.rev))
        linarith
      · rw [← hπ0]
        exact hanti ⟨le_rfl, zero_le_one⟩ (ha1 k) h
    exact race_peace_core hω1 (hπlt 0) (hπlt 1) (hSpos 0) (hSpos 1) (hsa0 0) (hsa0 1) (hsa 0)
      (hsa 1) (hD 0) (hD 1)
  · by_contra h
    push Not at h
    exact p.race_oo_no_peace_above_floor hPOP hN hNP hτ₀ hA5 hd' h hpc

/-- **STEP-31** (Lemma B.17, step `step:lem:capacity_race:oligarchies`). A nation that builds `τ^s`
always fights. If the rival is below the floor, no tax deters it (step
`step:lem:capacity_race:floor`); otherwise the rival reaches the floor, hence so does `τ^s`, and
there is no peace above the floor (step `step:lem:capacity_race:above_floor`).
AUD-17. -/
theorem race_oo_war_of_full (hPOP : p.POP) {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) {d : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs) {i : Fin 2} (hi : d i = p.τs) :
    ¬ (p.raceContest (fun _ ↦ .olig N) P d).RacePeace := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have hτs := p.τs_spec.1
  obtain ⟨-, -, hmono, -⟩ := p.barrierStrength_peak hN hNP
  obtain ⟨-, -, -, -, h1, hωl⟩ := p.ω_lam_props
  have hω1 : 1 < p.ω (N / P) := h1.trans (hωl _ hν).1
  have hS := p.barrierStrength_pos hτs hN hNP
  have hmemT : p.τs ∈ Icc 0 p.τs := ⟨hτs.1.le, le_rfl⟩
  have hsr0 := p.barrierStrength_nonneg ⟨(hd i.rev).1, (hd i.rev).2.trans_lt hτs.2⟩ hN hNP
  by_cases hFl : p.barrierStrength (d i.rev) N P * (1 - p.lam (N / P)) <
      p.barrierStrength p.τs N P * (p.ω (N / P) - 1)
  · rintro ⟨a, harms, hdet⟩
    have ha : ∀ k, a k ∈ Icc 0 (d k) := harms
    have hsi : 0 < p.barrierStrength (d i) N P := by rw [hi]; exact hS
    have hD := (p.race_oo_deterred_iff hN hNP hd ha i hsi).1 (hdet i)
    rw [hi] at hD
    have hai1 : a i ∈ Icc (0 : ℝ) 1 := ⟨(ha i).1, ((ha i).2.trans (hd i).2).trans hτs.2.le⟩
    have hmem : a i.rev ∈ Ico (0 : ℝ) 1 :=
      ⟨(ha i.rev).1, ((ha i.rev).2.trans (hd i.rev).2).trans_lt hτs.2⟩
    have hle : p.barrierStrength (a i.rev) N P ≤ p.barrierStrength (d i.rev) N P :=
      hmono.monotoneOn ⟨(ha i.rev).1, (ha i.rev).2.trans (hd i.rev).2⟩ (hd i.rev) (ha i.rev).2
    have := race_floor_not_deterred hω1 (p.π_le_one hai1) hS
      (p.barrierStrength_nonneg hmem hN hNP) hle hFl
    linarith
  · push Not at hFl
    have hL : 0 < p.barrierStrength p.τs N P * (p.ω (N / P) - 1) := mul_pos hS (by linarith)
    have hl1 : 0 < 1 - p.lam (N / P) := by
      by_contra h
      push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos hsr0 h
      linarith
    have hle : p.barrierStrength (d i.rev) N P ≤ p.barrierStrength p.τs N P :=
      hmono.monotoneOn (hd i.rev) hmemT (hd i.rev).2
    have h2 : ∀ i k : Fin 2, k = i ∨ k = i.rev := by decide
    refine p.race_oo_no_peace_above_floor hPOP hN hNP hτ₀ hA5 hd fun k ↦ ?_
    rcases h2 i k with rfl | rfl
    · rw [hi]
      exact hFl.trans (mul_le_mul_of_nonneg_right hle hl1.le)
    · exact hFl

/-- **STEP-31** (Lemma B.17, step `step:lem:capacity_race:oligarchies`). At peace between two
oligarchies, at capacities in `[0, τ^s]`, an equilibrium armament exists and each elite earns at
most `Π(0,N;P)`. -/
theorem race_oo_peace_payoff_le {N P : ℝ} (hN : 0 < N) (hNP : N < P) {d : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs) (hp : (p.raceContest (fun _ ↦ .olig N) P d).RacePeace)
    (i : Fin 2) : p.racePayoff (fun _ ↦ .olig N) P d i ≤ p.barrierProfit 0 N P := by
  have hτs := p.τs_spec.1
  obtain ⟨hcs, -, -, -⟩ := p.barrierStrength_peak hN hNP
  obtain ⟨hcI, hanti⟩ := p.barrierProfit_cont_anti hN hNP
  have hsub : ∀ k, Icc 0 (d k) ⊆ Ico (0 : ℝ) 1 := fun k t ht ↦
    ⟨ht.1, (ht.2.trans (hd k).2).trans_lt hτs.2⟩
  obtain ⟨a, ha⟩ := (p.raceContest (fun _ ↦ .olig N) P d).exists_isRaceEquilibriumArmament
    (fun k ↦ isCompact_Icc (a := (0 : ℝ)) (b := d k))
    (fun k t ht ↦ p.barrierStrength_nonneg (hsub k ht) hN hNP)
    (fun k ↦ hcs.mono (hsub k)) (fun k ↦ hcI.mono (hsub k))
    (fun k ↦ hanti.antitoneOn.mono (hsub k))
    (fun k ↦ p.barrierStrength_nonneg ⟨(hd k).1, (hd k).2.trans_lt hτs.2⟩ hN hNP) hp
  have hmem : a i ∈ Icc 0 (d i) := ha.1.1 i
  rw [racePayoff, Contest.racePayoff_of_isEquilibrium _ ha]
  exact hanti.antitoneOn ⟨le_rfl, one_pos⟩ (hsub i hmem) hmem.1

/-- **STEP-31** (proof of Lemma B.17, `lem:capacity_race`, step
`step:lem:capacity_race:oligarchies`; equation (B.30), `eq:cap_deterrence`). Assume (POP) and free
exit, and let both oligarchies have `N` firms and population `P`. The unique equilibrium is
`(τ^s, τ^s)`; there is war, and the equilibrium is strict. AUD-17. -/
theorem lem_capacity_race_step2 (hPOP : p.POP) {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    (∀ d, p.IsRaceEquilibrium (fun _ ↦ .olig N) P d ↔ d = fun _ ↦ p.τs) ∧
      ¬ (p.raceContest (fun _ ↦ .olig N) P (fun _ ↦ p.τs)).RacePeace ∧
      p.IsStrictRaceEquilibrium (fun _ ↦ .olig N) P (fun _ ↦ p.τs) := by
  have hP : 0 < P := hN.trans hNP
  have hν : N / P ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hN hP, (div_lt_one hP).2 hNP⟩
  have hτs := p.τs_spec.1
  have hmemT : p.τs ∈ Icc 0 p.τs := ⟨hτs.1.le, le_rfl⟩
  obtain ⟨-, h00, hmono, -⟩ := p.barrierStrength_peak hN hNP
  have hS := p.barrierStrength_pos hτs hN hNP
  have hK := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hlω := p.lam_lt_ω hτ₀ hN hNP hA5
  obtain ⟨hW, hL, -, -⟩ := p.ω_lam_eq hN hNP
  rw [div_eq_iff hK.ne', two_mul] at hW hL
  have hrev : ∀ i : Fin 2, i.rev ≠ i := by decide
  have hrevrev : ∀ i : Fin 2, i.rev.rev = i := by decide
  have hnn : ∀ y ∈ Icc 0 p.τs, 0 ≤ p.barrierStrength y N P := fun y hy ↦
    p.barrierStrength_nonneg ⟨hy.1, hy.2.trans_lt hτs.2⟩ hN hNP
  -- the war lottery, as a function of the two capacities
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, ∀ x y, G x y =
      p.barrierStrength x N P / (p.barrierStrength x N P + p.barrierStrength y N P) *
          (p.ω (N / P) * p.barrierProfit 0 N P) +
        (1 - p.barrierStrength x N P / (p.barrierStrength x N P + p.barrierStrength y N P)) *
          (p.lam (N / P) * p.barrierProfit 0 N P) := ⟨_, fun _ _ ↦ rfl⟩
  have hwar : ∀ d : Fin 2 → ℝ, ¬ (p.raceContest (fun _ ↦ .olig N) P d).RacePeace → ∀ i,
      p.racePayoff (fun _ ↦ .olig N) P d i = G (d i) (d i.rev) := by
    intro d hw i
    rw [racePayoff, Contest.racePayoff_of_war _ hw, hG, ← hW, ← hL]
    rfl
  have hup := fun {d : Fin 2 → ℝ} (hd : ∀ i, d i ∈ Icc 0 p.τs) (i : Fin 2) ↦
    update_mem_race hd i hmemT
  have hfull := fun {d : Fin 2 → ℝ} (hd : ∀ i, d i ∈ Icc 0 p.τs) {i : Fin 2} (hi : d i = p.τs) ↦
    p.race_oo_war_of_full hPOP hN hNP hτ₀ hA5 hd hi
  -- the odds rise strictly
  have hodds : ∀ x y, x ∈ Icc 0 p.τs → y ∈ Icc 0 p.τs → x < p.τs → 0 < y → G x y < G p.τs y := by
    intro x y hx hy hxT hy0
    rw [hG, hG]
    exact race_lottery_lt (hnn x hx) (hmono hx hmemT hxT)
      (p.barrierStrength_pos ⟨hy0, hy.2.trans_lt hτs.2⟩ hN hNP)
      (mul_lt_mul_of_pos_right hlω hK)
  have hstrict : p.IsStrictRaceEquilibrium (fun _ ↦ .olig N) P (fun _ ↦ p.τs) := by
    have h0 : ∀ i : Fin 2, (fun _ : Fin 2 ↦ p.τs) i ∈ Icc 0 p.τs := fun _ ↦ hmemT
    refine ⟨h0, fun i x hx hne ↦ ?_⟩
    have hd' := update_mem_race h0 i hx
    have hrv : Function.update (fun _ : Fin 2 ↦ p.τs) i x i.rev = p.τs :=
      Function.update_of_ne (hrev i) _ _
    rw [hwar _ (hfull hd' hrv) i, hwar _ (hfull h0 (i := i) rfl) i, Function.update_self, hrv]
    exact hodds x p.τs hx hmemT (lt_of_le_of_ne hx.2 hne) hτs.1
  refine ⟨fun d ↦ ⟨fun hE ↦ ?_, fun hE ↦ hE ▸ hstrict.isRaceEquilibrium⟩,
    hfull (fun _ ↦ hmemT) (i := 0) rfl, hstrict⟩
  have hD := hE.1
  by_cases hpc : (p.raceContest (fun _ ↦ .olig N) P d).RacePeace
  · -- no equilibrium at peace: the nation facing a rival below the floor builds `τ^s`
    exfalso
    have hFl : ∃ j, p.barrierStrength (d j) N P * (1 - p.lam (N / P)) <
        p.barrierStrength p.τs N P * (p.ω (N / P) - 1) := by
      by_contra h
      push Not at h
      exact p.race_oo_no_peace_above_floor hPOP hN hNP hτ₀ hA5 hD h hpc
    obtain ⟨j, hj⟩ := hFl
    have hdev := hE.2 j.rev p.τs hmemT
    have hw' := hfull (hup hD j.rev) (i := j.rev) (Function.update_self _ _ _)
    rw [hwar _ hw' j.rev, Function.update_self, hrevrev,
      Function.update_of_ne (hrev j).symm] at hdev
    have hle := p.race_oo_peace_payoff_le hN hNP hD hpc j.rev
    have hbig : p.barrierProfit 0 N P < G p.τs (d j) := by
      by_contra hc
      push Not at hc
      rw [hG, ← one_mul (p.barrierProfit 0 N P)] at hc
      rw [one_mul] at hc
      have h1 := (race_lottery_le_iff hS (hnn _ (hD j)) hK (o := p.ω (N / P)) (l := p.lam (N / P))
        (π := 1)).1 (by rw [one_mul]; exact hc)
      linarith
    linarith
  · -- at war, a nation below `τ^s` raises its odds, or its rival at zero capacity does
    funext i
    by_contra hne
    have hlt : d i < p.τs := lt_of_le_of_ne (hD i).2 hne
    by_cases h0 : d i.rev = 0
    · have hi0 : 0 < d i := by
        rcases (hD i).1.eq_or_lt with h | h
        · exfalso
          refine hpc ⟨fun _ ↦ 0, fun k ↦ ⟨le_rfl, (hD k).1⟩, fun k ↦ Or.inl ?_⟩
          have h2 : ∀ i k : Fin 2, k = i ∨ k = i.rev := by decide
          have hk0 : d k = 0 := by
            rcases h2 i k with rfl | rfl
            exacts [h.symm, h0]
          change p.barrierStrength (d k) N P = 0
          rw [hk0, h00]
        · exact h
      have hdev := hE.2 i.rev p.τs hmemT
      have hw' := hfull (hup hD i.rev) (i := i.rev) (Function.update_self _ _ _)
      rw [hwar _ hw' i.rev, hwar _ hpc i.rev, Function.update_self, hrevrev,
        Function.update_of_ne (hrev i).symm] at hdev
      have := hodds (d i.rev) (d i) (hD _) (hD _) (by rw [h0]; exact hτs.1) hi0
      linarith
    · have hj0 : 0 < d i.rev := lt_of_le_of_ne (hD _).1 (Ne.symm h0)
      have hdev := hE.2 i p.τs hmemT
      have hw' := hfull (hup hD i) (i := i) (Function.update_self _ _ _)
      rw [hwar _ hw' i, hwar _ hpc i, Function.update_self,
        Function.update_of_ne (hrev i)] at hdev
      have := hodds (d i) (d i.rev) (hD _) (hD _) hlt hj0
      linarith

/-- **STEP-32** (auxiliary). A lottery that wins with positive probability beats losing for
sure. -/
theorem race_lottery_gt {q W L : ℝ} (hq : 0 < q) (hLW : L < W) : L < q * W + (1 - q) * L := by
  nlinarith [mul_pos hq (sub_pos.2 hLW)]

/-- **STEP-32** (auxiliary). At a positive capacity a democracy's strength is nonnegative and
continuous on its budgets, and its income is continuous and falls in the budget. -/
theorem race_dem_arms {y P : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hP : 0 < P) :
    (∀ B ∈ Icc 0 (p.demFullBudget y P), 0 ≤ p.demStrength y B P) ∧
      ContinuousOn (fun B ↦ p.demStrength y B P) (Icc 0 (p.demFullBudget y P)) ∧
      ContinuousOn (fun B ↦ p.demIncome y B P) (Icc 0 (p.demFullBudget y P)) ∧
      AntitoneOn (fun B ↦ p.demIncome y B P) (Icc 0 (p.demFullBudget y P)) := by
  have hB := p.demFullBudget_pos hy hP
  have hs := p.demFullStrength_pos hy hP
  have hS : ∀ B ∈ Icc 0 (p.demFullBudget y P), p.demStrength y B P =
      p.demFullStrength y P * (B / p.demFullBudget y P) := fun B h ↦
    (p.demStrength_eq hy hP h.1 h.2).1
  have hI : ∀ B ∈ Icc 0 (p.demFullBudget y P), p.demIncome y B P =
      p.demIncomeZero y - (p.demIncomeZero y - p.demWage y) * (B / p.demFullBudget y P) :=
    fun B h ↦ (p.demIncome_eq hy hP h.1 h.2).1
  have hc : 0 < p.demIncomeZero y - p.demWage y :=
    (p.demIncome_eq hy hP le_rfl hB.le).2.2.1
  refine ⟨fun B h ↦ ?_, ?_, ?_, ?_⟩
  · rw [hS B h]
    have := h.1
    positivity
  · exact (continuousOn_const.mul (continuousOn_id.div_const _)).congr hS
  · exact (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.div_const _))).congr hI
  · intro a ha b hb hab
    simp only [hI a ha, hI b hb]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hab hB.le) hc.le) _

/-- **STEP-32** (auxiliary). At a positive democratic capacity, wherever there is peace an
equilibrium armament exists. -/
theorem race_od_exists {N P : ℝ} (hN : 0 < N) (hNP : N < P) {d : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs) (hy : 0 < d 1)
    (hp : (p.raceContest ![.olig N, .dem] P d).RacePeace) :
    ∃ a, (p.raceContest ![.olig N, .dem] P d).IsRaceEquilibriumArmament a := by
  have hτs := p.τs_spec.1
  have hP : 0 < P := hN.trans hNP
  have hy1 : d 1 ∈ Ioo (0 : ℝ) 1 := ⟨hy, (hd 1).2.trans_lt hτs.2⟩
  obtain ⟨hcs, -, -, -⟩ := p.barrierStrength_peak hN hNP
  obtain ⟨hcI, hanti⟩ := p.barrierProfit_cont_anti hN hNP
  obtain ⟨h1, h2, h3, h4⟩ := p.race_dem_arms hy1 hP
  have hsub : Icc 0 (d 0) ⊆ Ico (0 : ℝ) 1 := fun t ht ↦
    ⟨ht.1, (ht.2.trans (hd 0).2).trans_lt hτs.2⟩
  refine (p.raceContest ![.olig N, .dem] P d).exists_isRaceEquilibriumArmament
    (Fin.forall_fin_two.2 ⟨isCompact_Icc (a := (0 : ℝ)) (b := d 0),
      isCompact_Icc (a := (0 : ℝ)) (b := p.demFullBudget (d 1) P)⟩)
    (Fin.forall_fin_two.2 ⟨fun t ht ↦ p.barrierStrength_nonneg (hsub ht) hN hNP, h1⟩)
    (Fin.forall_fin_two.2 ⟨hcs.mono hsub, h2⟩) (Fin.forall_fin_two.2 ⟨hcI.mono hsub, h3⟩)
    (Fin.forall_fin_two.2 ⟨hanti.antitoneOn.mono hsub, h4⟩)
    (Fin.forall_fin_two.2 ⟨p.barrierStrength_nonneg ⟨(hd 0).1, (hd 0).2.trans_lt hτs.2⟩ hN hNP,
      (p.demFullStrength_pos hy1 hP).le⟩) hp

/-- **STEP-32** (Lemma B.17, step `step:lem:capacity_race:mixed`, “(a) Two kinds of peace”, at
`δ_O = 0`). At `δ_O = 0` the zero pair is the equilibrium armament; the elite earns `Π(0,N;P)` and
the democracy `I^D(0)` at its capacity. -/
theorem race_od_zero {N P : ℝ} (hN : 0 < N) (hNP : N < P) {d : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs) (h0 : d 0 = 0) :
    (p.raceContest ![.olig N, .dem] P d).IsRaceEquilibriumArmament ![0, 0] ∧
      p.racePayoff ![.olig N, .dem] P d 0 = p.barrierProfit 0 N P ∧
      p.racePayoff ![.olig N, .dem] P d 1 = p.demIncomeZero (d 1) := by
  have hτs := p.τs_spec.1
  have hP : 0 < P := hN.trans hNP
  have hy : d 1 ∈ Ico (0 : ℝ) 1 := ⟨(hd 1).1, (hd 1).2.trans_lt hτs.2⟩
  obtain ⟨-, h00, -, -⟩ := p.barrierStrength_peak hN hNP
  have hq : (p.raceContest ![.olig N, .dem] P d).IsRaceEquilibriumArmament ![0, 0] := by
    refine ⟨⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩,
      fun b hb ↦ Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (⟨le_rfl, (hd 0).1⟩ : (0 : ℝ) ∈ Icc 0 (d 0))
    · exact (⟨le_rfl, p.demFullBudget_nonneg hy hP⟩ :
        (0 : ℝ) ∈ Icc 0 (p.demFullBudget (d 1) P))
    · refine Or.inl ?_
      change p.barrierStrength (d 0) N P = 0
      rw [h0, h00]
    · by_cases hz : p.demFullStrength (d 1) P = 0
      · exact Or.inl hz
      · refine Or.inr ?_
        change p.demFullStrength (d 1) P / (p.demFullStrength (d 1) P +
            p.barrierStrength 0 N P) * p.demIncomeZero (d 1) +
          (1 - p.demFullStrength (d 1) P / (p.demFullStrength (d 1) P +
            p.barrierStrength 0 N P)) * p.wage 0 N (P + P) ≤ p.demIncome (d 1) 0 P
        rw [h00, add_zero, div_self hz, one_mul, sub_self, zero_mul, add_zero,
          p.demIncome_zero_budget hy hP]
    · exact (show b 0 ∈ Icc 0 (d 0) from hb.1 0).1
    · exact (show b 1 ∈ Icc 0 (p.demFullBudget (d 1) P) from hb.1 1).1
  refine ⟨hq, ?_, ?_⟩
  · rw [racePayoff, Contest.racePayoff_of_isEquilibrium _ hq]
    rfl
  · rw [racePayoff, Contest.racePayoff_of_isEquilibrium _ hq]
    exact p.demIncome_zero_budget hy hP

/-- **STEP-32** (Lemma B.17, step `step:lem:capacity_race:mixed`, “(a) Two kinds of peace”, at
`δ_O > 0`). At `δ_O > 0`, a mutually deterring pair needs `δ_D > 0` and a positive tax. -/
theorem race_od_pos {N P : ℝ} (hN : 0 < N) (hNP : N < P) {d a : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs) (hx : 0 < d 0)
    (ha : (p.raceContest ![.olig N, .dem] P d).RaceMutuallyDeterring a) :
    0 < d 1 ∧ 0 < a 0 := by
  have hτs := p.τs_spec.1
  have hP : 0 < P := hN.trans hNP
  have hy : d 1 ∈ Ico (0 : ℝ) 1 := ⟨(hd 1).1, (hd 1).2.trans_lt hτs.2⟩
  obtain ⟨-, h00, -, -⟩ := p.barrierStrength_peak hN hNP
  obtain ⟨-, hanti⟩ := p.barrierProfit_cont_anti hN hNP
  have hK := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hWK : p.barrierProfit 0 N P < p.barrierProfit 0 N (P + P) := by
    have h := (p.ωO_eq hN hNP hP).2
    rwa [ωO, one_lt_div hK] at h
  have hsx : 0 < p.barrierStrength (d 0) N P :=
    p.barrierStrength_pos ⟨hx, (hd 0).2.trans_lt hτs.2⟩ hN hNP
  have ha0 : a 0 ∈ Icc 0 (d 0) := ha.1 0
  have ha1 : a 1 ∈ Icc 0 (p.demFullBudget (d 1) P) := ha.1 1
  have ha01 : a 0 ∈ Ico (0 : ℝ) 1 := ⟨ha0.1, (ha0.2.trans (hd 0).2).trans_lt hτs.2⟩
  have hIle : p.barrierProfit (a 0) N P ≤ p.barrierProfit 0 N P :=
    hanti.antitoneOn ⟨le_rfl, one_pos⟩ ha01 ha0.1
  have hdet0 : p.barrierStrength (d 0) N P / (p.barrierStrength (d 0) N P +
      p.demStrength (d 1) (a 1) P) * p.barrierProfit 0 N (P + P) +
      (1 - p.barrierStrength (d 0) N P / (p.barrierStrength (d 0) N P +
        p.demStrength (d 1) (a 1) P)) * p.demIncomeZero (d 1) ≤ p.barrierProfit (a 0) N P := by
    rcases ha.2 0 with h | h
    · exact absurd h hsx.ne'
    · exact h
  have hkey : p.demStrength (d 1) (a 1) P ≠ 0 := by
    intro hz
    rw [hz, add_zero, div_self hsx.ne', one_mul, sub_self, zero_mul, add_zero] at hdet0
    linarith
  have hy0 : 0 < d 1 := by
    rcases (hd 1).1.eq_or_lt with h | h
    · exfalso
      have hB : p.demFullBudget (d 1) P = 0 := by
        rw [← h]
        exact (p.zero_capacity hN hNP).2.2.1
      have hz : a 1 = 0 := le_antisymm (hB ▸ ha1.2) ha1.1
      exact hkey (by rw [hz]; exact p.demStrength_zero hy hP)
    · exact h
  have hy1 : d 1 ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy.2⟩
  refine ⟨hy0, ?_⟩
  have hB1 : 0 < a 1 := by
    rcases ha1.1.eq_or_lt with h | h
    · exact absurd (by rw [← h]; exact p.demStrength_zero hy hP) hkey
    · exact h
  rcases ha0.1.eq_or_lt with h | h
  · exfalso
    have hs := p.demFullStrength_pos hy1 hP
    have hdet1 : p.demFullStrength (d 1) P / (p.demFullStrength (d 1) P +
        p.barrierStrength (a 0) N P) * p.demIncomeZero (d 1) +
        (1 - p.demFullStrength (d 1) P / (p.demFullStrength (d 1) P +
          p.barrierStrength (a 0) N P)) * p.wage 0 N (P + P) ≤
        p.demIncome (d 1) (a 1) P := by
      rcases ha.2 1 with h' | h'
      · exact absurd h' hs.ne'
      · exact h'
    rw [← h, h00, add_zero, div_self hs.ne', one_mul, sub_self, zero_mul, add_zero] at hdet1
    obtain ⟨hI, -, hc, -⟩ := p.demIncome_eq hy1 hP ha1.1 ha1.2
    have hB := p.demFullBudget_pos hy1 hP
    have : 0 < (p.demIncomeZero (d 1) - p.demWage (d 1)) * (a 1 / p.demFullBudget (d 1) P) :=
      mul_pos hc (div_pos hB1 hB)
    linarith
  · exact h

/-- **STEP-32** (Lemma B.17, step `step:lem:capacity_race:mixed`, “(a) Two kinds of peace”). At
peace with `δ_O > 0`, the elite earns less than `Π(0,N;P)`. -/
theorem race_od_peace_payoff_lt {N P : ℝ} (hN : 0 < N) (hNP : N < P) {d : Fin 2 → ℝ}
    (hd : ∀ i, d i ∈ Icc 0 p.τs) (hx : 0 < d 0)
    (hp : (p.raceContest ![.olig N, .dem] P d).RacePeace) :
    p.racePayoff ![.olig N, .dem] P d 0 < p.barrierProfit 0 N P := by
  have hτs := p.τs_spec.1
  obtain ⟨b, hb⟩ := id hp
  obtain ⟨a, ha⟩ := p.race_od_exists hN hNP hd (p.race_od_pos hN hNP hd hx hb).1 hp
  have ha0 := (p.race_od_pos hN hNP hd hx ha.1).2
  have hmem : a 0 ∈ Icc 0 (d 0) := ha.1.1 0
  rw [racePayoff, Contest.racePayoff_of_isEquilibrium _ ha]
  exact (p.barrierProfit_cont_anti hN hNP).2 ⟨le_rfl, one_pos⟩
    ⟨hmem.1, (hmem.2.trans (hd 0).2).trans_lt hτs.2⟩ ha0

/-- **STEP-32** (auxiliary). The oligarchy's payoff at war. -/
theorem race_od_war0 {N P : ℝ} {d : Fin 2 → ℝ}
    (hw : ¬ (p.raceContest ![.olig N, .dem] P d).RacePeace) :
    p.racePayoff ![.olig N, .dem] P d 0 =
      p.barrierStrength (d 0) N P / (p.barrierStrength (d 0) N P + p.demFullStrength (d 1) P) *
          p.barrierProfit 0 N (P + P) +
        (1 - p.barrierStrength (d 0) N P /
          (p.barrierStrength (d 0) N P + p.demFullStrength (d 1) P)) * p.demIncomeZero (d 1) := by
  rw [racePayoff, Contest.racePayoff_of_war _ hw]
  rfl

/-- **STEP-32** (auxiliary). The democracy's payoff at war. -/
theorem race_od_war1 {N P : ℝ} {d : Fin 2 → ℝ}
    (hw : ¬ (p.raceContest ![.olig N, .dem] P d).RacePeace) :
    p.racePayoff ![.olig N, .dem] P d 1 =
      p.demFullStrength (d 1) P / (p.demFullStrength (d 1) P + p.barrierStrength (d 0) N P) *
          p.demIncomeZero (d 1) +
        (1 - p.demFullStrength (d 1) P /
          (p.demFullStrength (d 1) P + p.barrierStrength (d 0) N P)) * p.wage 0 N (P + P) := by
  rw [racePayoff, Contest.racePayoff_of_war _ hw]
  rfl

/-- **STEP-32** (Lemma B.17, step `step:lem:capacity_race:mixed`, “(d) A democratic state fixed
first”, the limit). For every `δ_D ∈ (0, τ^s]` there is a positive threshold, depending on `δ_D` and
the parameters only, such that every elite share below it satisfies
`s(τ^s,N)(ω_O − 1) < s̄^D(1 − λ_O)`: as `ν → 0`, `s(τ^s,N)/P → 0`, `ω_O → 2^ρ` and `λ_O → 0`, while
`s̄^D/P > 0` does not depend on `ν`. -/
theorem race_narrow_elite {δD : ℝ} (hδD : δD ∈ Ioc 0 p.τs) :
    ∃ ν₀ > 0, ∀ N P : ℝ, 0 < N → N < P → N / P < ν₀ →
      p.barrierStrength p.τs N P * (p.ωO N P P - 1) <
        p.demFullStrength δD P * (1 - p.lamO δD N P) := by
  have hτs := p.τs_spec.1
  have hδ : δD ∈ Ioo (0 : ℝ) 1 := ⟨hδD.1, hδD.2.trans_lt hτs.2⟩
  have hρ := p.ρ_pos
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  obtain ⟨hb0, hb1⟩ := p.νbar_mem
  have hb1' : 0 < 1 - p.νbar := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = p.κ * p.τs * (1 - p.τs) ^ (p.γ * p.η / (1 - p.α * p.η)) *
    p.ψ p.τs ^ (-(1 - p.νbar)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = p.demFullStrength δD 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact p.demFullStrength_pos hδ one_pos
  obtain ⟨I0, hI0⟩ : ∃ I, I = p.demIncomeZero δD := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, ∀ ν, X ν = ν ^ p.νbar * (1 - ν) ^ (1 - p.νbar) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, ∀ ν, h ν = (p.ρ / (1 - p.ρ) * (ν / (1 - ν))) ^ p.ρ :=
    ⟨_, fun _ ↦ rfl⟩
  have hXc : ContinuousAt X 0 := by
    rw [show X = fun ν ↦ ν ^ p.νbar * (1 - ν) ^ (1 - p.νbar) from funext hX]
    exact (continuousAt_id.rpow_const (Or.inr hb0.le)).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hb1'.le))
  have hhc : ContinuousAt h 0 := by
    rw [show h = fun ν ↦ (p.ρ / (1 - p.ρ) * (ν / (1 - ν))) ^ p.ρ from funext hh]
    exact (continuousAt_const.mul (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
      (by norm_num))).rpow_const (Or.inr hρ.le)
  have hX0 : X 0 = 0 := by rw [hX, Real.zero_rpow hb0.ne', zero_mul]
  have hh0 : h 0 = 0 := by rw [hh, zero_div, mul_zero, Real.zero_rpow hρ.ne']
  have hXt := hXc.tendsto
  have hht := hhc.tendsto
  rw [hX0] at hXt
  rw [hh0] at hht
  have hXt' := hXt.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hht' := hht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨-, -, hω, -⟩ := p.ω_lam_props
  have hF : Tendsto (fun ν ↦ A * X ν * (p.ω ν - 1)) (𝓝[>] 0) (𝓝 (A * 0 * ((2 : ℝ) ^ p.ρ - 1))) :=
    (hXt'.const_mul A).mul (hω.sub_const 1)
  have hG : Tendsto (fun ν ↦ c * (1 - I0 * h ν)) (𝓝[>] 0) (𝓝 (c * (1 - I0 * 0))) :=
    ((hht'.const_mul I0).const_sub 1).const_mul c
  have hlim : A * 0 * ((2 : ℝ) ^ p.ρ - 1) < c * (1 - I0 * 0) := by
    simpa using hc0
  have hev := hF.eventually_lt hG hlim
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  refine ⟨u, hu, fun N P hN hNP hν ↦ ?_⟩
  have hP : 0 < P := hN.trans hNP
  have hν0 : 0 < N / P := div_pos hN hP
  have hν1 : N / P < 1 := (div_lt_one hP).2 hNP
  have hev' : A * X (N / P) * (p.ω (N / P) - 1) < c * (1 - I0 * h (N / P)) := hsub ⟨hν0, hν⟩
  have e1 : p.barrierStrength p.τs N P = P * (A * X (N / P)) := by
    rw [p.barrierStrength_eq ⟨hτs.1.le, hτs.2⟩ hN hNP, hX, hA]
    ring
  have e2 : p.demFullStrength δD P = P * c := by
    rw [hc, (p.demStrength_eq hδ hP (p.demFullBudget_pos hδ hP).le le_rfl).2.2,
      (p.demStrength_eq hδ one_pos (p.demFullBudget_pos hδ one_pos).le le_rfl).2.2]
    ring
  have e3 : p.ωO N P P = p.ω (N / P) := by
    rw [ωO, ← two_mul]
    exact (p.ω_lam_eq hN hNP).1
  have e4 : p.lamO δD N P = I0 * h (N / P) := by
    obtain ⟨W0, -, -⟩ := p.warPayoff_eq hN hNP
    simp only [oligWinPayoff] at W0
    have hPN : 0 < P - N := sub_pos.2 hNP
    have hPN' : P - N ≠ 0 := hPN.ne'
    have hν1' : 1 - N / P ≠ 0 := (sub_pos.2 hν1).ne'
    have hinv : p.ρ / (1 - p.ρ) * ((N / P) / (1 - N / P)) =
        ((1 - p.ρ) / p.ρ * ((P - N) / N))⁻¹ := by
      have e : (N / P) / (1 - N / P) = N / (P - N) := by
        rw [div_eq_div_iff hν1' hPN']
        field_simp
      rw [e, mul_inv, inv_div, inv_div]
    rw [lamO, W0, hh, hinv, hI0, Real.inv_rpow (by positivity), div_eq_mul_inv]
  rw [e1, e2, e3, e4]
  have := mul_lt_mul_of_pos_left hev' hP
  linarith

/-- **STEP-32** (auxiliary). `I^D(0)` is continuous at capacity zero. -/
theorem demIncomeZero_continuousAt_zero : ContinuousAt p.demIncomeZero 0 := by
  have h : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (p.α * p.η / (1 - p.α * p.η)) *
      (1 + p.α * p.η / (1 - p.α * p.η) * δ)) 0 :=
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simp))).mul
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  refine h.congr ?_
  filter_upwards [Iio_mem_nhds one_pos] with t ht
  exact (p.demIncomeZero_eq_of_lt_one ht).1.symm

/-- **STEP-32** (Lemma B.17, step `step:lem:capacity_race:mixed`, “(d) A democratic state fixed
first”). Let the democracy fix `δ_D ∈ (0, τ^s]`. If `s(τ^s,N)(ω_O − 1) < s̄^D(1 − λ_O)`, every
positive capacity pays the oligarchy less than building no state, and then the equilibrium armament
is `(0,0)`. Free exit is not used. -/
theorem race_od_best_response {N P : ℝ} (hN : 0 < N) (hNP : N < P) {δD : ℝ}
    (hδD : δD ∈ Ioc 0 p.τs)
    (hcond : p.barrierStrength p.τs N P * (p.ωO N P P - 1) <
      p.demFullStrength δD P * (1 - p.lamO δD N P)) :
    (∀ δO ∈ Ioc 0 p.τs, p.racePayoff ![.olig N, .dem] P ![δO, δD] 0 <
      p.racePayoff ![.olig N, .dem] P ![0, δD] 0) ∧
    (p.raceContest ![.olig N, .dem] P ![0, δD]).IsRaceEquilibriumArmament ![0, 0] := by
  have hτs := p.τs_spec.1
  have hP : 0 < P := hN.trans hNP
  have hmemT : p.τs ∈ Icc 0 p.τs := ⟨hτs.1.le, le_rfl⟩
  have hmem0 : (0 : ℝ) ∈ Icc 0 p.τs := ⟨le_rfl, hτs.1.le⟩
  obtain ⟨-, -, hmono, -⟩ := p.barrierStrength_peak hN hNP
  have hK := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hmk : ∀ {x y : ℝ}, x ∈ Icc 0 p.τs → y ∈ Icc 0 p.τs →
      ∀ i, (![x, y] : Fin 2 → ℝ) i ∈ Icc 0 p.τs := fun hx hy ↦
    Fin.forall_fin_two.2 ⟨hx, hy⟩
  have h0m : ∀ i, (![0, δD] : Fin 2 → ℝ) i ∈ Icc 0 p.τs := hmk hmem0 ⟨hδD.1.le, hδD.2⟩
  obtain ⟨hq, hpay, -⟩ := p.race_od_zero hN hNP h0m rfl
  refine ⟨fun δO hδO ↦ ?_, hq⟩
  rw [hpay]
  have hd := hmk (x := δO) (y := δD) ⟨hδO.1.le, hδO.2⟩ ⟨hδD.1.le, hδD.2⟩
  by_cases hp : (p.raceContest ![.olig N, .dem] P ![δO, δD]).RacePeace
  · exact p.race_od_peace_payoff_lt hN hNP hd hδO.1 hp
  · have hδ1 : δD ∈ Ioo (0 : ℝ) 1 := ⟨hδD.1, hδD.2.trans_lt hτs.2⟩
    have hsO := p.barrierStrength_pos ⟨hδO.1, hδO.2.trans_lt hτs.2⟩ hN hNP
    have hsD := p.demFullStrength_pos hδ1 hP
    have hWe : p.barrierProfit 0 N (P + P) = p.ωO N P P * p.barrierProfit 0 N P := by
      rw [ωO, div_mul_cancel₀ _ hK.ne']
    have hLe : p.demIncomeZero δD = p.lamO δD N P * p.barrierProfit 0 N P := by
      rw [lamO, div_mul_cancel₀ _ hK.ne']
    have hω1 := (p.ωO_eq hN hNP hP).2
    have hle' : p.barrierStrength δO N P ≤ p.barrierStrength p.τs N P :=
      hmono.monotoneOn ⟨hδO.1.le, hδO.2⟩ hmemT hδO.2
    have hkey : p.barrierStrength δO N P * (p.ωO N P P - 1) <
        p.demFullStrength δD P * (1 - p.lamO δD N P) :=
      (mul_le_mul_of_nonneg_right hle' (by linarith)).trans_lt hcond
    have hlot := (race_lottery_lt_iff (π := 1) hsO hsD.le hK).2 hkey
    rw [one_mul, ← hWe, ← hLe] at hlot
    exact (p.race_od_war0 hp).trans_lt hlot

/-- **STEP-32** (proof of Lemma B.17, `lem:capacity_race`, parts 3 and 4). Assume free exit. An
oligarchy (nation `0`, `N` firms) and a democracy (nation `1`) of equal population `P`; `I^D(0)`,
`s̄^D`, `λ_O` at the democracy's capacity `δ_D`. (1) At `δ_O = 0` there is peace with the
equilibrium armament `(0,0)` and the elite earns `Π(0,N;P)`; at `δ_O > 0`, peace requires `δ_D > 0`
and a positive tax, so the elite earns less than `Π(0,N;P)`. (2) No equilibrium of the race is at
peace; in every equilibrium both capacities are positive. (3) If the democracy fixes `δ_D > 0` and
`s(τ^s,N)(ω_O − 1) < s̄^D(1 − λ_O)`, the oligarchy's unique best response is `δ_O = 0`, and the
peace is unarmed; for every `δ_D ∈ (0, τ^s]` this holds for every elite share below a positive
threshold that depends on `δ_D` and the parameters only. -/
theorem lem_capacity_race_step3 {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    (∀ δD ∈ Icc 0 p.τs,
      (p.raceContest ![.olig N, .dem] P ![0, δD]).RacePeace ∧
      (p.raceContest ![.olig N, .dem] P ![0, δD]).IsRaceEquilibriumArmament ![0, 0] ∧
      p.racePayoff ![.olig N, .dem] P ![0, δD] 0 = p.barrierProfit 0 N P) ∧
    (∀ δO ∈ Ioc 0 p.τs, ∀ δD ∈ Icc 0 p.τs,
      (p.raceContest ![.olig N, .dem] P ![δO, δD]).RacePeace →
      0 < δD ∧
      (∀ a, (p.raceContest ![.olig N, .dem] P ![δO, δD]).RaceMutuallyDeterring a → 0 < a 0) ∧
      p.racePayoff ![.olig N, .dem] P ![δO, δD] 0 < p.barrierProfit 0 N P) ∧
    (∀ d, p.IsRaceEquilibrium ![.olig N, .dem] P d →
      ¬ (p.raceContest ![.olig N, .dem] P d).RacePeace ∧ 0 < d 0 ∧ 0 < d 1) ∧
    (∀ δD ∈ Ioc 0 p.τs,
      p.barrierStrength p.τs N P * (p.ωO N P P - 1) <
          p.demFullStrength δD P * (1 - p.lamO δD N P) →
        (∀ δO ∈ Ioc 0 p.τs, p.racePayoff ![.olig N, .dem] P ![δO, δD] 0 <
          p.racePayoff ![.olig N, .dem] P ![0, δD] 0) ∧
        (p.raceContest ![.olig N, .dem] P ![0, δD]).IsRaceEquilibriumArmament ![0, 0]) ∧
    ∀ δD ∈ Ioc 0 p.τs, ∃ ν₀ > 0, ∀ N' P' : ℝ, 0 < N' → N' < P' → N' / P' < ν₀ →
      p.barrierStrength p.τs N' P' * (p.ωO N' P' P' - 1) <
        p.demFullStrength δD P' * (1 - p.lamO δD N' P') := by
  have hτs := p.τs_spec.1
  have hP : 0 < P := hN.trans hNP
  have hmemT : p.τs ∈ Icc 0 p.τs := ⟨hτs.1.le, le_rfl⟩
  have hmem0 : (0 : ℝ) ∈ Icc 0 p.τs := ⟨le_rfl, hτs.1.le⟩
  obtain ⟨-, h00, hmono, -⟩ := p.barrierStrength_peak hN hNP
  have hK := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
  have hWK : p.barrierProfit 0 N P < p.barrierProfit 0 N (P + P) := by
    have h := (p.ωO_eq hN hNP hP).2
    rwa [ωO, one_lt_div hK] at h
  obtain ⟨hle, -, -, -, hLone⟩ := p.freeExit_bounds hτ₀ hN hNP hA5
  have hw2 : p.wage 0 N (P + P) < 1 := hLone P N hN hle
  have hanti := p.demIncomeZero_deriv.2.2.1
  have hI01 : p.demIncomeZero 0 = 1 := (p.zero_capacity hN hNP).2.1
  have hsD0 : p.demFullStrength 0 P = 0 := (p.zero_capacity hN hNP).2.2.2.1
  have hmk : ∀ {x y : ℝ}, x ∈ Icc 0 p.τs → y ∈ Icc 0 p.τs →
      ∀ i, (![x, y] : Fin 2 → ℝ) i ∈ Icc 0 p.τs := fun hx hy ↦
    Fin.forall_fin_two.2 ⟨hx, hy⟩
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨fun δD hδD ↦ ?_, fun δO hδO δD hδD hp ↦ ?_, fun d hE ↦ ?_, fun δD hδD hcond ↦ ?_,
    fun δD hδD ↦ p.race_narrow_elite hδD⟩
  · obtain ⟨h1, h2, -⟩ := p.race_od_zero hN hNP (d := ![0, δD]) (hmk hmem0 hδD) rfl
    exact ⟨⟨_, h1.1⟩, h1, h2⟩
  · have hd := hmk (x := δO) (y := δD) ⟨hδO.1.le, hδO.2⟩ hδD
    obtain ⟨b, hb⟩ := id hp
    exact ⟨(p.race_od_pos hN hNP hd hδO.1 hb).1,
      fun a ha ↦ (p.race_od_pos hN hNP hd hδO.1 ha).2,
      p.race_od_peace_payoff_lt hN hNP hd hδO.1 hp⟩
  · have hD := hE.1
    have hnp : ¬ (p.raceContest ![.olig N, .dem] P d).RacePeace := by
      intro hpc
      rcases (hD 0).1.eq_or_lt with h0 | h0
      · rcases (hD 1).1.eq_or_lt with h1 | h1
        · -- at `(0,0)` the oligarchy builds `τ^s` and wins for sure
          have hdev := hE.2 0 p.τs hmemT
          have hd' := update_mem_race hD 0 hmemT
          have hy' : Function.update d 0 p.τs 1 = 0 := by
            rw [Function.update_of_ne hne10]
            exact h1.symm
          have hx' : Function.update d 0 p.τs 0 = p.τs := Function.update_self _ _ _
          have hw' : ¬ (p.raceContest ![.olig N, .dem] P (Function.update d 0 p.τs)).RacePeace := by
            rintro ⟨b, hb⟩
            exact (p.race_od_pos hN hNP hd' (by rw [hx']; exact hτs.1) hb).1.ne' hy'
          have hS := p.barrierStrength_pos hτs hN hNP
          rw [p.race_od_war0 hw', hx', hy', hsD0, add_zero, div_self hS.ne', one_mul, sub_self,
            zero_mul, add_zero, (p.race_od_zero hN hNP hD h0.symm).2.1] at hdev
          linarith
        · -- at `(0, δ_D)` the democracy gives up its state
          have hdev := hE.2 1 0 hmem0
          have hd' := update_mem_race hD 1 hmem0
          have hx' : Function.update d 1 0 0 = 0 := by
            rw [Function.update_of_ne hne10.symm]
            exact h0.symm
          have hz := (p.race_od_zero hN hNP hd' hx').2.2
          rw [hz, (p.race_od_zero hN hNP hD h0.symm).2.2, Function.update_self] at hdev
          have := hanti ⟨le_rfl, one_pos⟩ ⟨(hD 1).1, (hD 1).2.trans_lt hτs.2⟩ h1
          linarith
      · -- at peace with `δ_O > 0` the oligarchy builds no state
        have hdev := hE.2 0 0 hmem0
        have hd' := update_mem_race hD 0 hmem0
        have hz := (p.race_od_zero hN hNP hd' (Function.update_self _ _ _)).2.1
        rw [hz] at hdev
        have := p.race_od_peace_payoff_lt hN hNP hD h0 hpc
        linarith
    have hx0 : 0 < d 0 := by
      rcases (hD 0).1.eq_or_lt with h | h
      · exact absurd ⟨_, (p.race_od_zero hN hNP hD h.symm).1.1⟩ hnp
      · exact h
    refine ⟨hnp, hx0, ?_⟩
    rcases (hD 1).1.eq_or_lt with h1 | h1
    · -- the democracy at zero capacity loses for sure; a small state gives it a chance
      exfalso
      have hsx := p.barrierStrength_pos ⟨hx0, (hD 0).2.trans_lt hτs.2⟩ hN hNP
      have hc := p.demIncomeZero_continuousAt_zero
      have hgt : p.wage 0 N (P + P) < p.demIncomeZero 0 := by rw [hI01]; exact hw2
      obtain ⟨y, hyw, hy⟩ := ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds hgt)).and (Ioc_mem_nhdsGT hτs.1) |>.exists
      have hdev := hE.2 1 y ⟨hy.1.le, hy.2⟩
      have hd' := update_mem_race hD 1 (x := y) ⟨hy.1.le, hy.2⟩
      have hy' : Function.update d 1 y 1 = y := Function.update_self _ _ _
      have hx' : Function.update d 1 y 0 = d 0 := Function.update_of_ne hne10.symm _ _
      have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_lt hτs.2⟩
      have hsD := p.demFullStrength_pos hy1 hP
      have hbase : p.racePayoff ![.olig N, .dem] P d 1 = p.wage 0 N (P + P) := by
        rw [p.race_od_war1 hnp, ← h1, hsD0, zero_add, zero_div, zero_mul, sub_zero, one_mul,
          zero_add]
      rw [hbase] at hdev
      have hgain : p.wage 0 N (P + P) < p.racePayoff ![.olig N, .dem] P
          (Function.update d 1 y) 1 := by
        by_cases hp' : (p.raceContest ![.olig N, .dem] P (Function.update d 1 y)).RacePeace
        · obtain ⟨a, ha⟩ := p.race_od_exists hN hNP hd' (by rw [hy']; exact hy.1) hp'
          rw [racePayoff, Contest.racePayoff_of_isEquilibrium _ ha]
          have hmem : a 0 ∈ Ico (0 : ℝ) 1 := by
            have h3 : a 0 ∈ Icc 0 (Function.update d 1 y 0) := ha.1.1 0
            exact ⟨h3.1, (h3.2.trans (hd' 0).2).trans_lt hτs.2⟩
          have ht := p.barrierStrength_nonneg hmem hN hNP
          have hdet : p.demFullStrength (Function.update d 1 y 1) P /
              (p.demFullStrength (Function.update d 1 y 1) P + p.barrierStrength (a 0) N P) *
                p.demIncomeZero (Function.update d 1 y 1) +
              (1 - p.demFullStrength (Function.update d 1 y 1) P /
                (p.demFullStrength (Function.update d 1 y 1) P + p.barrierStrength (a 0) N P)) *
                p.wage 0 N (P + P) ≤ p.demIncome (Function.update d 1 y 1) (a 1) P := by
            rcases ha.1.2 1 with h' | h'
            · have h3 : p.demFullStrength (Function.update d 1 y 1) P = 0 := h'
              rw [hy'] at h3
              exact absurd h3 hsD.ne'
            · exact h'
          change p.wage 0 N (P + P) < p.demIncome (Function.update d 1 y 1) (a 1) P
          rw [hy'] at hdet ⊢
          exact (race_lottery_gt (div_pos hsD (by positivity)) hyw).trans_le hdet
        · rw [p.race_od_war1 hp', hy', hx']
          exact race_lottery_gt (div_pos hsD (by positivity)) hyw
      linarith
    · exact h1
  · exact p.race_od_best_response hN hNP hδD hcond

/-- **RES-48** (Appendix B.12, `appendix:capacity`, Lemma B.17, `lem:capacity_race`), part 1.
Two democracies of equal size: the unique equilibrium is `(0,0)`, and it is strict. -/
theorem lem_capacity_race_part1 {P : ℝ} (hP : 0 < P) :
    (∀ d, p.IsRaceEquilibrium (fun _ ↦ .dem) P d ↔ d = fun _ ↦ 0) ∧
      p.IsStrictRaceEquilibrium (fun _ ↦ .dem) P (fun _ ↦ 0) :=
  p.lem_capacity_race_step1 hP

/-- **RES-48**, part 2. Assume (POP) and free exit. Two oligarchies of equal size with the same
elite: the unique equilibrium is `(τ^s, τ^s)`, they fight, and it is strict. -/
theorem lem_capacity_race_part2 (hPOP : p.POP) {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    (∀ d, p.IsRaceEquilibrium (fun _ ↦ .olig N) P d ↔ d = fun _ ↦ p.τs) ∧
      ¬ (p.raceContest (fun _ ↦ .olig N) P (fun _ ↦ p.τs)).RacePeace ∧
      p.IsStrictRaceEquilibrium (fun _ ↦ .olig N) P (fun _ ↦ p.τs) :=
  p.lem_capacity_race_step2 hPOP hN hNP hτ₀ hA5

/-- **RES-48**, part 3. Assume free exit. An oligarchy and a democracy of equal size are at
peace in no equilibrium: in every equilibrium both build a state, and they fight. -/
theorem lem_capacity_race_part3 {N P τ₀ : ℝ} (hN : 0 < N) (hNP : N < P) (hτ₀ : τ₀ ∈ Ico 0 1)
    (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) :
    ∀ d, p.IsRaceEquilibrium ![.olig N, .dem] P d →
      ¬ (p.raceContest ![.olig N, .dem] P d).RacePeace ∧ 0 < d 0 ∧ 0 < d 1 :=
  (p.lem_capacity_race_step3 hN hNP hτ₀ hA5).2.2.1

/-- **RES-48**, part 4. If the democracy fixes `δ_D ∈ (0, τ^s]` first and forever, there is an
unarmed peace against every sufficiently narrow elite: below a threshold for the elite share
that depends on `δ_D` and the parameters only, building no state is the oligarchy's unique best
response, and then the equilibrium armament is `(0,0)`. -/
theorem lem_capacity_race_part4 :
    ∀ δD ∈ Ioc 0 p.τs, ∃ ν₀ > 0, ∀ N P : ℝ, 0 < N → N < P → N / P < ν₀ →
      (∀ δO ∈ Ioc 0 p.τs, p.racePayoff ![.olig N, .dem] P ![δO, δD] 0 <
        p.racePayoff ![.olig N, .dem] P ![0, δD] 0) ∧
      (p.raceContest ![.olig N, .dem] P ![0, δD]).RacePeace ∧
      (p.raceContest ![.olig N, .dem] P ![0, δD]).IsRaceEquilibriumArmament ![0, 0] := by
  intro δD hδD
  obtain ⟨ν₀, hν₀, h⟩ := p.race_narrow_elite hδD
  refine ⟨ν₀, hν₀, fun N P hN hNP hν ↦ ?_⟩
  obtain ⟨h1, h2⟩ := p.race_od_best_response hN hNP hδD (h N P hN hNP hν)
  exact ⟨h1, ⟨_, h2.1⟩, h2⟩

end Params

end DemOlig
