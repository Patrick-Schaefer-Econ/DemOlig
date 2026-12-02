/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Contest.Equilibrium
public import DemOlig.Contest.OligOligCompStat
public import DemOlig.Discussion.Tribute

/-!
# Lemma B.5 (`lem:equilibrium`) at the pairings of the paper

Lemma B.5 (`lem:equilibrium`, Appendix B.5, `appendix:prize`) for the contests of the paper:
`p.contest n` of two nations of a common capacity `δ ∈ (0, τ^s]` (A3) whose oligarchies satisfy
free exit (A5), and the two pairings with a given tribute (DEF-30, DEF-31). The steps "regularity"
(STEP-40) and "victory pays" (STEP-46) of the proof show that they satisfy the hypotheses
(G1)–(G3) of `Contest/Equilibrium.lean`, and (G4) wherever some pair is mutually deterring; the
three parts (RES-67) then follow from the other five steps.

* Free exit of an oligarchy is `w(τ₀,N;P) ≤ Π(τ₀,N;P)` at some `τ₀ ∈ [0,1)`, as elsewhere where a
  proof uses it only through `N ≤ (1−ρ)P` (RES-15).
* "Every equilibrium at peace" is a peaceful path on which no mover gains by attacking (DEF-33).
* Two tests of the definitions: part 1 instantiated at two democracies (an equilibrium at the
  unarmed pair, whose play is the unarmed peace) and at identical oligarchies at peace (an
  equilibrium at the smallest deterring common tax `τ̲`).
-/

@[expose] public section

namespace DemOlig

open Set

namespace Params

variable (p : Params)

/-- **DEF-32** (A5 for a nation). An oligarchy with `N` firms satisfies free exit at some tax
`τ₀ ∈ [0,1)`, `w(τ₀,N;P) ≤ Π(τ₀,N;P)`; a democracy has free entry and exit. -/
def HasFreeExit (n : Nation) : Prop :=
  match n.regime with
  | .dem => True
  | .olig N => ∃ τ₀ ∈ Ico (0 : ℝ) 1, p.wage τ₀ N n.P ≤ p.barrierProfit τ₀ N n.P

/-- **DEF-32** (Section 4.1, `subsec:contest_setup`; Lemma B.5, `lem:equilibrium`). The contests
of the paper at the common capacity `δ`: two admissible nations of capacity `δ` whose oligarchies
satisfy free exit; an oligarchy and a democracy of a common population with a tribute
`X ∈ [0, P(I^D(0) − w^D)]`, which leaves the democracy some budget (DEF-30); two identical
oligarchies with any net tribute `x` (DEF-31). -/
inductive IsPairing (δ : ℝ) : Contest → Prop
  /-- two nations of capacity `δ`, with free exit -/
  | nations (n : Fin 2 → Nation) (hn : ∀ i, (n i).IsAdmissible) (hδ : ∀ i, (n i).δ = δ)
      (hA5 : ∀ i, p.HasFreeExit (n i)) : IsPairing δ (p.contest n)
  /-- an oligarchy and a democracy with the tribute `X` -/
  | withODTribute {N P X τ₀ : ℝ} (hN : 0 < N) (hNP : N < P) (hτ₀ : τ₀ ∈ Ico 0 1)
      (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) (hX : 0 ≤ X)
      (hXP : X / P ≤ p.demIncomeZero δ - p.demWage δ) : IsPairing δ (p.odTribute N P δ X)
  /-- two identical oligarchies with the net tribute `x` -/
  | withOOTribute {N P x τ₀ : ℝ} (hN : 0 < N) (hNP : N < P) (hτ₀ : τ₀ ∈ Ico 0 1)
      (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P) : IsPairing δ (p.ooTribute N P δ x)

/-! ### Steps 1 and 2: the pairings satisfy the hypotheses -/

/-- **STEP-40** (G1)–(G3) for a nation. For an admissible nation of capacity `δ ≤ τ^s`: its
armaments form a nonempty compact interval, its full strength is positive, its peace income is
continuous and weakly decreasing on them, and its peacetime strength is continuous on them and
lies in `[0, s̄]`. A democracy: `I^D(B;P)` is affine and decreasing, `s^D(B) = s̄^D B/B̄^D`
(RES-10, RES-11). An oligarchy: `Π(τ,N;P) = Π(0,N;P) π(τ)` with `π` continuous and decreasing
(RES-20), and `s(·,N)` is continuous and increasing on `[0, τ^s]` from `s(0,N) = 0` (RES-08). -/
theorem nation_regular {n : Nation} (hn : n.IsAdmissible) (hδs : n.δ ≤ p.τs) :
    (p.armaments n).Nonempty ∧ 0 < p.fullStrength n ∧ IsCompact (p.armaments n) ∧
      ContinuousOn (p.peaceIncome n) (p.armaments n) ∧
      AntitoneOn (p.peaceIncome n) (p.armaments n) ∧
      ContinuousOn (p.peaceStrength n) (p.armaments n) ∧
      (∀ x ∈ p.armaments n, 0 ≤ p.peaceStrength n x) ∧
      ∀ x ∈ p.armaments n, p.peaceStrength n x ≤ p.fullStrength n := by
  refine ⟨⟨0, p.zero_mem_armaments hn⟩, p.fullStrength_pos hn, ?_⟩
  obtain ⟨r, P, δ⟩ := n
  cases r with
  | dem =>
    obtain ⟨hP, hδ, -⟩ := hn
    have hBbar := p.demFullBudget_pos hδ hP
    obtain ⟨-, -, hgap, -⟩ := p.demIncome_eq hδ hP le_rfl hBbar.le
    have hsD := p.demFullStrength_pos hδ hP
    have hIe : ∀ x ∈ Icc 0 (p.demFullBudget δ P), p.demIncome δ x P = p.demIncomeZero δ -
        (p.demIncomeZero δ - p.demWage δ) * (x / p.demFullBudget δ P) :=
      fun x hx ↦ (p.demIncome_eq hδ hP hx.1 hx.2).1
    have hSe : ∀ x ∈ Icc 0 (p.demFullBudget δ P),
        p.demStrength δ x P = p.demFullStrength δ P * (x / p.demFullBudget δ P) :=
      fun x hx ↦ (p.demStrength_eq hδ hP hx.1 hx.2).1
    change IsCompact (Icc 0 (p.demFullBudget δ P)) ∧
      ContinuousOn (fun x ↦ p.demIncome δ x P) (Icc 0 (p.demFullBudget δ P)) ∧
      AntitoneOn (fun x ↦ p.demIncome δ x P) (Icc 0 (p.demFullBudget δ P)) ∧
      ContinuousOn (fun x ↦ p.demStrength δ x P) (Icc 0 (p.demFullBudget δ P)) ∧
      (∀ x ∈ Icc 0 (p.demFullBudget δ P), 0 ≤ p.demStrength δ x P) ∧
      ∀ x ∈ Icc 0 (p.demFullBudget δ P), p.demStrength δ x P ≤ p.demFullStrength δ P
    refine ⟨isCompact_Icc,
      ((continuous_const.sub (continuous_const.mul (continuous_id.div_const _))).continuousOn).congr
        hIe, fun x hx y hy hxy ↦ ?_,
      ((continuous_const.mul (continuous_id.div_const _)).continuousOn).congr hSe,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h := div_le_div_of_nonneg_right hxy hBbar.le
      change p.demIncome δ y P ≤ p.demIncome δ x P
      rw [hIe x hx, hIe y hy]
      linarith [mul_le_mul_of_nonneg_left h hgap.le]
    · rw [hSe x hx]
      exact mul_nonneg hsD.le (div_nonneg hx.1 hBbar.le)
    · rw [hSe x hx]
      exact mul_le_of_le_one_right hsD.le ((div_le_one hBbar).2 hx.2)
  | olig N =>
    obtain ⟨hP, hδ, hN, hNP⟩ := hn
    change δ ≤ p.τs at hδs
    have hsub : Icc 0 δ ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hδ.2⟩
    have hsub' : Icc 0 δ ⊆ Icc 0 p.τs := Icc_subset_Icc_right hδs
    have hsub1 : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans hδ.2.le⟩
    have hK := p.barrierProfit_pos ⟨le_rfl, one_pos⟩ hN hNP
    have he : ∀ x ∈ Icc 0 δ, p.barrierProfit x N P = p.π x * p.barrierProfit 0 N P := by
      intro x hx
      rw [← p.barrierProfit_div_eq_π (hsub hx) hN hNP, div_mul_cancel₀ _ hK.ne']
    obtain ⟨hπc, hπa, -, -⟩ := p.π_props
    obtain ⟨hSc, hS0, hSm, -⟩ := p.barrierStrength_peak hN hNP
    change IsCompact (Icc 0 δ) ∧ ContinuousOn (fun x ↦ p.barrierProfit x N P) (Icc 0 δ) ∧
      AntitoneOn (fun x ↦ p.barrierProfit x N P) (Icc 0 δ) ∧
      ContinuousOn (fun x ↦ p.barrierStrength x N P) (Icc 0 δ) ∧
      (∀ x ∈ Icc 0 δ, 0 ≤ p.barrierStrength x N P) ∧
      ∀ x ∈ Icc 0 δ, p.barrierStrength x N P ≤ p.barrierStrength δ N P
    have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.1.le⟩
    refine ⟨isCompact_Icc, ((hπc.mono hsub1).mul continuousOn_const).congr he,
      fun x hx y hy hxy ↦ ?_, hSc.mono hsub, fun x hx ↦ ?_,
      fun x hx ↦ hSm.monotoneOn (hsub' hx) (hsub' ⟨hδ.1.le, le_rfl⟩) hx.2⟩
    · change p.barrierProfit y N P ≤ p.barrierProfit x N P
      rw [he x hx, he y hy]
      exact mul_le_mul_of_nonneg_right (hπa.antitoneOn (hsub1 hx) (hsub1 hy) hxy) hK.le
    · have h := hSm.monotoneOn (hsub' h0) (hsub' hx) hx.1
      change p.barrierStrength 0 N P ≤ p.barrierStrength x N P at h
      rw [hS0] at h
      exact h

/-- **STEP-40** (G1)–(G3) for the contest of two admissible nations of capacities at most
`τ^s`. -/
theorem contest_isRegular {n : Fin 2 → Nation} (hn : ∀ i, (n i).IsAdmissible)
    (hδs : ∀ i, (n i).δ ≤ p.τs) : (p.contest n).IsRegular where
  arms_nonempty i := (p.nation_regular (hn i) (hδs i)).1
  arms_compact i := (p.nation_regular (hn i) (hδs i)).2.2.1
  I_continuousOn i := (p.nation_regular (hn i) (hδs i)).2.2.2.1
  I_antitoneOn i := (p.nation_regular (hn i) (hδs i)).2.2.2.2.1
  S_continuousOn i := (p.nation_regular (hn i) (hδs i)).2.2.2.2.2.1
  sbar_pos i := (p.nation_regular (hn i) (hδs i)).2.1
  S_nonneg i := (p.nation_regular (hn i) (hδs i)).2.2.2.2.2.2.1
  S_le_sbar i := (p.nation_regular (hn i) (hδs i)).2.2.2.2.2.2.2

/-- **STEP-46** (G4) for two nations `a` (the decisive group of `a` after a war against `b`) of a
common capacity with free exit: victory pays at least as much as defeat, unless `a` is a
democracy and `b` an oligarchy. An elite prefers victory, `Π(0,N;Q) > 1` (RES-15), while defeat
pays it `w(0,N';Q) < 1` against an oligarchy (RES-15, free exit of the victor) or `I^D(0) < 1`
against a democracy (RES-10); two democracies of a common capacity have `W = L = I^D(0)`. -/
theorem defeat_le_win_or {a b : Nation} (ha : a.IsAdmissible) (hb : b.IsAdmissible)
    (hδ : a.δ = b.δ) (hA5a : p.HasFreeExit a) (hA5b : p.HasFreeExit b) :
    p.defeatPayoff b (a.P + b.P) ≤ p.winPayoff a (a.P + b.P) ∨
      (a.regime = .dem ∧ ∃ N, b.regime = .olig N) := by
  obtain ⟨ra, Pa, δa⟩ := a
  obtain ⟨rb, Pb, δb⟩ := b
  obtain ⟨hPa, hδa, ha'⟩ := ha
  obtain ⟨hPb, hδb, hb'⟩ := hb
  change δa = δb at hδ
  cases ra with
  | dem =>
    cases rb with
    | dem =>
      left
      change p.demIncomeZero δb ≤ p.demIncomeZero δa
      rw [hδ]
    | olig N => exact Or.inr ⟨rfl, N, rfl⟩
  | olig Na =>
    obtain ⟨hNa, hNPa⟩ : 0 < Na ∧ Na < Pa := ha'
    obtain ⟨τa, hτa, hfa⟩ : ∃ τ₀ ∈ Ico (0 : ℝ) 1, p.wage τ₀ Na Pa ≤ p.barrierProfit τ₀ Na Pa :=
      hA5a
    have hFa := p.freeExit_bounds hτa hNa hNPa hfa
    left
    cases rb with
    | dem =>
      change p.demIncomeZero δb ≤ p.barrierProfit 0 Na (Pa + Pb)
      linarith [hFa.2.2.2.1 Pb hPb, p.demIncomeZero_deriv.2.2.2.2 δb hδb]
    | olig Nb =>
      obtain ⟨hNb, hNPb⟩ : 0 < Nb ∧ Nb < Pb := hb'
      obtain ⟨τb, hτb, hfb⟩ : ∃ τ₀ ∈ Ico (0 : ℝ) 1, p.wage τ₀ Nb Pb ≤ p.barrierProfit τ₀ Nb Pb :=
        hA5b
      have hFb := p.freeExit_bounds hτb hNb hNPb hfb
      change p.wage 0 Nb (Pa + Pb) ≤ p.barrierProfit 0 Na (Pa + Pb)
      linarith [hFa.2.2.2.1 Pb hPb, hFa.2.2.2.2 Pb Nb hNb hFb.1]

/-- **STEP-46** (G4), a democracy `a` against an oligarchy `b`. The democracy's peace income is
at most `I^D(0)`, its payoff after a victory, and reaches it only at the budget `0`, where its
strength is `0`; the elite's peace income `Π(τ,N;P_b) ≤ Π(0,N;P_b)` is below its payoff after a
victory, `Π(0,N;P_a + P_b)` (RES-18, part 1). -/
theorem dem_olig_bound {a b : Nation} (ha : a.IsAdmissible) (hb : b.IsAdmissible)
    (hda : a.regime = .dem) {N : ℝ} (hdb : b.regime = .olig N) :
    ∀ x ∈ p.armaments a, p.peaceIncome a x ≤ p.winPayoff a (a.P + b.P) ∧
      (p.winPayoff a (a.P + b.P) ≤ p.peaceIncome a x → p.peaceStrength a x = 0 ∧
        ∀ y ∈ p.armaments b, p.peaceIncome b y < p.winPayoff b (a.P + b.P)) := by
  obtain ⟨ra, Pa, δa⟩ := a
  obtain ⟨rb, Pb, δb⟩ := b
  obtain rfl : ra = .dem := hda
  obtain rfl : rb = .olig N := hdb
  obtain ⟨hPa, hδa, -⟩ := ha
  obtain ⟨hPb, hδb, hN, hNP⟩ := hb
  intro x hx
  change x ∈ Icc 0 (p.demFullBudget δa Pa) at hx
  obtain ⟨hI, -, hgap, -⟩ := p.demIncome_eq hδa hPa hx.1 hx.2
  have hBbar := p.demFullBudget_pos hδa hPa
  have hb0 : 0 ≤ x / p.demFullBudget δa Pa := div_nonneg hx.1 hBbar.le
  change p.demIncome δa x Pa ≤ p.demIncomeZero δa ∧
    (p.demIncomeZero δa ≤ p.demIncome δa x Pa → p.demStrength δa x Pa = 0 ∧
      ∀ y ∈ Icc 0 δb, p.barrierProfit y N Pb < p.barrierProfit 0 N (Pa + Pb))
  rw [hI]
  refine ⟨by nlinarith [mul_nonneg hgap.le hb0], fun hle ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · have hx0 : x / p.demFullBudget δa Pa = 0 := le_antisymm (by nlinarith) hb0
    rw [(p.demStrength_eq hδa hPa hx.1 hx.2).1, hx0, mul_zero]
  · have hy1 : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_lt hδb.2⟩
    have h0 : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, one_pos⟩
    have hK := p.barrierProfit_pos h0 hN hNP
    have hπ : p.π y ≤ 1 := p.π_le_one ⟨hy1.1, hy1.2.le⟩
    have h1 : p.barrierProfit y N Pb ≤ p.barrierProfit 0 N Pb := by
      rw [← div_le_one hK, p.barrierProfit_div_eq_π hy1 hN hNP]
      exact hπ
    have h2 : p.barrierProfit 0 N Pb < p.barrierProfit 0 N (Pa + Pb) :=
      (p.prop_prize_part1 h0 hN).1 (mem_Ioi.2 hNP) (mem_Ioi.2 (by linarith))
        (by linarith : Pb < Pa + Pb)
    exact h1.trans_lt h2

/-- **STEP-46** (G4) fails only without peace. If victory pays nation `i` less than defeat, its
peace income is at most its payoff after a victory and reaches it only where its strength is `0`
and the rival's peace income lies below the rival's payoff after a victory, then no pair is
mutually deterring: a deterred `i` would need `ℓ_i ≤ I_i ≤ W_i ≤ ℓ_i`, so its strength is `0`, and
the rival's attack wins for sure and pays more than peace. -/
theorem _root_.DemOlig.Contest.not_peace_of_prefers_defeat (C : Contest) (hC : C.IsRegular)
    {i : Fin 2} (hWL : C.W i < C.L i)
    (hI : ∀ x ∈ C.arms i, C.I i x ≤ C.W i ∧
      (C.W i ≤ C.I i x → C.S i x = 0 ∧ ∀ y ∈ C.arms i.rev, C.I i.rev y < C.W i.rev)) :
    ¬ C.Peace := by
  rintro ⟨a, harms, hdet⟩
  have hdi := (C.deterred_iff i a).1 (hdet i)
  have hden := C.winProb_den_pos hC (harms i.rev)
  have hS := hC.S_nonneg i.rev _ (harms i.rev)
  have hp : C.winProb i (a i.rev) ≤ 1 := by
    rw [Contest.winProb, div_le_one hden]
    linarith
  have hlot : C.W i ≤ C.lottery i (a i.rev) := by
    simp only [Contest.lottery]
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hWL.le)]
  obtain ⟨hS0, hj⟩ := (hI (a i) (harms i)).2 (hlot.trans hdi)
  have hdj := (C.deterred_iff i.rev a).1 (hdet i.rev)
  have hsj := hC.sbar_pos i.rev
  simp only [Contest.lottery, Contest.winProb, Fin.rev_rev, hS0, add_zero, div_self hsj.ne',
    one_mul, sub_self, zero_mul] at hdj
  linarith [hj (a i.rev) (harms i.rev)]

/-- **STEP-40** (Lemma B.5, `lem:equilibrium`, step "regularity" of the proof). For
`δ ∈ (0, τ^s]`, every contest of the paper satisfies (G1)–(G3): its armaments form a compact
interval, its peace income is continuous and falls weakly in its own armament, its peacetime
strength is continuous and lies between zero and its full strength, which is positive. -/
theorem lem_equilibrium_step1_1 {δ : ℝ} (hδ : δ ∈ Ioc 0 p.τs) {C : Contest}
    (hC : p.IsPairing δ C) : C.IsRegular := by
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt p.τs_spec.1.2⟩
  cases hC with
  | nations n hn hδn _ =>
    exact p.contest_isRegular hn fun i ↦ (hδn i).trans_le hδ.2
  | @withODTribute N P X τ₀ hN hNP hτ₀ hA5 hX hXP =>
    have hP : 0 < P := hN.trans hNP
    have hO : Nation.IsAdmissible ⟨.olig N, P, δ⟩ := ⟨hP, hδ1, hN, hNP⟩
    have hD : Nation.IsAdmissible ⟨.dem, P, δ⟩ := ⟨hP, hδ1, trivial⟩
    obtain ⟨-, hsO, -, hOc, hOa, hOSc, hOS0, hOS1⟩ := p.nation_regular hO hδ.2
    obtain ⟨-, hsD, -, hDc, hDa, hDSc, hDS0, hDS1⟩ := p.nation_regular hD hδ.2
    have hBbar := p.demFullBudget_pos hδ1 hP
    -- the democracy's budgets with tribute
    have hTsub : {B | B ∈ Icc 0 (p.demFullBudget δ P) ∧
        (p.demIncomeZero δ - p.demWage δ) * (B / p.demFullBudget δ P) + X / P ≤
          p.demIncomeZero δ - p.demWage δ} ⊆ Icc 0 (p.demFullBudget δ P) := fun _ hx ↦ hx.1
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
      fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
    · exact ⟨0, le_rfl, hδ1.1.le⟩
    · refine ⟨0, ⟨le_rfl, hBbar.le⟩, ?_⟩
      rw [zero_div, mul_zero, zero_add]
      exact hXP
    · exact isCompact_Icc
    · exact isCompact_Icc.inter_right (isClosed_le
        ((continuous_const.mul (continuous_id.div_const _)).add continuous_const)
        continuous_const)
    · change ContinuousOn (fun τ ↦ p.barrierProfit τ N P + X / N) (Icc 0 δ)
      exact hOc.add continuousOn_const
    · change ContinuousOn (fun B ↦ p.demIncome δ B P - X / P) _
      exact (hDc.mono hTsub).sub continuousOn_const
    · intro x hx y hy hxy
      have h : p.barrierProfit y N P ≤ p.barrierProfit x N P := hOa hx hy hxy
      change p.barrierProfit y N P + X / N ≤ p.barrierProfit x N P + X / N
      linarith
    · intro x hx y hy hxy
      have h : p.demIncome δ y P ≤ p.demIncome δ x P := hDa (hTsub hx) (hTsub hy) hxy
      change p.demIncome δ y P - X / P ≤ p.demIncome δ x P - X / P
      linarith
    · exact hOSc
    · exact hDSc.mono hTsub
    · exact hsO
    · exact hsD
    · exact hOS0
    · exact fun x hx ↦ hDS0 x (hTsub hx)
    · exact hOS1
    · exact fun x hx ↦ hDS1 x (hTsub hx)
  | @withOOTribute N P x τ₀ hN hNP hτ₀ hA5 =>
    have hP : 0 < P := hN.trans hNP
    obtain ⟨hne, hs, hc, hIc, hIa, hSc, hS0, hS1⟩ :=
      p.nation_regular (n := ⟨.olig N, P, δ⟩) ⟨hP, hδ1, hN, hNP⟩ hδ.2
    refine ⟨fun _ ↦ hne, fun _ ↦ hc, fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ hSc, fun _ ↦ hs,
      fun _ ↦ hS0, fun _ ↦ hS1⟩
    · fin_cases i
      · change ContinuousOn (fun τ ↦ p.barrierProfit τ N P + x * p.barrierProfit 0 N P) (Icc 0 δ)
        exact hIc.add continuousOn_const
      · change ContinuousOn (fun τ ↦ p.barrierProfit τ N P - x * p.barrierProfit 0 N P) (Icc 0 δ)
        exact hIc.sub continuousOn_const
    · fin_cases i
      · intro a ha b hb hab
        have h : p.barrierProfit b N P ≤ p.barrierProfit a N P := hIa ha hb hab
        change p.barrierProfit b N P + x * p.barrierProfit 0 N P ≤
          p.barrierProfit a N P + x * p.barrierProfit 0 N P
        linarith
      · intro a ha b hb hab
        have h : p.barrierProfit b N P ≤ p.barrierProfit a N P := hIa ha hb hab
        change p.barrierProfit b N P - x * p.barrierProfit 0 N P ≤
          p.barrierProfit a N P - x * p.barrierProfit 0 N P
        linarith

/-- **STEP-46** (Lemma B.5, `lem:equilibrium`, step "victory pays" of the proof). For
`δ ∈ (0, τ^s]`, wherever some pair of a contest of the paper is mutually deterring, victory pays
each decisive group at least as much as defeat (G4). -/
theorem lem_equilibrium_step1_2 {δ : ℝ} (hδ : δ ∈ Ioc 0 p.τs) {C : Contest}
    (hC : p.IsPairing δ C) : C.Peace → ∀ i, C.L i ≤ C.W i := by
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt p.τs_spec.1.2⟩
  have hreg := p.lem_equilibrium_step1_1 hδ hC
  cases hC with
  | nations n hn hδn hA5 =>
    intro hpeace i
    have hQ : (n 0).P + (n 1).P = (n i).P + (n i.rev).P := by
      fin_cases i
      · rfl
      · exact add_comm _ _
    rcases p.defeat_le_win_or (hn i) (hn i.rev) ((hδn i).trans (hδn i.rev).symm) (hA5 i)
        (hA5 i.rev) with h | ⟨hdem, N, holig⟩
    · change p.defeatPayoff (n i.rev) ((n 0).P + (n 1).P) ≤ p.winPayoff (n i) ((n 0).P + (n 1).P)
      rw [hQ]
      exact h
    · by_contra hlt
      refine (p.contest n).not_peace_of_prefers_defeat hreg (not_le.1 hlt) ?_ hpeace
      change ∀ x ∈ p.armaments (n i), p.peaceIncome (n i) x ≤
          p.winPayoff (n i) ((n 0).P + (n 1).P) ∧
        (p.winPayoff (n i) ((n 0).P + (n 1).P) ≤ p.peaceIncome (n i) x →
          p.peaceStrength (n i) x = 0 ∧ ∀ y ∈ p.armaments (n i.rev),
            p.peaceIncome (n i.rev) y < p.winPayoff (n i.rev) ((n 0).P + (n 1).P))
      rw [hQ]
      exact p.dem_olig_bound (hn i) (hn i.rev) hdem holig
  | @withODTribute N P X τ₀ hN hNP hτ₀ hA5 hX hXP =>
    have hP : 0 < P := hN.trans hNP
    have hO : Nation.IsAdmissible ⟨.olig N, P, δ⟩ := ⟨hP, hδ1, hN, hNP⟩
    have hD : Nation.IsAdmissible ⟨.dem, P, δ⟩ := ⟨hP, hδ1, trivial⟩
    -- the democracy's budgets with tribute
    have hTsub : {B | B ∈ Icc 0 (p.demFullBudget δ P) ∧
        (p.demIncomeZero δ - p.demWage δ) * (B / p.demFullBudget δ P) + X / P ≤
          p.demIncomeZero δ - p.demWage δ} ⊆ Icc 0 (p.demFullBudget δ P) := fun _ hx ↦ hx.1
    intro hpeace i
    have hF := p.freeExit_bounds hτ₀ hN hNP hA5
    fin_cases i
    · change p.demIncomeZero δ ≤ p.barrierProfit 0 N (P + P)
      linarith [hF.2.2.2.1 P hP, p.demIncomeZero_deriv.2.2.2.2 δ hδ1]
    · by_contra hlt
      refine (p.odTribute N P δ X).not_peace_of_prefers_defeat hreg (not_le.1 hlt) ?_ hpeace
      change ∀ x ∈ {B | B ∈ Icc 0 (p.demFullBudget δ P) ∧
          (p.demIncomeZero δ - p.demWage δ) * (B / p.demFullBudget δ P) + X / P ≤
            p.demIncomeZero δ - p.demWage δ},
        p.demIncome δ x P - X / P ≤ p.demIncomeZero δ ∧
          (p.demIncomeZero δ ≤ p.demIncome δ x P - X / P → p.demStrength δ x P = 0 ∧
            ∀ y ∈ Icc 0 δ, p.barrierProfit y N P + X / N < p.barrierProfit 0 N (P + P))
      intro x hx
      obtain ⟨h1, h2⟩ := p.dem_olig_bound hD hO rfl rfl x (hTsub hx)
      change p.demIncome δ x P ≤ p.demIncomeZero δ at h1
      change p.demIncomeZero δ ≤ p.demIncome δ x P → p.demStrength δ x P = 0 ∧
        ∀ y ∈ Icc 0 δ, p.barrierProfit y N P < p.barrierProfit 0 N (P + P) at h2
      have hXP0 : 0 ≤ X / P := div_nonneg hX hP.le
      refine ⟨by linarith, fun hle ↦ ?_⟩
      have hX0 : X = 0 := by
        have h : X / P = 0 := by linarith
        rcases div_eq_zero_iff.1 h with h | h
        · exact h
        · exact absurd h hP.ne'
      obtain ⟨hS, hy⟩ := h2 (by linarith)
      refine ⟨hS, fun y hy' ↦ ?_⟩
      rw [hX0, zero_div, add_zero]
      exact hy y hy'
  | @withOOTribute N P x τ₀ hN hNP hτ₀ hA5 =>
    have hP : 0 < P := hN.trans hNP
    have hF := p.freeExit_bounds hτ₀ hN hNP hA5
    intro _ _
    change p.wage 0 N (P + P) ≤ p.barrierProfit 0 N (P + P)
    linarith [hF.2.2.2.1 P hP, hF.2.2.2.2 P N hN hF.1]

/-- **RES-67** (Lemma B.5, `lem:equilibrium`, part 1). Let `δ ∈ (0, τ^s]` and `C` a contest of the
paper. If some pair is mutually deterring, there is a smallest one, `a`. Each nation holding its
armament in `a` whenever the rival's current armament deters it there, and attacking otherwise,
is an equilibrium of the limit game, whose play from the pair is peace at the pair. On every
peaceful path on which no mover gains by attacking ("every equilibrium at peace"), each armament
a nation chooses at a move is at least its armament in `a`. -/
theorem lem_equilibrium_part1 {δ : ℝ} (hδ : δ ∈ Ioc 0 p.τs) {C : Contest}
    (hC : p.IsPairing δ C) (h : C.Peace) :
    ∃ a, C.IsEquilibriumArmament a ∧ C.IsEquilibrium (C.peaceProfile a) ∧
      (∀ i t, Contest.action (Contest.markov (C.peaceProfile a)) i (a i.rev) t =
        .hold (a (Contest.mover i t))) ∧
      ∀ i path, C.IsPeacefulPath i path → C.NoGainByAttacking i path →
        ∀ t, a (Contest.mover i t) ≤ path t (Contest.mover i t) := by
  have hreg := p.lem_equilibrium_step1_1 hδ hC
  have hW := p.lem_equilibrium_step1_2 hδ hC
  obtain ⟨a, ha⟩ := C.lem_equilibrium_step2 hreg h
  obtain ⟨heq, hplay⟩ := C.lem_equilibrium_step4 hreg (hW h) ha
  refine ⟨a, ha, heq, fun i ↦ (hplay i (a i.rev)).1 ?_, fun i path hpath hno ↦
    (C.lem_equilibrium_step5 hreg hpath hno).2.2 a ha⟩
  rw [Contest.deterred_pair]
  exact (C.deterred_iff i a).1 (ha.1.2 i)

/-- **RES-67** (Lemma B.5, `lem:equilibrium`, part 2). If no pair is mutually deterring, there is
war in every equilibrium: on every peaceful path some mover gains by attacking. -/
theorem lem_equilibrium_part2 {δ : ℝ} (hδ : δ ∈ Ioc 0 p.τs) {C : Contest}
    (hC : p.IsPairing δ C) (h : ¬ C.Peace) :
    ∀ i path, C.IsPeacefulPath i path → ¬ C.NoGainByAttacking i path := fun _ _ hpath hno ↦
  h (C.lem_equilibrium_step5 (p.lem_equilibrium_step1_1 hδ hC) hpath hno).2.1

/-- **RES-67** (Lemma B.5, `lem:equilibrium`, part 3). If victory pays each decisive group at
least as much as defeat, each nation attacking at every move is an equilibrium of the limit game,
whatever the deterrence conditions. From full armies its war is fought at full strength: the
first mover attacks at once, and if the rival holds its full army it wins with probability
`s̄_i/(s̄_i + s̄_j)`. -/
theorem lem_equilibrium_part3 {δ : ℝ} (hδ : δ ∈ Ioc 0 p.τs) {C : Contest}
    (hC : p.IsPairing δ C) (hW : ∀ i, C.L i ≤ C.W i) :
    C.IsEquilibrium Contest.attackProfile ∧
      ∀ i y, Contest.action (Contest.markov Contest.attackProfile) i y 0 = .attack ∧
        (C.S i.rev y = C.sbar i.rev → C.winProb i y = C.sbar i / (C.sbar i + C.sbar i.rev)) :=
  ⟨C.lem_equilibrium_step6 (p.lem_equilibrium_step1_1 hδ hC) hW, fun _ _ ↦
    ⟨rfl, fun hS ↦ by rw [Contest.winProb, hS]⟩⟩

/-! ### Tests of the definitions: part 1 at two pairings -/

/-- **RES-67** (a test of the definitions). Two democracies of any populations and a common
capacity `δ ∈ (0, τ^s]`: holding the unarmed pair, and attacking any army that fails to deter at
it, is an equilibrium of the limit game, and its play from the unarmed pair is the unarmed peace
(Proposition 2, `prop:prize`, part 3, with part 1 of Lemma B.5, `lem:equilibrium`). -/
example {P₁ P₂ δ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hδ : δ ∈ Ioc 0 p.τs) :
    (p.contest ![⟨.dem, P₁, δ⟩, ⟨.dem, P₂, δ⟩]).IsEquilibrium
        ((p.contest ![⟨.dem, P₁, δ⟩, ⟨.dem, P₂, δ⟩]).peaceProfile ![0, 0]) ∧
      ∀ i t, Contest.action (Contest.markov
        ((p.contest ![⟨.dem, P₁, δ⟩, ⟨.dem, P₂, δ⟩]).peaceProfile ![0, 0])) i 0 t = .hold 0 := by
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt p.τs_spec.1.2⟩
  obtain ⟨hpeace, h00⟩ := p.prop_prize_part3 hP₁ hP₂ hδ1 hδ1
  have hC : p.IsPairing δ (p.contest ![⟨.dem, P₁, δ⟩, ⟨.dem, P₂, δ⟩]) := by
    refine .nations _ (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_ <;> fin_cases i
    exacts [⟨hP₁, hδ1, trivial⟩, ⟨hP₂, hδ1, trivial⟩, rfl, rfl, trivial, trivial]
  obtain ⟨a, ha, heq, hplay, -⟩ := p.lem_equilibrium_part1 hδ hC hpeace
  obtain rfl := Contest.isEquilibriumArmament_unique _ ha h00
  have h0 : ∀ n : Fin 2, (![0, 0] : Fin 2 → ℝ) n = 0 := fun n ↦ by fin_cases n <;> rfl
  refine ⟨heq, fun i t ↦ ?_⟩
  have := hplay i t
  rwa [h0, h0] at this

/-- **RES-67** (a test of the definitions). Two identical oligarchies at peace, under (POP),
`δ ∈ (0, τ^s]` and free exit: at the smallest deterring common tax `τ̲ ∈ (0, δ]`
(Proposition 3, `prop:symmetric_peace`, part 1), holding `τ̲` and attacking any army that fails
to deter at it is an equilibrium of the limit game, its play from `(τ̲, τ̲)` is the peace at
`(τ̲, τ̲)`, and in every equilibrium at peace each elite taxes at least `τ̲` at every move. -/
example (hPOP : p.POP) {N P δ τ₀ : ℝ} (hN : 0 < N) (hNP : N < P) (hδ : δ ∈ Ioc 0 p.τs)
    (hτ₀ : τ₀ ∈ Ico 0 1) (hA5 : p.wage τ₀ N P ≤ p.barrierProfit τ₀ N P)
    (hpeace : (p.contest (identicalOligarchies N P δ)).Peace) :
    ∃ τl ∈ Ioc 0 δ,
      (p.contest (identicalOligarchies N P δ)).IsEquilibrium
        ((p.contest (identicalOligarchies N P δ)).peaceProfile fun _ ↦ τl) ∧
      (∀ i t, Contest.action (Contest.markov
        ((p.contest (identicalOligarchies N P δ)).peaceProfile fun _ ↦ τl)) i τl t = .hold τl) ∧
      ∀ i path, (p.contest (identicalOligarchies N P δ)).IsPeacefulPath i path →
        (p.contest (identicalOligarchies N P δ)).NoGainByAttacking i path →
        ∀ t, τl ≤ path t (Contest.mover i t) := by
  have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_lt p.τs_spec.1.2⟩
  obtain ⟨τl, hτl, -, hEA⟩ :=
    p.prop_symmetric_peace_part1_2 hPOP hN hNP hδ1 hδ.2 hτ₀ hA5 hpeace
  have hC : p.IsPairing δ (p.contest (identicalOligarchies N P δ)) :=
    .nations _ (fun _ ↦ ⟨hN.trans hNP, hδ1, hN, hNP⟩) (fun _ ↦ rfl) fun _ ↦ ⟨τ₀, hτ₀, hA5⟩
  obtain ⟨a, ha, heq, hplay, hmin⟩ := p.lem_equilibrium_part1 hδ hC hpeace
  obtain rfl := Contest.isEquilibriumArmament_unique _ ha hEA
  exact ⟨τl, hτl, heq, hplay, hmin⟩

end Params

end DemOlig
