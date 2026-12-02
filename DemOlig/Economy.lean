/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
module

public import DemOlig.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The economy

Section 2 (`sec:economy`) of the paper: the entrepreneur's problem (Section 2.1,
`subsec:technology`), the army's problem (Section 2.2, `subsubsec:military_budgets`),
labour-market clearing and the equilibria given policy (Section 2.3, `subsec:eq_policy`),
and the strength that the budget behind an entry barrier buys as a function of the tax
(Appendix B.4, `appendix:strength`).

* The two maximisation problems are given by their objectives and feasible sets. The profit
  `Π(τ,w)` (`profit`) and the strength `s(B,w)` (`strength`) are defined as their greatest
  values, and the entrepreneur's and the army's choices as their unique maximisers.
* Labour-market clearing uses these choices: the labour demand of the firms and of the army,
  not their closed forms.
* The two equilibria are predicates (`IsRestrictedEq`, `IsFreeEntryEq`); the wage `w(τ,N;P)`
  (`wage`) is the unique wage of the equilibrium with restricted entry.
* The closed forms of (1) `eq:profit-shares`, (3) `eq:olig_wage`, (B.12) `eq:budget_identity` and
  (4) `eq:strength-scale` are theorems about these objects, under the paper's domain
  hypotheses.
* The strength-maximising tax `τ^s` (`τs`) is the unique zero of `h(τ) − 1`, where
  `h(τ) = τ b(τ)` and `b` is the bracket of (B.4) `eq:dlogstrength`; that it is the peak of
  strength is a theorem.
-/

@[expose] public section

namespace DemOlig

open Set Filter Topology

/-- **DEF-02** (Section 2.1, `subsec:technology`). The entrepreneur's feasible set,
`x = (k, l)` with `k, l ≥ 0`. -/
def firmFeasible : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2}

/-- **DEF-04** (Section 2.2, `subsubsec:military_budgets`). The military's feasible set at the
budget `B` and the wage `w`: `x = (K_m, L_m)` with `K_m, L_m ≥ 0` and `wL_m + K_m ≤ B`. -/
def armyFeasible (B w : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ w * x.2 + x.1 ≤ B}

/-- **ML-01** (the weighted AM–GM inequality), the
equality case for three positive weights: if `x₁^a x₂^b x₃^c = a x₁ + b x₂ + c x₃` with
`a, b, c > 0`, `a + b + c = 1` and `x₁, x₂, x₃ ≥ 0`, then `x₁ = x₂ = x₃`. From Mathlib's
`Real.geom_mean_eq_arith_mean_weighted_iff_of_pos` over `Fin 3`. -/
theorem eq_of_geom_mean_eq_arith_mean3_weighted {a b c x₁ x₂ x₃ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (habc : a + b + c = 1) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (h : x₁ ^ a * x₂ ^ b * x₃ ^ c = a * x₁ + b * x₂ + c * x₃) : x₁ = x₃ ∧ x₂ = x₃ := by
  have key := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ ![a, b, c]
    ![x₁, x₂, x₃] (by intro i _; fin_cases i <;> simp [ha, hb, hc])
    (by simp [Fin.sum_univ_three, habc])
    (by intro i _; fin_cases i <;> simp [h₁, h₂, h₃])).1
    (by simpa [Fin.prod_univ_three, Fin.sum_univ_three] using h)
  exact ⟨by simpa using key 0 (by simp) 2 (by simp), by simpa using key 1 (by simp) 2 (by simp)⟩

/-- **ML-01** (the weighted AM–GM inequality), the equality case for two positive weights: if
`x₁^a x₂^b = a x₁ + b x₂` with `a, b > 0`, `a + b = 1` and `x₁, x₂ ≥ 0`, then `x₁ = x₂`. -/
theorem eq_of_geom_mean_eq_arith_mean2_weighted {a b x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂)
    (h : x₁ ^ a * x₂ ^ b = a * x₁ + b * x₂) : x₁ = x₂ := by
  have key := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ ![a, b]
    ![x₁, x₂] (by intro i _; fin_cases i <;> simp [ha, hb])
    (by simp [Fin.sum_univ_two, hab])
    (by intro i _; fin_cases i <;> simp [h₁, h₂])).1
    (by simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h)
  simpa using key 0 (by simp) 1 (by simp)

namespace Params

variable (p : Params)

/-! ### The entrepreneur's problem (Section 2.1) -/

/-- **DEF-02** (Section 2.1, `subsec:technology`). The normalising constant
`A = [(1−η)^(1−η) η^η α^(αη) (1−α)^((1−α)η)]⁻¹`. -/
noncomputable def A : ℝ :=
  ((1 - p.η) ^ (1 - p.η) * p.η ^ p.η * p.α ^ (p.α * p.η) * (1 - p.α) ^ ((1 - p.α) * p.η))⁻¹

/-- **DEF-02**. Output from capital `k` and labour `l`, `y(k,l) = A (k^α l^(1−α))^η`. For
`k, l ≥ 0` it is zero if `k = 0` or `l = 0`, as in the paper. -/
noncomputable def output (k l : ℝ) : ℝ := p.A * (k ^ p.α * l ^ (1 - p.α)) ^ p.η

/-- **DEF-02**. The entrepreneur's objective at the tax `τ` and the wage `w`, as a function of
`x = (k, l)`: `(1−τ) y(k,l) − k − wl`. -/
noncomputable def firmObjective (τ w : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 - τ) * p.output x.1 x.2 - x.1 - w * x.2

/-- **DEF-02**. `x = (k, l)` solves the entrepreneur's problem at `(τ, w)`. -/
def IsFirmOptimal (τ w : ℝ) (x : ℝ × ℝ) : Prop :=
  x ∈ firmFeasible ∧ IsMaxOn (p.firmObjective τ w) firmFeasible x

/-- **DEF-02**. The entrepreneur's choice `(k, l)` at `(τ, w)`, the unique solution of the
problem (RES-01). -/
noncomputable def firmChoice (τ w : ℝ) : ℝ × ℝ := theUnique (p.IsFirmOptimal τ w)

/-- **DEF-02**. The profit `Π(τ,w)`, the value of the entrepreneur's problem: the greatest
attainable profit (RES-01). -/
noncomputable def profit (τ w : ℝ) : ℝ :=
  theUnique (IsGreatest (p.firmObjective τ w '' firmFeasible))

/-- **DEF-02**. The output `y` of an entrepreneur at `(τ, w)`, at the solution of the problem. -/
noncomputable def firmOutput (τ w : ℝ) : ℝ :=
  p.output (p.firmChoice τ w).1 (p.firmChoice τ w).2

/-- **RES-01** (auxiliary; equation (1), `eq:profit-shares`). With `a = αη`, `b = (1−α)η`,
`c = 1−η`: `A a^a b^b c^c = 1`, as `a^a b^b = α^(αη) (1−α)^((1−α)η) η^η`. -/
theorem A_mul_pow_weights :
    p.A * ((p.α * p.η) ^ (p.α * p.η) * ((1 - p.α) * p.η) ^ ((1 - p.α) * p.η) *
      (1 - p.η) ^ (1 - p.η)) = 1 := by
  have hα := p.α_pos
  have hα1 : 0 < 1 - p.α := by linarith [p.α_lt_one]
  have hη := p.η_pos
  have hη1 : 0 < 1 - p.η := by linarith [p.η_lt_one]
  have hηη : p.η ^ (p.α * p.η) * p.η ^ ((1 - p.α) * p.η) = p.η ^ p.η := by
    rw [← Real.rpow_add hη]; ring_nf
  have hD : (p.α * p.η) ^ (p.α * p.η) * ((1 - p.α) * p.η) ^ ((1 - p.α) * p.η) *
      (1 - p.η) ^ (1 - p.η) =
      (1 - p.η) ^ (1 - p.η) * p.η ^ p.η * p.α ^ (p.α * p.η) * (1 - p.α) ^ ((1 - p.α) * p.η) := by
    rw [Real.mul_rpow hα.le hη.le, Real.mul_rpow hα1.le hη.le, ← hηη]; ring
  rw [hD, A]
  exact inv_mul_cancel₀ (by positivity)

/-- **RES-01** (auxiliary; equation (1), `eq:profit-shares`). With `a = αη`, `b = (1−α)η`, `c = 1−η`
and the claimed value `V = (1−τ)^(1/(1−η)) w^(−ρ/(1−ρ))`, for `k, l > 0`:
`(1−τ) y(k,l) = (k/a)^a (wl/b)^b (V/c)^c`, the product to which weighted AM–GM applies. -/
theorem output_amgm {τ w V k l a b c : ℝ} (hτ : τ ∈ Ico 0 1) (hw : 0 < w)
    (hV : V = (1 - τ) ^ (1 / (1 - p.η)) * w ^ (-(p.ρ / (1 - p.ρ)))) (hk : 0 < k) (hl : 0 < l)
    (ha : a = p.α * p.η) (hb : b = (1 - p.α) * p.η) (hc : c = 1 - p.η) :
    (1 - τ) * p.output k l = (k / a) ^ a * (w * l / b) ^ b * (V / c) ^ c := by
  subst ha hb hc
  have hα := p.α_pos
  have hα1 : 0 < 1 - p.α := by linarith [p.α_lt_one]
  have hη := p.η_pos
  have hη1 : 0 < 1 - p.η := by linarith [p.η_lt_one]
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  set a := p.α * p.η with ha
  set b := (1 - p.α) * p.η with hb
  set c := 1 - p.η with hc
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hbc : p.ρ / (1 - p.ρ) = b / c := p.ρ_identities.2.2.2.1
  -- `V^c = (1−τ) w^(−b)`
  have hVc : V ^ c = (1 - τ) * (w ^ b)⁻¹ := by
    rw [hV, hbc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1τ.le,
      ← Real.rpow_mul hw.le, show 1 / c * c = 1 by field_simp,
      show -(b / c) * c = -b by field_simp, Real.rpow_one, Real.rpow_neg hw.le]
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hy : p.output k l = p.A * (k ^ a * l ^ b) := by
    rw [output, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk.le,
      ← Real.rpow_mul hl.le]
  have hA : p.A = 1 / (a ^ a * b ^ b * c ^ c) := by
    rw [eq_div_iff (by positivity)]; exact p.A_mul_pow_weights
  rw [hy, hA, Real.div_rpow hk.le ha0.le, Real.div_rpow (by positivity) hb0.le,
    Real.div_rpow hV0 hη1.le, hVc, Real.mul_rpow hw.le hl.le]
  have : w ^ b ≠ 0 := by positivity
  field_simp

/-- **RES-01** (auxiliary; equation (1), `eq:profit-shares`). For `τ ∈ [0,1)`, `w > 0` and
`V = (1−τ)^(1/(1−η)) w^(−ρ/(1−ρ))`: `V > 0`; the point `x* = (αη/(1−η) V, ρ/(1−ρ) V/w)` is
feasible, attains the profit `V` and produces `y = V/((1−η)(1−τ))`; and every feasible `x` has
profit at most `V`, with equality only at `x*`. Without capital or labour the profit is
`−k − wl ≤ 0 < V`; otherwise weighted AM–GM (ML-01) with `x₁ = k/a`, `x₂ = wl/b`, `x₃ = V/c`
gives `(1−τ)y ≤ k + wl + V`, with equality only if `x₁ = x₂ = x₃`. -/
theorem firmObjective_bound {τ w V : ℝ} (hτ : τ ∈ Ico 0 1) (hw : 0 < w)
    (hV : V = (1 - τ) ^ (1 / (1 - p.η)) * w ^ (-(p.ρ / (1 - p.ρ)))) :
    0 < V ∧
    (p.α * p.η / (1 - p.η) * V, p.ρ / (1 - p.ρ) * V / w) ∈ firmFeasible ∧
    p.firmObjective τ w (p.α * p.η / (1 - p.η) * V, p.ρ / (1 - p.ρ) * V / w) = V ∧
    p.output (p.α * p.η / (1 - p.η) * V) (p.ρ / (1 - p.ρ) * V / w) = V / ((1 - p.η) * (1 - τ)) ∧
    ∀ x ∈ firmFeasible, p.firmObjective τ w x ≤ V ∧
      (p.firmObjective τ w x = V →
        x = (p.α * p.η / (1 - p.η) * V, p.ρ / (1 - p.ρ) * V / w)) := by
  have hα := p.α_pos
  have hα1 : 0 < 1 - p.α := by linarith [p.α_lt_one]
  have hη := p.η_pos
  have hη1 : 0 < 1 - p.η := by linarith [p.η_lt_one]
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hV0 : 0 < V := by rw [hV]; positivity
  rw [p.ρ_identities.2.2.2.1]
  obtain ⟨a, ha⟩ : ∃ a, a = p.α * p.η := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - p.α) * p.η := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - p.η := ⟨_, rfl⟩
  have hid := fun {k l : ℝ} (hk : 0 < k) (hl : 0 < l) ↦ p.output_amgm hτ hw hV hk hl ha hb hc
  rw [← ha, ← hb, ← hc]
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hc0 : 0 < c := by rw [hc]; exact hη1
  have habc : a + b + c = 1 := by rw [ha, hb, hc]; ring
  -- the maximiser `k = aV/c`, `wl = bV/c`
  have hk0 : 0 < a / c * V := by positivity
  have hl0 : 0 < b / c * V / w := by positivity
  have e1 : a / c * V / a = V / c := by field_simp
  have e2 : w * (b / c * V / w) / b = V / c := by field_simp
  have hy : (1 - τ) * p.output (a / c * V) (b / c * V / w) = V / c := by
    rw [hid hk0 hl0, e1, e2, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      habc, Real.rpow_one]
  have hyout : p.output (a / c * V) (b / c * V / w) = V / (c * (1 - τ)) := by
    rw [eq_div_iff (by positivity)]
    have h := hy
    rw [eq_div_iff hc0.ne'] at h
    linear_combination h
  have hstar : p.firmObjective τ w (a / c * V, b / c * V / w) = V := by
    simp only [firmObjective]
    rw [hy]
    have : V / c - a / c * V - w * (b / c * V / w) = V * (1 - a - b) / c := by field_simp
    rw [this, show 1 - a - b = c by linarith]
    field_simp
  refine ⟨hV0, ⟨hk0.le, hl0.le⟩, hstar, hyout, ?_⟩
  rintro ⟨k, l⟩ ⟨hk, hl⟩
  simp only [firmObjective] at *
  rcases hk.eq_or_lt with hk | hk
  · -- no capital: no output
    subst hk
    have : p.output 0 l = 0 := by
      rw [output, Real.zero_rpow hα.ne', zero_mul, Real.zero_rpow hη.ne', mul_zero]
    rw [this]
    refine ⟨by nlinarith, fun h ↦ ?_⟩
    nlinarith
  rcases hl.eq_or_lt with hl | hl
  · subst hl
    have : p.output k 0 = 0 := by
      rw [output, Real.zero_rpow hα1.ne', mul_zero, Real.zero_rpow hη.ne', mul_zero]
    rw [this]
    refine ⟨by nlinarith, fun h ↦ ?_⟩
    nlinarith
  -- weighted AM–GM with `x₁ = k/a`, `x₂ = wl/b`, `x₃ = V/c`
  have hamgm := Real.geom_mean_le_arith_mean3_weighted ha0.le hb0.le hc0.le
    (by positivity : 0 ≤ k / a) (by positivity : 0 ≤ w * l / b) (by positivity : 0 ≤ V / c) habc
  have hsum : a * (k / a) + b * (w * l / b) + c * (V / c) = k + w * l + V := by field_simp
  rw [hsum, ← hid hk hl] at hamgm
  refine ⟨by linarith, fun h ↦ ?_⟩
  have heq : (k / a) ^ a * (w * l / b) ^ b * (V / c) ^ c =
      a * (k / a) + b * (w * l / b) + c * (V / c) := by
    rw [hsum, ← hid hk hl]; linarith
  obtain ⟨h1, h2⟩ := eq_of_geom_mean_eq_arith_mean3_weighted ha0 hb0 hc0 habc (by positivity)
    (by positivity) (by positivity) heq
  rw [div_eq_div_iff ha0.ne' hc0.ne'] at h1
  rw [div_eq_div_iff hb0.ne' hc0.ne'] at h2
  ext
  · simp only; field_simp; linarith
  · simp only; field_simp; linarith

/-- **RES-01** (Section 2.1, `subsec:technology`, equation (1), `eq:profit-shares`). For
`τ ∈ [0,1)` and `w > 0` the entrepreneur's problem has a unique solution. -/
theorem existsUnique_isFirmOptimal {τ w : ℝ} (hτ : τ ∈ Ico 0 1) (hw : 0 < w) :
    ∃! x, p.IsFirmOptimal τ w x := by
  obtain ⟨-, hmem, hstar, -, hle⟩ := p.firmObjective_bound hτ hw rfl
  refine ⟨_, ⟨hmem, isMaxOn_iff.2 fun x hx ↦ (hle x hx).1.trans_eq hstar.symm⟩, fun y hy ↦ ?_⟩
  have h1 := (hle y hy.1).1
  have h2 := isMaxOn_iff.1 hy.2 _ hmem
  exact (hle y hy.1).2 (le_antisymm h1 (hstar.symm.trans_le h2))

/-- **RES-01**. The value of the entrepreneur's problem is attained and equals
`Π(τ,w) = (1−τ)^(1/(1−η)) w^(−ρ/(1−ρ))`. -/
theorem profit_eq {τ w : ℝ} (hτ : τ ∈ Ico 0 1) (hw : 0 < w) :
    IsGreatest (p.firmObjective τ w '' firmFeasible) (p.profit τ w) ∧
      p.profit τ w = (1 - τ) ^ (1 / (1 - p.η)) * w ^ (-(p.ρ / (1 - p.ρ))) := by
  obtain ⟨-, hmem, hstar, -, hle⟩ := p.firmObjective_bound hτ hw rfl
  have hG : IsGreatest (p.firmObjective τ w '' firmFeasible)
      ((1 - τ) ^ (1 / (1 - p.η)) * w ^ (-(p.ρ / (1 - p.ρ)))) :=
    ⟨⟨_, hmem, hstar⟩, by rintro _ ⟨x, hx, rfl⟩; exact (hle x hx).1⟩
  have hP : p.profit τ w = (1 - τ) ^ (1 / (1 - p.η)) * w ^ (-(p.ρ / (1 - p.ρ))) :=
    theUnique_eq ⟨_, hG, fun y hy ↦ hy.unique hG⟩ hG
  exact ⟨hP ▸ hG, hP⟩

/-- **RES-01**. `Π(τ,w) > 0`. -/
theorem profit_pos {τ w : ℝ} (hτ : τ ∈ Ico 0 1) (hw : 0 < w) : 0 < p.profit τ w := by
  rw [(p.profit_eq hτ hw).2]
  exact (p.firmObjective_bound hτ hw rfl).1

/-- **RES-01**. At the solution, `wl = ρ/(1−ρ) Π`, `k = αη/(1−η) Π` and
`y = Π/((1−η)(1−τ))`. -/
theorem firmChoice_eq {τ w : ℝ} (hτ : τ ∈ Ico 0 1) (hw : 0 < w) :
    w * (p.firmChoice τ w).2 = p.ρ / (1 - p.ρ) * p.profit τ w ∧
      (p.firmChoice τ w).1 = p.α * p.η / (1 - p.η) * p.profit τ w ∧
      p.firmOutput τ w = p.profit τ w / ((1 - p.η) * (1 - τ)) := by
  obtain ⟨-, hmem, hstar, hy, hle⟩ := p.firmObjective_bound hτ hw rfl
  have hP := (p.profit_eq hτ hw).2
  have hch : p.firmChoice τ w = (p.α * p.η / (1 - p.η) * p.profit τ w,
      p.ρ / (1 - p.ρ) * p.profit τ w / w) := by
    rw [hP]
    exact theUnique_eq (p.existsUnique_isFirmOptimal hτ hw)
      ⟨hmem, isMaxOn_iff.2 fun x hx ↦ (hle x hx).1.trans_eq hstar.symm⟩
  refine ⟨by rw [hch]; field_simp, by rw [hch], ?_⟩
  rw [firmOutput, hch, hP]
  exact hy

/-! ### The army's problem (Section 2.2) -/

/-- **DEF-04** (Section 2.2, `subsubsec:military_budgets`). Military strength from capital and
labour `x = (K_m, L_m)`: `K_m^γ L_m^(1−γ)`. -/
noncomputable def armyObjective (x : ℝ × ℝ) : ℝ := x.1 ^ p.γ * x.2 ^ (1 - p.γ)

/-- **DEF-04**. `x = (K_m, L_m)` solves the military's problem at the budget `B` and the
wage `w`. -/
def IsArmyOptimal (B w : ℝ) (x : ℝ × ℝ) : Prop :=
  x ∈ armyFeasible B w ∧ IsMaxOn p.armyObjective (armyFeasible B w) x

/-- **DEF-04**. The military's choice `(K_m, L_m)` at `(B, w)`, the unique solution of the
problem (RES-02). -/
noncomputable def armyChoice (B w : ℝ) : ℝ × ℝ := theUnique (p.IsArmyOptimal B w)

/-- **DEF-04**. The strength `s(B,w)`, the value of the military's problem: the greatest
attainable strength (RES-02). -/
noncomputable def strength (B w : ℝ) : ℝ :=
  theUnique (IsGreatest (p.armyObjective '' armyFeasible B w))

/-- **RES-02** (auxiliary; Section 2.2, `subsubsec:military_budgets`). For `B ≥ 0`, `w > 0` and
`C = γ^γ ((1−γ)/w)^(1−γ)`: the point `x* = (γB, (1−γ)B/w)` is feasible and attains `BC`, and every
feasible `x` has strength at most `BC`, with equality only at `x*`. Without capital or labour the
strength is zero (and `BC = 0` forces `B = 0`, hence `x = 0`); otherwise weighted AM–GM (ML-01)
with `x₁ = K_m/γ`, `x₂ = wL_m/(1−γ)` gives `s ≤ C(K_m + wL_m) ≤ CB`, with equality only if
`x₁ = x₂` and the budget is spent. -/
theorem armyObjective_bound {B w : ℝ} (hB : 0 ≤ B) (hw : 0 < w) :
    (p.γ * B, (1 - p.γ) * B / w) ∈ armyFeasible B w ∧
    p.armyObjective (p.γ * B, (1 - p.γ) * B / w) = B * p.γ ^ p.γ * ((1 - p.γ) / w) ^ (1 - p.γ) ∧
    ∀ x ∈ armyFeasible B w, p.armyObjective x ≤ B * p.γ ^ p.γ * ((1 - p.γ) / w) ^ (1 - p.γ) ∧
      (p.armyObjective x = B * p.γ ^ p.γ * ((1 - p.γ) / w) ^ (1 - p.γ) →
        x = (p.γ * B, (1 - p.γ) * B / w)) := by
  have hg := p.γ_pos
  have hg1 : 0 < 1 - p.γ := by linarith [p.γ_lt_one]
  obtain ⟨C, hC⟩ : ∃ C, C = p.γ ^ p.γ * ((1 - p.γ) / w) ^ (1 - p.γ) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  rw [mul_assoc B, ← hC]
  have hfeas : (p.γ * B, (1 - p.γ) * B / w) ∈ armyFeasible B w := by
    simp only [armyFeasible, mem_ofPred_eq]
    have : w * ((1 - p.γ) * B / w) = (1 - p.γ) * B := by field_simp
    refine ⟨by positivity, by positivity, by linarith⟩
  have hstar : p.armyObjective (p.γ * B, (1 - p.γ) * B / w) = B * C := by
    simp only [armyObjective]
    have e : (1 - p.γ) * B / w = B * ((1 - p.γ) / w) := by ring
    have hBB : B ^ p.γ * B ^ (1 - p.γ) = B := by
      rw [← Real.rpow_add' hB (by norm_num), show p.γ + (1 - p.γ) = 1 by ring, Real.rpow_one]
    rw [e, Real.mul_rpow hg.le hB, Real.mul_rpow hB (by positivity), hC]
    linear_combination (p.γ ^ p.γ * ((1 - p.γ) / w) ^ (1 - p.γ)) * hBB
  refine ⟨hfeas, hstar, ?_⟩
  rintro ⟨K, L⟩ ⟨hK, hL, hbud⟩
  simp only [armyObjective]
  rcases hK.eq_or_lt with hK | hK
  · -- no capital: no strength
    subst hK
    rw [Real.zero_rpow hg.ne', zero_mul]
    refine ⟨by positivity, fun h ↦ ?_⟩
    have hB0 : B = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · exact h
      · exact absurd h hC0.ne'
    subst hB0
    have : L = 0 := by nlinarith
    subst this
    ext <;> simp
  rcases hL.eq_or_lt with hL | hL
  · subst hL
    rw [Real.zero_rpow hg1.ne', mul_zero]
    refine ⟨by positivity, fun h ↦ ?_⟩
    have hB0 : B = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · exact h
      · exact absurd h hC0.ne'
    subst hB0
    have : K = 0 := by linarith
    subst this
    ext <;> simp
  -- weighted AM–GM with `x₁ = K/γ`, `x₂ = wL/(1−γ)`
  have hid : K ^ p.γ * L ^ (1 - p.γ) =
      C * ((K / p.γ) ^ p.γ * (w * L / (1 - p.γ)) ^ (1 - p.γ)) := by
    rw [hC, Real.div_rpow hK.le hg.le, Real.div_rpow (by positivity) hg1.le,
      Real.mul_rpow hw.le hL.le, Real.div_rpow hg1.le hw.le]
    field_simp
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hg.le hg1.le
    (by positivity : 0 ≤ K / p.γ) (by positivity : 0 ≤ w * L / (1 - p.γ)) (by ring)
  have hsum : p.γ * (K / p.γ) + (1 - p.γ) * (w * L / (1 - p.γ)) = K + w * L := by field_simp
  rw [hsum] at hamgm
  rw [hid]
  refine ⟨by nlinarith, fun h ↦ ?_⟩
  have hG : (K / p.γ) ^ p.γ * (w * L / (1 - p.γ)) ^ (1 - p.γ) = B := by
    have := mul_left_cancel₀ hC0.ne' (h.trans (mul_comm B C))
    exact this
  have heq : (K / p.γ) ^ p.γ * (w * L / (1 - p.γ)) ^ (1 - p.γ) =
      p.γ * (K / p.γ) + (1 - p.γ) * (w * L / (1 - p.γ)) := by
    rw [hsum]; linarith
  have h12 := eq_of_geom_mean_eq_arith_mean2_weighted hg hg1 (by ring) (by positivity)
    (by positivity) heq
  have hsumB : K + w * L = B := by linarith
  rw [div_eq_div_iff hg.ne' hg1.ne'] at h12
  ext
  · simp only; nlinarith
  · simp only; field_simp; nlinarith

/-- **RES-02** (Section 2.2, `subsubsec:military_budgets`). For `B ≥ 0` and `w > 0` the
military's problem has a unique solution. -/
theorem existsUnique_isArmyOptimal {B w : ℝ} (hB : 0 ≤ B) (hw : 0 < w) :
    ∃! x, p.IsArmyOptimal B w x := by
  obtain ⟨hmem, hstar, hle⟩ := p.armyObjective_bound hB hw
  refine ⟨_, ⟨hmem, isMaxOn_iff.2 fun x hx ↦ (hle x hx).1.trans_eq hstar.symm⟩, fun y hy ↦ ?_⟩
  exact (hle y hy.1).2 (le_antisymm (hle y hy.1).1
    (hstar.symm.trans_le (isMaxOn_iff.1 hy.2 _ hmem)))

/-- **RES-02**. The solution is `K_m = γB`, `wL_m = (1−γ)B` (so `K_m = L_m = 0` at `B = 0`). -/
theorem armyChoice_eq {B w : ℝ} (hB : 0 ≤ B) (hw : 0 < w) :
    (p.armyChoice B w).1 = p.γ * B ∧ w * (p.armyChoice B w).2 = (1 - p.γ) * B := by
  obtain ⟨hmem, hstar, hle⟩ := p.armyObjective_bound hB hw
  have hch : p.armyChoice B w = (p.γ * B, (1 - p.γ) * B / w) :=
    theUnique_eq (p.existsUnique_isArmyOptimal hB hw)
      ⟨hmem, isMaxOn_iff.2 fun x hx ↦ (hle x hx).1.trans_eq hstar.symm⟩
  rw [hch]
  exact ⟨rfl, by field_simp⟩

/-- **RES-02**. The value is attained and equals `s(B,w) = B γ^γ ((1−γ)/w)^(1−γ)` (so
`s(0,w) = 0`). -/
theorem strength_eq {B w : ℝ} (hB : 0 ≤ B) (hw : 0 < w) :
    IsGreatest (p.armyObjective '' armyFeasible B w) (p.strength B w) ∧
      p.strength B w = B * p.γ ^ p.γ * ((1 - p.γ) / w) ^ (1 - p.γ) := by
  obtain ⟨hmem, hstar, hle⟩ := p.armyObjective_bound hB hw
  have hG : IsGreatest (p.armyObjective '' armyFeasible B w)
      (B * p.γ ^ p.γ * ((1 - p.γ) / w) ^ (1 - p.γ)) :=
    ⟨⟨_, hmem, hstar⟩, by rintro _ ⟨x, hx, rfl⟩; exact (hle x hx).1⟩
  have hS : p.strength B w = B * p.γ ^ p.γ * ((1 - p.γ) / w) ^ (1 - p.γ) :=
    theUnique_eq ⟨_, hG, fun y hy ↦ hy.unique hG⟩ hG
  exact ⟨hS ▸ hG, hS⟩

/-! ### Market clearing and equilibrium (Section 2.3) -/

/-- **DEF-05** (Section 2.3, `subsec:eq_policy`). Firm-sector output `Y = Ny` of `N`
entrepreneurs at `(τ, w)`. -/
noncomputable def firmSectorOutput (τ N w : ℝ) : ℝ := N * p.firmOutput τ w

/-- **DEF-05** (Section 2.3, `subsec:eq_policy`, equation (2), `eq:clearing`).
Labour-market clearing at the tax `τ`, with `N` firms, the military budget `B`, the population
`P` and the wage `w`: entrepreneurs, their workers and the soldiers add up to the population,
`N + Nl + L_m = P`, where `l` is the entrepreneur's labour demand (DEF-02) and `L_m` the
military's (DEF-04). The paper writes `L_m = (1−γ)B/w` (RES-02). -/
def Clears (τ N B P w : ℝ) : Prop :=
  N + N * (p.firmChoice τ w).2 + (p.armyChoice B w).2 = P

/-- **DEF-05** (Section 2.3, `subsec:eq_policy`). An
equilibrium with restricted entry at `(τ, N, P)`: a wage `w > 0` at which the labour market clears
when the whole revenue goes to the military, `B = τY`, i.e. `T = 0` in the government budget
`PT + B = τY`. -/
def IsRestrictedEq (τ N P w : ℝ) : Prop :=
  0 < w ∧ p.Clears τ N (τ * p.firmSectorOutput τ N w) P w

/-- **DEF-05**; **DEF-03** (free entry). An equilibrium with free entry at `(τ, B, P)`: a pair
`x = (w, N)` with `w > 0`, `N > 0`, `Π(τ,w) = w` (entrepreneurs enter until profit equals the
wage) and labour-market clearing at the military budget `B`. -/
def IsFreeEntryEq (τ B P : ℝ) (x : ℝ × ℝ) : Prop :=
  0 < x.1 ∧ 0 < x.2 ∧ p.profit τ x.1 = x.1 ∧ p.Clears τ x.2 B P x.1

/-- **RES-03** (Section 2.3, `subsec:eq_policy`). The equilibrium `(w, N)` with free entry at
`(τ, B, P)`, unique under the hypotheses of `existsUnique_isFreeEntryEq`. -/
noncomputable def freeEntryEq (τ B P : ℝ) : ℝ × ℝ := theUnique (p.IsFreeEntryEq τ B P)

/-- **RES-04** (Section 2.3, `subsec:eq_policy`, equation (3), `eq:olig_wage`). The wage
`w(τ,N;P)` of the equilibrium with restricted entry at `(τ, N, P)`, unique for `τ ∈ [0,1)` and
`0 < N < P`. -/
noncomputable def wage (τ N P : ℝ) : ℝ := theUnique (p.IsRestrictedEq τ N P)

/-- **RES-04**. The profit behind the barrier, `Π(τ,N;P) = Π(τ, w(τ,N;P))`. -/
noncomputable def barrierProfit (τ N P : ℝ) : ℝ := p.profit τ (p.wage τ N P)

/-- **RES-03** (auxiliary; Section 2.3, `subsec:eq_policy`). For `τ ∈ [0,1)`, `w > 0` and `r > 0`:
`Π(τ,w) = r w` iff `w = ((1−τ)^(1/(1−η))/r)^(1−ρ)`. By RES-01,
`Π(τ,w)/w = (1−τ)^(1/(1−η)) w^(−1/(1−ρ))`, a strictly decreasing bijection of `(0,∞)` in `w`,
so it takes the value `r` at exactly one wage. Used again for equation (3), `eq:olig_wage` (RES-04).
-/
theorem profit_eq_mul_iff {τ w r : ℝ} (hτ : τ ∈ Ico 0 1) (hw : 0 < w) (hr : 0 < r) :
    p.profit τ w = r * w ↔ w = ((1 - τ) ^ (1 / (1 - p.η)) / r) ^ (1 - p.ρ) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - τ) ^ (1 / (1 - p.η)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  rw [(p.profit_eq hτ hw).2, ← hc]
  -- `w · w^(ρ/(1−ρ)) = w^(1/(1−ρ))`
  have hpow : w * w ^ (p.ρ / (1 - p.ρ)) = w ^ (1 / (1 - p.ρ)) := by
    have h : w ^ (1 / (1 - p.ρ)) = w ^ (1 : ℝ) * w ^ (p.ρ / (1 - p.ρ)) := by
      rw [← Real.rpow_add hw]
      congr 1
      field_simp
      ring
    rw [h, Real.rpow_one]
  have hwa : 0 < w ^ (p.ρ / (1 - p.ρ)) := by positivity
  have key : c * w ^ (-(p.ρ / (1 - p.ρ))) = r * w ↔ w ^ (1 / (1 - p.ρ)) = c / r := by
    rw [Real.rpow_neg hw.le, ← hpow, eq_div_iff hr.ne']
    constructor
    · intro h
      field_simp at h
      linear_combination -h
    · intro h
      field_simp
      linear_combination -h
  rw [key]
  constructor
  · intro h
    rw [← h, ← Real.rpow_mul hw.le, one_div_mul_cancel hρ1.ne', Real.rpow_one]
  · intro h
    rw [h, ← Real.rpow_mul (by positivity), mul_one_div_cancel hρ1.ne', Real.rpow_one]

/-- **RES-03** (Section 2.3, `subsec:eq_policy`). For `τ ∈ [0,1)` and `w > 0`,
`Π(τ,w) = w` iff `w = (1−τ)^(1/(1−αη))`. -/
theorem profit_eq_self_iff {τ w : ℝ} (hτ : τ ∈ Ico 0 1) (hw : 0 < w) :
    p.profit τ w = w ↔ w = (1 - τ) ^ (1 / (1 - p.α * p.η)) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have h := p.profit_eq_mul_iff hτ hw one_pos
  rw [one_mul, div_one, ← Real.rpow_mul h1τ.le] at h
  rw [h, show 1 / (1 - p.η) * (1 - p.ρ) = 1 / (1 - p.α * p.η) by
    rw [← p.ρ_identities.2.2.2.2]; ring]

/-- **RES-03**. At the wage `(1−τ)^(1/(1−αη))` each firm hires `l = ρ/(1−ρ)`. -/
theorem firmChoice_free_entry {τ : ℝ} (hτ : τ ∈ Ico 0 1) :
    (p.firmChoice τ ((1 - τ) ^ (1 / (1 - p.α * p.η)))).2 = p.ρ / (1 - p.ρ) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hw : 0 < (1 - τ) ^ (1 / (1 - p.α * p.η)) := by positivity
  have h := (p.firmChoice_eq hτ hw).1
  rw [(p.profit_eq_self_iff hτ hw).2 rfl] at h
  exact mul_left_cancel₀ hw.ne' (h.trans (mul_comm _ _))

/-- **RES-03** (auxiliary; Section 2.3, `subsec:eq_policy`). With `w₀ = (1−τ)^(1/(1−αη))` and
`0 ≤ B < Pw₀/(1−γ)`, `x = (w, N)` is an equilibrium with free entry at `(τ, B, P)` iff
`x = (w₀, (1−ρ)(P − (1−γ)B/w₀))`: free entry forces `w = w₀` (`profit_eq_self_iff`), where
`l = ρ/(1−ρ)`, and clearing then reads `N/(1−ρ) + (1−γ)B/w₀ = P`. -/
theorem isFreeEntryEq_iff {τ B P : ℝ} (hτ : τ ∈ Ico 0 1) (hB : 0 ≤ B)
    (hBP : B < P * (1 - τ) ^ (1 / (1 - p.α * p.η)) / (1 - p.γ)) (x : ℝ × ℝ) :
    p.IsFreeEntryEq τ B P x ↔
      x = ((1 - τ) ^ (1 / (1 - p.α * p.η)),
        (1 - p.ρ) * (P - (1 - p.γ) * B / (1 - τ) ^ (1 / (1 - p.α * p.η)))) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hρ1 : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  have hg1 : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hl := p.firmChoice_free_entry hτ
  have hfe := fun {w : ℝ} (hw : 0 < w) ↦ p.profit_eq_self_iff hτ hw
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = (1 - τ) ^ (1 / (1 - p.α * p.η)) := ⟨_, rfl⟩
  have hw0 : 0 < w₀ := by rw [hw₀]; positivity
  rw [← hw₀] at hBP hl hfe ⊢
  have hLm : (p.armyChoice B w₀).2 = (1 - p.γ) * B / w₀ := by
    rw [eq_div_iff hw0.ne', mul_comm]; exact (p.armyChoice_eq hB hw0).2
  have hpos : 0 < P - (1 - p.γ) * B / w₀ := by
    rw [lt_div_iff₀ hg1] at hBP
    rw [sub_pos, div_lt_iff₀ hw0]
    linarith
  have hsum : ∀ N : ℝ, N + N * (p.ρ / (1 - p.ρ)) = N / (1 - p.ρ) := fun N ↦ by
    field_simp; ring
  obtain ⟨w, N⟩ := x
  simp only [IsFreeEntryEq, Clears, Prod.mk.injEq]
  constructor
  · rintro ⟨hw, -, hV, hcl⟩
    obtain rfl := (hfe hw).1 hV
    rw [hl, hLm, hsum] at hcl
    refine ⟨rfl, ?_⟩
    rw [← hcl]
    field_simp
    ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨hw0, by positivity, (hfe hw0).2 rfl, ?_⟩
    rw [hl, hLm, hsum]
    field_simp
    ring

/-- **RES-03**. With `w = (1−τ)^(1/(1−αη))` and `0 ≤ B < Pw/(1−γ)`, the equilibrium with free
entry at `(τ, B, P)` exists and is unique. (`P > 0` follows from the hypotheses.) -/
theorem existsUnique_isFreeEntryEq {τ B P : ℝ} (hτ : τ ∈ Ico 0 1) (hB : 0 ≤ B)
    (hBP : B < P * (1 - τ) ^ (1 / (1 - p.α * p.η)) / (1 - p.γ)) :
    ∃! x, p.IsFreeEntryEq τ B P x :=
  ⟨_, (p.isFreeEntryEq_iff hτ hB hBP _).2 rfl, fun y hy ↦ (p.isFreeEntryEq_iff hτ hB hBP y).1 hy⟩

/-- **RES-03**. Its wage is `w = (1−τ)^(1/(1−αη))` and its number of firms
`N = (1−ρ)(P − (1−γ)B/w)`. -/
theorem freeEntryEq_eq {τ B P : ℝ} (hτ : τ ∈ Ico 0 1) (hB : 0 ≤ B)
    (hBP : B < P * (1 - τ) ^ (1 / (1 - p.α * p.η)) / (1 - p.γ)) :
    p.freeEntryEq τ B P =
      ((1 - τ) ^ (1 / (1 - p.α * p.η)),
        (1 - p.ρ) * (P - (1 - p.γ) * B / (1 - τ) ^ (1 / (1 - p.α * p.η)))) :=
  theUnique_eq (p.existsUnique_isFreeEntryEq hτ hB hBP) ((p.isFreeEntryEq_iff hτ hB hBP _).2 rfl)

/-- **RES-04** (auxiliary; equation (3), `eq:olig_wage`). For `τ ∈ [0,1)`, `0 < N < P` and `w > 0`,
with `ν = N/P`: labour-market clearing with `B = τY` holds at `w` iff `Π(τ,w) = r w` with
`r = (1−ν)/ν · (1−η)(1−τ)/ψ(τ)`. With `wl = ρ/(1−ρ) Π`, `y = Π/((1−η)(1−τ))` (RES-01) and
`wL_m = (1−γ)τNy` (RES-02), clearing reads `N[1 + (Π/w) ψ(τ)/((1−η)(1−τ))] = P`. -/
theorem clears_restricted_iff {τ N P w : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P)
    (hw : 0 < w) :
    p.Clears τ N (τ * p.firmSectorOutput τ N w) P w ↔
      p.profit τ w = (1 - N / P) / (N / P) * ((1 - p.η) * (1 - τ) / p.ψ τ) * w := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hP : 0 < P := hN.trans hNP
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  obtain ⟨hl, -, hy⟩ := p.firmChoice_eq hτ hw
  have hB : 0 ≤ τ * p.firmSectorOutput τ N w := by
    have := hτ.1
    have := p.profit_pos hτ hw
    rw [firmSectorOutput, hy]
    positivity
  simp only [Clears]
  have hLm := (p.armyChoice_eq hB hw).2
  generalize (p.armyChoice (τ * p.firmSectorOutput τ N w) w).2 = L at hLm ⊢
  rw [firmSectorOutput, hy] at hLm
  rw [p.ρ_identities.2.2.2.1] at hl
  generalize (p.firmChoice τ w).2 = l at hl ⊢
  generalize p.profit τ w = V at hl hLm ⊢
  have hl' : (1 - p.η) * (w * l) = (1 - p.α) * p.η * V := by rw [hl]; field_simp
  have hLm' : (1 - p.η) * (1 - τ) * (w * L) = (1 - p.γ) * τ * N * V := by rw [hLm]; field_simp
  have hψ' : p.ψ τ = (1 - p.α) * p.η * (1 - τ) + (1 - p.γ) * τ := rfl
  rw [show (1 - N / P) / (N / P) = (P - N) / N by field_simp, div_mul_div_comm,
    div_mul_eq_mul_div, eq_div_iff (by positivity), hψ']
  constructor
  · intro h
    linear_combination (1 - p.η) * (1 - τ) * w * h - N * (1 - τ) * hl' - hLm'
  · intro h
    apply mul_left_cancel₀ (show (1 - p.η) * (1 - τ) * w ≠ 0 by positivity)
    linear_combination h + N * (1 - τ) * hl' + hLm'

/-- **RES-04** (auxiliary; equation (3), `eq:olig_wage`). For `τ ∈ [0,1)` and `0 < N < P`, with
`r = (1−ν)/ν · (1−η)(1−τ)/ψ(τ)` and `ν = N/P`: the restricted-entry wage is
`w(τ,N;P) = ((1−τ)^(1/(1−η))/r)^(1−ρ) > 0` and it satisfies `Π(τ,N;P) = r w(τ,N;P)`; it is
the only equilibrium wage. -/
theorem wage_spec {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    (∃! w, p.IsRestrictedEq τ N P w) ∧
    p.wage τ N P = ((1 - τ) ^ (1 / (1 - p.η)) /
      ((1 - N / P) / (N / P) * ((1 - p.η) * (1 - τ) / p.ψ τ))) ^ (1 - p.ρ) ∧
    0 < p.wage τ N P ∧
    p.barrierProfit τ N P =
      (1 - N / P) / (N / P) * ((1 - p.η) * (1 - τ) / p.ψ τ) * p.wage τ N P := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hP : 0 < P := hN.trans hNP
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - N / P) / (N / P) * ((1 - p.η) * (1 - τ) / p.ψ τ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  rw [← hr]
  have hiff : ∀ w, p.IsRestrictedEq τ N P w ↔
      w = ((1 - τ) ^ (1 / (1 - p.η)) / r) ^ (1 - p.ρ) := by
    intro w
    constructor
    · rintro ⟨hw, hcl⟩
      rw [p.clears_restricted_iff hτ hN hNP hw, ← hr] at hcl
      exact (p.profit_eq_mul_iff hτ hw hr0).1 hcl
    · intro h
      have hw : 0 < w := by rw [h]; positivity
      refine ⟨hw, ?_⟩
      rw [p.clears_restricted_iff hτ hN hNP hw, ← hr]
      exact (p.profit_eq_mul_iff hτ hw hr0).2 h
  have hEU : ∃! w, p.IsRestrictedEq τ N P w := ⟨_, (hiff _).2 rfl, fun y hy ↦ (hiff y).1 hy⟩
  have hspec := theUnique_spec hEU
  obtain ⟨hw, hcl⟩ := hspec
  rw [p.clears_restricted_iff hτ hN hNP hw, ← hr] at hcl
  exact ⟨hEU, (hiff _).1 (theUnique_spec hEU), hw, hcl⟩

/-- **RES-04** (Section 2.3, `subsec:eq_policy`, equation (3), `eq:olig_wage`). For
`τ ∈ [0,1)` and `0 < N < P` there is a unique equilibrium with restricted entry at
`(τ, N, P)`. (`P > 0` follows from the hypotheses.) -/
theorem existsUnique_isRestrictedEq {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    ∃! w, p.IsRestrictedEq τ N P w :=
  (p.wage_spec hτ hN hNP).1

/-- **RES-04**. With `ν = N/P`: `Π(τ,N;P)/w(τ,N;P) = (1−ν)/ν · (1−η)(1−τ)/ψ(τ)`. -/
theorem barrierProfit_div_wage {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    p.barrierProfit τ N P / p.wage τ N P =
      (1 - N / P) / (N / P) * ((1 - p.η) * (1 - τ) / p.ψ τ) := by
  obtain ⟨-, -, hw, hV⟩ := p.wage_spec hτ hN hNP
  rw [hV, mul_div_cancel_right₀ _ hw.ne']

/-- **RES-04**. `w(τ,N;P) = (1−τ)^(1/(1−αη)) [ν/(1−ν) · ψ(τ)/((1−η)(1−τ))]^(1−ρ)`. -/
theorem wage_eq {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    p.wage τ N P = (1 - τ) ^ (1 / (1 - p.α * p.η)) *
      ((N / P) / (1 - N / P) * (p.ψ τ / ((1 - p.η) * (1 - τ)))) ^ (1 - p.ρ) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hP : 0 < P := hN.trans hNP
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  rw [(p.wage_spec hτ hN hNP).2.1, div_eq_mul_inv, mul_inv, inv_div, inv_div,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1τ.le,
    show 1 / (1 - p.η) * (1 - p.ρ) = 1 / (1 - p.α * p.η) by
      rw [← p.ρ_identities.2.2.2.2]; ring]

/-- **RES-04**. `Π(τ,N;P) = (1−τ)^(1/(1−αη)) [(1−ν)/ν · (1−η)(1−τ)/ψ(τ)]^ρ`. -/
theorem barrierProfit_eq {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    p.barrierProfit τ N P = (1 - τ) ^ (1 / (1 - p.α * p.η)) *
      ((1 - N / P) / (N / P) * ((1 - p.η) * (1 - τ) / p.ψ τ)) ^ p.ρ := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hP : 0 < P := hN.trans hNP
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - N / P) / (N / P) * ((1 - p.η) * (1 - τ) / p.ψ τ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hinv : (N / P) / (1 - N / P) * (p.ψ τ / ((1 - p.η) * (1 - τ))) = r⁻¹ := by
    rw [hr, mul_inv, inv_div, inv_div]
  rw [(p.wage_spec hτ hN hNP).2.2.2, p.wage_eq hτ hN hNP, hinv, ← hr, Real.inv_rpow hr0.le]
  -- `r · (r^(1−ρ))⁻¹ = r^ρ`, as `r = r^ρ r^(1−ρ)`
  have hrr : r = r ^ p.ρ * r ^ (1 - p.ρ) := by
    rw [← Real.rpow_add hr0, show p.ρ + (1 - p.ρ) = 1 by ring, Real.rpow_one]
  have hr1 : 0 < r ^ (1 - p.ρ) := by positivity
  nth_rw 1 [hrr]
  field_simp

/-! ### Budget and strength behind a barrier (Section 2.3, `subsec:eq_policy`; Appendix B.4,
`appendix:strength`) -/

/-- **RES-05** (Section 2.3, `subsec:eq_policy`; proof of Lemma B.2 (`lem:optimal_firms`),
equation (B.12), `eq:budget_identity`). The military budget `B(τ,N) = τY` in the equilibrium
with restricted entry at `(τ, N, P)`. -/
noncomputable def budget (τ N P : ℝ) : ℝ := τ * p.firmSectorOutput τ N (p.wage τ N P)

/-- **RES-05**. For `τ ∈ [0,1)` and `0 < N < P`, with `ν = N/P`:
`B(τ,N) = τ/(1−τ) · N/(1−η) · Π(τ,N;P) = τ P w(τ,N;P) (1−ν)/ψ(τ)`. -/
theorem budget_eq {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    p.budget τ N P = τ / (1 - τ) * (N / (1 - p.η)) * p.barrierProfit τ N P ∧
      p.budget τ N P = τ * P * p.wage τ N P * ((1 - N / P) / p.ψ τ) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hP : 0 < P := hN.trans hNP
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  obtain ⟨-, -, hw, hV⟩ := p.wage_spec hτ hN hNP
  have hB : p.budget τ N P = τ / (1 - τ) * (N / (1 - p.η)) * p.barrierProfit τ N P := by
    rw [budget, firmSectorOutput, (p.firmChoice_eq hτ hw).2.2, barrierProfit]
    field_simp
  refine ⟨hB, ?_⟩
  rw [hB, hV]
  field_simp

/-- **RES-06** (Section 2.3, `subsec:eq_policy`, equation (4), `eq:strength-scale`). The strength
`s(τ,N) = s(B(τ,N), w(τ,N;P))` that the equilibrium with restricted entry at `(τ, N, P)` buys. -/
noncomputable def barrierStrength (τ N P : ℝ) : ℝ := p.strength (p.budget τ N P) (p.wage τ N P)

/-- **RES-06**. The factor of proportionality in (4), `κ = γ^γ (1−γ)^(1−γ) (1−η)^(−ν^s)`, which
depends on `α`, `γ`, `η` only. -/
noncomputable def κ : ℝ := p.γ ^ p.γ * (1 - p.γ) ^ (1 - p.γ) * (1 - p.η) ^ (-p.νbar)

/-- **RES-06**. `κ > 0`. -/
theorem κ_pos : 0 < p.κ := by
  have := p.γ_pos
  have := sub_pos.2 p.γ_lt_one
  have := sub_pos.2 p.η_lt_one
  rw [κ]
  positivity

/-- **RES-06**. For `τ ∈ [0,1)` and `0 < N < P`, with `ν = N/P`:
`s(τ,N) = κ P ν^(ν^s) (1−ν)^(1−ν^s) τ (1−τ)^(γη/(1−αη)) ψ(τ)^(−(1−ν^s))`. The paper states the
proportionality; here the factor is explicit. -/
theorem barrierStrength_eq {τ N P : ℝ} (hτ : τ ∈ Ico 0 1) (hN : 0 < N) (hNP : N < P) :
    p.barrierStrength τ N P = p.κ * P * (N / P) ^ p.νbar * (1 - N / P) ^ (1 - p.νbar) * τ *
      (1 - τ) ^ (p.γ * p.η / (1 - p.α * p.η)) * p.ψ τ ^ (-(1 - p.νbar)) := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hη1 : 0 < 1 - p.η := sub_pos.2 p.η_lt_one
  have hγ1 : 0 < 1 - p.γ := sub_pos.2 p.γ_lt_one
  have hP : 0 < P := hN.trans hNP
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hw := (p.wage_spec hτ hN hNP).2.2.1
  have hB0 : 0 ≤ p.budget τ N P := by
    rw [(p.budget_eq hτ hN hNP).2]
    have := hτ.1
    positivity
  rw [barrierStrength, (p.strength_eq hB0 hw).2, (p.budget_eq hτ hN hNP).2,
    Real.div_rpow hγ1.le hw.le]
  -- `w · w^(−(1−γ)) = w^γ`, and `w^γ` from the closed form of the wage
  have hww : p.wage τ N P / p.wage τ N P ^ (1 - p.γ) = p.wage τ N P ^ p.γ := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add hw, show p.γ + (1 - p.γ) = 1 by ring,
      Real.rpow_one]
  have hwγ : p.wage τ N P ^ p.γ = (1 - τ) ^ (p.γ / (1 - p.α * p.η)) *
      ((N / P) ^ p.νbar / (1 - N / P) ^ p.νbar *
        (p.ψ τ ^ p.νbar / ((1 - p.η) ^ p.νbar * (1 - τ) ^ p.νbar))) := by
    rw [p.wage_eq hτ hN hNP, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul h1τ.le, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hν.le hν1.le,
      Real.div_rpow hψ.le (by positivity), Real.mul_rpow hη1.le h1τ.le,
      show 1 / (1 - p.α * p.η) * p.γ = p.γ / (1 - p.α * p.η) by ring,
      show (1 - p.ρ) * p.γ = p.νbar by rw [νbar]; ring]
  -- the powers on the right in terms of the same atoms
  have hexp : p.γ * p.η / (1 - p.α * p.η) = p.γ / (1 - p.α * p.η) - p.νbar := by
    have h1 := p.ρ_identities.1
    have hd := p.one_sub_αη_pos.ne'
    rw [νbar, h1]
    field_simp
    ring
  rw [κ, hexp, Real.rpow_sub h1τ, Real.rpow_sub hν1, Real.rpow_one, Real.rpow_neg hη1.le,
    Real.rpow_neg hψ.le, Real.rpow_sub hψ, Real.rpow_one]
  rw [show τ * P * p.wage τ N P * ((1 - N / P) / p.ψ τ) *
      p.γ ^ p.γ * ((1 - p.γ) ^ (1 - p.γ) / p.wage τ N P ^ (1 - p.γ)) =
      τ * P * ((1 - N / P) / p.ψ τ) * (p.γ ^ p.γ * (1 - p.γ) ^ (1 - p.γ)) *
        (p.wage τ N P / p.wage τ N P ^ (1 - p.γ)) by ring, hww, hwγ]
  have : 0 < (N / P) ^ p.νbar := by positivity
  have : 0 < (1 - N / P) ^ p.νbar := by positivity
  have : 0 < p.ψ τ ^ p.νbar := by positivity
  have : 0 < (1 - p.η) ^ p.νbar := by positivity
  have : 0 < (1 - τ) ^ p.νbar := by positivity
  field_simp

/-- **RES-07** (Appendix B.1, `appendix:preliminaries`, equation (B.4), `eq:dlogstrength`). The
bracket `b(τ) = γη/(1−αη) · 1/(1−τ) + (1−ν^s) ψ'/ψ(τ)`. -/
noncomputable def strengthBracket (τ : ℝ) : ℝ :=
  p.γ * p.η / (1 - p.α * p.η) * (1 / (1 - τ)) + (1 - p.νbar) * (p.ψ' / p.ψ τ)

/-- **RES-07** (Lemma B.4, step `step:lem:strength_tax:bracket`). The identity
`γη/(1−αη) · ψ(0) + (1−ν^s)ψ' = (1−ρ)(1−γ)² + ραη`, with `γη/(1−αη) · ψ(0) = γηρ`. -/
theorem strength_identity :
    p.γ * p.η / (1 - p.α * p.η) * p.ψ 0 + (1 - p.νbar) * p.ψ' =
      (1 - p.ρ) * (1 - p.γ) ^ 2 + p.ρ * p.α * p.η := by
  have hd := p.one_sub_αη_pos.ne'
  have hd' : 1 - p.η * p.α ≠ 0 := by rw [mul_comm]; exact hd
  simp only [ψ, ψ', νbar, ρ]
  field_simp
  ring

/-- **RES-07**. `γη/(1−αη) · ψ(0) + (1−ν^s)ψ' > 0`. -/
theorem strength_identity_pos :
    0 < p.γ * p.η / (1 - p.α * p.η) * p.ψ 0 + (1 - p.νbar) * p.ψ' := by
  rw [p.strength_identity]
  have := p.ρ_pos
  have := p.α_pos
  have := p.η_pos
  have := sub_pos.2 p.γ_lt_one
  have : 0 < 1 - p.ρ := sub_pos.2 p.ρ_lt_one
  positivity

/-- **RES-07** (DEF-06). `ψ` is affine with slope `ψ'`: `ψ'(τ) = ψ'` at every `τ`. -/
theorem hasDerivAt_ψ (τ : ℝ) : HasDerivAt p.ψ p.ψ' τ := by
  have h : p.ψ = fun t ↦ p.ψ' * t + (1 - p.α) * p.η := by
    funext t; simp only [ψ, ψ']; ring
  rw [h]
  simpa using ((hasDerivAt_id τ).const_mul p.ψ').add_const ((1 - p.α) * p.η)

/-- **RES-07**. For `τ ∈ (0,1)` and `0 < N < P`, `s(τ,N) > 0` (from (4), RES-06). -/
theorem barrierStrength_pos {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    0 < p.barrierStrength τ N P := by
  have hP : 0 < P := hN.trans hNP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hψ := (p.ψ_bounds ⟨hτ.1.le, hτ.2.le⟩).1
  have hκ := p.κ_pos
  have := hτ.1
  rw [p.barrierStrength_eq ⟨hτ.1.le, hτ.2⟩ hN hNP]
  positivity

/-- **RES-07**. For `τ ∈ (0,1)` and `0 < N < P`, `d/dτ ln s(τ,N) = 1/τ − b(τ)`. By (4),
`ln s(t,N) = ln(κPν^(ν^s)(1−ν)^(1−ν^s)) + ln t + γη/(1−αη) · ln(1−t) − (1−ν^s) ln ψ(t)`
on `(0,1)`. -/
theorem hasDerivAt_log_barrierStrength {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N)
    (hNP : N < P) :
    HasDerivAt (fun t ↦ Real.log (p.barrierStrength t N P)) (1 / τ - p.strengthBracket τ) τ := by
  have hP : 0 < P := hN.trans hNP
  have hν : 0 < N / P := div_pos hN hP
  have hν1 : 0 < 1 - N / P := by rw [sub_pos, div_lt_one hP]; exact hNP
  have hκ := p.κ_pos
  obtain ⟨K, hK⟩ : ∃ K, K = p.κ * P * (N / P) ^ p.νbar * (1 - N / P) ^ (1 - p.νbar) :=
    ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = p.γ * p.η / (1 - p.α * p.η) := ⟨_, rfl⟩
  -- the logarithm of the closed form (4) (`eq:strength-scale`), on `(0,1)`
  have hs : ∀ t ∈ Ioo (0 : ℝ) 1, Real.log (p.barrierStrength t N P) =
      Real.log K + Real.log t + c * Real.log (1 - t) +
        (-(1 - p.νbar)) * Real.log (p.ψ t) := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hψ := (p.ψ_bounds ⟨ht.1.le, ht.2.le⟩).1
    have := ht.1
    rw [p.barrierStrength_eq ⟨ht.1.le, ht.2⟩ hN hNP, ← hK, ← hc,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hK0.ne' ht.1.ne', Real.log_rpow h1t, Real.log_rpow hψ]
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hψτ := (p.ψ_bounds ⟨hτ.1.le, hτ.2.le⟩).1
  have hd1 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - τ)) τ :=
    ((hasDerivAt_id τ).const_sub 1).log h1τ.ne'
  have hg := (((hasDerivAt_const τ (Real.log K)).add (Real.hasDerivAt_log hτ.1.ne')).add
    (hd1.const_mul c)).add (((p.hasDerivAt_ψ τ).log hψτ.ne').const_mul (-(1 - p.νbar)))
  refine (hg.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    exact hs t ht
  · rw [strengthBracket, ← hc]
    ring

/-- **RES-07**. `b(τ) ≥ 0` for `τ ∈ [0,1)`. With `ψ(τ) ≥ ψ(0)(1−τ)`,
`(1−τ)ψ(τ) b(τ) = γη/(1−αη) ψ(τ) + (1−ν^s)(1−τ)ψ' ≥ (1−τ)[(1−ρ)(1−γ)² + ραη]`; this covers
both signs of `ψ'` at once. -/
theorem strengthBracket_nonneg {τ : ℝ} (hτ : τ ∈ Ico 0 1) : 0 ≤ p.strengthBracket τ := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  obtain ⟨hψ, -, -, hψ0⟩ := p.ψ_bounds ⟨hτ.1, hτ.2.le⟩
  have hc : 0 < p.γ * p.η / (1 - p.α * p.η) := by
    have := p.γ_pos; have := p.η_pos; have := p.one_sub_αη_pos; positivity
  have hQ := p.strength_identity_pos
  have key : p.strengthBracket τ = (p.γ * p.η / (1 - p.α * p.η) * p.ψ τ +
      (1 - p.νbar) * (1 - τ) * p.ψ') / ((1 - τ) * p.ψ τ) := by
    rw [strengthBracket]; field_simp
  rw [key]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hψ0 hc.le, mul_pos h1τ hQ]

/-- **RES-07**. For `0 < N < P`, `τ ↦ s(τ,N)/τ` is weakly decreasing on `(0,1)`:
`ln(s(τ,N)/τ)` has derivative `−b(τ) ≤ 0`. -/
theorem antitoneOn_barrierStrength_div {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    AntitoneOn (fun t ↦ p.barrierStrength t N P / t) (Ioo 0 1) := by
  have hL : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun u ↦ Real.log (p.barrierStrength u N P) - Real.log u) (-p.strengthBracket t) t := by
    intro t ht
    have := (p.hasDerivAt_log_barrierStrength ht hN hNP).sub (Real.hasDerivAt_log ht.1.ne')
    convert this using 1
    ring
  have hanti : AntitoneOn (fun u ↦ Real.log (p.barrierStrength u N P) - Real.log u)
      (Ioo 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    · exact fun t ht ↦ (hL t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun t ht ↦ (hL t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      rw [(hL t ht).deriv]
      linarith [p.strengthBracket_nonneg ⟨ht.1.le, ht.2⟩]
  have hexp : ∀ t ∈ Ioo (0 : ℝ) 1, p.barrierStrength t N P / t =
      Real.exp (Real.log (p.barrierStrength t N P) - Real.log t) := by
    intro t ht
    rw [Real.exp_sub, Real.exp_log (p.barrierStrength_pos ht hN hNP), Real.exp_log ht.1]
  intro a ha b hb hab
  simp only
  rw [hexp a ha, hexp b hb]
  exact Real.exp_le_exp.2 (hanti ha hb hab)

/-- **RES-08** (Appendix B.4, `appendix:strength`). `h(τ) = τ b(τ)`, so that
`τ d/dτ ln s(τ,N) = 1 − h(τ)` (RES-07). -/
noncomputable def scaledBracket (τ : ℝ) : ℝ := τ * p.strengthBracket τ

/-- **RES-08** (Lemma B.4, step `step:lem:strength_tax:peak`). The sign of `h'`: for
`c, a, y > 0`, `x ≥ ya` and `cy + d > 0`, `c/a² + dy/x² > 0` (as `1/a² ≥ y²/x²`). -/
theorem pos_of_bracket_bound {c a x y d : ℝ} (hc : 0 < c) (ha : 0 < a) (hy : 0 < y)
    (hx : y * a ≤ x) (hQ : 0 < c * y + d) : 0 < c / a ^ 2 + d * y / x ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (mul_pos hy ha) hx
  have h1 : c * y ^ 2 / x ^ 2 ≤ c / a ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (y * a) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    nlinarith [mul_le_mul_of_nonneg_left this hc.le]
  have h2 : 0 < (c * y ^ 2 + d * y) / x ^ 2 := by
    apply div_pos _ (by positivity)
    nlinarith [mul_pos hy hQ]
  have h3 : (c * y ^ 2 + d * y) / x ^ 2 = c * y ^ 2 / x ^ 2 + d * y / x ^ 2 := by ring
  linarith

/-- **RES-08**. `h(t) = t (γη/(1−αη) (1−t)⁻¹ + (1−ν^s) ψ' ψ(t)⁻¹)` for every `t`. -/
theorem scaledBracket_eq_fun : p.scaledBracket = fun t ↦
    t * (p.γ * p.η / (1 - p.α * p.η) * (1 - t)⁻¹ + (1 - p.νbar) * (p.ψ' * (p.ψ t)⁻¹)) := by
  funext t
  rw [scaledBracket, strengthBracket]
  ring

/-- **RES-08**. For `τ ∈ [0,1)`, `h'(τ) = γη/(1−αη) · 1/(1−τ)² + (1−ν^s) ψ'ψ(0)/ψ(τ)²`, using
`ψ(τ) − τψ' = ψ(0)`. -/
theorem hasDerivAt_scaledBracket {τ : ℝ} (hτ : τ ∈ Ico 0 1) :
    HasDerivAt p.scaledBracket (p.γ * p.η / (1 - p.α * p.η) / (1 - τ) ^ 2 +
      (1 - p.νbar) * p.ψ' * p.ψ 0 / p.ψ τ ^ 2) τ := by
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hψ := (p.ψ_bounds ⟨hτ.1, hτ.2.le⟩).1
  have h1 := ((hasDerivAt_id τ).const_sub 1).inv h1τ.ne'
  have h2 : HasDerivAt (fun t ↦ (p.ψ t)⁻¹) (-p.ψ' / p.ψ τ ^ 2) τ :=
    (p.hasDerivAt_ψ τ).inv hψ.ne'
  have h := (hasDerivAt_id τ).mul ((h1.const_mul (p.γ * p.η / (1 - p.α * p.η))).add
    (h2.const_mul p.ψ' |>.const_mul (1 - p.νbar)))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [scaledBracket_eq_fun]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, id_eq]
  simp only [Pi.add_apply, Pi.inv_apply, id_eq]
  rw [show p.ψ 0 = p.ψ τ - τ * p.ψ' by
    linarith [(p.ψ_identities τ).1, (p.ψ_identities τ).2.2.1]]
  field_simp
  ring

/-- **RES-08**. On `[0,1)`, `h` is continuous, `h(0) = 0`, `h` is strictly increasing, and
`h(τ) → ∞` as `τ → 1`. Monotonicity: `h' > 0` on `(0,1)` by `pos_of_bracket_bound` with
`ψ(τ) ≥ ψ(0)(1−τ)` and the identity of RES-07. The limit: `h(t) = γη/(1−αη) · t/(1−t)` plus a
term continuous at `t = 1` (`ψ(1) = 1−γ > 0`). -/
theorem scaledBracket_props :
    ContinuousOn p.scaledBracket (Ico 0 1) ∧ p.scaledBracket 0 = 0 ∧
      StrictMonoOn p.scaledBracket (Ico 0 1) ∧ Tendsto p.scaledBracket (𝓝[<] 1) atTop := by
  have hc : 0 < p.γ * p.η / (1 - p.α * p.η) := by
    have := p.γ_pos; have := p.η_pos; have := p.one_sub_αη_pos; positivity
  have hcont : ContinuousOn p.scaledBracket (Ico 0 1) :=
    fun t ht ↦ (p.hasDerivAt_scaledBracket ht).continuousAt.continuousWithinAt
  refine ⟨hcont, by simp [scaledBracket], ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont
    rw [interior_Ico]
    intro t ht
    rw [(p.hasDerivAt_scaledBracket ⟨ht.1.le, ht.2⟩).deriv]
    obtain ⟨hψ, -, -, hψ0⟩ := p.ψ_bounds ⟨ht.1.le, ht.2.le⟩
    have hψ00 := (p.ψ_bounds ⟨le_rfl, zero_le_one⟩).1
    have := p.strength_identity_pos
    exact pos_of_bracket_bound hc (by linarith [ht.2]) hψ00 hψ0 (by linarith)
  · have hψ1 := (p.ψ_bounds ⟨zero_le_one, le_rfl⟩).1
    have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 (show t < 1 from ht)
    have hfirst : Tendsto (fun t : ℝ ↦ p.γ * p.η / (1 - p.α * p.η) * (t * (1 - t)⁻¹))
        (𝓝[<] 1) atTop :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).pos_mul_atTop one_pos
        (tendsto_inv_nhdsGT_zero.comp h1)).const_mul_atTop hc
    have hsecond : Tendsto (fun t ↦ t * ((1 - p.νbar) * (p.ψ' * (p.ψ t)⁻¹))) (𝓝[<] 1)
        (𝓝 (1 * ((1 - p.νbar) * (p.ψ' * (p.ψ 1)⁻¹)))) :=
      ((continuousAt_id.mul (continuousAt_const.mul (continuousAt_const.mul
        ((p.hasDerivAt_ψ 1).continuousAt.inv₀ hψ1.ne'))))).tendsto.mono_left nhdsWithin_le_nhds
    have := hfirst.atTop_add hsecond
    convert this using 1
    rw [scaledBracket_eq_fun]
    funext t
    ring

/-- **RES-08**. There is a unique `τ ∈ (0,1)` with `h(τ) = 1`: existence by the intermediate
value theorem (ML-03) on `[0, t₁]` with `h(t₁) > 1`, uniqueness by strict monotonicity. -/
theorem existsUnique_scaledBracket_eq_one : ∃! τ, τ ∈ Ioo 0 1 ∧ p.scaledBracket τ = 1 := by
  obtain ⟨hcont, h0, hmono, htend⟩ := p.scaledBracket_props
  obtain ⟨t₁, ht₁, ht₁'⟩ : ∃ t₁, t₁ ∈ Ioo (0 : ℝ) 1 ∧ 1 < p.scaledBracket t₁ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      (htend.eventually (eventually_gt_atTop 1))).exists
  obtain ⟨τ, hτ, hτ1⟩ := intermediate_value_Icc ht₁.1.le
    (hcont.mono (Icc_subset_Ico_right ht₁.2)) ⟨by rw [h0]; norm_num, ht₁'.le⟩
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    rw [h0] at hτ1
    norm_num at hτ1
  refine ⟨τ, ⟨⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), hτ.2.trans_lt ht₁.2⟩, hτ1⟩, ?_⟩
  rintro y ⟨hy, hy1⟩
  exact hmono.injOn ⟨hy.1.le, hy.2⟩ ⟨hτ.1, hτ.2.trans_lt ht₁.2⟩ (hy1.trans hτ1.symm)

/-- **DEF-08** (Section 2.3, `subsec:eq_policy`). The strength-maximising tax `τ^s`: the unique
`τ ∈ (0,1)` with `h(τ) = 1` (RES-08). It depends on the parameters only, not on `N` or `P`.

**DEF-10** (Section 2.4, `subsec:timing`). The state capacity `δ`, the largest tax a state can
levy, is a real variable; assumption A3, `0 < δ ≤ τ^s`, is written out as hypotheses
`0 < δ` and `δ ≤ p.τs` where a result uses it. -/
noncomputable def τs : ℝ := theUnique fun τ ↦ τ ∈ Ioo 0 1 ∧ p.scaledBracket τ = 1

/-- **RES-08**. `τ^s ∈ (0,1)` and `h(τ^s) = 1`. -/
theorem τs_spec : p.τs ∈ Ioo 0 1 ∧ p.scaledBracket p.τs = 1 :=
  theUnique_spec p.existsUnique_scaledBracket_eq_one

/-- **RES-08**. `τ d/dτ ln s(τ,N) = 1 − h(τ)` is positive on `(0, τ^s)`; it is decreasing on
`[0,1)` because `h` is strictly increasing (`scaledBracket_props`). -/
theorem one_sub_scaledBracket_pos {τ : ℝ} (hτ : τ ∈ Ioo 0 p.τs) : 0 < 1 - p.scaledBracket τ := by
  obtain ⟨hs, hs1⟩ := p.τs_spec
  have := p.scaledBracket_props.2.2.1 ⟨hτ.1.le, hτ.2.trans hs.2⟩ ⟨hs.1.le, hs.2⟩ hτ.2
  linarith

/-- **RES-08**. `1/τ − b(τ) = (1 − h(τ))/τ` for `τ ≠ 0`. -/
theorem one_div_sub_strengthBracket {τ : ℝ} (hτ : τ ≠ 0) :
    1 / τ - p.strengthBracket τ = (1 - p.scaledBracket τ) / τ := by
  rw [scaledBracket]
  field_simp

/-- **RES-08**. For `τ ∈ (0,1)` and `0 < N < P`, `d/dτ s(τ,N) = s(τ,N) (1/τ − b(τ))`
(RES-07, as `s = exp(ln s)` near `τ`). -/
theorem hasDerivAt_barrierStrength {τ N P : ℝ} (hτ : τ ∈ Ioo 0 1) (hN : 0 < N) (hNP : N < P) :
    HasDerivAt (fun t ↦ p.barrierStrength t N P)
      (p.barrierStrength τ N P * (1 / τ - p.strengthBracket τ)) τ := by
  have h := (p.hasDerivAt_log_barrierStrength hτ hN hNP).exp
  beta_reduce at h
  rw [Real.exp_log (p.barrierStrength_pos hτ hN hNP)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
  exact (Real.exp_log (p.barrierStrength_pos ht hN hNP)).symm

/-- **RES-08**. For `0 < N < P`, `s(·,N)` is continuous on `[0,1)`, `s(0,N) = 0`, and `s(·,N)`
is strictly increasing on `[0, τ^s]` and strictly decreasing on `[τ^s, 1)`: the derivative
`s(τ,N)(1 − h(τ))/τ` is positive on `(0, τ^s)` and negative on `(τ^s, 1)` (ML-02), and
continuity at the ends carries this to the closed intervals. -/
theorem barrierStrength_peak {N P : ℝ} (hN : 0 < N) (hNP : N < P) :
    ContinuousOn (fun t ↦ p.barrierStrength t N P) (Ico 0 1) ∧ p.barrierStrength 0 N P = 0 ∧
      StrictMonoOn (fun t ↦ p.barrierStrength t N P) (Icc 0 p.τs) ∧
      StrictAntiOn (fun t ↦ p.barrierStrength t N P) (Ico p.τs 1) := by
  obtain ⟨hs, hs1⟩ := p.τs_spec
  have hmono := p.scaledBracket_props.2.2.1
  have hc0 : 0 ≤ p.γ * p.η / (1 - p.α * p.η) := by
    have := p.γ_pos; have := p.η_pos; have := p.one_sub_αη_pos; positivity
  -- continuity from the closed form (4) (`eq:strength-scale`) on `[0,1)`
  have hcont : ContinuousOn (fun t ↦ p.barrierStrength t N P) (Ico 0 1) := by
    refine ContinuousOn.congr (f := fun t ↦ p.κ * P * (N / P) ^ p.νbar *
      (1 - N / P) ^ (1 - p.νbar) * t * (1 - t) ^ (p.γ * p.η / (1 - p.α * p.η)) *
      p.ψ t ^ (-(1 - p.νbar))) ?_ fun t ht ↦ p.barrierStrength_eq ht hN hNP
    intro t ht
    have hψ := (p.ψ_bounds ⟨ht.1, ht.2.le⟩).1
    exact (((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hc0))).mul
      ((p.hasDerivAt_ψ t).continuousAt.rpow_const (Or.inl hψ.ne'))).continuousWithinAt
  refine ⟨hcont, ?_, ?_, ?_⟩
  · rw [p.barrierStrength_eq ⟨le_rfl, zero_lt_one⟩ hN hNP]
    simp
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 p.τs) (hcont.mono (Icc_subset_Ico_right hs.2))
    rw [interior_Icc]
    intro t ht
    have ht' : t ∈ Ioo 0 1 := ⟨ht.1, ht.2.trans hs.2⟩
    rw [(p.hasDerivAt_barrierStrength ht' hN hNP).deriv, p.one_div_sub_strengthBracket ht.1.ne']
    exact mul_pos (p.barrierStrength_pos ht' hN hNP)
      (div_pos (p.one_sub_scaledBracket_pos ht) ht.1)
  · apply strictAntiOn_of_deriv_neg (convex_Ico p.τs 1) (hcont.mono (Ico_subset_Ico_left hs.1.le))
    rw [interior_Ico]
    intro t ht
    have ht0 : 0 < t := hs.1.trans ht.1
    have ht' : t ∈ Ioo 0 1 := ⟨ht0, ht.2⟩
    rw [(p.hasDerivAt_barrierStrength ht' hN hNP).deriv, p.one_div_sub_strengthBracket ht0.ne']
    have := hmono ⟨hs.1.le, hs.2⟩ ⟨ht0.le, ht.2⟩ ht.1
    exact mul_neg_of_pos_of_neg (p.barrierStrength_pos ht' hN hNP)
      (div_neg_of_neg_of_pos (by linarith) ht0)

end Params

end DemOlig
