/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Basic facts on the map

The logistic function and its symmetry, the derivative of the map and of its iterates, and the reflection
`z ↦ -z`, which exchanges the labels `q` and `1 - q`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

/-! ## The logistic function -/

theorem one_add_exp_pos (z : ℝ) : 0 < 1 + Real.exp (-z) := by positivity

theorem sig_zero : sig 0 = 1 / 2 := by norm_num [sig]

theorem sig_pos (z : ℝ) : 0 < sig z := inv_pos.2 (one_add_exp_pos z)

theorem sig_neg (z : ℝ) : sig (-z) = 1 - sig z := by
  unfold sig
  have h1 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
  have h2 := (one_add_exp_pos z).ne'
  have h3 := (one_add_exp_pos (-z)).ne'
  rw [neg_neg] at h3 ⊢
  field_simp
  linear_combination -h1

theorem sig_strictMono : StrictMono sig := by
  intro x y h
  unfold sig
  have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.2 (by linarith)
  exact inv_strictAnti₀ (one_add_exp_pos y) (by linarith)

theorem hasDerivAt_sig (z : ℝ) : HasDerivAt sig (sig z * (1 - sig z)) z := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (Real.exp (-z) * -1) z :=
    ((hasDerivAt_neg z).exp).const_add 1
  have h2 := h1.fun_inv (one_add_exp_pos z).ne'
  have h3 : -(Real.exp (-z) * -1) / (1 + Real.exp (-z)) ^ 2 = sig z * (1 - sig z) := by
    unfold sig
    have := (one_add_exp_pos z).ne'
    field_simp
    ring
  rw [h3] at h2
  exact h2

theorem continuous_sig : Continuous sig :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_sig z).continuousAt

theorem continuous_gd (q η : ℝ) : Continuous (gd q η) := by
  unfold gd
  have := continuous_sig
  fun_prop

theorem hasDerivAt_gd (q η z : ℝ) : HasDerivAt (gd q η) (1 - η * (sig z * (1 - sig z))) z := by
  have h := (hasDerivAt_id z).add (((hasDerivAt_sig z).const_sub q).const_mul η)
  have h2 : 1 + η * -(sig z * (1 - sig z)) = 1 - η * (sig z * (1 - sig z)) := by ring
  rw [h2] at h
  exact h

/-- The step used in Section 2 of the written proof: the logistic function stays below its tangent at `0` on
the positive axis. -/
theorem sig_lt_tangent {z : ℝ} (hz : 0 < z) : sig z < 1 / 2 + z / 4 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y => y / 4 - sig y) (1 / 4 - sig x * (1 - sig x)) x := fun x =>
    ((hasDerivAt_id x).div_const 4).sub (hasDerivAt_sig x)
  have hc : ContinuousOn (fun y : ℝ => y / 4 - sig y) (Ici 0) := fun x _ =>
    (hd x).continuousAt.continuousWithinAt
  have hm : StrictMonoOn (fun y : ℝ => y / 4 - sig y) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc fun x hx => ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hd x).deriv]
    have h1 := sig_strictMono hx
    rw [sig_zero] at h1
    nlinarith [sq_pos_of_pos (sub_pos.2 h1)]
  have h := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hz.le) hz
  simp only [sig_zero] at h
  linarith

/-! ## Derivatives of the iterates -/

/-- The derivative of the map, `F'(z) = 1 - η σ(z) (1 - σ(z))`. It does not depend on the label. -/
def slope (η z : ℝ) : ℝ := 1 - η * (sig z * (1 - sig z))

theorem hasDerivAt_gd_slope (q η z : ℝ) : HasDerivAt (gd q η) (slope η z) z := hasDerivAt_gd q η z

theorem continuous_slope (η : ℝ) : Continuous (slope η) := by
  unfold slope
  have := continuous_sig
  fun_prop

theorem slope_neg (η z : ℝ) : slope η (-z) = slope η z := by
  unfold slope
  rw [sig_neg]
  ring

/-- The derivative of the `n`-th iterate as a product along the orbit. -/
def slopes (q η : ℝ) (n : ℕ) (z : ℝ) : ℝ := ∏ i ∈ Finset.range n, slope η ((gd q η)^[i] z)

theorem slopes_zero (q η z : ℝ) : slopes q η 0 z = 1 := by simp [slopes]

theorem slopes_succ (q η : ℝ) (n : ℕ) (z : ℝ) :
    slopes q η (n + 1) z = slopes q η n z * slope η ((gd q η)^[n] z) := by
  simp [slopes, Finset.prod_range_succ]

theorem slopes_add (q η : ℝ) (m n : ℕ) (z : ℝ) :
    slopes q η (m + n) z = slopes q η m z * slopes q η n ((gd q η)^[m] z) := by
  unfold slopes
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← iterate_add_apply, add_comm]

theorem hasDerivAt_iterate (q η : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt ((gd q η)^[n]) (slopes q η n z) z := by
  induction n with
  | zero => rw [slopes_zero]; exact hasDerivAt_id z
  | succ n ih =>
    rw [slopes_succ, iterate_succ', mul_comm]
    exact (hasDerivAt_gd_slope q η _).comp z ih

theorem continuous_iterate (q η : ℝ) (n : ℕ) : Continuous ((gd q η)^[n]) := (continuous_gd q η).iterate n

theorem continuous_slopes (q η : ℝ) (n : ℕ) : Continuous (slopes q η n) := by
  unfold slopes
  exact continuous_finsetProd _ fun i _ => (continuous_slope η).comp (continuous_iterate q η i)

theorem slopes_ne_zero_iff (q η : ℝ) (n : ℕ) (z : ℝ) :
    slopes q η n z ≠ 0 ↔ ∀ i < n, slope η ((gd q η)^[i] z) ≠ 0 := by
  simp [slopes, Finset.prod_ne_zero_iff]

/-! ## Reflection -/

theorem gd_reflect (q η z : ℝ) : gd (1 - q) η (-z) = -gd q η z := by
  unfold gd
  rw [sig_neg]
  ring

theorem iterate_reflect (q η : ℝ) (n : ℕ) (z : ℝ) :
    (gd (1 - q) η)^[n] (-z) = -(gd q η)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, gd_reflect]

end LogisticCycles
