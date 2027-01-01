/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Param
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The band and the step size

Section 3: how the turning point `t` and the quantity `w` (here `band N h`) depend on `h`, for `N ≥ 3` and `h ≥ 6`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

variable {N : ℕ} {h : ℝ}

theorem eta_ge (hN : 3 ≤ N) (hh : 6 ≤ h) : 18 ≤ N * h := by
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

/-- The derivative of the turning point in `h`. -/
def turnD (N : ℕ) (h : ℝ) : ℝ :=
  (1 + Real.exp (-turn (N * h))) / (h * (1 - Real.exp (-turn (N * h))))

theorem turnD_bounds (hN : 3 ≤ N) (hh : 6 ≤ h) : 0 < turnD N h ∧ turnD N h < 23 / 100 := by
  have h1 := exp_neg_turn_lt (eta_ge hN hh)
  have h0 := Real.exp_pos (-turn (N * h))
  unfold turnD
  have h2 : 0 < h * (1 - Real.exp (-turn (N * h))) := mul_pos (by linarith) (by linarith)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ h2]
  nlinarith

theorem hasDerivAt_turn (hN : 3 ≤ N) (hh : 6 ≤ h) :
    HasDerivAt (fun h => turn (N * h)) (turnD N h) h := by
  have hη := eta_ge hN hh
  have hx : N * h / 4 - 1 ∈ Ioi (1 : ℝ) := by rw [mem_Ioi]; linarith
  have h1 : HasDerivAt (fun h : ℝ => N * h / 4 - 1) (N / 4) h := by
    refine ((((hasDerivAt_id' h).const_mul (N : ℝ)).div_const 4).sub_const 1).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_arcosh hx).comp h h1).congr_deriv ?_
  rw [← Real.sinh_arcosh (le_of_lt hx)]
  change (Real.sinh (turn (N * h)))⁻¹ * (N / 4) = turnD N h
  have h2 := eta_mul_exp_turn (by linarith : 8 ≤ N * h)
  have h3 := exp_neg_turn_lt hη
  have h0 := Real.exp_pos (-turn (N * h))
  have h4 : Real.exp (turn (N * h)) = 1 / Real.exp (-turn (N * h)) := by rw [Real.exp_neg]; simp
  rw [Real.sinh_eq, h4, turnD]
  set ρ := Real.exp (-turn (N * h))
  have h5 : 1 - ρ ≠ 0 := by linarith
  have h6 : (1 / ρ - ρ) / 2 = (1 - ρ) * (1 + ρ) / (2 * ρ) := by field_simp; ring
  rw [h6, inv_div]
  have h7 : h ≠ 0 := by linarith
  have h8 : 1 + ρ ≠ 0 := by positivity
  field_simp
  linear_combination 2 * h2

theorem tail_turn_bounds (hN : 3 ≤ N) (hh : 6 ≤ h) :
    2 < tail (N * h) (turn (N * h)) ∧ tail (N * h) (turn (N * h)) < 23 / 10 := by
  have hη := eta_ge hN hh
  rw [tail_turn (by linarith)]
  have h1 := exp_neg_turn_lt hη
  have h0 := Real.exp_pos (-turn (N * h))
  constructor <;> linarith

theorem den_turn {η : ℝ} (hη : 8 ≤ η) : den η (turn η) = 2 := by
  have h := den_turn_add hη 0
  have h1 := Real.exp_pos (-turn η)
  rw [add_zero, neg_zero, Real.exp_zero, mul_one, mul_one] at h
  rw [h]; field_simp

/-- A tail whose argument moves with `h`. -/
theorem hasDerivAt_tail_move {N h x' : ℝ} {x : ℝ → ℝ} (hh : h ≠ 0) (hx : HasDerivAt x x' h) :
    HasDerivAt (fun h => tail (N * h) (x h)) (tail (N * h) (x h) / h - den (N * h) (x h) * x') h := by
  have h1 : (fun h => tail (N * h) (x h)) = fun h => N * h * (1 - sig (x h)) := by
    funext h; rw [tail_eq]
  rw [h1]
  have h2 := ((hasDerivAt_id' h).const_mul N).fun_mul (((hasDerivAt_sig (x h)).comp h hx).const_sub 1)
  refine h2.congr_deriv ?_
  rw [tail_eq, den]; simp only [comp_apply]; field_simp; ring

/-- Section 3: `w_h = 1 - d₀ / h`, by the cancellation `D(t) = 2`. -/
theorem hasDerivAt_band (hN : 3 ≤ N) (hh : 6 ≤ h) : HasDerivAt (band N) (factorW N h) h := by
  have hη := eta_ge hN hh
  have h1 := hasDerivAt_turn hN hh
  have h2 := hasDerivAt_tail_move (N := N) (by linarith : h ≠ 0) h1
  refine (((hasDerivAt_id' h).fun_sub (h1.const_mul 2)).fun_sub h2).congr_deriv ?_
  rw [den_turn (by linarith), factorW]; ring

theorem factorW_bounds (hN : 3 ≤ N) (hh : 6 ≤ h) : 61 / 100 < factorW N h ∧ factorW N h < 1 := by
  obtain ⟨h1, h2⟩ := tail_turn_bounds hN hh
  have h0 : 0 < h := by linarith
  unfold factorW
  have h3 : tail (N * h) (turn (N * h)) / h < 39 / 100 := by rw [div_lt_iff₀ h0]; linarith
  have h4 : 0 < tail (N * h) (turn (N * h)) / h := by positivity
  constructor <;> linarith

theorem continuousOn_band (hN : 3 ≤ N) : ContinuousOn (band N) (Ici 6) :=
  fun _ hx => (hasDerivAt_band hN hx).continuousAt.continuousWithinAt

theorem band_sub_ge (hN : 3 ≤ N) {h' : ℝ} (hh : 6 ≤ h) (hhh : h ≤ h') :
    61 / 100 * (h' - h) ≤ band N h' - band N h ∧ band N h' - band N h ≤ h' - h := by
  have hd : DifferentiableOn ℝ (band N) (interior (Ici 6)) :=
    fun x hx => (hasDerivAt_band hN (interior_subset hx)).differentiableAt.differentiableWithinAt
  constructor
  · exact (convex_Ici 6).mul_sub_le_image_sub_of_le_deriv (continuousOn_band hN) hd
      (fun x hx => by
        rw [(hasDerivAt_band hN (interior_subset hx)).deriv]
        exact (factorW_bounds hN (interior_subset hx)).1.le) h hh h' (hh.trans hhh) hhh
  · have := (convex_Ici 6).image_sub_le_mul_sub_of_deriv_le (continuousOn_band hN) hd (C := 1)
      (fun x hx => by
        rw [(hasDerivAt_band hN (interior_subset hx)).deriv]
        exact (factorW_bounds hN (interior_subset hx)).2.le) h hh h' (hh.trans hhh) hhh
    rwa [one_mul] at this

theorem band_strictMono (hN : 3 ≤ N) : StrictMonoOn (band N) (Ici 6) := fun x hx y _ hxy => by
  have := (band_sub_ge hN hx hxy.le).1
  linarith

/-- An upper bound of `w` from a lower bound of `t`. -/
theorem band_le_of_turn (hN : 3 ≤ N) (hh : 6 ≤ h) {t₀ : ℝ} (h0 : 0 ≤ t₀) (ht : t₀ ≤ turn (N * h)) :
    band N h ≤ h - 2 * t₀ - 2 - 2 * Real.exp (-t₀) := by
  have hη := eta_ge hN hh
  have h1 : 1 - (turn (N * h) - t₀) ≤ Real.exp (-(turn (N * h) - t₀)) := by
    have := Real.add_one_le_exp (-(turn (N * h) - t₀)); linarith
  have h2 : Real.exp (-turn (N * h)) = Real.exp (-t₀) * Real.exp (-(turn (N * h) - t₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-t₀) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h4 : 0 < Real.exp (-t₀) := Real.exp_pos _
  unfold band
  rw [tail_turn (by linarith), h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 h4.le]

theorem band_six (hN : 3 ≤ N) : band N 6 < -(1 / 50) := by
  have h1 := band_le_of_turn hN le_rfl (by norm_num) (turn_gt (eta_ge hN le_rfl)).le
  have h2 : (1 / 7 : ℝ) < Real.exp (-(19 / 10)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [exp_nineteen_tenths.2])
  linarith

theorem exists_band_eq (hN : 3 ≤ N) {v : ℝ} (hv : -(1 / 50) ≤ v) : ∃ h, 6 < h ∧ band N h = v := by
  have h6 := band_six hN
  set b := 6 + (v - band N 6) / (61 / 100) with hb
  have hb6 : 6 ≤ b := by
    have : 0 ≤ (v - band N 6) / (61 / 100) := div_nonneg (by linarith) (by norm_num)
    linarith
  have h1 := (band_sub_ge hN le_rfl hb6).1
  have h2 : v ≤ band N b := by
    have : 61 / 100 * (b - 6) = v - band N 6 := by rw [hb]; ring
    linarith
  obtain ⟨h, hh, hh'⟩ := intermediate_value_Icc hb6
    ((continuousOn_band hN).mono Icc_subset_Ici_self) ⟨by linarith, h2⟩
  refine ⟨h, lt_of_le_of_ne hh.1 fun e => ?_, hh'⟩
  rw [← e] at hh'; linarith

theorem exp_neg_lt (hh : 6 ≤ h) : Real.exp (-h) < 1 / 400 :=
  lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) exp_neg_six_lt

end LogisticCycles
