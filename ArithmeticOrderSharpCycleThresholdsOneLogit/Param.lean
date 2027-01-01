/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Map
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform bounds for the parameters

Section 3: the quantities `t`, `ρ = e^(-t)`, `d`, `D` and the function `H`, with the numerical bounds that the
later sections use. Here `den η x` is the text's `D(x)`, and `hump ρ u` is its `H(u)`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-! ## Values of the exponential function -/

/-- Partial sums bound the exponential from below; used for all lower decimal bounds. -/
theorem le_exp_of (x : ℝ) (hx : 0 ≤ x) (n : ℕ) {b : ℝ} (h : b ≤ ∑ i ∈ Finset.range n, x ^ i / i.factorial) :
    b ≤ Real.exp x := h.trans (Real.sum_le_exp_of_nonneg hx n)

/-- The Taylor bound with remainder; used for all upper decimal bounds. -/
theorem exp_le_of (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n) {b : ℝ}
    (h : (∑ m ∈ Finset.range n, x ^ m / m.factorial) + x ^ n * (n + 1) / (n.factorial * n) ≤ b) :
    Real.exp x ≤ b := (Real.exp_bound' hx hx1 hn).trans h

theorem exp_nineteen_tenths : 667 / 100 < Real.exp (19 / 10) ∧ Real.exp (19 / 10) < 67 / 10 := by
  have h : Real.exp (19 / 10) = Real.exp (19 / 20) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : (25856 / 10000 : ℝ) ≤ Real.exp (19 / 20) :=
    le_exp_of _ (by norm_num) 9 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : Real.exp (19 / 20) ≤ 2586 / 1000 :=
    exp_le_of _ (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [h]
  constructor <;> nlinarith

theorem exp_neg_six_lt : Real.exp (-6) < 1 / 400 := by
  have h1 : (27182 / 10000 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h2 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (400 : ℝ) < Real.exp 6 := by
    rw [h2]
    calc (400 : ℝ) < (27182 / 10000) ^ 6 := by norm_num
      _ < _ := by gcongr
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h3

/-- The tangent of the exponential at `u₀`, in the form in which it bounds `u` from below through `e^(-u)`. -/
theorem tangent_le (u u₀ : ℝ) {k : ℝ} (hk : Real.exp u₀ ≤ k) : u₀ + 1 - k * Real.exp (-u) ≤ u := by
  have h1 := Real.add_one_le_exp (u₀ - u)
  have h2 : Real.exp (u₀ - u) = Real.exp u₀ * Real.exp (-u) := by rw [← Real.exp_add, sub_eq_add_neg]
  have h3 : Real.exp u₀ * Real.exp (-u) ≤ k * Real.exp (-u) := by gcongr
  linarith

/-! ## The functions `d` and `D` -/

/-- The text's `D(x) = η σ(x) (1 - σ(x))`. -/
def den (η x : ℝ) : ℝ := η * (sig x * (1 - sig x))

theorem slope_eq_den (η x : ℝ) : slope η x = 1 - den η x := rfl

theorem den_neg (η x : ℝ) : den η (-x) = den η x := by unfold den; rw [sig_neg]; ring

theorem one_sub_sig (x : ℝ) : 1 - sig x = 1 / (1 + Real.exp x) := by
  rw [← sig_neg, sig, neg_neg, one_div]

theorem tail_eq (η x : ℝ) : tail η x = η * (1 - sig x) := by
  rw [one_sub_sig, tail, mul_one_div]

theorem sig_lt_one (x : ℝ) : sig x < 1 := by have := sig_pos (-x); rw [sig_neg] at this; linarith

theorem tail_pos {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 < tail η x := by
  unfold tail; have := Real.exp_pos x; positivity

theorem den_pos {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 < den η x :=
  mul_pos hη (mul_pos (sig_pos x) (by linarith [sig_lt_one x]))

theorem den_le_tail {η : ℝ} (hη : 0 < η) (x : ℝ) : den η x ≤ tail η x := by
  rw [tail_eq, den]
  have h1 := sig_lt_one x
  have h2 : sig x * (1 - sig x) ≤ 1 * (1 - sig x) :=
    mul_le_mul_of_nonneg_right h1.le (by linarith)
  rw [one_mul] at h2
  gcongr

theorem den_le_tail_neg {η : ℝ} (hη : 0 < η) (x : ℝ) : den η x ≤ tail η (-x) := by
  rw [← den_neg]; exact den_le_tail hη _

theorem tail_le_exp {η : ℝ} (hη : 0 < η) (x : ℝ) : tail η x ≤ η * Real.exp (-x) := by
  unfold tail
  have h := Real.exp_pos x
  rw [Real.exp_neg, ← div_eq_mul_inv]
  gcongr; linarith

theorem tail_eq_exp (η x : ℝ) : tail η x = η * Real.exp (-x) / (1 + Real.exp (-x)) := by
  have h := Real.exp_pos x
  unfold tail
  rw [Real.exp_neg]
  field_simp
  ring

theorem hasDerivAt_tail (η x : ℝ) : HasDerivAt (tail η) (-den η x) x := by
  have h : tail η = fun x => η * (1 - sig x) := funext (tail_eq η)
  rw [h]
  have := ((hasDerivAt_sig x).const_sub 1).const_mul η
  refine this.congr_deriv ?_
  unfold den; ring

theorem tail_strictAnti {η : ℝ} (hη : 0 < η) : StrictAnti (tail η) := by
  intro x y hxy
  unfold tail
  have := Real.exp_lt_exp.2 hxy
  have h := Real.exp_pos x
  gcongr

theorem sig_mul_cosh (z : ℝ) : sig z * (1 - sig z) = 1 / (4 * Real.cosh (z / 2) ^ 2) := by
  have h1 : Real.cosh (z / 2) ^ 2 * 4 = (1 + Real.exp (-z)) * (1 + Real.exp z) := by
    have h2 : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (-z) = Real.exp (-(z / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.cosh_eq, h2, h3]
    linear_combination (1 - Real.exp (z / 2) * Real.exp (-(z / 2))) * h4
  rw [one_sub_sig, sig, mul_comm 4, h1, ← one_div, div_mul_div_comm, one_mul]

/-- `D` decreases on the positive axis. -/
theorem den_lt_of_abs {η x y : ℝ} (hη : 0 < η) (h : |x| < |y|) : den η y < den η x := by
  have h1 : ∀ z, den η z = η / (4 * Real.cosh (z / 2) ^ 2) := fun z => by rw [den, sig_mul_cosh, mul_one_div]
  rw [h1, h1]
  have h2 : Real.cosh (x / 2) < Real.cosh (y / 2) := by
    rw [Real.cosh_lt_cosh, abs_div, abs_div]
    gcongr
  have := Real.cosh_pos (x / 2)
  gcongr

/-! ## The turning point -/

theorem cosh_turn {η : ℝ} (hη : 8 ≤ η) : Real.cosh (turn η) = η / 4 - 1 :=
  Real.cosh_arcosh (by linarith)

/-- The identity `η ρ = 2 (1 + ρ)²`. -/
theorem eta_mul_exp_turn {η : ℝ} (hη : 8 ≤ η) :
    η * Real.exp (-turn η) = 2 * (1 + Real.exp (-turn η)) ^ 2 := by
  have h1 := cosh_turn hη
  rw [Real.cosh_eq] at h1
  have h2 : Real.exp (turn η) * Real.exp (-turn η) = 1 := by rw [← Real.exp_add]; simp
  have h3 : η = 2 * (Real.exp (turn η) + Real.exp (-turn η)) + 4 := by linarith
  calc η * Real.exp (-turn η) = (2 * (Real.exp (turn η) + Real.exp (-turn η)) + 4) * Real.exp (-turn η) := by
        rw [← h3]
    _ = 2 * (Real.exp (turn η) * Real.exp (-turn η)) + 2 * Real.exp (-turn η) ^ 2 + 4 * Real.exp (-turn η) := by
        ring
    _ = _ := by rw [h2]; ring

theorem turn_gt {η : ℝ} (hη : 18 ≤ η) : 19 / 10 < turn η := by
  have h1 : 0 ≤ turn η := Real.arcosh_nonneg (by linarith)
  have h2 : Real.cosh (19 / 10) < Real.cosh (turn η) := by
    rw [cosh_turn (by linarith), Real.cosh_eq, Real.exp_neg]
    obtain ⟨h3, h4⟩ := exp_nineteen_tenths
    have h5 : (Real.exp (19 / 10))⁻¹ < 1 / 6 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  rw [Real.cosh_lt_cosh, abs_of_nonneg h1, abs_of_pos (by norm_num)] at h2
  exact h2

theorem exp_neg_turn_lt {η : ℝ} (hη : 18 ≤ η) : Real.exp (-turn η) < 3 / 20 := by
  have h1 : Real.exp (-turn η) < Real.exp (-(19 / 10)) := Real.exp_lt_exp.2 (by linarith [turn_gt hη])
  have h2 : Real.exp (-(19 / 10)) < 3 / 20 := by
    rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [exp_nineteen_tenths.1]
  exact h1.trans h2

theorem tail_turn_add {η : ℝ} (hη : 8 ≤ η) (u : ℝ) : tail η (turn η + u) =
    2 * (1 + Real.exp (-turn η)) ^ 2 * Real.exp (-u) / (1 + Real.exp (-turn η) * Real.exp (-u)) := by
  rw [tail_eq_exp, neg_add, Real.exp_add, ← mul_assoc, eta_mul_exp_turn hη]

theorem tail_turn {η : ℝ} (hη : 8 ≤ η) : tail η (turn η) = 2 * (1 + Real.exp (-turn η)) := by
  have h := tail_turn_add hη 0
  have h1 := Real.exp_pos (-turn η)
  rw [add_zero, neg_zero, Real.exp_zero, mul_one, mul_one] at h
  rw [h]; field_simp

theorem den_turn_add {η : ℝ} (hη : 8 ≤ η) (u : ℝ) : den η (turn η + u) =
    2 * (1 + Real.exp (-turn η)) ^ 2 * Real.exp (-u) / (1 + Real.exp (-turn η) * Real.exp (-u)) ^ 2 := by
  have h1 := tail_turn_add hη u
  have h2 : den η (turn η + u) = tail η (turn η + u) * sig (turn η + u) := by rw [tail_eq, den]; ring
  have h3 : sig (turn η + u) = 1 / (1 + Real.exp (-turn η) * Real.exp (-u)) := by
    rw [sig, neg_add, Real.exp_add, one_div]
  rw [h2, h1, h3, div_mul_div_comm, mul_one, ← sq]

/-! ## The function `H` -/

/-- The text's `H(u)`, with `ρ` as a parameter. -/
def hump (ρ u : ℝ) : ℝ := 2 * (1 + ρ) * (1 - Real.exp (-u)) / (1 + ρ * Real.exp (-u)) - u

theorem hump_eq {η : ℝ} (hη : 8 ≤ η) (u : ℝ) :
    hump (Real.exp (-turn η)) u = tail η (turn η) - tail η (turn η + u) - u := by
  have h1 := Real.exp_pos (-turn η)
  have h2 := Real.exp_pos (-u)
  rw [tail_turn hη, tail_turn_add hη, hump]
  field_simp
  ring

theorem hump_zero (ρ : ℝ) : hump ρ 0 = 0 := by simp [hump]

/-- A bound `H(u) ≤ k` follows from its two cases `ρ = 0` and `ρ = 3 / 20`. -/
theorem hump_le_of {ρ u k : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 3 / 20) (e0 : 2 * (1 - Real.exp (-u)) ≤ k + u)
    (e1 : 23 / 10 * (1 - Real.exp (-u)) ≤ (k + u) * (1 + 3 / 20 * Real.exp (-u))) : hump ρ u ≤ k := by
  have h2 := Real.exp_pos (-u)
  rw [hump, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ (1 - 20 / 3 * ρ) * ((k + u) - 2 * (1 - Real.exp (-u))) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (20 / 3 * ρ) * ((k + u) * (1 + 3 / 20 * Real.exp (-u)) - 23 / 10 * (1 - Real.exp (-u))) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem le_hump_of {ρ u k : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 3 / 20) (e0 : k + u ≤ 2 * (1 - Real.exp (-u)))
    (e1 : (k + u) * (1 + 3 / 20 * Real.exp (-u)) ≤ 23 / 10 * (1 - Real.exp (-u))) : k ≤ hump ρ u := by
  have h2 := Real.exp_pos (-u)
  rw [hump, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  have h3 : 0 ≤ (1 - 20 / 3 * ρ) * (2 * (1 - Real.exp (-u)) - (k + u)) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (20 / 3 * ρ) * (23 / 10 * (1 - Real.exp (-u)) - (k + u) * (1 + 3 / 20 * Real.exp (-u))) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem exp_neg_taylor {u : ℝ} (h1 : -(1 / 4) ≤ u) (h2 : u ≤ 9 / 20) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 - 5 / 96 * u ^ 4 ≤ Real.exp (-u) ∧
      Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + 5 / 96 * u ^ 4 := by
  have h := Real.exp_bound (x := -u) (by rw [abs_neg, abs_le]; constructor <;> linarith) (n := 4) (by norm_num)
  have e : |-u| ^ 4 = u ^ 4 := by rw [abs_neg]; exact Even.pow_abs (by decide) u
  rw [e] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  obtain ⟨h3, h4⟩ := abs_le.1 h
  have e3 : (-u) ^ 3 = -u ^ 3 := by ring
  rw [e3] at h3 h4
  constructor <;> linarith

/-- The quadratic bounds of `H` near zero. -/
theorem hump_quad {ρ u : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 3 / 20) (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) :
    u - 28 / 25 * u ^ 2 ≤ hump ρ u ∧ hump ρ u ≤ u - 2 / 5 * u ^ 2 := by
  obtain ⟨h4, h5⟩ := exp_neg_taylor h2 h3
  set v := Real.exp (-u)
  have hu2 := sq_nonneg u
  have hmul : ∀ q : ℝ, 0 ≤ q → 0 ≤ u ^ 2 * q := fun q hq => mul_nonneg hu2 hq
  have hub : u ^ 2 ≤ 81 / 400 := by nlinarith
  constructor
  · refine le_hump_of h0 h1 ?_ ?_
    · have := hmul (3 / 50 + u / 6 - 5 / 96 * u ^ 2) (by nlinarith)
      nlinarith
    · have hc : 0 ≤ 23 / 10 + 3 / 10 * u - 21 / 125 * u ^ 2 := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 hc
      have hq : 0 ≤ 7 * u ^ 4 / 800 - 349 * u ^ 3 / 8000 + 341 * u ^ 2 / 24000 + 49 * u / 750 + 219 / 500 := by
        have h7 : u ^ 3 ≤ 1 / 10 := by nlinarith [mul_nonneg hu2 (by linarith : 0 ≤ 9 / 20 - u)]
        nlinarith [sq_nonneg (u ^ 2)]
      have := hmul _ hq
      nlinarith
  · refine hump_le_of h0 h1 ?_ ?_
    · have := hmul (3 / 10 - u / 6 - 5 / 96 * u ^ 2) (by nlinarith)
      nlinarith
    · have hc : 0 ≤ 23 / 10 + 3 / 10 * u - 3 / 50 * u ^ 2 := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h4 hc
      have hq : 0 ≤ u ^ 4 / 320 - 9 * u ^ 3 / 1600 - 959 * u ^ 2 / 4800 - 13 * u / 75 + 39 / 100 := by
        have h7 : u ^ 3 ≤ 1 / 10 := by nlinarith [mul_nonneg hu2 (by linarith : 0 ≤ 9 / 20 - u)]
        nlinarith [sq_nonneg (u ^ 2)]
      have := hmul _ hq
      nlinarith

/-- `H(u) ≤ u`. -/
theorem hump_le_self {ρ u : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 3 / 20) (h2 : -(1 / 4) ≤ u) : hump ρ u ≤ u := by
  rcases le_total u (9 / 20) with h3 | h3
  · have := (hump_quad h0 h1 h2 h3).2
    nlinarith [sq_nonneg u]
  · have hv := Real.exp_pos (-u)
    have h4 := Real.add_one_le_exp (-u)
    -- the case `ρ = 1` is the tangent bound of the logistic function
    have h5 : 2 * (1 - Real.exp (-u)) ≤ u * (1 + Real.exp (-u)) := by
      have h6 := sig_lt_tangent (by linarith : 0 < u)
      rw [sig, inv_lt_iff_one_lt_mul₀ (by positivity)] at h6
      linarith
    refine hump_le_of h0 h1 (by linarith) ?_
    nlinarith

/-- `H ≤ 0.4`. The tangents of the exponential at three points cover all values. -/
theorem hump_le_two_fifths {ρ u : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 3 / 20) (h2 : -(1 / 4) ≤ u) : hump ρ u ≤ 2 / 5 := by
  rcases le_total u (9 / 20) with h3 | h3
  · have := (hump_quad h0 h1 h2 h3).2
    nlinarith [sq_nonneg (u - 9 / 20)]
  · have hv := Real.exp_pos (-u)
    have t1 : u ≥ 17 / 20 + 1 - 234 / 100 * Real.exp (-u) := tangent_le u (17 / 20)
      (exp_le_of _ (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    have t2 : u ≥ 1 / 2 + 1 - 165 / 100 * Real.exp (-u) := tangent_le u (1 / 2)
      (exp_le_of _ (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    have t3 : u ≥ 3 / 2 + 1 - 449 / 100 * Real.exp (-u) := by
      refine tangent_le u (3 / 2) ?_
      have h4 : Real.exp (3 / 4) ≤ 21175 / 10000 := exp_le_of _ (by norm_num) (by norm_num) 8 (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have h5 : Real.exp (3 / 2) = Real.exp (3 / 4) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      have := Real.exp_pos (3 / 4)
      nlinarith
    have h64 : Real.exp (-u) ≤ 16 / 25 := by
      have h6 : Real.exp (-u) ≤ Real.exp (-(9 / 20)) := Real.exp_le_exp.2 (by linarith)
      have h7 : (1.5683 : ℝ) ≤ Real.exp (9 / 20) :=
        le_exp_of _ (by norm_num) 8 (by norm_num [Finset.sum_range_succ, Nat.factorial])
      refine h6.trans ?_
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    set v := Real.exp (-u)
    have hm : ∀ k : ℝ, k ≤ u → k * (1 + 3 / 20 * v) ≤ u * (1 + 3 / 20 * v) := fun k hk => by gcongr
    refine hump_le_of h0 h1 (by linarith) ?_
    rcases le_total v (27 / 100) with h4 | h4
    · nlinarith [hm _ t3]
    · rcases le_total v (3 / 5) with h5 | h5
      · nlinarith [hm _ t1, mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5)]
      · nlinarith [hm _ t2, mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h64)]

/-! ## The function `D` near the turning point -/

section

variable {η : ℝ}

/-- The bounds of `D(t + u)` on the basic interval. -/
theorem den_bounds (hη : 18 ≤ η) {u : ℝ} (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) :
    127 / 100 < den η (turn η + u) ∧ den η (turn η + u) < 257 / 100 := by
  have h0 := Real.exp_pos (-turn η)
  have h1 := exp_neg_turn_lt hη
  have hv := Real.exp_pos (-u)
  have hv1 : Real.exp (-u) < 1285 / 1000 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith : -u ≤ 1 / 4)) ?_
    refine lt_of_le_of_lt (exp_le_of _ (by norm_num) (by norm_num) 5 (b := 12841 / 10000) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)
  have hv2 : 6375 / 10000 < Real.exp (-u) := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 (by linarith : -(9 / 20) ≤ -u))
    have h4 : Real.exp (9 / 20) ≤ 15684 / 10000 := exp_le_of _ (by norm_num) (by norm_num) 6 (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  rw [den_turn_add (by linarith)]
  set ρ := Real.exp (-turn η)
  set v := Real.exp (-u)
  have hp : 0 < 1 + ρ * v := by positivity
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  rcases le_total v 1 with h | h
  · have h4 : 1 + ρ * v ≤ 1 + ρ := by nlinarith
    have h5 : (1 + ρ * v) ^ 2 ≤ (1 + ρ) ^ 2 := by gcongr
    have h6 : (1 + ρ) ^ 2 * v ≤ (1 + ρ * v) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith [mul_pos h0 h0] : 0 ≤ 1 - ρ ^ 2 * v)]
    constructor
    · nlinarith [mul_pos hp hp]
    · nlinarith [mul_pos hp hp]
  · have h4 : 1 + ρ ≤ 1 + ρ * v := by nlinarith
    have h5 : (1 + ρ) ^ 2 ≤ (1 + ρ * v) ^ 2 := by gcongr
    have h6 : (1 + ρ * v) ^ 2 ≤ (1 + ρ) ^ 2 * v := by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith [mul_pos h0 h0] : 0 ≤ 1 - ρ ^ 2 * v)]
    constructor
    · nlinarith [mul_pos hp hp]
    · nlinarith [mul_pos hp hp]

/-- `D(t + u) < 2` for positive `u`. -/
theorem den_lt_two (hη : 18 ≤ η) {u : ℝ} (hu : 0 < u) : den η (turn η + u) < 2 := by
  have h0 := Real.exp_pos (-turn η)
  have h1 := exp_neg_turn_lt hη
  have hv := Real.exp_pos (-u)
  have hv1 : Real.exp (-u) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  rw [den_turn_add (by linarith)]
  set ρ := Real.exp (-turn η)
  set v := Real.exp (-u)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (sub_pos.2 hv1) (by nlinarith [mul_pos h0 h0] : 0 < 1 - ρ ^ 2 * v)]

theorem den_at_nine_tenths (hη : 18 ≤ η) : den η (turn η + 9 / 10) < 1 := by
  have h0 := Real.exp_pos (-turn η)
  have h1 := exp_neg_turn_lt hη
  have hv := Real.exp_pos (-(9 / 10 : ℝ))
  have hv1 : Real.exp (-(9 / 10 : ℝ)) < 4067 / 10000 := by
    have h4 : (2.4595 : ℝ) ≤ Real.exp (9 / 10) :=
      le_exp_of _ (by norm_num) 9 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  rw [den_turn_add (by linarith)]
  set ρ := Real.exp (-turn η)
  set v := Real.exp (-(9 / 10 : ℝ))
  rw [div_lt_one (by positivity)]
  have h5 : 1 + ρ ≤ (1 + ρ * v) * (1 + 3 / 20 * (1 - v)) := by
    nlinarith [mul_pos h0 hv, mul_nonneg (mul_pos h0 hv).le (by linarith : 0 ≤ 1 - v)]
  have h6 : (1 + ρ) ^ 2 ≤ ((1 + ρ * v) * (1 + 3 / 20 * (1 - v))) ^ 2 := by gcongr
  have h7 : 2 * (1 + 3 / 20 * (1 - v)) ^ 2 * v < 1 := by nlinarith [mul_pos hv hv, mul_pos hv (sub_pos.2 hv1)]
  have hp : 0 < (1 + ρ * v) ^ 2 := by positivity
  calc 2 * (1 + ρ) ^ 2 * v ≤ 2 * ((1 + ρ * v) * (1 + 3 / 20 * (1 - v))) ^ 2 * v := by gcongr
    _ = (1 + ρ * v) ^ 2 * (2 * (1 + 3 / 20 * (1 - v)) ^ 2 * v) := by ring
    _ < (1 + ρ * v) ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

/-- The positive critical point, written as `t + c`. -/
theorem exists_crit_offset (hη : 18 ≤ η) : ∃ c : ℝ, 9 / 20 < c ∧ c < 9 / 10 ∧ slope η (turn η + c) = 0 ∧
    ∀ u, -(1 / 4) ≤ u → u < c → 1 < den η (turn η + u) := by
  have ht := turn_gt hη
  have hη0 : 0 < η := by linarith
  have hcont : Continuous fun u => den η (turn η + u) :=
    (continuous_const.mul (continuous_sig.mul (continuous_const.sub continuous_sig))).comp
      (continuous_const.add continuous_id)
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc' (by norm_num : (9 / 20 : ℝ) ≤ 9 / 10)
    hcont.continuousOn ⟨(den_at_nine_tenths hη).le, by linarith [(den_bounds hη (u := 9 / 20) (by norm_num) le_rfl).1]⟩
  simp only at hc'
  have hne1 : c ≠ 9 / 20 := fun h => by
    have := (den_bounds hη (u := 9 / 20) (by norm_num) le_rfl).1
    rw [← h, hc'] at this; linarith
  have hne2 : c ≠ 9 / 10 := fun h => by
    have := den_at_nine_tenths hη
    rw [← h, hc'] at this; linarith
  refine ⟨c, lt_of_le_of_ne hc.1 hne1.symm, lt_of_le_of_ne hc.2 hne2, by rw [slope_eq_den, hc', sub_self],
    fun u hu huc => ?_⟩
  rw [← hc']
  exact den_lt_of_abs hη0 (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hc.1])]; linarith)

end

end LogisticCycles
