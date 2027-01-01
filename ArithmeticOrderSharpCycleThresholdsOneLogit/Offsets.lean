/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Compare

/-!
# One passage for two labels

The constants of Section 9 for `N ≥ 7`, the size of the two offsets at a fold, and the comparison of Section 10 for
one passage in terms of the factors `A` and `B`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

variable {a N r : ℕ} {h u : ℝ}

/-! ## Constants -/

/-- The range (7) of the comparison: `N ≥ 7`, a large scaled step size and a small band. -/
structure Big (N : ℕ) (h : ℝ) : Prop where
  /-- the denominator -/
  seven : 7 ≤ N
  /-- the scaled step size -/
  le : 87 / 10 ≤ h
  /-- the band -/
  bd : |band N h| ≤ 22 / 5 * Real.exp (-h)

theorem Big.three (G : Big N h) : 3 ≤ N := by have := G.seven; omega

theorem Big.six (G : Big N h) : 6 ≤ h := by linarith [G.le]

theorem exp_neg_lt' (hh : 87 / 10 ≤ h) : Real.exp (-h) < 1 / 5900 := by
  refine (Real.exp_le_exp.2 (neg_le_neg hh)).trans_lt ?_
  have h7 : (2386 / 1000 : ℝ) ≤ Real.exp (87 / 100) :=
    le_exp_of _ (by norm_num) 9 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h8 : Real.exp (87 / 10) = Real.exp (87 / 100) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num), h8]
  calc (1 / 5900 : ℝ)⁻¹ < (2386 / 1000) ^ 10 := by norm_num
    _ ≤ _ := by gcongr

theorem Big.eps (G : Big N h) : Real.exp (-h) < 1 / 5900 := exp_neg_lt' G.le

theorem Big.eta (G : Big N h) : 609 / 10 ≤ N * h := by
  have h1 : (7 : ℝ) ≤ N := by exact_mod_cast G.seven
  nlinarith [G.le]

theorem Big.rho (G : Big N h) : Real.exp (-turn (N * h)) < 36 / 1000 := by
  have h1 := G.eta
  have h2 := exp_neg_turn_lt (by linarith : 18 ≤ N * h)
  have h3 := eta_mul_exp_turn (by linarith : 8 ≤ N * h)
  have h0 := Real.exp_pos (-turn (N * h))
  set ρ := Real.exp (-turn (N * h))
  have h4 : 609 / 10 * ρ ≤ N * h * ρ := by gcongr
  have h5 : ρ < 44 / 1000 := by nlinarith
  nlinarith

theorem factorB_eq (hN : 3 ≤ N) (hh : 6 ≤ h) : factorB N h = 2 * (1 + Real.exp (-turn (N * h))) ^ 2 :=
  eta_mul_exp_turn (by linarith [eta_ge hN hh])

theorem factorA_eq (hN : 3 ≤ N) (hh : 6 ≤ h) : factorA N h =
    2 * Real.exp (-2) * ((1 + Real.exp (-turn (N * h))) * Real.exp (-Real.exp (-turn (N * h)))) ^ 2 := by
  have h1 : Real.exp (-tail (N * h) (turn (N * h))) =
      Real.exp (-2) * Real.exp (-Real.exp (-turn (N * h))) ^ 2 := by
    rw [tail_turn (by linarith [eta_ge hN hh]), ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [factorA, factorB_eq hN hh, h1]; ring

/-- The factor `A` is close to `2 / e²`. -/
theorem factorA_near (hN : 3 ≤ N) (hh : 6 ≤ h) : factorA N h ≤ 2 * Real.exp (-2) ∧
    2 * Real.exp (-2) * (1 - 2 * Real.exp (-turn (N * h)) ^ 2) ≤ factorA N h := by
  have h0 := Real.exp_pos (-turn (N * h))
  have h1 := exp_neg_turn_lt (eta_ge hN hh)
  rw [factorA_eq hN hh]
  set ρ := Real.exp (-turn (N * h))
  have h2 : (1 + ρ) * Real.exp (-ρ) ≤ 1 := by
    have h3 := Real.add_one_le_exp ρ
    calc _ ≤ Real.exp ρ * Real.exp (-ρ) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : 1 - ρ ^ 2 ≤ (1 + ρ) * Real.exp (-ρ) := by
    have h3 := Real.add_one_le_exp (-ρ)
    calc 1 - ρ ^ 2 = (1 + ρ) * (-ρ + 1) := by ring
      _ ≤ _ := by gcongr
  have h4 : 0 ≤ (1 + ρ) * Real.exp (-ρ) := by positivity
  constructor
  · have : ((1 + ρ) * Real.exp (-ρ)) ^ 2 ≤ 1 := pow_le_one₀ h4 h2
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * Real.exp (-2))
    linarith
  · gcongr
    have h5 : ρ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_self_nonneg (ρ ^ 2), mul_self_le_mul_self (by linarith : 0 ≤ 1 - ρ ^ 2) h3]

theorem exp_neg_two_bounds : 1353 / 10000 < Real.exp (-2) ∧ Real.exp (-2) < 13535 / 100000 := by
  have h1 : (271828 / 100000 : ℝ) ≤ Real.exp 1 :=
    le_exp_of _ (by norm_num) 10 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : Real.exp 1 ≤ 27183 / 10000 :=
    exp_le_of _ (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, h3]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    calc _ ≤ (27183 / 10000 : ℝ) ^ 2 := by gcongr
      _ < _ := by norm_num
  · rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    calc _ < (271828 / 100000 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := by gcongr

theorem Big.factors (G : Big N h) : 2 < factorB N h ∧ factorB N h < 2147 / 1000 ∧ 269 / 1000 < factorA N h ∧
    factorA N h < 271 / 1000 := by
  have h0 := Real.exp_pos (-turn (N * h))
  have h1 := G.rho
  obtain ⟨h2, h3⟩ := factorA_near G.three G.six
  obtain ⟨h4, h5⟩ := exp_neg_two_bounds
  rw [factorB_eq G.three G.six]
  set ρ := Real.exp (-turn (N * h))
  refine ⟨by nlinarith, by nlinarith, ?_, by linarith⟩
  have h6 : ρ ^ 2 ≤ 1296 / 1000000 := by nlinarith
  have h7 : 2 * Real.exp (-2) * (1 - 2 * (1296 / 1000000)) ≤ 2 * Real.exp (-2) * (1 - 2 * ρ ^ 2) := by gcongr
  linarith

/-- Section 9: the product `N e^(-h)` is small. -/
theorem Big.mul_eps (G : Big N h) : N * Real.exp (-h) ≤ 13 / 10000 := by
  have h0 := Real.exp_pos (-turn (N * h))
  have hρ := G.rho
  have hB := G.factors.2.1
  have hN0 : (0 : ℝ) < N := by have := G.seven; positivity
  have hh := G.le
  have hw := (abs_le.1 G.bd).1
  have hε := G.eps
  have h1 : Real.exp (-h) = Real.exp (-turn (N * h)) ^ 2 *
      Real.exp (-(tail (N * h) (turn (N * h)) + band N h)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; unfold band; push_cast; ring
  have h2 : Real.exp (-(tail (N * h) (turn (N * h)) + band N h)) ≤ 14 / 100 := by
    have h3 := (tail_turn_bounds G.three G.six).1
    have h4 : -(tail (N * h) (turn (N * h)) + band N h) ≤ 1 / 1000 + -2 := by linarith
    refine (Real.exp_le_exp.2 h4).trans ?_
    rw [Real.exp_add]
    have h5 : Real.exp (1 / 1000) ≤ 1002 / 1000 := exp_le_of _ (by norm_num) (by norm_num) 2 (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h6 := exp_neg_two_bounds.2
    calc _ ≤ (1002 / 1000 : ℝ) * (13535 / 100000) := by gcongr
      _ ≤ _ := by norm_num
  have h3 : N * Real.exp (-turn (N * h)) ≤ 2468 / 10000 := by
    have h4 : N * Real.exp (-turn (N * h)) * h < 2147 / 1000 := by
      have : N * Real.exp (-turn (N * h)) * h = factorB N h := by unfold factorB; ring
      rw [this]; exact hB
    have h5 : 0 < N * Real.exp (-turn (N * h)) := by positivity
    nlinarith
  rw [h1]
  set ρ := Real.exp (-turn (N * h))
  calc N * (ρ ^ 2 * Real.exp (-(tail (N * h) (turn (N * h)) + band N h)))
      = (N * ρ) * ρ * Real.exp (-(tail (N * h) (turn (N * h)) + band N h)) := by ring
    _ ≤ 2468 / 10000 * (36 / 1000) * (14 / 100) := by gcongr
    _ ≤ _ := by norm_num

/-- Section 9: for `N ≥ 7` the fold is in the range (7). -/
theorem FoldAt.big (X : Ctx a N r) (hN : 7 ≤ N) (hF : FoldAt a N r h u) : Big N h := by
  refine ⟨hN, ?_, hF.abs_band_le X⟩
  by_contra hlt
  have hlt := (not_le.1 hlt).le
  have h1 := (band_strictMono X.three).monotoneOn (mem_Ici.2 hF.six.le) (mem_Ici.2 (by norm_num : (6 : ℝ) ≤ 87 / 10)) hlt
  have hN5 : (7 : ℝ) ≤ N := by exact_mod_cast hN
  have h5 : Real.exp (333 / 400) ≤ 23 / 10 := exp_le_of _ (by norm_num) (by norm_num) 8 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h6 : Real.exp (333 / 100) = Real.exp (333 / 400) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h7 : Real.exp (333 / 100) ≤ 28 := by
    rw [h6]
    calc _ ≤ (23 / 10 : ℝ) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  have h2 : 333 / 100 ≤ turn (N * (87 / 10)) := by
    have h3 : 0 ≤ turn (N * (87 / 10)) := Real.arcosh_nonneg (by linarith)
    have h4 : Real.cosh (333 / 100) ≤ Real.cosh (turn (N * (87 / 10))) := by
      rw [cosh_turn (by linarith), Real.cosh_eq]
      have h8 : Real.exp (-(333 / 100)) ≤ 3 / 20 :=
        (Real.exp_le_exp.2 (by norm_num : -(333 / 100 : ℝ) ≤ -(19 / 10))).trans (by
          rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]; linarith [exp_nineteen_tenths.1])
      linarith
    rw [Real.cosh_le_cosh, abs_of_nonneg h3, abs_of_pos (by norm_num)] at h4
    exact h4
  have h3 := band_le_of_turn X.three (by norm_num) (by norm_num) h2
  have h8 : 1 / 28 ≤ Real.exp (-(333 / 100)) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) h7
  linarith [hF.low]

/-! ## The offsets at a fold -/

/-- Used to compare the derivative of a passage near zero offset with one. -/
theorem den_sub_two {η : ℝ} (hη : 18 ≤ η) (x : ℝ) : den η (turn η + x) - 2 =
    2 * (Real.exp (-x) - 1) * ((1 - Real.exp (-turn η) ^ 2 * Real.exp (-x)) /
      (1 + Real.exp (-turn η) * Real.exp (-x)) ^ 2) := by
  have h0 := Real.exp_pos (-turn η)
  have h1 := Real.exp_pos (-x)
  rw [den_turn_add (by linarith)]
  field_simp
  ring

theorem den_ge_of_neg {η : ℝ} (hη : 18 ≤ η) {x : ℝ} (h1 : -(1 / 4) ≤ x) (h2 : x ≤ 0) :
    2 - x ≤ den η (turn η + x) := by
  have h0 := Real.exp_pos (-turn η)
  have h3 := exp_neg_turn_lt hη
  have h4 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  have h5 : Real.exp (-x) ≤ 13 / 10 := (Real.exp_le_exp.2 (by linarith : -x ≤ 1 / 4)).trans
    (exp_le_of _ (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
  have h6 := den_sub_two hη x
  set ρ := Real.exp (-turn η)
  set y := Real.exp (-x)
  have h7 : 1 / 2 ≤ (1 - ρ ^ 2 * y) / (1 + ρ * y) ^ 2 := by
    have e1 : ρ * y ≤ 3 / 20 * (13 / 10) := by gcongr
    have e2 : ρ ^ 2 * y ≤ (3 / 20) ^ 2 * (13 / 10) := by gcongr
    have e3 : 0 < ρ * y := by positivity
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h8 : 2 * (y - 1) * (1 / 2) ≤ 2 * (y - 1) * ((1 - ρ ^ 2 * y) / (1 + ρ * y) ^ 2) := by
    gcongr; linarith
  linarith

theorem abs_den_sub_two {η : ℝ} (hη : 18 ≤ η) {x : ℝ} (hx : |x| ≤ 1 / 4) :
    |den η (turn η + x) - 2| ≤ 4 * |x| := by
  have h0 := Real.exp_pos (-turn η)
  have h3 := exp_neg_turn_lt hη
  have h5 : Real.exp (-x) ≤ 13 / 10 :=
    (Real.exp_le_exp.2 (by linarith [(abs_le.1 hx).1] : -x ≤ 1 / 4)).trans
    (exp_le_of _ (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
  have h6 := Real.abs_exp_sub_one_le (x := -x) (by rw [abs_neg]; linarith)
  rw [abs_neg] at h6
  have h7 := Real.exp_pos (-x)
  rw [den_sub_two hη x]
  set ρ := Real.exp (-turn η)
  set y := Real.exp (-x)
  have e3 : 0 < ρ * y := by positivity
  have e2 : ρ ^ 2 * y ≤ (3 / 20) ^ 2 * (13 / 10) := by gcongr
  have h8 : 0 ≤ (1 - ρ ^ 2 * y) / (1 + ρ * y) ^ 2 := div_nonneg (by linarith) (by positivity)
  have h9 : (1 - ρ ^ 2 * y) / (1 + ρ * y) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 0 < ρ ^ 2 * y := by positivity
    nlinarith
  rw [abs_mul, abs_mul, abs_of_nonneg h8, abs_two]
  calc _ ≤ 2 * (2 * |x|) * 1 := by gcongr
    _ = _ := by ring

/-- Two derivatives with the product one cannot both be below one. -/
theorem not_both_small {p q x y : ℝ} (h : (x - 1) * p * ((y - 1) * q) = 1) (hx : 1 < x) (hx' : x < 2) (hy : 1 < y)
    (hy' : y < 2) (hp : 0 < p) (hp' : p ≤ 1) (hq' : q ≤ 1) : False := by
  have d1 : (x - 1) * p < 1 := (mul_le_of_le_one_right (by linarith) hp').trans_lt (by linarith)
  have d2 : (y - 1) * q ≤ 1 := (mul_le_of_le_one_right (by linarith) hq').trans (by linarith)
  have := (mul_le_of_le_one_right (mul_pos (by linarith : 0 < x - 1) hp).le d2).trans_lt d1
  linarith

/-- Two derivatives with the product one cannot both be above one. -/
theorem not_both_large {p q x y e : ℝ} (h : (x - 1) * p * ((y - 1) * q) = 1) (he : 0 < e) (he' : e < 1 / 400)
    (hx : 2 + 6 * e ≤ x) (hy : 2 + 6 * e ≤ y) (hp : 1 - 22 / 5 * e ≤ p) (hq : 1 - 22 / 5 * e ≤ q) : False := by
  have d0 : 1 < (1 + 6 * e) * (1 - 22 / 5 * e) := by nlinarith
  have d1 : (1 + 6 * e) * (1 - 22 / 5 * e) ≤ (x - 1) * p :=
    mul_le_mul (by linarith) hp (by linarith) (by linarith)
  have d2 : (1 + 6 * e) * (1 - 22 / 5 * e) ≤ (y - 1) * q :=
    mul_le_mul (by linarith) hq (by linarith) (by linarith)
  have := one_lt_mul_of_lt_of_le (d0.trans_le d1) (d0.le.trans d2)
  linarith

/-- Estimate (8) for the label of the fold. -/
theorem FoldAt.offsets (X : Ctx a N r) (hF : FoldAt a N r h u) :
    |u| ≤ 15 * Real.exp (-h) ∧ |Pass a N (N - r) h u| ≤ 15 * Real.exp (-h) := by
  have h6 := hF.six.le
  have hw := hF.low.le
  have hη := eta_ge X.three h6
  have h0 := Real.exp_pos (-h)
  have hε := exp_neg_lt h6
  have hb := (abs_le.1 (hF.abs_band_le X)).2
  have h1 := pass_dom X h6 hw hF.high.le hF.dom
  have h2 := pass_le_add X.first X.three h6 hw hF.dom.1 hF.dom.2.1
  have h3 := pass_le_add X.second X.three h6 hw h1.1 h1.2.le
  have h4 : Pass (N - a) N r h (Pass a N (N - r) h u) = u := hF.fix
  have h5 := hF.retD_one X
  rw [retD_eq X] at h5
  have hd1 := hF.dom.1
  have hd2 := hF.dom.2.1
  obtain ⟨q1, q2⟩ := prodQ_bounds X.first X.three h6 (adm_of_mem X.three h6 hw hd1 hd2)
  obtain ⟨q3, q4⟩ := prodQ_bounds X.second X.three h6 (adm_of_mem X.three h6 hw h1.1 h1.2.le)
  rw [h4] at h3
  set v := Pass a N (N - r) h u
  have b1 := (den_bounds hη hd1 hd2).1
  have b2 := (den_bounds hη h1.1 h1.2.le).1
  have key1 : ¬ (0 < u ∧ 0 < v) := by
    rintro ⟨hu, hv⟩
    exact not_both_small h5 (by linarith) (den_lt_two hη hv) (by linarith) (den_lt_two hη hu) (by linarith) q4
      q2
  have key2 : ¬ (u < -6 * Real.exp (-h) ∧ v < -6 * Real.exp (-h)) := by
    rintro ⟨hu, hv⟩
    have c1 := den_ge_of_neg hη hd1 (by linarith)
    have c2 := den_ge_of_neg hη h1.1 (by linarith)
    exact not_both_large h5 h0 hε (by linarith) (by linarith) q3 q1
  rcases not_and_or.1 key1 with k1 | k1 <;> rcases not_and_or.1 key2 with k2 | k2 <;>
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-! ## The comparison of one passage -/

theorem Big.adm (G : Big N h) {x : ℝ} (hx : |x| ≤ 24 * Real.exp (-h)) :
    -(1 / 50) ≤ band N h ∧ -(1 / 4) ≤ x ∧ x ≤ 9 / 20 ∧ Adm N h x := by
  have h1 := abs_le.1 G.bd
  have h2 := abs_le.1 hx
  have h3 := G.eps
  have hw : -(1 / 50) ≤ band N h := by linarith
  exact ⟨hw, by linarith, by linarith, adm_of_mem G.three G.six hw (by linarith) (by linarith)⟩

/-- The two amplitudes at a small offset. -/
theorem Big.amplitudes (G : Big N h) {x : ℝ} (hx : |x| ≤ 24 * Real.exp (-h)) :
    |N * h * Real.exp (-base N h x) - factorA N h| ≤ 14 * Real.exp (-h) ∧
      |N * h * Real.exp (-(h - base N h x)) - factorB N h| ≤ 125 * Real.exp (-h) ∧
      |N * h * Real.exp (-base N h x) * (N * h * Real.exp (-(h - base N h x))) - factorA N h * factorB N h| ≤
        27 / 5 * Real.exp (-h) := by
  obtain ⟨-, h2, h3, -⟩ := G.adm hx
  obtain ⟨b1, b2, b3, b4⟩ := G.factors
  have h0 := Real.exp_pos (-h)
  have hε := G.eps
  have hw := G.bd
  have hH : |humpAt N h x| ≤ 242 / 10 * Real.exp (-h) := by
    obtain ⟨e1, e2⟩ := humpAt_quad G.three G.six h2 h3
    obtain ⟨e3, e4⟩ := abs_le.1 hx
    have e5 : x ^ 2 ≤ (24 * Real.exp (-h)) ^ 2 := by rw [← sq_abs]; gcongr
    have e6 : (24 * Real.exp (-h)) ^ 2 ≤ 576 / 5900 * Real.exp (-h) := by nlinarith
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have hA : N * h * Real.exp (-base N h x) = factorA N h * Real.exp (humpAt N h x) := by
    unfold factorA factorB
    rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, base_eq G.three G.six]
    congr 3; ring
  have hB : N * h * Real.exp (-(h - base N h x)) =
      factorB N h * Real.exp (-(band N h + humpAt N h x)) := by
    unfold factorB
    rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, sub_base_eq G.three G.six]
    congr 3; ring
  have hs : ∀ {z c : ℝ}, |z| ≤ c * Real.exp (-h) → c ≤ 30 → |Real.exp z - 1| ≤ 2 * (c * Real.exp (-h)) := by
    intro z c hz hc
    refine (Real.abs_exp_sub_one_le (hz.trans ?_)).trans (by linarith)
    nlinarith
  have hAB : N * h * Real.exp (-base N h x) * (N * h * Real.exp (-(h - base N h x))) =
      factorA N h * factorB N h * Real.exp (-band N h) := by
    have : Real.exp (-band N h) = Real.exp (humpAt N h x) *
        Real.exp (-(band N h + humpAt N h x)) := by rw [← Real.exp_add]; congr 1; ring
    rw [hA, hB, this]; ring
  have key : ∀ {F E c d : ℝ}, 0 < F → F ≤ c → |E - 1| ≤ d → |F * E - F| ≤ c * d := by
    intro F E c d hF hc hE
    have : F * E - F = F * (E - 1) := by ring
    rw [this, abs_mul, abs_of_pos hF]
    exact mul_le_mul hc hE (abs_nonneg _) (hF.le.trans hc)
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
    refine (key (by linarith) b4.le (hs hH (by norm_num))).trans (by linarith)
  · rw [hB]
    refine (key (by linarith) b2.le (hs (c := 286 / 10) ?_ (by norm_num))).trans (by linarith)
    rw [abs_neg]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hAB]
    refine (key (c := 5819 / 10000) (by nlinarith) (by nlinarith) (hs (c := 22 / 5) ?_ (by norm_num))).trans
      (by linarith)
    rwa [abs_neg]

theorem abs_ind_sub (l l' : List ℤ) (k : ℤ) : |ind l k - ind l' k| ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

variable {a' r' J : ℕ} {f : ℤ}

/-- Section 10 for one passage: the two accumulated errors at the same input. -/
theorem Big.passage_compare (G : Big N h) (X : Ctx a N r) (X' : Ctx a' N r') (hj : Jump N r r' J f) (hJ1 : 1 ≤ J)
    (hJ : J + 1 < N) (h1 : J ≤ a) (h2 : J ≤ N - a) (h1' : J ≤ a') (h2' : J ≤ N - a') {x : ℝ}
    (hx : |x| ≤ 24 * Real.exp (-h)) :
    |err a N (N - r) h x - err a' N (N - r') h x - Real.exp (-h) ^ J *
        (factorA N h * (ind (visits a N r) J - ind (visits a' N r') J) -
          factorB N h * (ind (visits a N r) (-1 - J) - ind (visits a' N r') (-1 - J)) -
          f * (factorA N h * factorB N h) *
            leadCount J ((visits a N r).toFinset ∩ (visits a' N r').toFinset))| ≤
      (130 + 30 * ((J : ℝ) + 1)) * Real.exp (-h) ^ (J + 1) := by
  obtain ⟨b1, b2, b3, b4⟩ := G.factors
  have h0 := Real.exp_pos (-h)
  have hε := G.eps
  obtain ⟨c1, c2, c3⟩ := G.amplitudes hx
  have d1 := abs_le.1 c1
  have d2 := abs_le.1 c2
  have d3 := abs_le.1 c3
  have hfR : |(f : ℝ)| ≤ 1 := by exact_mod_cast hj.small
  have key := run_compare (h := h) (R := base N h x) (by linarith [G.eta] : 18 ≤ N * h) (by linarith)
    (by linarith) (by nlinarith) X.visits_nodup X'.visits_nodup X.visits_typ X'.visits_typ hJ1
    (fun k hk hk' => mem_visits_low X X' hj hJ h1 h2 h1' h2' hk hk') hfR
    (fun m hm k hk hm' hk' hs => swap_low X X' hj hJ hm hk hm' hk' hs)
  have hc := leadCount_le J hJ1 ((visits a N r).toFinset ∩ (visits a' N r').toFinset)
    fun k hk => X.visits_typ k (List.mem_toFinset.1 (Finset.mem_inter.1 hk).1)
  have hc0 : (0 : ℝ) ≤ leadCount J ((visits a N r).toFinset ∩ (visits a' N r').toFinset) := Nat.cast_nonneg _
  have i1 := abs_ind_sub (visits a N r) (visits a' N r') J
  have i2 := abs_ind_sub (visits a N r) (visits a' N r') (-1 - J)
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have e0 : err a N (N - r) h x = run (N * h) h (base N h x) (visits a N r) 0 := rfl
  have e1 : err a' N (N - r') h x = run (N * h) h (base N h x) (visits a' N r') 0 := rfl
  rw [e0, e1]
  generalize (leadCount J ((visits a N r).toFinset ∩ (visits a' N r').toFinset) : ℝ) = n at *
  generalize ind (visits a N r) J - ind (visits a' N r') J = i at *
  generalize ind (visits a N r) (-1 - J) - ind (visits a' N r') (-1 - J) = k at *
  generalize run (N * h) h (base N h x) (visits a N r) 0 - run (N * h) h (base N h x) (visits a' N r') 0 = D at *
  generalize N * h * Real.exp (-base N h x) = A₀ at *
  generalize N * h * Real.exp (-(h - base N h x)) = B₀ at *
  generalize factorA N h = A at *
  generalize factorB N h = B at *
  have hp : Real.exp (-h) ^ (J + 1) = Real.exp (-h) ^ J * Real.exp (-h) := pow_succ _ _
  have hp0 : 0 < Real.exp (-h) ^ J := by positivity
  rw [hp] at key ⊢
  have s1 : |(A₀ - A) * i| ≤ 14 * Real.exp (-h) := by
    rw [abs_mul]; calc _ ≤ 14 * Real.exp (-h) * 1 := by gcongr
      _ = _ := mul_one _
  have s2 : |(B₀ - B) * k| ≤ 125 * Real.exp (-h) := by
    rw [abs_mul]; calc _ ≤ 125 * Real.exp (-h) * 1 := by gcongr
      _ = _ := mul_one _
  have s3 : |f * (A₀ * B₀ - A * B) * n| ≤ 27 / 5 * Real.exp (-h) * (2 * ((J : ℝ) - 1)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc0]
    calc _ ≤ 1 * (27 / 5 * Real.exp (-h)) * (2 * ((J : ℝ) - 1)) := by gcongr
      _ = _ := by ring
  have s4 : |(A₀ - A) * i - (B₀ - B) * k - f * (A₀ * B₀ - A * B) * n| ≤
      (139 + 54 / 5 * ((J : ℝ) - 1)) * Real.exp (-h) := by
    have t1 := abs_le.1 s1
    have t2 := abs_le.1 s2
    have t3 := abs_le.1 s3
    rw [abs_le]; constructor <;> linarith
  have s5 := mul_le_mul_of_nonneg_left s4 hp0.le
  rw [← abs_of_pos hp0, ← abs_mul, abs_of_pos hp0] at s5
  have t1 := abs_le.1 key
  have t2 := abs_le.1 s5
  rw [abs_le]
  constructor <;> nlinarith [mul_pos hp0 h0]

end LogisticCycles
