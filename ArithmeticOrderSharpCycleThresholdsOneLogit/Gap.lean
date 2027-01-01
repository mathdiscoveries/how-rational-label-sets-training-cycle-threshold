/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Asymp
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Transfer

/-!
# The size of the gaps

Section 12: the expansion of the gap between two thresholds with the same denominator, its uniform limits, and the
two sides of the simplest separating fraction `1 / 3`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

variable {a a' N r r' p M : ℕ} {h u : ℝ}

/-- The leading coefficient `A (2 B K + L)`. -/
def leadCoef (a a' N p M : ℕ) (h : ℝ) : ℝ :=
  factorA N h * (2 * factorB N h * coefK a a' N p M + coefL a a' N M)

/-- The sizes of `K` and `L`. -/
theorem IsPair.coef_le (P : IsPair a a' r r' N p M) :
    0 ≤ (coefK a a' N p M : ℝ) ∧ (coefK a a' N p M : ℝ) ≤ (cutoff a a' N M : ℝ) - 1 ∧
      |(coefL a a' N M : ℝ)| ≤ 1 := by
  obtain ⟨X, X', hM, hp, h2p, hJ1, hne, hJN, hJM⟩ := P.facts
  have h1 : 0 ≤ coefK a a' N p M ∧ coefK a a' N p M ≤ (cutoff a a' N M : ℤ) - 1 := by
    unfold coefK; split_ifs <;> omega
  have h2 : |coefL a a' N M| ≤ 1 := by unfold coefL; split_ifs <;> norm_num
  exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2, by exact_mod_cast h2⟩

theorem IsPair.abs_leadCoef_le (P : IsPair a a' r r' N p M) (G : Big N h) :
    |leadCoef a a' N p M h| ≤ 6 / 5 * ((cutoff a a' N M : ℝ) + 1) := by
  obtain ⟨k1, k2, l1⟩ := P.coef_le
  obtain ⟨b1, b2, b3, b4⟩ := G.factors
  have l1 := abs_le.1 l1
  unfold leadCoef
  rw [abs_mul, abs_of_pos (by linarith)]
  have h1 : 0 ≤ factorB N h * coefK a a' N p M := mul_nonneg (by linarith) k1
  have h2 : factorB N h * coefK a a' N p M ≤ 2147 / 1000 * ((cutoff a a' N M : ℝ) - 1) := by gcongr
  have h3 : |2 * factorB N h * coefK a a' N p M + coefL a a' N M| ≤
      4294 / 1000 * ((cutoff a a' N M : ℝ) - 1) + 1 := by
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ 271 / 1000 * (4294 / 1000 * ((cutoff a a' N M : ℝ) - 1) + 1) := by gcongr
    _ ≤ _ := by linarith

/-- The leading coefficient changes slowly with the step size. -/
theorem IsPair.leadCoef_sub (P : IsPair a a' r r' N p M) (G : Big N h) {h' : ℝ} (G' : Big N h') :
    |leadCoef a a' N p M h' - leadCoef a a' N p M h| ≤ 13 / 2 * ((cutoff a a' N M : ℝ) + 1) * |h' - h| := by
  obtain ⟨k1, k2, l1⟩ := P.coef_le
  obtain ⟨b1, b2, b3, b4⟩ := G.factors
  obtain ⟨b1', b2', b3', b4'⟩ := G'.factors
  obtain ⟨d1, d2⟩ := factors_sub G.three G'.six G.six
  have l1 := abs_le.1 l1
  have hg := abs_nonneg (h' - h)
  have e : leadCoef a a' N p M h' - leadCoef a a' N p M h =
      (factorA N h' - factorA N h) * (2 * factorB N h' * coefK a a' N p M + coefL a a' N M) +
        2 * factorA N h * coefK a a' N p M * (factorB N h' - factorB N h) := by unfold leadCoef; ring
  have h2 : factorB N h' * coefK a a' N p M ≤ 2147 / 1000 * ((cutoff a a' N M : ℝ) - 1) := by gcongr
  have h1 : 0 ≤ factorB N h' * coefK a a' N p M := mul_nonneg (by linarith) k1
  have h3 : |2 * factorB N h' * coefK a a' N p M + coefL a a' N M| ≤
      4294 / 1000 * ((cutoff a a' N M : ℝ) - 1) + 1 := by
    rw [abs_le]; constructor <;> linarith
  have h4 : |2 * factorA N h * coefK a a' N p M| ≤ 542 / 1000 * ((cutoff a a' N M : ℝ) - 1) := by
    rw [abs_of_nonneg (by have : 0 < factorA N h := by linarith
                          positivity)]
    calc _ ≤ 2 * (271 / 1000) * ((cutoff a a' N M : ℝ) - 1) := by gcongr
      _ = _ := by ring
  have hJ : (0 : ℝ) ≤ (cutoff a a' N M : ℝ) - 1 := by linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ |h' - h| * (4294 / 1000 * ((cutoff a a' N M : ℝ) - 1) + 1) +
        542 / 1000 * ((cutoff a a' N M : ℝ) - 1) * (2 * |h' - h|) := by gcongr
    _ ≤ _ := by nlinarith

/-- The first bound for the gap in Section 12. -/
theorem gap_crude {W g e J Y D D' : ℝ} (hW : 61 / 100 < W) (hes : e < 1 / 5900)
    (hD : D ≤ 13 / 10 * (J + 1) * Y) (hD' : -(13 / 10 * (J + 1) * Y) ≤ D')
    (up : 2 * W * g ≤ D + 510 * e * |g|) (lo : D' - 510 * e * |g| ≤ 2 * W * g) :
    |g| ≤ 6 / 5 * (J + 1) * Y := by
  have h1 : 510 * e * |g| ≤ 510 / 5900 * |g| := by have := abs_nonneg g; gcongr; linarith
  rcases le_total 0 g with h | h
  · rw [abs_of_nonneg h] at *; nlinarith
  · rw [abs_of_nonpos h] at *; nlinarith

/-- The powers of `e^(-h)` and `e^(-h')` agree to the leading order. -/
theorem pow_exp_near {h h' e : ℝ} {J : ℕ} (hg : (J : ℝ) * |h' - h| ≤ 12 / 5 * e) (he : 0 < e) (hes : e < 1 / 5900) :
    |Real.exp (-h') ^ J - Real.exp (-h) ^ J| ≤ 24 / 5 * e * Real.exp (-h) ^ J := by
  have h1 : Real.exp (-h') ^ J = Real.exp (-h) ^ J * Real.exp (-(J * (h' - h))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h2 : |-(J * (h' - h))| = J * |h' - h| := by rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h3 := Real.abs_exp_sub_one_le (x := -(J * (h' - h))) (by rw [h2]; linarith)
  rw [h2] at h3
  have hp : 0 < Real.exp (-h) ^ J := by positivity
  have e1 : Real.exp (-h) ^ J * Real.exp (-(J * (h' - h))) - Real.exp (-h) ^ J =
      Real.exp (-h) ^ J * (Real.exp (-(J * (h' - h))) - 1) := by ring
  rw [h1, e1, abs_mul, abs_of_pos hp]
  calc _ ≤ Real.exp (-h) ^ J * (2 * (12 / 5 * e)) := by gcongr; linarith
    _ = _ := by ring

/-- The collection of the error terms in Section 12. -/
theorem gap_sum {W g e x x' y y' J X X' D D' : ℝ} (he : 0 < e) (hes : e < 1 / 5900) (hJ : 1 ≤ J)
    (hx : 0 < x) (hx' : 0 < x') (hxe' : x' ≤ e) (hex : e ≤ 101 / 100 * x) (hxe : x ≤ e)
    (hy : 0 < y) (hy' : 0 < y') (hyy : |y' - y| ≤ 24 / 5 * e * y) (hg : |g| ≤ 5 / 4 * (J + 1) * y)
    (hgJ : (J + 1) * |g| ≤ 24 / 5 * e) (hX : |X| ≤ 6 / 5 * (J + 1)) (hXX : |X' - X| ≤ 13 / 2 * (J + 1) * |g|)
    (hD : |D - y * X| ≤ 370 * (J + 1) * (y * x)) (hD' : |D' - y' * X'| ≤ 370 * (J + 1) * (y' * x'))
    (up : 2 * W * g ≤ D + 510 * e * |g|) (lo : D' - 510 * e * |g| ≤ 2 * W * g) :
    |2 * W * g - y * X| ≤ 1100 * (J + 1) * (y * x) := by
  have hye : 0 < y * e := mul_pos hy he
  have hy2 := abs_le.1 hyy
  have hy3 : y' ≤ 1001 / 1000 * y := by nlinarith
  have a1 : 510 * e * |g| ≤ 638 * (J + 1) * (y * e) := by
    have h1 : 510 * e * |g| ≤ 510 * e * (5 / 4 * (J + 1) * y) := by gcongr
    have h2 : 0 < (J + 1) * (y * e) := by positivity
    linarith
  have a2 : |y' * X' - y * X| ≤ 22 * (J + 1) * (y * e) := by
    have e1 : y' * X' - y * X = y' * (X' - X) + (y' - y) * X := by ring
    have h1 : |y' * (X' - X)| ≤ 1001 / 1000 * y * (13 / 2 * (24 / 5 * e)) := by
      rw [abs_mul, abs_of_pos hy']
      refine mul_le_mul hy3 (hXX.trans ?_) (abs_nonneg _) (by positivity)
      linarith
    have h2 : |(y' - y) * X| ≤ 24 / 5 * e * y * (6 / 5 * (J + 1)) := by
      rw [abs_mul]; gcongr
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have h3 : 1 * (y * e) ≤ J * (y * e) := by gcongr
    nlinarith
  have a3 : 370 * (J + 1) * (y' * x') ≤ 371 * (J + 1) * (y * e) := by
    have h1 : y' * x' ≤ 1001 / 1000 * y * e := by gcongr
    have h2 : 370 * (J + 1) * (y' * x') ≤ 370 * (J + 1) * (1001 / 1000 * y * e) := by gcongr
    have h3 : 0 < (J + 1) * (y * e) := by positivity
    nlinarith
  have a4 : 370 * (J + 1) * (y * x) ≤ 370 * (J + 1) * (y * e) := by gcongr
  have a5 : 1031 * (J + 1) * (y * e) ≤ 1100 * (J + 1) * (y * x) := by
    have h1 : 1031 * (J + 1) * (y * e) ≤ 1031 * (J + 1) * (y * (101 / 100 * x)) := by gcongr
    have h3 : 0 < (J + 1) * (y * x) := by positivity
    nlinarith
  have b1 := abs_le.1 hD
  have b2 := abs_le.1 hD'
  have b3 := abs_le.1 a2
  rw [abs_le]; constructor <;> linarith

/-- The two inequalities behind (13). -/
theorem IsPair.gap_bounds (P : IsPair a a' r r' N p M) (hN : 7 ≤ N) {h' u' e : ℝ} (hF : FoldAt a N r h u)
    (hF' : FoldAt a' N r' h' u') (he1 : Real.exp (-h) ≤ e) (he2 : Real.exp (-h') ≤ e) (hes : e < 1 / 5900) :
    2 * factorW N h * (h' - h) ≤ (Ret a N r h u - Ret a' N r' h u) + 510 * e * |h' - h| ∧
      (Ret a N r h' u' - Ret a' N r' h' u') - 510 * e * |h' - h| ≤ 2 * factorW N h * (h' - h) := by
  obtain ⟨X, X', -⟩ := P.facts
  have G := hF.big X hN
  have G' := hF'.big X' hN
  obtain ⟨o1, o2, o3⟩ := hF.offset_other X X' G
  obtain ⟨o1', o2', o3'⟩ := hF'.offset_other X' X G'
  have he0 : 0 < e := (Real.exp_pos (-h)).trans_le he1
  have hg : |h' - h| ≤ 15 * e := by
    have b1 := abs_le.1 G.bd
    have b2 := abs_le.1 G'.bd
    rcases le_total h h' with hh | hh
    · have := (band_sub_ge G.three G.six hh).1
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := (band_sub_ge G.three G'.six hh).1
      rw [abs_of_nonpos (by linarith)]; linarith
  have q1 := ret_param_near X' G G' he1 he2 hg (o1.trans (by linarith)) (o3.trans (by linarith)) (by linarith)
  have q2 := ret_param_near X G' G he2 he1 (by rwa [abs_sub_comm]) (o1'.trans (by linarith))
    (o3'.trans (by linarith)) (by linarith)
  have hpos : 0 ≤ e * |h' - h| := mul_nonneg he0.le (abs_nonneg _)
  constructor
  · have c1 := hF'.le u q1.2
    have c2 := hF.fix
    have c3 := (abs_le.1 q1.1).1
    linarith
  · have c1 := hF.le u' q2.2
    have c2 := hF'.fix
    have c3 := (abs_le.1 q2.1).1
    rw [abs_sub_comm h h'] at c3
    have c4 : |(factorW N h' - factorW N h) * (h' - h)| ≤ 1 / 4 * (15 * e) * |h' - h| := by
      rw [abs_mul]
      have := (factorW_sub G.three G'.six G.six).trans (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 1 / 4))
      gcongr
    have c4 := (abs_le.1 c4).2
    have c5 : 2 * factorW N h' * (h - h') = -2 * ((factorW N h' - factorW N h) * (h' - h)) -
        2 * factorW N h * (h' - h) := by ring
    rw [c5] at c3
    linarith

/-- The numbers of Section 12: from the two displacements to the gap. -/
theorem gap_numbers {J : ℕ} {h h' e W X X' D D' : ℝ} (hJ1 : 1 ≤ J)
    (he : e = max (Real.exp (-h)) (Real.exp (-h'))) (hes : e < 1 / 5900) (w1 : 61 / 100 < W)
    (hx1 : |X| ≤ 6 / 5 * ((J : ℝ) + 1)) (hx2 : |X'| ≤ 6 / 5 * ((J : ℝ) + 1))
    (hxx : |X' - X| ≤ 13 / 2 * ((J : ℝ) + 1) * |h' - h|)
    (hD : |D - Real.exp (-h) ^ J * X| ≤ 370 * ((J : ℝ) + 1) * (Real.exp (-h) ^ J * Real.exp (-h)))
    (hD' : |D' - Real.exp (-h') ^ J * X'| ≤ 370 * ((J : ℝ) + 1) * (Real.exp (-h') ^ J * Real.exp (-h')))
    (up : 2 * W * (h' - h) ≤ D + 510 * e * |h' - h|) (lo : D' - 510 * e * |h' - h| ≤ 2 * W * (h' - h)) :
    |2 * W * (h' - h) - Real.exp (-h) ^ J * X| ≤
      1100 * ((J : ℝ) + 1) * (Real.exp (-h) ^ J * Real.exp (-h)) := by
  have h0 := Real.exp_pos (-h)
  have h0' := Real.exp_pos (-h')
  have he1 : Real.exp (-h) ≤ e := he ▸ le_max_left _ _
  have he2 : Real.exp (-h') ≤ e := he ▸ le_max_right _ _
  have he0 : 0 < e := h0.trans_le he1
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hy : 0 < Real.exp (-h) ^ J := by positivity
  have hy' : 0 < Real.exp (-h') ^ J := by positivity
  have hY : 0 < e ^ J := by positivity
  have hyY : Real.exp (-h) ^ J ≤ e ^ J := by gcongr
  have hyY' : Real.exp (-h') ^ J ≤ e ^ J := by gcongr
  have hcr : ∀ {y x X D : ℝ}, 0 < y → y ≤ e ^ J → 0 < x → x ≤ e → |X| ≤ 6 / 5 * ((J : ℝ) + 1) →
      |D - y * X| ≤ 370 * ((J : ℝ) + 1) * (y * x) → |D| ≤ 13 / 10 * ((J : ℝ) + 1) * e ^ J := by
    intro y x X D c1 c2 c3 c4 c5 c6
    have d1 : |y * X| ≤ e ^ J * (6 / 5 * ((J : ℝ) + 1)) := by
      rw [abs_mul, abs_of_pos c1]; gcongr
    have d2 : 370 * ((J : ℝ) + 1) * (y * x) ≤ 370 * ((J : ℝ) + 1) * (e ^ J * (1 / 5900)) := by
      have : x ≤ 1 / 5900 := by linarith
      gcongr
    have d1 := abs_le.1 d1
    have d3 := abs_le.1 (c6.trans d2)
    have d4 : 0 < ((J : ℝ) + 1) * e ^ J := by positivity
    rw [abs_le]; constructor <;> linarith
  have crude := gap_crude w1 hes (abs_le.1 (hcr hy hyY h0 he1 hx1 hD)).2
    (abs_le.1 (hcr hy' hyY' h0' he2 hx2 hD')).1 up lo
  have small := mul_pow_small he0 (by linarith) hJ1
  have hJg : (J : ℝ) * |h' - h| ≤ 12 / 5 * e := by
    calc _ ≤ (J : ℝ) * (6 / 5 * (J + 1) * e ^ J) := by gcongr
      _ = 6 / 5 * (J * (J + 1) * e ^ J) := by ring
      _ ≤ 6 / 5 * (2 * e) := by gcongr
      _ = _ := by ring
  have hyy := pow_exp_near hJg he0 hes
  have hgn := abs_nonneg (h' - h)
  have hgg : |h' - h| ≤ J * |h' - h| := le_mul_of_one_le_left hgn hJ1'
  have h1g : ((1 : ℕ) : ℝ) * |h' - h| ≤ 12 / 5 * e := by rw [Nat.cast_one, one_mul]; exact hgg.trans hJg
  have hxx1 := abs_le.1 (pow_exp_near h1g he0 hes)
  rw [pow_one, pow_one] at hxx1
  have hbig : ∀ {y y' : ℝ}, 0 < y → y' - y ≤ 24 / 5 * e * y → y' ≤ 1001 / 1000 * y := by
    intro y y' c1 c2
    have : 24 / 5 * e * y ≤ 24 / 5 * (1 / 5900) * y := by gcongr
    linarith
  have hex : e ≤ 101 / 100 * Real.exp (-h) := by
    rw [he]; exact max_le (by linarith) ((hbig h0 hxx1.2).trans (by linarith))
  have heY : e ^ J ≤ 1001 / 1000 * Real.exp (-h) ^ J := by
    have h2 := hbig hy (abs_le.1 hyy).2
    rcases max_choice (Real.exp (-h)) (Real.exp (-h')) with h3 | h3 <;> rw [he, h3]
    · linarith
    · exact h2
  refine gap_sum he0 hes hJ1' h0 h0' he2 hex he1 hy hy' hyy ?_ ?_ hx1 hxx hD hD' up lo
  · have h5 : 0 < ((J : ℝ) + 1) * Real.exp (-h) ^ J := by positivity
    calc _ ≤ 6 / 5 * ((J : ℝ) + 1) * e ^ J := crude
      _ ≤ 6 / 5 * ((J : ℝ) + 1) * (1001 / 1000 * Real.exp (-h) ^ J) := by gcongr
      _ ≤ _ := by linarith
  · linarith

/-- Section 12: the gap to the leading order, in terms of the scaled step sizes. -/
theorem IsPair.gap_core (P : IsPair a a' r r' N p M) (hN : 7 ≤ N) {h' u' : ℝ} (hF : FoldAt a N r h u)
    (hF' : FoldAt a' N r' h' u') :
    |2 * factorW N h * (h' - h) - Real.exp (-h) ^ cutoff a a' N M * leadCoef a a' N p M h| ≤
      1100 * ((cutoff a a' N M : ℝ) + 1) * (Real.exp (-h) ^ cutoff a a' N M * Real.exp (-h)) := by
  obtain ⟨X, X', -, -, -, hJ1, -, hJN, -⟩ := P.facts
  have G := hF.big X hN
  have G' := hF'.big X' hN
  obtain ⟨o1, o2, o3⟩ := hF.offset_other X X' G
  obtain ⟨o1', o2', o3'⟩ := hF'.offset_other X' X G'
  have hes : max (Real.exp (-h)) (Real.exp (-h')) < 1 / 5900 := max_lt G.eps G'.eps
  obtain ⟨up, lo⟩ := P.gap_bounds hN hF hF' (le_max_left _ (Real.exp (-h'))) (le_max_right _ _) hes
  have hJ1' : (1 : ℝ) ≤ cutoff a a' N M := by exact_mod_cast hJ1
  have hc : ∀ x : ℝ, (365 + 185 * ((cutoff a a' N M : ℝ) + 1)) * Real.exp (-x) ^ (cutoff a a' N M + 1) ≤
      370 * ((cutoff a a' N M : ℝ) + 1) * (Real.exp (-x) ^ cutoff a a' N M * Real.exp (-x)) := by
    intro x
    rw [pow_succ]
    have : 0 < Real.exp (-x) ^ cutoff a a' N M * Real.exp (-x) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) this.le
  exact gap_numbers hJ1 rfl hes (factorW_bounds G.three G.six).1 (P.abs_leadCoef_le G) (P.abs_leadCoef_le G')
    (P.leadCoef_sub G G') ((G.displacement P o1 o2 o3).trans (hc h)) ((G'.displacement P o1' o3' o2').trans (hc h'))
    up lo

/-- The gap expansion with an explicit constant, for every `N ≥ 7`. -/
theorem IsPair.gap_expansion_seven (P : IsPair a a' r r' N p M) (hN : 7 ≤ N) (hh : h = threshold a N / N) :
    |2 * factorW N h * Real.exp (cutoff a a' N M * h) / N * (threshold a' N - threshold a N)
          - factorA N h * (2 * factorB N h * coefK a a' N p M + coefL a a' N M)|
        ≤ 1100 * (cutoff a a' N M + 1) * Real.exp (-h) := by
  obtain ⟨X, X', -⟩ := P.facts
  obtain ⟨x, u, hF⟩ := exists_fold X
  obtain ⟨x', u', hF'⟩ := exists_fold X'
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  obtain rfl : h = x := by rw [hh]; exact (hF.h_eq X).symm
  have key := P.gap_core hN hF hF'
  rw [hF.threshold_eq X, hF'.threshold_eq X']
  have hE : 0 < Real.exp (cutoff a a' N M * h) := Real.exp_pos _
  have h1 : Real.exp (cutoff a a' N M * h) * Real.exp (-h) ^ cutoff a a' N M = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left key hE.le
  rw [← abs_of_pos hE, ← abs_mul, abs_of_pos hE] at h2
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · congr 1
    have h3 : 2 * factorW N h * Real.exp (cutoff a a' N M * h) / N * (N * x' - N * h) =
        2 * factorW N h * Real.exp (cutoff a a' N M * h) * (x' - h) := by field_simp
    rw [h3]
    unfold leadCoef
    linear_combination (factorA N h * (2 * factorB N h * coefK a a' N p M + coefL a a' N M)) * h1
  · linear_combination (1100 * ((cutoff a a' N M : ℝ) + 1) * Real.exp (-h)) * h1

/-- The scaled gap of a pair is `A (2 B K + L)` with an error of at most `C (J + 1) e^(-h)`, where
`h = E(a, N) / N`. The constant `C` is the same for all pairs and all large `N`. -/
theorem gap_expansion :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ (a a' r r' N p M : ℕ) (h : ℝ), N₀ ≤ N → IsPair a a' r r' N p M →
      h = threshold a N / N →
      |2 * factorW N h * Real.exp (cutoff a a' N M * h) / N * (threshold a' N - threshold a N)
          - factorA N h * (2 * factorB N h * coefK a a' N p M + coefL a a' N M)|
        ≤ C * (cutoff a a' N M + 1) * Real.exp (-h) :=
  ⟨1100, 7, fun _ _ _ _ _ _ _ _ hN P hh => P.gap_expansion_seven hN hh⟩

/-! ## The uniform limits -/

/-- The seven numbers of a pair, as the index of a uniform limit. -/
structure PairIndex where
  /-- the first numerator -/
  a : ℕ
  /-- the second numerator -/
  a' : ℕ
  /-- the first inverse -/
  r : ℕ
  /-- the second inverse -/
  r' : ℕ
  /-- the denominator -/
  N : ℕ
  /-- the numerator of the simplest fraction -/
  p : ℕ
  /-- the denominator of the simplest fraction -/
  M : ℕ

/-- The limit along all pairs with a growing denominator. -/
def pairs : Filter PairIndex := unif PairIndex.N fun x => IsPair x.a x.a' x.r x.r' x.N x.p x.M

theorem along_pairs : Along pairs PairIndex.N fun x => threshold x.a x.N / x.N :=
  along_threshold unif_top (unif_prop.mono fun _ P => P.1.1)

/-- The scaled gap minus `2 e^(-2) κ` tends to zero along all pairs. -/
theorem tendsto_scaled_gap : Tendsto (fun x : PairIndex =>
    2 * factorW x.N (threshold x.a x.N / x.N) * Real.exp (cutoff x.a x.a' x.N x.M * (threshold x.a x.N / x.N)) /
      x.N * (threshold x.a' x.N - threshold x.a x.N) - 2 * Real.exp (-2) * kappa x.a x.a' x.N x.p x.M)
    pairs (𝓝 0) := by
  have A := along_pairs
  have h1 := ((A.mul_eps.const_mul 1100).add (A.mul_rho.const_mul 10)).add
    (A.rho.const_mul 10)
  rw [mul_zero, mul_zero, add_zero, add_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  have hP : ∀ᶠ x : PairIndex in pairs, IsPair x.a x.a' x.r x.r' x.N x.p x.M := unif_prop
  filter_upwards [hP, A.top.eventually_ge_atTop 7, A.six] with x P hN h6
  have h3 : 3 ≤ x.N := by omega
  have key := abs_le.1 (P.gap_expansion_seven hN rfl)
  obtain ⟨X, X', -, -, -, hJ1, -, hJN, -⟩ := P.facts
  obtain ⟨k1, k2, l1⟩ := P.coef_le
  have hJN' : (2 : ℝ) * (cutoff x.a x.a' x.N x.M + 1) ≤ x.N := by exact_mod_cast hJN
  have hκ : (kappa x.a x.a' x.N x.p x.M : ℝ) = 4 * coefK x.a x.a' x.N x.p x.M + coefL x.a x.a' x.N x.M := by
    unfold kappa; push_cast; ring
  rw [hκ]
  generalize threshold x.a x.N / x.N = h at *
  have hA := factorA_near h3 h6
  have hB := factorB_eq h3 h6
  have hρ := exp_neg_turn_lt (eta_ge h3 h6)
  have hρ0 := Real.exp_pos (-turn (x.N * h))
  have he0 := Real.exp_pos (-h)
  have hc := exp_neg_two_bounds
  generalize Real.exp (-turn (x.N * h)) = ρ at *
  generalize factorA x.N h = α at *
  generalize factorB x.N h = β at *
  generalize (coefK x.a x.a' x.N x.p x.M : ℝ) = K at *
  generalize (coefL x.a x.a' x.N x.M : ℝ) = Λ at *
  generalize (cutoff x.a x.a' x.N x.M : ℝ) = J at *
  generalize Real.exp (-2) = c at *
  have l1' := abs_le.1 l1
  have hc0 : 0 < c := by linarith [hc.1]
  have a1 : |α - 2 * c| ≤ ρ := by
    have : 2 * c * (1 - 2 * ρ ^ 2) = 2 * c - 4 * c * ρ ^ 2 := by ring
    have h5 : 4 * c * ρ ^ 2 ≤ ρ := by
      calc 4 * c * ρ ^ 2 = 4 * c * ρ * ρ := by ring
        _ ≤ 1 * ρ := by gcongr; nlinarith
        _ = ρ := one_mul _
    rw [abs_le]; constructor <;> linarith
  have a1' := abs_le.1 a1
  have a2 : |2 * α * β - 8 * c| ≤ 10 * ρ := by
    have e : 2 * α * β - 8 * c = 4 * (α - 2 * c) + 4 * α * (2 * ρ + ρ ^ 2) := by rw [hB]; ring
    have h5 : 0 < α := by nlinarith
    have h6 : 4 * α * (2 * ρ + ρ ^ 2) ≤ 6 * ρ := by
      have : 2 * ρ + ρ ^ 2 ≤ 43 / 20 * ρ := by nlinarith
      have hA1 := hA.1
      calc _ ≤ 4 * (2 * c) * (43 / 20 * ρ) := by gcongr
        _ ≤ 4 * (2 * (13535 / 100000)) * (43 / 20 * ρ) := by gcongr; exact hc.2.le
        _ ≤ _ := by linarith
    have h7 : 0 ≤ 4 * α * (2 * ρ + ρ ^ 2) := by positivity
    rw [e, abs_le]; constructor <;> linarith
  have a3 : |K * (2 * α * β - 8 * c)| ≤ x.N * (10 * ρ) := by
    rw [abs_mul, abs_of_nonneg k1]
    exact mul_le_mul (by linarith) a2 (abs_nonneg _) (Nat.cast_nonneg _)
  have a4 : |Λ * (α - 2 * c)| ≤ 1 * ρ := by rw [abs_mul]; gcongr
  have a5 : 1100 * (J + 1) * Real.exp (-h) ≤ 1100 * (x.N * Real.exp (-h)) := by
    rw [mul_assoc]; gcongr; linarith
  have a3 := abs_le.1 a3
  have a4 := abs_le.1 a4
  have e : α * (2 * β * K + Λ) = K * (2 * α * β - 8 * c) + Λ * (α - 2 * c) + 2 * c * (4 * K + Λ) := by ring
  rw [e] at key
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The same scaled gap differs from `2 e^(-2) κ` by an error that tends to zero, uniformly over all pairs. -/
theorem gap_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (a a' r r' N p M : ℕ) (h : ℝ), N₀ ≤ N → IsPair a a' r r' N p M →
      h = threshold a N / N →
      |2 * factorW N h * Real.exp (cutoff a a' N M * h) / N * (threshold a' N - threshold a N)
          - 2 * Real.exp (-2) * kappa a a' N p M| < ε := by
  obtain ⟨N₀, h1⟩ := tendsto_unif.1 tendsto_scaled_gap ε hε
  refine ⟨N₀, fun a a' r r' N p M h hN P hh => ?_⟩
  have := h1 ⟨a, a', r, r', N, p, M⟩ hN P
  rw [sub_zero] at this
  rw [hh]; exact this

/-- The quotient of the gap and its leading term tends to one along all pairs. -/
theorem tendsto_gap_ratio : Tendsto (fun x : PairIndex => (threshold x.a' x.N - threshold x.a x.N) /
    (kappa x.a x.a' x.N x.p x.M * Real.exp (-2) * x.N *
      Real.exp (-(cutoff x.a x.a' x.N x.M * (threshold x.a x.N / x.N))))) pairs (𝓝 1) := by
  have A := along_pairs
  have hW := A.factorW.inv₀ one_ne_zero
  rw [inv_one] at hW
  have h1 : Tendsto (fun x : PairIndex =>
      (2 * factorW x.N (threshold x.a x.N / x.N) * Real.exp (cutoff x.a x.a' x.N x.M * (threshold x.a x.N / x.N)) /
      x.N * (threshold x.a' x.N - threshold x.a x.N) - 2 * Real.exp (-2) * kappa x.a x.a' x.N x.p x.M) /
        kappa x.a x.a' x.N x.p x.M) pairs (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_scaled_gap.norm.trans (by rw [norm_zero]))
    have hP : ∀ᶠ x : PairIndex in pairs, IsPair x.a x.a' x.r x.r' x.N x.p x.M := unif_prop
    filter_upwards [hP] with x P
    have h2 := (complete_ordering _ _ _ _ _ _ _ P).1
    have h3 : (1 : ℝ) ≤ |(kappa x.a x.a' x.N x.p x.M : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    rw [norm_div, Real.norm_eq_abs (kappa _ _ _ _ _ : ℝ)]
    exact div_le_self (norm_nonneg _) h3
  have h2 := ((h1.div_const (2 * Real.exp (-2))).add_const 1).mul hW
  rw [zero_div, zero_add, one_mul] at h2
  refine h2.congr' ?_
  have hP : ∀ᶠ x : PairIndex in pairs, IsPair x.a x.a' x.r x.r' x.N x.p x.M := unif_prop
  filter_upwards [hP, A.top.eventually_ge_atTop 3, A.six] with x P hN h6
  have hκ : (kappa x.a x.a' x.N x.p x.M : ℝ) ≠ 0 := by exact_mod_cast (complete_ordering _ _ _ _ _ _ _ P).1
  have hN0 : (x.N : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.N ≠ 0)
  have hW0 : factorW x.N (threshold x.a x.N / x.N) ≠ 0 := by linarith [(factorW_bounds hN h6).1]
  have he := (Real.exp_pos (-2)).ne'
  have hE := (Real.exp_pos (cutoff x.a x.a' x.N x.M * (threshold x.a x.N / x.N))).ne'
  rw [Real.exp_neg (_ * _)]
  generalize factorW x.N (threshold x.a x.N / x.N) = W at *
  generalize Real.exp (cutoff x.a x.a' x.N x.M * (threshold x.a x.N / x.N)) = E at *
  field_simp
  ring

/-- The quotient of the gap and `κ e^(-2) N e^(-J h)` tends to `1`, uniformly over all pairs. -/
theorem gap_ratio (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (a a' r r' N p M : ℕ) (h : ℝ), N₀ ≤ N → IsPair a a' r r' N p M →
      h = threshold a N / N →
      |(threshold a' N - threshold a N) /
          (kappa a a' N p M * Real.exp (-2) * N * Real.exp (-(cutoff a a' N M * h))) - 1| < ε := by
  obtain ⟨N₀, h1⟩ := tendsto_unif.1 tendsto_gap_ratio ε hε
  refine ⟨N₀, fun a a' r r' N p M h hN P hh => ?_⟩
  rw [hh]; exact h1 ⟨a, a', r, r', N, p, M⟩ hN P

/-- The gaps with `J = 2`, times `N³ (log N)⁴`. -/
theorem gap_two (k : ℤ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ a a' r r' N p M : ℕ, N₀ ≤ N → IsPair a a' r r' N p M → cutoff a a' N M = 2 →
      kappa a a' N p M = k →
      |N ^ 3 * Real.log N ^ 4 * (threshold a' N - threshold a N) - k * Real.exp (-6)| < τ := by
  have h1 := (tendsto_gap_ratio.mul (along_pairs.eps_log.pow 2)).mul_const (k * Real.exp (-2))
  rw [one_mul, ← Real.exp_nat_mul, show Real.exp ((2 : ℕ) * -2) * (k * Real.exp (-2)) = k * Real.exp (-6) by
    rw [mul_left_comm, ← Real.exp_add]; norm_num] at h1
  obtain ⟨N₀, h2⟩ := tendsto_unif.1 h1 τ hτ
  refine ⟨N₀, fun a a' r r' N p M hN P hJ hκ => ?_⟩
  have h3 := h2 ⟨a, a', r, r', N, p, M⟩ hN P
  simp only at h3
  rw [hJ, hκ] at h3
  have hk : (k : ℝ) ≠ 0 := by rw [← hκ]; exact_mod_cast (complete_ordering _ _ _ _ _ _ _ P).1
  have hN0 : (N : ℝ) ≠ 0 := by
    have := P.1.2.2.2
    exact_mod_cast (by omega : N ≠ 0)
  have h4 : Real.exp (-(((2 : ℕ) : ℝ) * (threshold a N / N))) = Real.exp (-(threshold a N / N)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h4] at h3
  convert h3 using 3
  have e1 := (Real.exp_pos (-(threshold a N / N))).ne'
  have e2 := (Real.exp_pos (-2)).ne'
  generalize Real.exp (-(threshold a N / N)) = x at *
  field_simp

/-! ## The two sides of `1 / 3` -/

/-- A pair separated by `1 / 3`. -/
theorem simplest_third (h1 : IsRep a N r) (h2 : IsRep a' N r') (h3 : 3 * r < N) (h4 : N < 3 * r') :
    IsPair a a' r r' N 1 3 := by
  refine ⟨h1, h2, by omega, by norm_num, by norm_num, by omega, by omega, fun p' M' hM h5 h6 => ?_⟩
  by_contra hlt
  have hr := h2.2.2.2
  have h7 : M' = 1 ∨ M' = 2 := by omega
  have h8 : p' = 0 := by
    by_contra h0
    have : 1 * N ≤ p' * N := Nat.mul_le_mul_right N (by omega)
    rcases h7 with rfl | rfl <;> omega
  rw [h8] at h5; omega

/-- Two representatives on the two sides of `1 / 3` with `m ≥ 3` have `J = 2` and `κ = 4`. -/
theorem kappa_sides (h1 : 3 ≤ low a N) (h2 : 3 ≤ low a' N) :
    cutoff a a' N 3 = 2 ∧ kappa a a' N 1 3 = 4 := by
  have hJ : cutoff a a' N 3 = 2 := by unfold cutoff; omega
  refine ⟨hJ, ?_⟩
  unfold kappa coefK coefL
  rw [hJ, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num

/-- A positive `κ` puts the first threshold below the second one. -/
theorem IsPair.lt_of_kappa (P : IsPair a a' r r' N p M) (h : 0 < kappa a a' N p M) :
    threshold a N < threshold a' N := by
  have h1 := (complete_ordering _ _ _ _ _ _ _ P).2.1
  rw [sign_pos h, sign_eq_one_iff] at h1
  linarith

/-- A negative `κ` puts the first threshold above the second one. -/
theorem IsPair.gt_of_kappa (P : IsPair a a' r r' N p M) (h : kappa a a' N p M < 0) :
    threshold a' N < threshold a N := by
  have h1 := (complete_ordering _ _ _ _ _ _ _ P).2.1
  rw [sign_neg h, sign_eq_neg_one_iff] at h1
  linarith

/-- The example at the end of Section 12: `κ` is not bounded. For `N = 6 k + 1` the numerators `3 k + 1` and
`4 k + 1` have the inverses `2` and `3`, and `κ = 8 k - 5`. -/
theorem large_kappa (k : ℕ) (hk : 2 ≤ k) : IsPair (3 * k + 1) (4 * k + 1) 2 3 (6 * k + 1) 1 (2 * k + 1) ∧
    kappa (3 * k + 1) (4 * k + 1) (6 * k + 1) 1 (2 * k + 1) = 8 * k - 5 := by
  have cop : ∀ a r N q : ℕ, a * r = 1 + N * q → Nat.Coprime a N ∧ a * r ≡ 1 [MOD N] := by
    intro a r N q h
    have h3 : a.gcd N ∣ N * q + 1 := by rw [add_comm, ← h]; exact (Nat.gcd_dvd_left a N).mul_right r
    refine ⟨Nat.dvd_one.1 ((Nat.dvd_add_right ((Nat.gcd_dvd_right a N).mul_right q)).1 h3), ?_⟩
    rw [h]; exact Nat.add_mul_mod_self_left 1 _ q
  obtain ⟨c1, c2⟩ := cop (3 * k + 1) 2 (6 * k + 1) 1 (by ring)
  obtain ⟨c3, c4⟩ := cop (4 * k + 1) 3 (6 * k + 1) 2 (by ring)
  refine ⟨⟨⟨⟨by omega, by omega, by omega, c1⟩, c2, by norm_num, by omega⟩,
    ⟨⟨by omega, by omega, by omega, c3⟩, c4, by norm_num, by omega⟩, by norm_num,
    by omega, Nat.coprime_one_left _, by omega, by omega, fun p' M' h0 h1 h2 => ?_⟩, ?_⟩
  · by_contra h
    rcases Nat.eq_zero_or_pos p' with rfl | hp
    · omega
    · have : 1 * (6 * k + 1) ≤ p' * (6 * k + 1) := Nat.mul_le_mul_right _ hp
      omega
  · have hJ : cutoff (3 * k + 1) (4 * k + 1) (6 * k + 1) (2 * k + 1) = 2 * k := by unfold cutoff low; omega
    unfold kappa coefK coefL low
    rw [hJ, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    push_cast; ring

/-- Every threshold of the lower side is below every threshold of the upper side with the same denominator. The
gap, times `N³ (log N)⁴`, tends to `4 e^(-6)`, uniformly. -/
theorem lower_and_upper_side :
    (∀ a a' N : ℕ, IsLower a N → IsUpper a' N → threshold a N < threshold a' N) ∧
    ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℕ, ∀ a a' N : ℕ, N₀ ≤ N → IsLower a N → IsUpper a' N →
      |N ^ 3 * Real.log N ^ 4 * (threshold a' N - threshold a N) - 4 * Real.exp (-6)| < τ := by
  constructor
  · rintro a a' N ⟨h1, r, h2, h3⟩ ⟨h1', r', h2', h3'⟩
    exact (simplest_third h2 h2' h3 h3').lt_of_kappa (by rw [(kappa_sides h1 h1').2]; norm_num)
  · intro τ hτ
    obtain ⟨N₀, h⟩ := gap_two 4 τ hτ
    refine ⟨N₀, ?_⟩
    rintro a a' N hN ⟨h1, r, h2, h3⟩ ⟨h1', r', h2', h3'⟩
    have := h a a' r r' N 1 3 hN (simplest_third h2 h2' h3 h3') (kappa_sides h1 h1').1 (kappa_sides h1 h1').2
    exact_mod_cast this

/-- For odd `N ≥ 5` the class of the numerator `2` has the representative `N - 2`. -/
theorem isRep_two (hN : 5 ≤ N) (hodd : Odd N) : IsRep (N - 2) N ((N - 1) / 2) ∧ low (N - 2) N = 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have e1 : (2 * k + 1 - 1) / 2 = k := by omega
  have e2 : 2 * k + 1 - 2 = 2 * k - 1 := by omega
  rw [e1, e2]
  refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, ?_, by omega, by omega⟩, by unfold low; omega⟩
  · have h1 : Nat.gcd (2 * k - 1) (2 * k + 1) ∣ 2 := by
      have h2 := Nat.dvd_sub (Nat.gcd_dvd_right (2 * k - 1) (2 * k + 1)) (Nat.gcd_dvd_left (2 * k - 1) (2 * k + 1))
      rwa [show 2 * k + 1 - (2 * k - 1) = 2 by omega] at h2
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
    · exact h
    · have h3 := Nat.gcd_dvd_right (2 * k - 1) (2 * k + 1)
      rw [h] at h3; omega
  · refine (Nat.modEq_iff_dvd' (by nlinarith [show 1 ≤ 2 * k - 1 by omega, show 1 ≤ k by omega])).2 ?_ |>.symm
    refine ⟨k - 1, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have h2 : j + 1 - 1 = j := by omega
    rw [h1, h2]
    have : (2 * j + 1) * (j + 1) = (2 * (j + 1) + 1) * j + 1 := by ring
    omega

/-- A representative of the lower side against the class of the numerator `2`. -/
theorem lower_pair (hN : 5 ≤ N) (hodd : Odd N) (h1 : 3 ≤ low a N) (h2 : IsRep a N r) (h3 : 3 * r < N) :
    IsPair a (N - 2) r ((N - 1) / 2) N 1 3 ∧ cutoff a (N - 2) N 3 = 2 ∧ kappa a (N - 2) N 1 3 = 3 := by
  obtain ⟨h4, h5⟩ := isRep_two hN hodd
  have hodd' : N % 2 = 1 := Nat.odd_iff.1 hodd
  have hJ : cutoff a (N - 2) N 3 = 2 := by unfold cutoff; omega
  refine ⟨simplest_third h2 h4 h3 (by omega), hJ, ?_⟩
  unfold kappa coefK coefL
  rw [hJ, h5, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]; norm_num

/-- A representative of the upper side against the class of the numerator `2`. -/
theorem upper_pair (hN : 5 ≤ N) (hodd : Odd N) (h1 : 3 ≤ low a N) (h2 : IsRep a N r) (h3 : N < 3 * r) :
    ∃ p M, IsPair a (N - 2) r ((N - 1) / 2) N p M ∧ cutoff a (N - 2) N M = 2 ∧ kappa a (N - 2) N p M = -1 := by
  obtain ⟨h4, h5⟩ := isRep_two hN hodd
  have hr := h2.2.2.2
  have hrr : r < (N - 1) / 2 := by
    refine lt_of_le_of_ne (by omega) fun h => ?_
    subst h
    have := isRep_inj h2 h4
    rw [this, h5] at h1; omega
  obtain ⟨p, M, P⟩ := exists_pair h2 h4 hrr
  obtain ⟨-, -, hM, hp, h2p, -⟩ := P.facts
  have hM4 : 4 ≤ M := by
    by_contra hlt
    have hM3 : M = 3 := by omega
    have hp1 : p = 1 := by omega
    have := P.2.2.2.2.2.1
    rw [hM3, hp1] at this; omega
  have hJ : cutoff a (N - 2) N M = 2 := by unfold cutoff; omega
  refine ⟨p, M, P, hJ, ?_⟩
  unfold kappa coefK coefL
  rw [hJ, h5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; norm_num

/-- For odd `N ≥ 5` the numerators `2` and `N - 2` have the same threshold. It is above every threshold of the
lower side and below every threshold of the upper side. The two gaps, times `N³ (log N)⁴`, tend to `3 e^(-6)` and
`e^(-6)`, uniformly. -/
theorem numerator_two :
    (∀ N : ℕ, 5 ≤ N → Odd N →
      threshold (N - 2) N = threshold 2 N ∧
      (∀ a : ℕ, IsLower a N → threshold a N < threshold 2 N) ∧
      (∀ a' : ℕ, IsUpper a' N → threshold 2 N < threshold a' N)) ∧
    ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      (∀ a : ℕ, IsLower a N →
        |N ^ 3 * Real.log N ^ 4 * (threshold 2 N - threshold a N) - 3 * Real.exp (-6)| < τ) ∧
      (∀ a' : ℕ, IsUpper a' N →
        |N ^ 3 * Real.log N ^ 4 * (threshold a' N - threshold 2 N) - Real.exp (-6)| < τ) := by
  have hsame : ∀ N : ℕ, 5 ≤ N → Odd N → threshold (N - 2) N = threshold 2 N := by
    intro N hN hodd
    have h1 := threshold_reflection (N - 2) N (isRep_two hN hodd).1.1
    rwa [show N - (N - 2) = 2 by omega] at h1
  constructor
  · intro N hN hodd
    refine ⟨hsame N hN hodd, ?_, ?_⟩
    · rintro a ⟨h1, r, h2, h3⟩
      obtain ⟨P, -, hκ⟩ := lower_pair hN hodd h1 h2 h3
      rw [← hsame N hN hodd]; exact P.lt_of_kappa (by rw [hκ]; norm_num)
    · rintro a ⟨h1, r, h2, h3⟩
      obtain ⟨p, M, P, -, hκ⟩ := upper_pair hN hodd h1 h2 h3
      rw [← hsame N hN hodd]; exact P.gt_of_kappa (by rw [hκ]; norm_num)
  · intro τ hτ
    obtain ⟨N₁, k1⟩ := gap_two 3 τ hτ
    obtain ⟨N₂, k2⟩ := gap_two (-1) τ hτ
    refine ⟨max (max N₁ N₂) 5, fun N hN hodd => ?_⟩
    have hN5 : 5 ≤ N := by omega
    rw [← hsame N hN5 hodd]
    constructor
    · rintro a ⟨h1, r, h2, h3⟩
      obtain ⟨P, hJ, hκ⟩ := lower_pair hN5 hodd h1 h2 h3
      exact_mod_cast k1 _ _ _ _ _ _ _ (by omega) P hJ hκ
    · rintro a ⟨h1, r, h2, h3⟩
      obtain ⟨p, M, P, hJ, hκ⟩ := upper_pair hN5 hodd h1 h2 h3
      have := k2 _ _ _ _ _ _ _ (by omega) P hJ hκ
      rw [← abs_neg]
      convert this using 2
      push_cast; ring

end LogisticCycles
