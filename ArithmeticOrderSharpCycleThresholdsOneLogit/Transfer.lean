/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Order

/-!
# From displacements to gaps

Section 12: the change of the return map with the step size, at small offsets, and further
estimates for the expansion of the gap in `Gap`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

variable {a a' N r r' p M : ℕ} {h u : ℝ}

/-- `W` changes slowly with the step size. -/
theorem factorW_sub (hN : 3 ≤ N) {x y : ℝ} (hx : 6 ≤ x) (hy : 6 ≤ y) :
    |factorW N x - factorW N y| ≤ 1 / 4 * |x - y| := by
  have h1 := (convex_Ici (6 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := factorW N)
    (f' := fun h => -(((tail (N * h) (turn (N * h)) / h - den (N * h) (turn (N * h)) * turnD N h) * h -
      tail (N * h) (turn (N * h)) * 1) / h ^ 2)) (C := 1 / 4)
    (fun h hh => by
      have hh6 : 6 ≤ h := hh
      have h0 : h ≠ 0 := by linarith
      exact (((hasDerivAt_tail_move h0 (hasDerivAt_turn hN hh6)).fun_div (hasDerivAt_id' h) h0).const_sub 1).hasDerivWithinAt)
    (fun h hh => by
      have hh6 : 6 ≤ h := hh
      have h0 : 0 < h := by linarith
      obtain ⟨t1, t2⟩ := turnD_bounds hN hh6
      obtain ⟨d1, d2⟩ := tail_turn_bounds hN hh6
      rw [den_turn (by linarith [eta_ge hN hh6]), Real.norm_eq_abs, abs_neg, mul_one]
      have e : ((tail (N * h) (turn (N * h)) / h - 2 * turnD N h) * h - tail (N * h) (turn (N * h))) / h ^ 2 =
          -(2 * turnD N h / h) := by field_simp; ring
      rw [e, abs_neg, abs_of_pos (by positivity), div_le_iff₀ h0]
      nlinarith)
    (mem_Ici.2 hy) (mem_Ici.2 hx)
  simpa [Real.norm_eq_abs] using h1

/-- The change of a passage with the step size, at a small offset. -/
theorem pass_param_near {s : ℕ} (hT : IsTurn a N s) (hN : 3 ≤ N) {h₁ h₂ e x : ℝ} (h6 : 6 ≤ h₁) (h6' : 6 ≤ h₂)
    (hw : -(1 / 50) ≤ band N h₁) (hw' : -(1 / 50) ≤ band N h₂) (he : Real.exp (-h₁) ≤ e)
    (he' : Real.exp (-h₂) ≤ e) (hg : |h₂ - h₁| ≤ 15 * e) (hx : |x| ≤ 40 * e) (hes : e < 1 / 5000) :
    |Pass a N s h₂ x - Pass a N s h₁ x - factorW N h₁ * (h₂ - h₁)| ≤ 72 * e * |h₂ - h₁| := by
  have hx' := abs_le.1 hx
  have hmin : ∀ z ∈ uIcc h₁ h₂, 6 ≤ z ∧ -(1 / 50) ≤ band N z ∧ Real.exp (-z) ≤ e ∧ |z - h₁| ≤ 15 * e := by
    intro z hz
    have h1 : 6 ≤ z := (le_min h6 h6').trans hz.1
    refine ⟨h1, ?_, ?_, (abs_sub_left_of_mem_uIcc hz).trans hg⟩
    · rcases le_total h₁ h₂ with h | h
      · rw [uIcc_of_le h] at hz
        exact hw.trans ((band_strictMono hN).monotoneOn (mem_Ici.2 h6) (mem_Ici.2 h1) hz.1)
      · rw [uIcc_of_ge h] at hz
        exact hw'.trans ((band_strictMono hN).monotoneOn (mem_Ici.2 h6') (mem_Ici.2 h1) hz.1)
    · rcases le_total h₁ h₂ with h | h
      · rw [uIcc_of_le h] at hz
        exact (Real.exp_le_exp.2 (neg_le_neg hz.1)).trans he
      · rw [uIcc_of_ge h] at hz
        exact (Real.exp_le_exp.2 (neg_le_neg hz.1)).trans he'
  have h1 := (convex_uIcc h₁ h₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Pass a N s z x - factorW N h₁ * z)
    (f' := fun z => deriv (fun z => Pass a N s z x) z - factorW N h₁ * 1) (C := 72 * e)
    (fun z hz => by
      obtain ⟨c1, c2, -, -⟩ := hmin z hz
      obtain ⟨B, hB, -⟩ := hasDerivAt_pass_param (u := x) hT hN c1 c2 (by linarith) (by linarith)
      rw [hB.deriv]
      exact (hB.fun_sub ((hasDerivAt_id' z).const_mul _)).hasDerivWithinAt)
    (fun z hz => by
      obtain ⟨c1, c2, c3, c4⟩ := hmin z hz
      obtain ⟨B, hB, hb⟩ := hasDerivAt_pass_param (u := x) hT hN c1 c2 (by linarith) (by linarith)
      have hη := eta_ge hN c1
      have hz0 : 0 < z := by linarith
      have d1 := abs_le.1 (factorW_sub hN c1 h6)
      have d2 := abs_le.1 ((abs_den_sub_two hη (x := x) (by linarith)).trans
        (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 4)))
      obtain ⟨t1, t2⟩ := turnD_bounds hN c1
      have d3 := abs_le.1 ((abs_humpAt_le hN c1 (u := x) (by linarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 32 / 25)))
      have d4 := humpAt_eq hN c1 x
      have d5 : |(tail (N * z) (turn (N * z)) - tail (N * z) (turn (N * z) + x)) / z| ≤ 92 * e / 6 := by
        rw [abs_div, abs_of_pos hz0]
        refine div_le_div₀ (by linarith [abs_nonneg x]) ?_ (by norm_num) c1
        rw [abs_le]; constructor <;> linarith
      have d5 := abs_le.1 d5
      rw [sub_div] at d5
      have d6 : |(den (N * z) (turn (N * z) + x) - 2) * turnD N z| ≤ 4 * (40 * e) * (23 / 100) := by
        rw [abs_mul, abs_of_pos t1]
        exact mul_le_mul (abs_le.2 d2) t2.le t1.le (by linarith [abs_nonneg x])
      have d6 := abs_le.1 d6
      have hb := abs_le.1 hb
      have d7 : factorW N z = 1 - tail (N * z) (turn (N * z)) / z := rfl
      rw [hB.deriv, Real.norm_eq_abs, mul_one, abs_le]
      constructor <;> linarith)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; ring

/-- A passage transmits a change of a small offset almost unchanged. -/
theorem Big.pass_transmit' (G : Big N h) {s : ℕ} (hT : IsTurn a N s) {e x y : ℝ} (he : Real.exp (-h) ≤ e)
    (hes : e < 1 / 5000) (hx : |x| ≤ 60 * e) (hy : |y| ≤ 60 * e) :
    |Pass a N s h x - Pass a N s h y - (x - y)| ≤ 260 * e * |x - y| := by
  have h0 := Real.exp_pos (-h)
  have hw : -(1 / 50) ≤ band N h := (G.adm (x := 0) (by rw [abs_zero]; positivity)).1
  have h1 := (convex_Icc (-(60 * e)) (60 * e)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Pass a N s h z - z)
    (f' := fun z => (den (N * h) (turn (N * h) + z) - 1) * prodQ a N s h z - 1) (C := 260 * e)
    (fun z _ => ((hasDerivAt_pass hT h z).fun_sub (hasDerivAt_id' z)).hasDerivWithinAt)
    (fun z hz => by
      have hz' : |z| ≤ 60 * e := abs_le.2 hz
      obtain ⟨q1, q2⟩ := prodQ_bounds hT G.three G.six
        (adm_of_mem G.three G.six hw (u := z) (by linarith [hz.1]) (by linarith [hz.2]))
      have h5 := (abs_den_sub_two (by linarith [G.eta] : 18 ≤ N * h) (hz'.trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 4))
      have h6 := abs_le.1 h5
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith)
    (abs_le.1 hy) (abs_le.1 hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; ring

/-- Section 12: the change of the return map with the step size is `2 W` to the leading order. -/
theorem ret_param_near (X : Ctx a N r) {h₁ h₂ e : ℝ} (G₁ : Big N h₁) (G₂ : Big N h₂) (he : Real.exp (-h₁) ≤ e)
    (he' : Real.exp (-h₂) ≤ e) (hg : |h₂ - h₁| ≤ 15 * e) (hu : |u| ≤ 24 * e)
    (hv : |Pass a N (N - r) h₁ u| ≤ 24 * e) (hes : e < 1 / 5000) :
    |Ret a N r h₂ u - Ret a N r h₁ u - 2 * factorW N h₁ * (h₂ - h₁)| ≤ 500 * e * |h₂ - h₁| ∧
      u ∈ Dom a N r h₂ := by
  have h0 := Real.exp_pos (-h₁)
  have hw₁ : -(1 / 50) ≤ band N h₁ := (G₁.adm (x := 0) (by rw [abs_zero]; positivity)).1
  have hw₂ : -(1 / 50) ≤ band N h₂ := (G₂.adm (x := 0) (by rw [abs_zero]; positivity)).1
  have p1 := pass_param_near X.first X.three G₁.six G₂.six hw₁ hw₂ he he' hg (by linarith : |u| ≤ 40 * e) hes
  have p2 := pass_param_near X.second X.three G₁.six G₂.six hw₁ hw₂ he he' hg
    (by linarith : |Pass a N (N - r) h₁ u| ≤ 40 * e) hes
  obtain ⟨w1, w2⟩ := factorW_bounds X.three G₁.six
  have hgg := abs_nonneg (h₂ - h₁)
  have e1 : |factorW N h₁ * (h₂ - h₁)| ≤ |h₂ - h₁| := by
    rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
  have e2 : 72 * e * |h₂ - h₁| ≤ 1 / 50 * |h₂ - h₁| := by gcongr; linarith
  have e3 : |Pass a N (N - r) h₂ u - Pass a N (N - r) h₁ u| ≤ 51 / 50 * |h₂ - h₁| := by
    have a1 := abs_le.1 p1
    have a2 := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith
  have hv2 : |Pass a N (N - r) h₂ u| ≤ 60 * e := by
    have a1 := abs_le.1 e3
    have a2 := abs_le.1 hv
    rw [abs_le]; constructor <;> linarith
  have p3 := G₂.pass_transmit' X.second he' hes hv2 (by linarith : |Pass a N (N - r) h₁ u| ≤ 60 * e)
  have e4 : 260 * e * |Pass a N (N - r) h₂ u - Pass a N (N - r) h₁ u| ≤ 260 * e * (51 / 50 * |h₂ - h₁|) := by
    gcongr; linarith
  have a1 := abs_le.1 p1
  have a2 := abs_le.1 p2
  have a3 := abs_le.1 (p3.trans e4)
  have hne : 0 ≤ e * |h₂ - h₁| := mul_nonneg (by linarith) hgg
  refine ⟨?_, ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2], by linarith [(abs_le.1 hv2).1]⟩⟩
  unfold Ret
  rw [abs_le]; constructor <;> nlinarith

/-- The factors change slowly with the step size. -/
theorem factors_sub (hN : 3 ≤ N) {x y : ℝ} (hx : 6 ≤ x) (hy : 6 ≤ y) :
    |factorB N x - factorB N y| ≤ 2 * |x - y| ∧ |factorA N x - factorA N y| ≤ |x - y| := by
  have hρ : |Real.exp (-turn (N * x)) - Real.exp (-turn (N * y))| ≤ 1 / 4 * |x - y| := by
    have h1 := (convex_Ici (6 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun h => Real.exp (-turn (N * h))) (f' := fun h => Real.exp (-turn (N * h)) * -turnD N h) (C := 1 / 4)
      (fun h hh => (hasDerivAt_turn hN hh).fun_neg.exp.hasDerivWithinAt)
      (fun h hh => by
        obtain ⟨t1, t2⟩ := turnD_bounds hN hh
        have h2 := exp_neg_turn_lt (eta_ge hN hh)
        have h0 := Real.exp_pos (-turn (N * h))
        rw [Real.norm_eq_abs, mul_neg, abs_neg, abs_of_pos (by positivity)]
        nlinarith)
      (mem_Ici.2 hy) (mem_Ici.2 hx)
    simpa [Real.norm_eq_abs] using h1
  have hx0 := Real.exp_pos (-turn (N * x))
  have hy0 := Real.exp_pos (-turn (N * y))
  have hx1 := exp_neg_turn_lt (eta_ge hN hx)
  have hy1 := exp_neg_turn_lt (eta_ge hN hy)
  rw [factorB_eq hN hx, factorB_eq hN hy, factorA_eq hN hx, factorA_eq hN hy]
  generalize Real.exp (-turn (N * x)) = ρ at *
  generalize Real.exp (-turn (N * y)) = ν at *
  have hnn := abs_nonneg (x - y)
  constructor
  · have e : 2 * (1 + ρ) ^ 2 - 2 * (1 + ν) ^ 2 = 2 * (2 + ρ + ν) * (ρ - ν) := by ring
    rw [e, abs_mul, abs_of_pos (by linarith)]
    calc _ ≤ 5 * (1 / 4 * |x - y|) := by gcongr; linarith
      _ ≤ _ := by linarith
  · have hφ : |(1 + ρ) * Real.exp (-ρ) - (1 + ν) * Real.exp (-ν)| ≤ 1 * |ρ - ν| := by
      have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => (1 + z) * Real.exp (-z)) (f' := fun z => 1 * Real.exp (-z) + (1 + z) * (Real.exp (-z) * -1))
        (C := 1)
        (fun z _ => (((hasDerivAt_id' z).const_add 1).fun_mul (hasDerivAt_id' z).fun_neg.exp).hasDerivWithinAt)
        (fun z hz => by
          have h2 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hz.1])
          have h3 := Real.exp_pos (-z)
          have h4 : 1 * Real.exp (-z) + (1 + z) * (Real.exp (-z) * -1) = -(z * Real.exp (-z)) := by ring
          rw [h4, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hz.1 h3.le)]
          nlinarith [hz.1, hz.2])
        (⟨hy0.le, by linarith⟩ : ν ∈ Icc (0 : ℝ) 1) (⟨hx0.le, by linarith⟩ : ρ ∈ Icc (0 : ℝ) 1)
      simpa [Real.norm_eq_abs] using h1
    have hle : ∀ z : ℝ, 0 < z → 0 < (1 + z) * Real.exp (-z) ∧ (1 + z) * Real.exp (-z) ≤ 1 := by
      intro z hz
      refine ⟨by positivity, ?_⟩
      have := Real.add_one_le_exp z
      calc _ ≤ Real.exp z * Real.exp (-z) := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    obtain ⟨m1, m2⟩ := hle ρ hx0
    obtain ⟨m3, m4⟩ := hle ν hy0
    have hexp := exp_neg_two_bounds
    generalize (1 + ρ) * Real.exp (-ρ) = s at *
    generalize (1 + ν) * Real.exp (-ν) = t at *
    have e : 2 * Real.exp (-2) * s ^ 2 - 2 * Real.exp (-2) * t ^ 2 = 2 * Real.exp (-2) * (s + t) * (s - t) := by ring
    have h5 : 2 * Real.exp (-2) * (s + t) ≤ 2 * (13535 / 100000) * 2 := by gcongr; exacts [hexp.2.le, by linarith]
    rw [e, abs_mul, abs_of_pos (by have := Real.exp_pos (-2); positivity)]
    calc _ ≤ 2 * (13535 / 100000) * 2 * (1 * (1 / 4 * |x - y|)) :=
          mul_le_mul h5 (hφ.trans (by linarith)) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith

/-- Section 12: the bound behind `J |g| = O(ε)`. -/
theorem mul_pow_small {e : ℝ} (h0 : 0 < e) (he : e < 1 / 5000) {J : ℕ} (hJ : 1 ≤ J) :
    (J : ℝ) * (J + 1) * e ^ J ≤ 2 * e := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ J hJ ih =>
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have h1 : ((J : ℝ) + 1 + 1) ≤ 3 * J := by linarith
    have hp : 0 < e ^ J := by positivity
    push_cast
    calc ((J : ℝ) + 1) * (J + 1 + 1) * e ^ (J + 1) ≤ ((J : ℝ) + 1) * (3 * J) * (e ^ J * e) := by
          rw [pow_succ]; gcongr
      _ = 3 * e * (J * (J + 1) * e ^ J) := by ring
      _ ≤ 1 * (2 * e) := by gcongr; linarith
      _ = _ := one_mul _

end LogisticCycles
