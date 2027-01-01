/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Repel
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Monotone branches of the iterates

Section 1: by the second inequality of `Schwarz` the monotone branches of the iterates have bounded distortion. The
file `Measure` uses this to show that the basin has full measure.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

/-! ## Distortion of one monotone branch -/

/-- An increasing branch `H` with derivative `D` on `(a, b)`, whose values run from at most `-2 r` to at least
`2 r`, and for which the second inequality of `Schwarz` holds. -/
structure Branch (H D : ℝ → ℝ) (a b r : ℝ) : Prop where
  /-- the radius is positive -/
  r_pos : 0 < r
  /-- the interval is not empty -/
  lt : a < b
  /-- the branch is continuous up to the ends -/
  cont : ContinuousOn H (Icc a b)
  /-- the derivative -/
  der : ∀ z ∈ Ioo a b, HasDerivAt H (D z) z
  /-- the derivative is positive -/
  pos : ∀ z ∈ Ioo a b, 0 < D z
  /-- the value at the left end -/
  low : H a ≤ -(2 * r)
  /-- the value at the right end -/
  high : 2 * r ≤ H b
  /-- the second inequality -/
  gauge : ∀ w ∈ Ioo a b, ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u ≠ w → v ≠ w → u < v →
    gauge (D w) H w u < LogisticCycles.gauge (D w) H w v

namespace Branch

variable {H D : ℝ → ℝ} {a b r : ℝ}

theorem strict (B : Branch H D a b r) : StrictMonoOn H (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) B.cont fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(B.der x hx).deriv]
  exact B.pos x hx

/-- Values between `-2 r` and `2 r` are taken in the open interval. -/
theorem exists_eq (B : Branch H D a b r) {w : ℝ} (h1 : -(2 * r) < w) (h2 : w < 2 * r) :
    ∃ z ∈ Ioo a b, H z = w := by
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Ioo B.lt.le B.cont
    ⟨lt_of_le_of_lt B.low h1, lt_of_lt_of_le h2 B.high⟩
  exact ⟨z, hz, hz'⟩

theorem lt_iff (B : Branch H D a b r) {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) : H u < H v ↔ u < v :=
  B.strict.lt_iff_lt ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩

/-- Lower bound of the derivative in the middle of the branch. It compares points on both sides. -/
theorem lower (B : Branch H D a b r) {z : ℝ} (hz : z ∈ Ioo a b) (h : |H z| ≤ r) :
    r ≤ 2 * (b - a) * D z := by
  have hr := B.r_pos
  obtain ⟨u, hu, hu'⟩ := B.exists_eq (w := -(3 / 2 * r)) (by linarith) (by linarith)
  obtain ⟨v, hv, hv'⟩ := B.exists_eq (w := 3 / 2 * r) (by linarith) (by linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have huz : u < z := (B.lt_iff hu hz).1 (by linarith)
  have hzv : z < v := (B.lt_iff hz hv).1 (by linarith)
  have hg := B.gauge z hz u hu v hv huz.ne hzv.ne' (huz.trans hzv)
  unfold LogisticCycles.gauge at hg
  have hD := B.pos z hz
  have hab : 0 < b - a := by linarith [B.lt]
  have e1 : 1 / (b - a) ≤ 1 / (v - z) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [hv.2, hz.1])
  have e2 : 1 / (b - a) ≤ 1 / (z - u) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [hz.2, hu.1])
  have e3 : D z / (H v - H z) ≤ D z / (r / 2) := div_le_div_of_nonneg_left hD.le (by linarith) (by linarith)
  have e4 : D z / (H z - H u) ≤ D z / (r / 2) := div_le_div_of_nonneg_left hD.le (by linarith) (by linarith)
  have e5 : D z / (H u - H z) = -(D z / (H z - H u)) := by rw [← div_neg, neg_sub]
  have e6 : 1 / (u - z) = -(1 / (z - u)) := by rw [← div_neg, neg_sub]
  rw [e5, e6] at hg
  have e7 : 2 / (b - a) < 2 * (D z / (r / 2)) := by
    have : 2 / (b - a) = 1 / (b - a) + 1 / (b - a) := by ring
    linarith
  have e8 : 2 * (D z / (r / 2)) = 4 * D z / r := by field_simp; ring
  rw [e8, div_lt_div_iff₀ hab hr] at e7
  linarith

/-- The derivative times a distance is at most five times the difference of the values. This is the one-sided
use of the second inequality, with a third point where the value is `3 r / 2` or `-3 r / 2`. -/
theorem upper (B : Branch H D a b r) {z z' : ℝ} (hz : z ∈ Ioo a b) (hz' : z' ∈ Ioo a b) (h : |H z| ≤ r)
    (h' : |H z'| ≤ r) : D z * |z' - z| ≤ 5 * |H z' - H z| := by
  have hr := B.r_pos
  have hD := B.pos z hz
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h1', h2'⟩ := abs_le.1 h'
  -- the common computation: `s` is the difference of the values and `S` the one with the third point
  have calc1 : ∀ s S l l' : ℝ, 0 < s → s + r / 2 ≤ S → S ≤ 5 / 2 * r → 0 < l → 0 < l' →
      D z / s - 1 / l < D z / S - 1 / l' → D z * l ≤ 5 * s := by
    intro s S l l' hs hS hS' hl hl' hlt
    have hS0 : 0 < S := by linarith
    have h3 : 1 / (5 * s) ≤ 1 / s - 1 / S := by
      rw [div_sub_div _ _ hs.ne' hS0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : 0 < 1 / l' := by positivity
    have h5 : D z * (1 / (5 * s)) < 1 / l := by
      have h6 := mul_le_mul_of_nonneg_left h3 hD.le
      have h7 : D z * (1 / s - 1 / S) = D z / s - D z / S := by ring
      linarith
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) hl] at h5
    linarith
  rcases lt_trichotomy z z' with hlt | heq | hlt
  · obtain ⟨v, hv, hv'⟩ := B.exists_eq (w := 3 / 2 * r) (by linarith) (by linarith)
    have hzv : z' < v := (B.lt_iff hz' hv).1 (by linarith)
    have hHH := (B.lt_iff hz hz').2 hlt
    have hg := B.gauge z hz z' hz' v hv hlt.ne' (hlt.trans hzv).ne' hzv
    unfold LogisticCycles.gauge at hg
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact calc1 _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hg
  · subst heq; simp
  · obtain ⟨u, hu, hu'⟩ := B.exists_eq (w := -(3 / 2 * r)) (by linarith) (by linarith)
    have huz : u < z' := (B.lt_iff hu hz').1 (by linarith)
    have hHH := (B.lt_iff hz' hz).2 hlt
    have hg := B.gauge z hz u hu z' hz' (huz.trans hlt).ne hlt.ne huz
    unfold LogisticCycles.gauge at hg
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    have e1 : ∀ x y w : ℝ, w / (x - y) = -(w / (y - x)) := fun x y w => by rw [← div_neg, neg_sub]
    rw [e1 (H u), e1 u, e1 (H z'), e1 z'] at hg
    have := calc1 (H z - H z') (H z - H u) (z - z') (z - u) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith

/-- Section 1: the part of the branch with values in `[-r, r]`, and the Lipschitz bound there. -/
theorem middle (B : Branch H D a b r) : ∃ α β, a < α ∧ α < β ∧ β < b ∧ H α = -r ∧ H β = r ∧
    (∀ z ∈ Icc α β, |H z| ≤ r) ∧ ∀ u ∈ Icc α β, ∀ v ∈ Icc α β, u ≤ v →
      (β - α) * (H v - H u) ≤ 10 * r * (v - u) := by
  have hr := B.r_pos
  obtain ⟨α, hα, hα'⟩ := B.exists_eq (w := -r) (by linarith) (by linarith)
  obtain ⟨β, hβ, hβ'⟩ := B.exists_eq (w := r) (by linarith) (by linarith)
  have hαβ : α < β := (B.lt_iff hα hβ).1 (by linarith)
  have hsub : Icc α β ⊆ Ioo a b := fun z hz => ⟨hα.1.trans_le hz.1, hz.2.trans_lt hβ.2⟩
  have hval : ∀ z ∈ Icc α β, |H z| ≤ r := fun z hz => by
    have h1 := B.strict.monotoneOn (Ioo_subset_Icc_self hα) (Ioo_subset_Icc_self (hsub hz)) hz.1
    have h2 := B.strict.monotoneOn (Ioo_subset_Icc_self (hsub hz)) (Ioo_subset_Icc_self hβ) hz.2
    rw [abs_le]; constructor <;> linarith
  have hder : ∀ z ∈ Icc α β, D z ≤ 10 * r / (β - α) := fun z hz => by
    have h1 := B.upper (hsub hz) hα (hval z hz) (hval α ⟨le_rfl, hαβ.le⟩)
    have h2 := B.upper (hsub hz) hβ (hval z hz) (hval β ⟨hαβ.le, le_rfl⟩)
    obtain ⟨h3, h4⟩ := abs_le.1 (hval z hz)
    rw [abs_of_nonpos (by linarith [hz.1]), hα', abs_of_nonpos (by linarith)] at h1
    rw [abs_of_nonneg (by linarith [hz.2]), hβ', abs_of_nonneg (by linarith)] at h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine ⟨α, β, hα.1, hαβ, hβ.2, hα', hβ', hval, fun u hu v hv huv => ?_⟩
  have h1 := (convex_Icc α β).image_sub_le_mul_sub_of_deriv_le
    (B.cont.mono (hsub.trans Ioo_subset_Icc_self))
    (fun x hx => (B.der x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (C := 10 * r / (β - α))
    (fun x hx => by rw [(B.der x (hsub (interior_subset hx))).deriv]; exact hder x (interior_subset hx))
    u hu v hv huv
  have h2 : 0 < β - α := by linarith
  calc (β - α) * (H v - H u) ≤ (β - α) * (10 * r / (β - α) * (v - u)) := by gcongr
    _ = 10 * r * (v - u) := by field_simp

/-- Section 1: a neighborhood of `x` of radius `e` covers a fixed ball around the value at `x`. -/
theorem cover (B : Branch H D a b r) {x w : ℝ} (hx : x ∈ Ioo a b) (hHx : |H x| < r / 2) (hw : |w - H x| < r / 2) :
    ∃ z ∈ Ioo a b, H z = w ∧ r * |z - x| ≤ 2 * (b - a) * |w - H x| := by
  have hr := B.r_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hHx
  obtain ⟨h3, h4⟩ := abs_lt.1 hw
  obtain ⟨z, hz, hz'⟩ := B.exists_eq (w := w) (by linarith) (by linarith)
  refine ⟨z, hz, hz', ?_⟩
  -- the mean value theorem on a segment
  have key : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u < v → |H u| ≤ r → |H v| ≤ r →
      r * (v - u) ≤ 2 * (b - a) * (H v - H u) := by
    intro u hu v hv huv hu' hv'
    have hsub : Icc u v ⊆ Ioo a b := fun y hy => ⟨hu.1.trans_le hy.1, hy.2.trans_lt hv.2⟩
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope H D huv (B.cont.mono (hsub.trans Ioo_subset_Icc_self))
      fun y hy => B.der y (hsub (Ioo_subset_Icc_self hy))
    have hcI := hsub (Ioo_subset_Icc_self hc)
    have h5 : |H c| ≤ r := by
      have h6 := (B.lt_iff hu hcI).2 hc.1
      have h7 := (B.lt_iff hcI hv).2 hc.2
      rw [abs_le] at *
      constructor <;> linarith
    have h8 := B.lower hcI h5
    rw [hc', ] at h8
    have h9 : 0 < v - u := by linarith
    have h10 := mul_le_mul_of_nonneg_right h8 h9.le
    calc r * (v - u) ≤ 2 * (b - a) * ((H v - H u) / (v - u)) * (v - u) := h10
      _ = _ := by field_simp
  have hzr : |H z| ≤ r := by rw [hz', abs_le]; constructor <;> linarith
  rcases lt_trichotomy x z with h | h | h
  · have := key x hx z hz h (by linarith) hzr
    rw [abs_of_pos (by linarith), ← hz', abs_of_pos (by linarith [(B.lt_iff hx hz).2 h])]
    exact this
  · subst h; rw [sub_self, abs_zero, mul_zero]
    have : 0 < b - a := by linarith [B.lt]
    positivity
  · have := key z hz x hx h hzr (by linarith)
    rw [abs_of_neg (by linarith), ← hz', abs_of_neg (by linarith [(B.lt_iff hz hx).2 h])]
    linarith

end Branch

/-- The branch of `F^n` around `x`, up to the sign. -/
theorem exists_branch {q η : ℝ} (hη : 4 < η) {n : ℕ} (hn : 0 < n) {a b x y r : ℝ} (hr : 0 < r) (hax : a < x)
    (hxb : x < b) (h : ∀ z ∈ Ioo a b, slopes q η n z ≠ 0) (hx : |(gd q η)^[n] x - y| < r / 2)
    (ha : 2 * r ≤ |(gd q η)^[n] a - y|) (hb : 2 * r ≤ |(gd q η)^[n] b - y|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Branch (fun z => s * ((gd q η)^[n] z - y)) (fun z => s * slopes q η n z) a b r := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hIo : (Ioo a b).OrdConnected := ordConnected_Ioo
  obtain ⟨s, hs, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ Ioo a b, 0 < s * slopes q η (n' + 1) z := by
    rcases iterate_strict hIo _ h with h1 | h1
    · exact ⟨1, Or.inl rfl, fun z hz => by rw [one_mul]; exact h1.1 z hz⟩
    · exact ⟨-1, Or.inr rfl, fun z hz => by rw [neg_one_mul]; linarith [h1.1 z hz]⟩
  have hcont : Continuous fun z => s * ((gd q η)^[n' + 1] z - y) :=
    ((continuous_iterate q η (n' + 1)).sub continuous_const).const_mul s
  have hder : ∀ z, HasDerivAt (fun z => s * ((gd q η)^[n' + 1] z - y)) (s * slopes q η (n' + 1) z) z :=
    fun z => ((hasDerivAt_iterate q η (n' + 1) z).sub_const y).const_mul s
  have hmono : StrictMonoOn (fun z => s * ((gd q η)^[n' + 1] z - y)) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont.continuousOn fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(hder z).deriv]
    exact hpos z hz
  have habs : ∀ w : ℝ, |s * w| = |w| := fun w => by
    rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, abs_neg]
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hab : a < b := hax.trans hxb
  rw [← habs] at hx ha hb
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have h1 := hmono ⟨le_rfl, hab.le⟩ ⟨hax.le, hxb.le⟩ hax
  have h2 := hmono ⟨hax.le, hxb.le⟩ ⟨hab.le, le_rfl⟩ hxb
  simp only at h1 h2
  refine ⟨s, hs, hr, hab, hcont.continuousOn, fun z _ => hder z, hpos, ?_, ?_, ?_⟩
  · rcases le_abs.1 ha with h3 | h3 <;> linarith
  · rcases le_abs.1 hb with h3 | h3 <;> linarith
  · intro w hw u hu v hv huw hvw huv
    have h3 := gauge_lt hη hIo n' h hw hu hv huw hvw huv
    have e : ∀ v', gauge (s * slopes q η (n' + 1) w) (fun z => s * ((gd q η)^[n' + 1] z - y)) w v' =
        gauge (slopes q η (n' + 1) w) ((gd q η)^[n' + 1]) w v' := by
      intro v'
      unfold gauge
      rw [← mul_sub, sub_sub_sub_cancel_right, mul_div_mul_left _ _ hs0]
    rw [e, e]
    exact h3

end LogisticCycles
