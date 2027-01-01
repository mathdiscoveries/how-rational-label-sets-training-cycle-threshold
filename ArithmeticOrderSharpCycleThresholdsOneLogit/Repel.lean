/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Phase
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Schwarz

/-!
# Every other cycle is repelling

Let `C > 0` be a critical point of the map, and suppose that all forward images of `C` and `-C` lie in the
interior of the basin of one cycle, with `F(C) < C` and `F(-C) > -C`. Then every other periodic point has a
multiplier of absolute value above one. This is the first half of the basin criterion of Section 1.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-- The hypotheses of the basin criterion for the cycle of `p`. The critical points are `C` and `-C`. -/
structure CritData (q η C p : ℝ) : Prop where
  /-- the label is a probability -/
  q_pos : 0 < q
  /-- the label is a probability -/
  q_lt : q < 1
  /-- the map has two critical points -/
  eta : 4 < η
  /-- the critical points are `C` and `-C` with `C > 0` -/
  C_pos : 0 < C
  /-- `C` is a critical point -/
  slope_C : slope η C = 0
  /-- `p` is periodic -/
  per : 0 < minimalPeriod (gd q η) p
  /-- the fixed point is below `C` -/
  right : gd q η C < C
  /-- the fixed point is above `-C` -/
  left : -C < gd q η (-C)
  /-- the orbit of `C` stays in the interior of the basin -/
  int_right : ∀ j : ℕ, (gd q η)^[j] C ∈ interior (basin q η p)
  /-- the orbit of `-C` stays in the interior of the basin -/
  int_left : ∀ j : ℕ, (gd q η)^[j] (-C) ∈ interior (basin q η p)

/-! ## The critical points and the visits to both sides -/

theorem slope_eq_cosh (η z : ℝ) : slope η z = 1 - η / (4 * Real.cosh (z / 2) ^ 2) := by
  rw [slope, sig_mul_eq, mul_one_div]

theorem slope_lt_of_abs {η x y : ℝ} (hη : 0 < η) (h : |x| < |y|) : slope η x < slope η y := by
  rw [slope_eq_cosh, slope_eq_cosh]
  have h1 : Real.cosh (x / 2) < Real.cosh (y / 2) := by
    rw [Real.cosh_lt_cosh, abs_div, abs_div]
    exact div_lt_div_of_pos_right h (by norm_num)
  have h0 := Real.cosh_pos (x / 2)
  have h2 : Real.cosh (x / 2) ^ 2 < Real.cosh (y / 2) ^ 2 := by gcongr
  have h3 : η / (4 * Real.cosh (y / 2) ^ 2) < η / (4 * Real.cosh (x / 2) ^ 2) := by
    apply div_lt_div_of_pos_left hη (by positivity) (by linarith)
  linarith

theorem abs_eq_of_slope_zero {η C z : ℝ} (hη : 0 < η) (hC : slope η C = 0) (h : slope η z = 0) :
    z = C ∨ z = -C := by
  have h1 : |z| = |C| := by
    rcases lt_trichotomy |z| |C| with h1 | h1 | h1
    · have := slope_lt_of_abs hη h1; linarith
    · exact h1
    · have := slope_lt_of_abs hη h1; linarith
  exact abs_eq_abs.1 h1

namespace CritData

variable {q η C p : ℝ}

theorem eta_pos (D : CritData q η C p) : 0 < η := by linarith [D.eta]

theorem lt_self (D : CritData q η C p) {z : ℝ} (hz : C ≤ z) : gd q η z < z := by
  have h1 := D.right
  have h2 := sig_strictMono.monotone hz
  have h3 := D.eta_pos
  unfold gd at *
  have h4 : η * (q - sig z) ≤ η * (q - sig C) := by gcongr
  linarith

theorem self_lt (D : CritData q η C p) {z : ℝ} (hz : z ≤ -C) : z < gd q η z := by
  have h1 := D.left
  have h2 := sig_strictMono.monotone hz
  have h3 := D.eta_pos
  unfold gd at *
  have h4 : η * (q - sig (-C)) ≤ η * (q - sig z) := by gcongr
  linarith

/-- The reflected data. -/
theorem reflect (D : CritData q η C p) : CritData (1 - q) η C (-p) where
  q_pos := by linarith [D.q_lt]
  q_lt := by linarith [D.q_pos]
  eta := D.eta
  C_pos := D.C_pos
  slope_C := D.slope_C
  per := by rw [minimalPeriod_reflect]; exact D.per
  right := by
    have := gd_reflect q η (-C)
    rw [neg_neg] at this
    rw [this]
    linarith [D.left]
  left := by rw [gd_reflect]; linarith [D.right]
  int_right := fun j => by
    have h1 := iterate_reflect q η j (-C)
    rw [neg_neg] at h1
    rw [h1]
    exact (reflect_interior _).2 (D.int_left j)
  int_left := fun j => by
    rw [iterate_reflect]
    exact (reflect_interior _).2 (D.int_right j)
where
  reflect_interior (z : ℝ) : -z ∈ interior (basin (1 - q) η (-p)) ↔ z ∈ interior (basin q η p) := by
    have h1 : (Homeomorph.neg ℝ) ⁻¹' basin (1 - q) η (-p) = basin q η p := by
      ext y
      exact basin_reflect q η p y
    rw [← h1, ← Homeomorph.preimage_interior]
    rfl

/-- Every orbit has a point below `C`. -/
theorem exists_lt (D : CritData q η C p) (x : ℝ) : ∃ j : ℕ, (gd q η)^[j] x < C := by
  by_contra h
  push Not at h
  have ha : Antitone fun n : ℕ => (gd q η)^[n] x := antitone_nat_of_succ_le fun n => by
    rw [iterate_succ_apply']; exact (D.lt_self (h n)).le
  have hb : BddBelow (range fun n : ℕ => (gd q η)^[n] x) := ⟨C, by rintro _ ⟨n, rfl⟩; exact h n⟩
  have hl := tendsto_atTop_ciInf ha hb
  have hf := isFixedPt_of_tendsto_iterate hl (continuous_gd q η).continuousAt
  have hC := D.lt_self (ge_of_tendsto' hl h)
  exact absurd hf.eq hC.ne

theorem exists_gt (D : CritData q η C p) (x : ℝ) : ∃ j : ℕ, -C < (gd q η)^[j] x := by
  obtain ⟨j, hj⟩ := D.reflect.exists_lt (-x)
  rw [iterate_reflect] at hj
  exact ⟨j, by linarith⟩

theorem sub_le_gd (D : CritData q η C p) (z : ℝ) : z - η ≤ gd q η z ∧ gd q η z ≤ z + η := by
  have h1 := sig_pos z
  have h2 : 0 < 1 - sig z := by rw [← sig_neg]; exact sig_pos _
  have h3 := D.q_pos
  have h4 := D.q_lt
  have h5 := D.eta_pos
  unfold gd
  constructor <;> nlinarith

theorem sub_le_iterate (D : CritData q η C p) (n : ℕ) (z : ℝ) : z - n * η ≤ (gd q η)^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have := (D.sub_le_gd ((gd q η)^[n] z)).1
    push_cast
    linarith

/-- If `F^j(x) < C`, some point to the right of `x` is sent to `C` by `F^j`. -/
theorem preimage_right (D : CritData q η C p) {x : ℝ} {j : ℕ} (h : (gd q η)^[j] x < C) :
    ∃ b, x < b ∧ (gd q η)^[j] b = C := by
  set z := max x (C + j * η) with hz
  have h1 : C ≤ (gd q η)^[j] z := by
    have := D.sub_le_iterate j z
    have := le_max_right x (C + j * η)
    linarith
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc (le_max_left x (C + j * η))
    (continuous_iterate q η j).continuousOn ⟨h.le, h1⟩
  refine ⟨b, lt_of_le_of_ne hb.1 fun he => ?_, hb'⟩
  rw [← he] at hb'
  exact h.ne hb'

theorem preimage_left (D : CritData q η C p) {x : ℝ} {j : ℕ} (h : -C < (gd q η)^[j] x) :
    ∃ a, a < x ∧ (gd q η)^[j] a = -C := by
  obtain ⟨b, hb, hb'⟩ := D.reflect.preimage_right (x := -x) (j := j) (by rw [iterate_reflect]; linarith)
  refine ⟨-b, by linarith, ?_⟩
  have := iterate_reflect q η j (-b)
  rw [neg_neg, hb'] at this
  linarith

theorem slopes_zero_of (D : CritData q η C p) {z : ℝ} {j n : ℕ} (hj : j < n)
    (h : (gd q η)^[j] z = C ∨ (gd q η)^[j] z = -C) : slopes q η n z = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_range.2 hj) ?_
  rcases h with h | h
  · rw [h, D.slope_C]
  · rw [h, slope_neg, D.slope_C]

/-- Section 1: the orbit of a zero of the derivative of `F^n` has passed a critical point. -/
theorem interior_of_slopes_zero (D : CritData q η C p) {z : ℝ} {n : ℕ} (h : slopes q η n z = 0) :
    ∃ i < n, (gd q η)^[n] z = (gd q η)^[n - i] C ∨ (gd q η)^[n] z = (gd q η)^[n - i] (-C) := by
  obtain ⟨i, hi, h1⟩ := Finset.prod_eq_zero_iff.1 h
  rw [Finset.mem_range] at hi
  refine ⟨i, hi, ?_⟩
  have e : (gd q η)^[n] z = (gd q η)^[n - i] ((gd q η)^[i] z) := by
    rw [← iterate_add_apply]; congr 2; omega
  rw [e]
  rcases abs_eq_of_slope_zero D.eta_pos D.slope_C h1 with h2 | h2
  · exact Or.inl (by rw [h2])
  · exact Or.inr (by rw [h2])

theorem basin_of_slopes_zero (D : CritData q η C p) {z : ℝ} {n : ℕ} (h : slopes q η n z = 0) :
    z ∈ basin q η p := by
  obtain ⟨i, -, h1 | h1⟩ := D.interior_of_slopes_zero h
  · exact (basin_iterate_iff n).1 (h1 ▸ interior_subset (D.int_right _))
  · exact (basin_iterate_iff n).1 (h1 ▸ interior_subset (D.int_left _))

end CritData

/-! ## Maximal intervals without zeros -/

/-- The gap of the zero set of a continuous function around a point. -/
theorem exists_gap {f : ℝ → ℝ} (hf : Continuous f) {a₀ b₀ x : ℝ} (ha : a₀ < x) (hb : x < b₀)
    (h1 : f a₀ = 0) (h2 : f b₀ = 0) (hx : f x ≠ 0) :
    ∃ a b, a₀ ≤ a ∧ a < x ∧ x < b ∧ b ≤ b₀ ∧ f a = 0 ∧ f b = 0 ∧ ∀ z ∈ Ioo a b, f z ≠ 0 := by
  have hZ : IsClosed {z | f z = 0} := isClosed_eq hf continuous_const
  have hA : IsCompact (Icc a₀ x ∩ {z | f z = 0}) := isCompact_Icc.inter_right hZ
  have hB : IsCompact (Icc x b₀ ∩ {z | f z = 0}) := isCompact_Icc.inter_right hZ
  obtain ⟨a, ha1, ha2⟩ := hA.exists_isGreatest ⟨a₀, ⟨le_rfl, ha.le⟩, h1⟩
  obtain ⟨b, hb1, hb2⟩ := hB.exists_isLeast ⟨b₀, ⟨hb.le, le_rfl⟩, h2⟩
  have hax : a < x := lt_of_le_of_ne ha1.1.2 fun h => hx (h ▸ ha1.2)
  have hxb : x < b := lt_of_le_of_ne hb1.1.1 fun h => hx (h ▸ hb1.2)
  refine ⟨a, b, ha1.1.1, hax, hxb, hb1.1.2, ha1.2, hb1.2, fun z hz h => ?_⟩
  rcases le_total z x with h3 | h3
  · exact absurd (ha2 ⟨⟨ha1.1.1.trans hz.1.le, h3⟩, h⟩) (not_le.2 hz.1)
  · exact absurd (hb2 ⟨⟨h3, hz.2.le.trans hb1.1.2⟩, h⟩) (not_le.2 hz.2)

/-! ## A one-sided attracting fixed point reaches a fixed point of slope at least one -/

/-- Section 1: to the right of an attracting fixed point `y` the first point with `G(z) ≥ z` is a fixed point of
slope at least one, unless the end point `b` converges to `y`. -/
theorem exists_fixed_right {G G' : ℝ → ℝ} {y b c : ℝ} (hyb : y < b) (hG : ∀ z, HasDerivAt G (G' z) z)
    (mono : MonotoneOn G (Icc y b)) (fix : G y = y) (hb : G' b = 0)
    (hconv : ¬ Tendsto (fun k : ℕ => G^[k] b) atTop (𝓝 y)) (hc : y < c) (near : ∀ z ∈ Ioo y c, G z < z) :
    ∃ e ∈ Ioo y b, G e = e ∧ 1 ≤ G' e := by
  have hcont : Continuous G := continuous_iff_continuousAt.2 fun z => (hG z).continuousAt
  by_cases hall : ∀ z ∈ Ioc y b, G z < z
  · exfalso
    apply hconv
    have hmem : ∀ k : ℕ, G^[k] b ∈ Icc y b := by
      intro k
      induction k with
      | zero => exact ⟨hyb.le, le_rfl⟩
      | succ k ih =>
        rw [iterate_succ_apply']
        refine ⟨by rw [← fix]; exact mono ⟨le_rfl, hyb.le⟩ ih ih.1, ?_⟩
        rcases ih.1.eq_or_lt with h | h
        · rw [← h, fix]; exact hyb.le
        · exact (hall _ ⟨h, ih.2⟩).le.trans ih.2
    have ha : Antitone fun k : ℕ => G^[k] b := antitone_nat_of_succ_le fun k => by
      rw [iterate_succ_apply']
      rcases (hmem k).1.eq_or_lt with h | h
      · rw [← h, fix]
      · exact (hall _ ⟨h, (hmem k).2⟩).le
    have hl := tendsto_atTop_ciInf ha ⟨y, by rintro _ ⟨k, rfl⟩; exact (hmem k).1⟩
    have h1 : y ≤ ⨅ k : ℕ, G^[k] b := ge_of_tendsto' hl fun k => (hmem k).1
    have h2 : (⨅ k : ℕ, G^[k] b) ≤ b := le_of_tendsto' hl fun k => (hmem k).2
    have hf : G (⨅ k : ℕ, G^[k] b) = ⨅ k : ℕ, G^[k] b := isFixedPt_of_tendsto_iterate hl hcont.continuousAt
    rcases h1.eq_or_lt with h | h
    · rwa [← h] at hl
    · exact absurd hf (hall _ ⟨h, h2⟩).ne
  · push Not at hall
    obtain ⟨z₀, hz₀, hz₀'⟩ := hall
    obtain ⟨c', hc1, hc2⟩ := exists_between hc
    have hcz : c ≤ z₀ := by
      by_contra h
      exact absurd (near z₀ ⟨hz₀.1, not_le.1 h⟩) (not_lt.2 hz₀')
    have hS : IsCompact (Icc c' b ∩ {z | z ≤ G z}) := isCompact_Icc.inter_right (isClosed_le continuous_id hcont)
    obtain ⟨e, he1, he2⟩ := hS.exists_isLeast ⟨z₀, ⟨(hc2.trans_le hcz).le, hz₀.2⟩, hz₀'⟩
    have hce : c' < e := lt_of_le_of_ne he1.1.1 fun h =>
      absurd (near c' ⟨hc1, hc2⟩) (not_lt.2 (h ▸ he1.2))
    have hlt : ∀ z ∈ Ioo c' e, G z < z := fun z hz => by
      by_contra h
      exact absurd (he2 ⟨⟨hz.1.le, hz.2.le.trans he1.1.2⟩, not_lt.1 h⟩) (not_le.2 hz.2)
    have hle : G e ≤ e := by
      have h1 : Tendsto G (𝓝[<] e) (𝓝 (G e)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun z : ℝ => z) (𝓝[<] e) (𝓝 e) := tendsto_id.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [Ioo_mem_nhdsLT hce] with z hz using (hlt z hz).le
    have hfe : G e = e := le_antisymm hle he1.2
    have hd : 1 ≤ G' e := by
      have h1 : Tendsto (_root_.slope G e) (𝓝[<] e) (𝓝 (G' e)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hG e)).mono_left (nhdsWithin_mono e fun x hx => ne_of_lt hx)
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsLT hce] with z hz
      rw [slope_def_field, hfe, le_div_iff_of_neg (by linarith [hz.2])]
      have := hlt z hz
      linarith
    refine ⟨e, ⟨hc1.trans hce, lt_of_le_of_ne he1.1.2 fun h => ?_⟩, hfe, hd⟩
    rw [h, hb] at hd
    norm_num at hd

theorem exists_fixed_left {G G' : ℝ → ℝ} {y a c : ℝ} (hya : a < y) (hG : ∀ z, HasDerivAt G (G' z) z)
    (mono : MonotoneOn G (Icc a y)) (fix : G y = y) (ha : G' a = 0)
    (hconv : ¬ Tendsto (fun k : ℕ => G^[k] a) atTop (𝓝 y)) (hc : c < y) (near : ∀ z ∈ Ioo c y, z < G z) :
    ∃ e ∈ Ioo a y, G e = e ∧ 1 ≤ G' e := by
  have hit : ∀ (k : ℕ) (z : ℝ), (fun z => -G (-z))^[k] z = -G^[k] (-z) := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, neg_neg]
  have s1 : ∀ z, HasDerivAt (fun z => -G (-z)) (G' (-z)) z := fun z => by
    have := ((hG (-z)).comp z (hasDerivAt_neg z)).neg
    refine this.congr_deriv ?_
    ring
  have s2 : MonotoneOn (fun z => -G (-z)) (Icc (-y) (-a)) := fun u hu v hv huv => by
    have := mono (a := -v) (b := -u) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
    simpa using this
  have s3 : ¬ Tendsto (fun k : ℕ => (fun z => -G (-z))^[k] (-a)) atTop (𝓝 (-y)) := fun h => hconv (by
    have := h.neg
    simp only [hit, neg_neg] at this
    exact this)
  have s4 : ∀ z ∈ Ioo (-y) (-c), -G (-z) < z := fun z hz => by
    have := near (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    linarith
  obtain ⟨e, he, h1, h2⟩ := exists_fixed_right (G := fun z => -G (-z)) (G' := fun z => G' (-z)) (y := -y)
    (b := -a) (c := -c) (by linarith) s1 s2 (by simp [fix]) (by simp [ha]) s3 (by linarith) s4
  exact ⟨-e, ⟨by linarith [he.2], by linarith [he.1]⟩, by linarith, h2⟩

/-! ## The first half of the criterion -/

theorem multiplier_eq (q η x : ℝ) : multiplier q η x = slopes q η (minimalPeriod (gd q η) x) x :=
  (hasDerivAt_iterate q η _ x).deriv

/-- Every periodic point off the cycle is strictly repelling. -/
theorem CritData.repelling {q η C p : ℝ} (D : CritData q η C p) {y : ℝ}
    (hy : 0 < minimalPeriod (gd q η) y) (hyO : y ∉ orbit q η p) : 1 < |multiplier q η y| := by
  by_contra hcon
  rw [not_lt] at hcon
  set m := minimalPeriod (gd q η) y with hm
  have hfix : (gd q η)^[m] y = y := isPeriodicPt_minimalPeriod _ y
  have hyB : y ∉ basin q η p := fun h => hyO (mem_orbit_of_periodic D.per hy h)
  have hne : ∀ n, slopes q η n y ≠ 0 := fun n h => hyB (D.basin_of_slopes_zero h)
  set n := m + m with hn
  have hsq : slopes q η n y = multiplier q η y ^ 2 := by rw [hn, slopes_add, hfix, multiplier_eq, sq]
  have hd0 : 0 < slopes q η n y := lt_of_le_of_ne (hsq ▸ sq_nonneg _) (hne n).symm
  have hd1 : slopes q η n y ≤ 1 := by rw [hsq, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hcon
  have hfixn : (gd q η)^[n] y = y := by rw [hn, iterate_add_apply, hfix, hfix]
  -- zeros of the derivative on both sides
  have hmod : ∀ j, (gd q η)^[j % m] y = (gd q η)^[j] y := fun j => iterate_mod_minimalPeriod_eq
  obtain ⟨j, hj⟩ := D.exists_lt y
  rw [← hmod] at hj
  obtain ⟨b₀, hb₀, hb₀'⟩ := D.preimage_right hj
  obtain ⟨i, hi⟩ := D.exists_gt y
  rw [← hmod] at hi
  obtain ⟨a₀, ha₀, ha₀'⟩ := D.preimage_left hi
  have hjm := Nat.mod_lt j hy
  have him := Nat.mod_lt i hy
  obtain ⟨a, b, -, hay, hyb, -, hza, hzb, hgap⟩ := exists_gap (continuous_slopes q η n) ha₀ hb₀
    (D.slopes_zero_of (by omega) (Or.inr ha₀')) (D.slopes_zero_of (by omega) (Or.inl hb₀')) (hne n)
  have hIo : (Ioo a b).OrdConnected := ordConnected_Ioo
  have hyI : y ∈ Ioo a b := ⟨hay, hyb⟩
  have hstrict : (∀ z ∈ Ioo a b, 0 < slopes q η n z) ∧ StrictMonoOn ((gd q η)^[n]) (Ioo a b) := by
    rcases iterate_strict hIo n hgap with h | h
    · exact h
    · exact absurd (h.1 y hyI) (not_lt.2 hd0.le)
  have hmono : MonotoneOn ((gd q η)^[n]) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (continuous_iterate q η n).continuousOn
      (fun x _ => (hasDerivAt_iterate q η n x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_iterate q η n x).deriv]
    exact (hstrict.1 x hx).le
  have hconv : ∀ z, slopes q η n z = 0 → ¬ Tendsto (fun k : ℕ => ((gd q η)^[n])^[k] z) atTop (𝓝 y) := by
    intro z hz h
    have h1 : Tendsto (fun k : ℕ => n * k) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
    have h2 := (tendsto_of_mem_basin (D.basin_of_slopes_zero hz)).comp h1
    have h3 := ((Metric.continuous_infDist_pt (orbit q η p)).tendsto y).comp h
    simp only [comp_def, ← iterate_mul] at h2 h3
    exact hyO (mem_orbit_of_infDist D.per (tendsto_nhds_unique h3 h2))
  have hder := hasDerivAt_iterate q η n
  have hR : (∃ c, y < c ∧ ∀ z ∈ Ioo y c, (gd q η)^[n] z < z) →
      ∃ e ∈ Ioo a b, y < e ∧ (gd q η)^[n] e = e ∧ 1 ≤ slopes q η n e := by
    rintro ⟨c, hc, hc'⟩
    obtain ⟨e, he, h1, h2⟩ := exists_fixed_right hyb hder
      (hmono.mono (Icc_subset_Icc_left hay.le)) hfixn hzb (hconv b hzb) hc hc'
    exact ⟨e, ⟨hay.trans he.1, he.2⟩, he.1, h1, h2⟩
  have hL : (∃ c, c < y ∧ ∀ z ∈ Ioo c y, z < (gd q η)^[n] z) →
      ∃ e ∈ Ioo a b, e < y ∧ (gd q η)^[n] e = e ∧ 1 ≤ slopes q η n e := by
    rintro ⟨c, hc, hc'⟩
    obtain ⟨e, he, h1, h2⟩ := exists_fixed_left hay hder
      (hmono.mono (Icc_subset_Icc_right hyb.le)) hfixn hza (hconv a hza) hc hc'
    exact ⟨e, ⟨he.1, he.2.trans hyb⟩, he.2, h1, h2⟩
  -- two fixed points of slope at least one contradict the first inequality
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hno : ∀ e ∈ Ioo a b, ∀ e' ∈ Ioo a b, e ≠ e' → (gd q η)^[n] e = e → (gd q η)^[n] e' = e' →
      1 ≤ slopes q η n e → 1 ≤ slopes q η n e' → False := by
    intro e he e' he' hee h1 h2 h3 h4
    have h5 := slopes_mul_lt D.eta hIo n' (hn' ▸ hgap) he he' hee
    rw [← hn', h1, h2] at h5
    have h6 : 1 ≤ slopes q η n e * slopes q η n e' := one_le_mul_of_one_le_of_one_le h3 h4
    nlinarith [sq_nonneg (e - e')]
  rcases hd1.lt_or_eq with hlt | heq
  · -- attracting on both sides
    have h1 := hasDerivAt_iff_tendsto_slope.1 (hder y)
    have h2 : ∀ᶠ z in 𝓝[≠] y, _root_.slope ((gd q η)^[n]) y z < 1 := h1.eventually (gt_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
    obtain ⟨δ, hδ, h2⟩ := h2
    obtain ⟨e, he, hye, h3, h4⟩ := hR ⟨y + δ, by linarith, fun z hz => by
      have h5 := h2 (y := z) (by rw [Real.dist_eq, abs_of_pos (by linarith [hz.1])]; linarith [hz.2])
        (ne_of_gt hz.1)
      rw [slope_def_field, hfixn, div_lt_one (by linarith [hz.1])] at h5
      linarith⟩
    obtain ⟨e', he', hye', h3', h4'⟩ := hL ⟨y - δ, by linarith, fun z hz => by
      have h5 := h2 (y := z) (by rw [Real.dist_eq, abs_of_neg (by linarith [hz.2])]; linarith [hz.1])
        (ne_of_lt hz.2)
      rw [slope_def_field, hfixn, div_lt_iff_of_neg (by linarith [hz.2])] at h5
      linarith⟩
    exact hno e he e' he' (by linarith [hye, hye'] : e' < e).ne' h3 h3' h4 h4'
  · -- neutral: attracting on one side by the second inequality
    by_cases hall : ∀ z ∈ Ioo y b, (gd q η)^[n] z < z
    · obtain ⟨e, he, hye, h3, h4⟩ := hR ⟨b, hyb, hall⟩
      exact hno e he y hyI hye.ne' h3 hfixn h4 heq.ge
    · push Not at hall
      obtain ⟨z₀, hz₀, hz₀'⟩ := hall
      obtain ⟨e, he, hye, h3, h4⟩ := hL ⟨a, hay, fun z hz => by
        have h5 := gauge_lt D.eta hIo n' (hn' ▸ hgap) hyI ⟨hz.1, hz.2.trans hyb⟩ ⟨hay.trans hz₀.1, hz₀.2⟩
          hz.2.ne hz₀.1.ne' (hz.2.trans hz₀.1)
        rw [← hn', heq] at h5
        unfold gauge at h5
        rw [hfixn] at h5
        have h6 : 1 / ((gd q η)^[n] z₀ - y) ≤ 1 / (z₀ - y) :=
          one_div_le_one_div_of_le (by linarith [hz₀.1]) (by linarith)
        have h7 : (gd q η)^[n] z < y := by
          have := hstrict.2 ⟨hz.1, hz.2.trans hyb⟩ hyI hz.2
          rwa [hfixn] at this
        have h8 : 1 / ((gd q η)^[n] z - y) < 1 / (z - y) := by linarith
        have h9 := (one_div_lt_one_div_of_neg (by linarith) (by linarith [hz.2])).1 h8
        linarith⟩
      exact hno e he y hyI hye.ne h3 hfixn h4 heq.ge

end LogisticCycles
