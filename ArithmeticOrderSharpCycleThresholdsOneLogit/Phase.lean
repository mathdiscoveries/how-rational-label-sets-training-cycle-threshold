/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Map
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convergence to a cycle

A start is in the basin of a cycle exactly when it follows one point of the cycle with a fixed shift in time. The
basin of a strictly attracting cycle is open. The reflection `z ↦ -z` carries cycles and basins for the label
`q` to those for `1 - q`, so complementary labels have the same threshold.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

/-! ## The points of a cycle -/

theorem orbit_finite {q η p : ℝ} (hp : 0 < minimalPeriod (gd q η) p) : (orbit q η p).Finite := by
  have : orbit q η p ⊆ (fun k : ℕ => (gd q η)^[k] p) '' (Finset.range (minimalPeriod (gd q η) p) : Set ℕ) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨k % minimalPeriod (gd q η) p, by simpa using Nat.mod_lt _ hp, ?_⟩
    exact iterate_mod_minimalPeriod_eq
  exact ((Finset.finite_toSet _).image _).subset this

theorem tendsto_of_mem_basin {q η p z : ℝ} (h : z ∈ basin q η p) :
    Tendsto (fun n : ℕ => Metric.infDist ((gd q η)^[n] z) (orbit q η p)) atTop (𝓝 0) := h

theorem mem_orbit_self (q η p : ℝ) : p ∈ orbit q η p := ⟨0, rfl⟩

theorem orbit_nonempty (q η p : ℝ) : (orbit q η p).Nonempty := ⟨p, mem_orbit_self q η p⟩

theorem iterate_mem_orbit {q η p x : ℝ} (hx : x ∈ orbit q η p) (n : ℕ) :
    (gd q η)^[n] x ∈ orbit q η p := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨n + k, iterate_add_apply _ _ _ _⟩

theorem mem_orbit_of_infDist {q η p x : ℝ} (hp : 0 < minimalPeriod (gd q η) p)
    (h : Metric.infDist x (orbit q η p) = 0) : x ∈ orbit q η p :=
  ((orbit_finite hp).isClosed.mem_iff_infDist_zero (orbit_nonempty q η p)).2 h

/-- A periodic point in the basin of a cycle is a point of the cycle. -/
theorem mem_orbit_of_periodic {q η p x : ℝ} (hp : 0 < minimalPeriod (gd q η) p)
    (hx : 0 < minimalPeriod (gd q η) x) (hb : x ∈ basin q η p) : x ∈ orbit q η p := by
  apply mem_orbit_of_infDist hp
  have h1 : Tendsto (fun n : ℕ => minimalPeriod (gd q η) x * n) atTop atTop :=
    tendsto_id.const_mul_atTop' hx
  have h2 := (tendsto_of_mem_basin hb).comp h1
  have h3 : ∀ n : ℕ, (gd q η)^[minimalPeriod (gd q η) x * n] x = x := fun n =>
    (isPeriodicPt_minimalPeriod _ x).mul_const n
  simp only [comp_def, h3] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-! ## Following one phase -/

theorem mem_basin_of_phase {q η p z : ℝ} {j : ℕ}
    (h : Tendsto (fun n : ℕ => (gd q η)^[n] z - (gd q η)^[n + j] p) atTop (𝓝 0)) : z ∈ basin q η p := by
  refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun n => ?_) (by simpa using h.abs)
  exact Metric.infDist_le_dist_of_mem ⟨n + j, rfl⟩

/-- Section 1: if the returns to one phase converge to a point of the cycle, the distance of the whole orbit to the
cycle tends to zero. -/
theorem mem_basin_of_subseq {q η p z e : ℝ} {m : ℕ} (hm : 0 < m) (he : e ∈ orbit q η p)
    (h : Tendsto (fun n : ℕ => (gd q η)^[m * n] z) atTop (𝓝 e)) : z ∈ basin q η p := by
  have h1 : ∀ i : ℕ, Tendsto (fun n : ℕ => Metric.infDist ((gd q η)^[m * n + i] z) (orbit q η p)) atTop
      (𝓝 0) := by
    intro i
    have h2 : Tendsto (fun n : ℕ => (gd q η)^[i] ((gd q η)^[m * n] z)) atTop (𝓝 ((gd q η)^[i] e)) :=
      ((continuous_iterate q η i).tendsto e).comp h
    have h3 := ((Metric.continuous_infDist_pt (orbit q η p)).tendsto _).comp h2
    rw [Metric.infDist_zero_of_mem (iterate_mem_orbit he i)] at h3
    refine h3.congr fun n => ?_
    simp only [comp_apply]
    rw [← iterate_add_apply, add_comm]
  change Tendsto _ _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h4 : ∀ i : ℕ, ∃ M : ℕ, ∀ n ≥ M, dist (Metric.infDist ((gd q η)^[m * n + i] z) (orbit q η p)) 0 < ε :=
    fun i => (Metric.tendsto_atTop.1 (h1 i)) ε hε
  choose M hM using h4
  refine ⟨m * ((Finset.range m).sup M + 1), fun n hn => ?_⟩
  have h5 : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  rw [h5]
  apply hM
  have h6 : M (n % m) ≤ (Finset.range m).sup M :=
    Finset.le_sup (f := M) (Finset.mem_range.2 (Nat.mod_lt _ hm))
  have h7 : (Finset.range m).sup M + 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).2 (by rwa [mul_comm])
  omega

/-- For a periodic point `p`, a start is in the basin exactly when its iterates follow those of `p` with some
fixed shift in time, so that the difference tends to zero. -/
theorem basin_iff_phase (q η p z : ℝ) (hp : 0 < minimalPeriod (gd q η) p) :
    z ∈ basin q η p ↔
      ∃ j : ℕ, Tendsto (fun n : ℕ => (gd q η)^[n] z - (gd q η)^[n + j] p) atTop (𝓝 0) := by
  refine ⟨fun h => ?_, fun ⟨j, hj⟩ => mem_basin_of_phase hj⟩
  set F := gd q η with hF
  set O := orbit q η p with hO
  have hfin : O.Finite := orbit_finite hp
  -- a separation constant for the finite set
  obtain ⟨s, hs, hsep⟩ : ∃ s : ℝ, 0 < s ∧ ∀ x ∈ O, ∀ y ∈ O, |x - y| < s → x = y := by
    have hf2 : (O ×ˢ O).Finite := hfin.prod hfin
    by_cases hne : ((O ×ˢ O) \ {x | x.1 = x.2}).Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := Set.exists_min_image _ (fun x : ℝ × ℝ => |x.1 - x.2|) (hf2.sdiff) hne
      refine ⟨|x0.1 - x0.2|, abs_pos.2 (sub_ne_zero.2 hx0.2), fun x hx y hy hxy => ?_⟩
      by_contra hn
      exact absurd (hmin (x, y) ⟨⟨hx, hy⟩, hn⟩) (not_le.2 hxy)
    · refine ⟨1, one_pos, fun x hx y hy _ => ?_⟩
      by_contra hn
      exact hne ⟨(x, y), ⟨hx, hy⟩, hn⟩
  have hc : Continuous F := continuous_gd q η
  -- uniform continuity at the points of the cycle
  obtain ⟨d, hd, hd2, hcont⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ s / 2 ∧ ∀ x ∈ O, ∀ y, |y - x| < d → |F y - F x| < s / 2 := by
    have h1 : ∀ x : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ y, |y - x| < d → |F y - F x| < s / 2 := by
      intro x
      obtain ⟨d, hd, h⟩ := Metric.continuous_iff.1 hc x (s / 2) (by linarith)
      exact ⟨d, hd, fun y hy => h y hy⟩
    choose d hd hd' using h1
    obtain ⟨x0, hx0, hmin⟩ := Set.exists_min_image O d hfin (orbit_nonempty q η p)
    exact ⟨min (d x0) (s / 2), lt_min (hd x0) (by linarith), min_le_right _ _, fun x hx y hy =>
      hd' x y (hy.trans_le ((min_le_left _ _).trans (hmin x hx)))⟩
  have hnear : ∀ y e : ℝ, Metric.infDist y O < e → ∃ x ∈ O, |y - x| < e := fun y e h => by
    obtain ⟨x, hx, h⟩ := (Metric.infDist_lt_iff (orbit_nonempty q η p)).1 h
    exact ⟨x, hx, h⟩
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 (tendsto_of_mem_basin h)) d hd
  have hM' : ∀ n ≥ M, Metric.infDist (F^[n] z) O < d := fun n hn => by
    have := hM n hn
    rwa [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg] at this
  obtain ⟨x, hx, hxM⟩ := hnear _ _ (hM' M le_rfl)
  -- the nearest point moves along the cycle
  have hfollow : ∀ n : ℕ, |F^[M + n] z - F^[n] x| < d := by
    intro n
    induction n with
    | zero => exact hxM
    | succ n ih =>
      obtain ⟨x', hx', h'⟩ := hnear _ _ (hM' (M + (n + 1)) (by omega))
      have h1 : |F (F^[M + n] z) - F (F^[n] x)| < s / 2 := hcont _ (iterate_mem_orbit hx n) _ ih
      have h2 : F^[M + (n + 1)] z = F (F^[M + n] z) := iterate_succ_apply' _ _ _
      have h3 : F^[n + 1] x = F (F^[n] x) := iterate_succ_apply' _ _ _
      have h4 : x' = F^[n + 1] x := by
        refine hsep _ hx' _ (iterate_mem_orbit hx _) ?_
        rw [h2] at h'
        rw [h3]
        have := abs_sub_abs_le_abs_sub (F (F^[M + n] z) - F (F^[n] x)) (F (F^[M + n] z) - x')
        calc |x' - F (F^[n] x)|
            = |(F (F^[M + n] z) - F (F^[n] x)) - (F (F^[M + n] z) - x')| := by congr 1; ring
          _ ≤ |F (F^[M + n] z) - F (F^[n] x)| + |F (F^[M + n] z) - x'| := abs_sub _ _
          _ < s := by linarith
      rwa [h4] at h'
  -- the shift
  obtain ⟨k, hk⟩ := hx
  set m := minimalPeriod F p with hm
  have hper : ∀ i : ℕ, F^[i + m * M] p = F^[i] p := fun i => by
    rw [iterate_add_apply, ((isPeriodicPt_minimalPeriod F p).mul_const M).eq]
  refine ⟨k + (m - 1) * M, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.1 (tendsto_of_mem_basin h)) (min ε (s / 2))
    (lt_min hε (by linarith))
  refine ⟨max M M2, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = M + i := ⟨n - M, by have := le_max_left M M2; omega⟩
  have h1 : F^[M + i + (k + (m - 1) * M)] p = F^[i] x := by
    have e : M + i + (k + (m - 1) * M) = i + k + m * M := by
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hm']
      simp only [Nat.add_sub_cancel]
      ring
    rw [e, hper, iterate_add_apply]
    exact congrArg _ hk
  rw [h1, Real.dist_0_eq_abs]
  have h2 := hM2 (M + i) (le_trans (le_max_right _ _) hn)
  rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg] at h2
  obtain ⟨x', hx', h3⟩ := hnear _ _ h2
  have h4 : x' = F^[i] x := by
    refine hsep _ hx' _ (iterate_mem_orbit ⟨k, hk⟩ _) ?_
    calc |x' - F^[i] x| = |(F^[M + i] z - F^[i] x) - (F^[M + i] z - x')| := by congr 1; ring
      _ ≤ |F^[M + i] z - F^[i] x| + |F^[M + i] z - x'| := abs_sub _ _
      _ < s := by
        have := hfollow i
        have := lt_of_lt_of_le h3 (min_le_right _ _)
        linarith
  rw [h4] at h3
  exact lt_of_lt_of_le h3 (min_le_left _ _)

/-! ## Attracting cycles have open basins -/

theorem basin_iterate_iff {q η p z : ℝ} (n : ℕ) : (gd q η)^[n] z ∈ basin q η p ↔ z ∈ basin q η p := by
  have : ∀ k, Metric.infDist ((gd q η)^[k] ((gd q η)^[n] z)) (orbit q η p) =
      Metric.infDist ((gd q η)^[k + n] z) (orbit q η p) := fun k => by rw [iterate_add_apply]
  change Tendsto _ _ _ ↔ Tendsto _ _ _
  simp only [this]
  exact tendsto_add_atTop_iff_nat (f := fun k => Metric.infDist ((gd q η)^[k] z) (orbit q η p)) n

theorem interior_basin_of_iterate {q η p z : ℝ} (n : ℕ)
    (h : (gd q η)^[n] z ∈ interior (basin q η p)) : z ∈ interior (basin q η p) := by
  rw [mem_interior]
  refine ⟨(gd q η)^[n] ⁻¹' interior (basin q η p), fun y hy => ?_,
    isOpen_interior.preimage (continuous_iterate q η n), h⟩
  exact (basin_iterate_iff n).1 (interior_subset hy)

/-- The basin of a cycle whose multiplier is below one in absolute value is open. -/
theorem basin_open_of_attracting {q η p : ℝ} (hp : 0 < minimalPeriod (gd q η) p)
    (hm : |multiplier q η p| < 1) : IsOpen (basin q η p) := by
  set m := minimalPeriod (gd q η) p with hmdef
  have hfix : (gd q η)^[m] p = p := isPeriodicPt_minimalPeriod _ p
  have hder : HasDerivAt ((gd q η)^[m]) (multiplier q η p) p :=
    (hasDerivAt_iterate q η m p).differentiableAt.hasDerivAt
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hm
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans hκ1.le
  have hev : ∀ᶠ z in 𝓝 p, |(gd q η)^[m] z - p| ≤ κ * |z - p| := by
    have h1 := hder.isLittleO.def (show 0 < κ - |multiplier q η p| by linarith)
    filter_upwards [h1] with z hz
    rw [hfix, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hz
    calc |(gd q η)^[m] z - p|
        = |((gd q η)^[m] z - p - (z - p) * multiplier q η p) + (z - p) * multiplier q η p| := by
          congr 1; ring
      _ ≤ |(gd q η)^[m] z - p - (z - p) * multiplier q η p| + |(z - p) * multiplier q η p| := abs_add_le _ _
      _ ≤ (κ - |multiplier q η p|) * |z - p| + |z - p| * |multiplier q η p| := by
          rw [abs_mul]; gcongr
      _ = κ * |z - p| := by ring
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hit : ∀ z, |z - p| < δ → ∀ n : ℕ, |(gd q η)^[m * n] z - p| ≤ κ ^ n * |z - p| := by
    intro z hz n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : |(gd q η)^[m * n] z - p| < δ :=
        ih.trans_lt ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hκ0 hκ2.le)).trans_lt hz)
      have h2 := hball h1
      have h3 : (gd q η)^[m * (n + 1)] z = (gd q η)^[m] ((gd q η)^[m * n] z) := by
        rw [← iterate_add_apply]; congr 2; ring
      rw [h3]
      calc _ ≤ κ * |(gd q η)^[m * n] z - p| := h2
        _ ≤ κ * (κ ^ n * |z - p|) := by gcongr
        _ = _ := by ring
  have hsub : ∀ z, |z - p| < δ → z ∈ basin q η p := by
    intro z hz
    refine mem_basin_of_subseq hp (mem_orbit_self q η p) ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => hit z hz n) ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ2).mul_const |z - p|
    rwa [zero_mul] at this
  rw [← interior_eq_iff_isOpen]
  refine subset_antisymm interior_subset fun z hz => ?_
  obtain ⟨j, hj⟩ := (basin_iff_phase q η p z hp).1 hz
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hj) δ hδ
  -- a time after `M` at which the phase is `p` itself
  obtain ⟨n, hn, k, hk⟩ : ∃ n, M ≤ n ∧ ∃ k, n + j = m * k := by
    refine ⟨m * (M + j) - j, ?_, M + j, ?_⟩
    · have : M + j ≤ m * (M + j) := Nat.le_mul_of_pos_left _ hp
      omega
    · have : M + j ≤ m * (M + j) := Nat.le_mul_of_pos_left _ hp
      omega
  have h1 := hM n hn
  rw [hk, ((isPeriodicPt_minimalPeriod (gd q η) p).mul_const k).eq, Real.dist_0_eq_abs] at h1
  refine interior_basin_of_iterate n ?_
  rw [mem_interior]
  exact ⟨Metric.ball p δ, fun y hy => hsub y hy, Metric.isOpen_ball, h1⟩

/-! ## Reflection -/

theorem minimalPeriod_reflect (q η z : ℝ) : minimalPeriod (gd (1 - q) η) (-z) = minimalPeriod (gd q η) z := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  unfold IsPeriodicPt IsFixedPt
  rw [iterate_reflect, neg_inj]

theorem infDist_orbit_reflect (q η p x : ℝ) :
    Metric.infDist (-x) (orbit (1 - q) η (-p)) = Metric.infDist x (orbit q η p) := by
  have : orbit (1 - q) η (-p) = (fun y : ℝ => -y) '' orbit q η p := by
    ext y
    simp only [orbit, iterate_reflect, mem_image, mem_range, exists_exists_eq_and]
  rw [this]
  exact Metric.infDist_image (Φ := fun y : ℝ => -y) (Isometry.of_dist_eq fun x y => dist_neg_neg x y)

theorem basin_reflect (q η p z : ℝ) : -z ∈ basin (1 - q) η (-p) ↔ z ∈ basin q η p := by
  change Tendsto _ _ _ ↔ Tendsto _ _ _
  simp only [iterate_reflect, infDist_orbit_reflect]

theorem captures_reflect {q η p : ℝ} (h : Captures q η p) : Captures (1 - q) η (-p) := by
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [h1] with z hz
  rw [← basin_reflect] at hz
  simpa using hz

theorem locked_reflect {q η : ℝ} {N : ℕ} (h : Locked q η N) : Locked (1 - q) η N := by
  obtain ⟨p, hp, hc⟩ := h
  exact ⟨-p, by rw [minimalPeriod_reflect, hp], captures_reflect hc⟩

theorem label_compl {a N : ℕ} (h : Red a N) : ((N - a : ℕ) : ℝ) / N = 1 - (a : ℝ) / N := by
  have : (N : ℝ) ≠ 0 := by have := h.1; positivity
  rw [Nat.cast_sub h.2.2.1.le]
  field_simp

theorem goodSet_reflect {a N : ℕ} (h : Red a N) : goodSet (N - a) N = goodSet a N := by
  ext b
  simp only [goodSet, mem_ofPred_eq, label_compl h]
  refine and_congr_right fun _ => forall₂_congr fun η _ => ⟨fun h1 => ?_, locked_reflect⟩
  have := locked_reflect h1
  rwa [sub_sub_cancel] at this

/-- Complementary labels have the same threshold. -/
theorem threshold_reflection (a N : ℕ) (hred : Red a N) : threshold a N = threshold (N - a) N := by
  unfold threshold
  rw [goodSet_reflect hred]

end LogisticCycles
