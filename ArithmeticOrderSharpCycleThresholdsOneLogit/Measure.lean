/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Branches

/-!
# The basin criterion: full measure

Under the hypotheses `CritData` the basin of the cycle has full Lebesgue measure. This is the second half of the
basin criterion of Section 1. First the interior of the basin is dense: an open set that misses it would have
images that overlap, and all points of the union would be periodic. Then a density point of the complement is
excluded by the bounded distortion of the branches.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

namespace CritData

variable {q η C p : ℝ}

/-- The orbits are bounded: the map cannot leave a large symmetric interval. -/
theorem iterate_bounded (D : CritData q η C p) (x : ℝ) (n : ℕ) :
    |(gd q η)^[n] x| ≤ max |x| (C + η) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [iterate_succ_apply']
    set z := (gd q η)^[n] x
    have hM := le_max_right |x| (C + η)
    obtain ⟨h1, h2⟩ := abs_le.1 ih
    obtain ⟨h3, h4⟩ := D.sub_le_gd z
    rw [abs_le]
    constructor
    · rcases le_total z (-C) with h | h
      · linarith [D.self_lt h]
      · linarith
    · rcases le_total C z with h | h
      · linarith [D.lt_self h]
      · linarith

/-- A point that is not on a critical orbit and not near the cycle keeps a distance from the critical orbit. -/
theorem exists_radius {u : ℕ → ℝ} {O : Set ℝ} {y ε : ℝ} (hε : 0 < ε) (hu : ∀ j, u j ≠ y)
    (hy : ε ≤ Metric.infDist y O) (h : Tendsto (fun j => Metric.infDist (u j) O) atTop (𝓝 0)) :
    ∃ r, 0 < r ∧ ∀ j, r ≤ |u j - y| := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (half_pos hε)))
  have key : ∀ J : ℕ, ∃ r, 0 < r ∧ ∀ j < J, r ≤ |u j - y| := by
    intro J
    induction J with
    | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ J ih =>
      obtain ⟨r, hr, h⟩ := ih
      refine ⟨min r |u J - y|, lt_min hr (abs_pos.2 (sub_ne_zero.2 (hu J))), fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      · exact (min_le_left _ _).trans (h j h')
      · exact min_le_right _ _
  obtain ⟨r, hr, h'⟩ := key J
  refine ⟨min r (ε / 2), lt_min hr (half_pos hε), fun j => ?_⟩
  rcases lt_or_ge j J with hj | hj
  · exact (min_le_left _ _).trans (h' j hj)
  · have h1 := Metric.infDist_le_infDist_add_dist (s := O) (x := y) (y := u j)
    rw [dist_comm, Real.dist_eq] at h1
    have h2 := hJ j hj
    exact (min_le_right _ _).trans (by linarith)

/-- Section 1: a start outside the basin has infinitely many times at which a whole branch of the iterate covers
a fixed interval around the start's image. -/
theorem branch_times (D : CritData q η C p) {x : ℝ} (hx : x ∉ basin q η p) :
    ∃ y r K, 0 < r ∧ 0 < K ∧ 2 * r ≤ Metric.infDist y (orbit q η p) ∧ ∀ δ : ℝ, 0 < δ → ∀ n₀ : ℕ,
      ∃ n ≥ n₀, ∃ a b s, x ∈ Ioo a b ∧ b - a ≤ K ∧ |(gd q η)^[n] x - y| < δ ∧ (s = 1 ∨ s = -1) ∧
        (|(gd q η)^[n] x - y| < r / 2 →
          Branch (fun z => s * ((gd q η)^[n] z - y)) (fun z => s * slopes q η n z) a b r) := by
  set O := orbit q η p with hO
  obtain ⟨ε, hε, hfr⟩ : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ Metric.infDist ((gd q η)^[n] x) O := by
    by_contra h
    push Not at h
    refine hx (?_ : Tendsto _ _ _)
    rw [Metric.tendsto_atTop']
    intro ε hε
    have h1 := h ε hε
    rw [eventually_atTop] at h1
    obtain ⟨N, hN⟩ := h1
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hN n hn.le
  set M := max |x| (C + η) with hM
  have hcomp : IsCompact (Icc (-M) M ∩ {z | ε ≤ Metric.infDist z O}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt O))
  obtain ⟨y, hy, hcl⟩ := hcomp.exists_mapClusterPt_of_frequently (f := fun n : ℕ => (gd q η)^[n] x)
    (l := atTop) (hfr.mono fun n hn => ⟨abs_le.1 (D.iterate_bounded x n), hn⟩)
  have hyε : ε ≤ Metric.infDist y O := hy.2
  have hfreq : ∀ U ∈ 𝓝 y, ∃ᶠ n in atTop, (gd q η)^[n] x ∈ U := fun U hU => hcl.frequently hU
  have hyi : y ∉ interior (basin q η p) := fun h => by
    obtain ⟨n, hn⟩ := (hfreq _ (isOpen_interior.mem_nhds h)).exists
    exact hx ((basin_iterate_iff n).1 (interior_subset hn))
  have hCb := fun c (hc : c ∈ basin q η p) => tendsto_of_mem_basin hc
  obtain ⟨r₁, hr₁, h₁⟩ := exists_radius hε (u := fun j => (gd q η)^[j] C)
    (fun j h => hyi (by have := D.int_right j; rwa [h] at this)) hyε
    (hCb C (interior_subset (D.int_right 0)))
  obtain ⟨r₂, hr₂, h₂⟩ := exists_radius hε (u := fun j => (gd q η)^[j] (-C))
    (fun j h => hyi (by have := D.int_left j; rwa [h] at this)) hyε
    (hCb (-C) (interior_subset (D.int_left 0)))
  obtain ⟨j, hj⟩ := D.exists_lt x
  obtain ⟨b₀, hb₀, hb₀'⟩ := D.preimage_right hj
  obtain ⟨i, hi⟩ := D.exists_gt x
  obtain ⟨a₀, ha₀, ha₀'⟩ := D.preimage_left hi
  set r := min (min r₁ r₂) ε / 2 with hr
  have hr0 : 0 < r := by have := lt_min (lt_min hr₁ hr₂) hε; linarith
  have e1 : 2 * r ≤ r₁ := by
    have : 2 * r = min (min r₁ r₂) ε := by rw [hr]; ring
    rw [this]; exact (min_le_left _ _).trans (min_le_left _ _)
  have e2 : 2 * r ≤ r₂ := by
    have : 2 * r = min (min r₁ r₂) ε := by rw [hr]; ring
    rw [this]; exact (min_le_left _ _).trans (min_le_right _ _)
  have e3 : 2 * r ≤ ε := by
    have : 2 * r = min (min r₁ r₂) ε := by rw [hr]; ring
    rw [this]; exact min_le_right _ _
  refine ⟨y, r, b₀ - a₀, hr0, by linarith, e3.trans hyε, fun δ hδ n₀ => ?_⟩
  obtain ⟨n, hn, hnU⟩ := frequently_atTop.1 (hfreq _ (Metric.ball_mem_nhds y hδ)) (max n₀ (i + j + 1))
  rw [Metric.mem_ball, Real.dist_eq] at hnU
  have hn1 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn2 : i + j + 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨a, b, ha, hax, hxb, hb, hza, hzb, hgap⟩ := exists_gap (continuous_slopes q η n) ha₀ hb₀
    (D.slopes_zero_of (by omega) (Or.inr ha₀')) (D.slopes_zero_of (by omega) (Or.inl hb₀'))
    (fun h => hx (D.basin_of_slopes_zero h))
  have hend : ∀ z, slopes q η n z = 0 → 2 * r ≤ |(gd q η)^[n] z - y| := by
    intro z hz
    obtain ⟨i', -, h | h⟩ := D.interior_of_slopes_zero hz
    · rw [h]; exact e1.trans (h₁ _)
    · rw [h]; exact e2.trans (h₂ _)
  by_cases hsm : |(gd q η)^[n] x - y| < r / 2
  · obtain ⟨s, hs, hB⟩ := exists_branch D.eta (by omega : 0 < n) hr0 hax hxb hgap hsm (hend a hza) (hend b hzb)
    exact ⟨n, hn1, a, b, s, ⟨hax, hxb⟩, by linarith, hnU, hs, fun _ => hB⟩
  · exact ⟨n, hn1, a, b, 1, ⟨hax, hxb⟩, by linarith, hnU, Or.inl rfl, fun h => absurd h hsm⟩

/-- Convergence to a repelling fixed point is only possible by reaching it. -/
theorem eventually_eq_of_expanding {G G' : ℝ → ℝ} {e w : ℝ} (hG : HasDerivAt G (G' e) e) (hfix : G e = e)
    (h : 1 < G' e) (hw : Tendsto (fun m : ℕ => G^[m] w) atTop (𝓝 e)) : ∃ m, G^[m] w = e := by
  by_contra hne
  push Not at hne
  have h1 : ∀ᶠ z in 𝓝[≠] e, 1 < _root_.slope G e z :=
    (hasDerivAt_iff_tendsto_slope.1 hG).eventually (lt_mem_nhds h)
  have h2 : Tendsto (fun m : ℕ => G^[m] w) atTop (𝓝[≠] e) :=
    tendsto_nhdsWithin_iff.2 ⟨hw, Eventually.of_forall hne⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually h1)
  have h3 : ∀ m ≥ N, |G^[m] w - e| ≤ |G^[m + 1] w - e| := by
    intro m hm
    have h4 := hN m hm
    rw [slope_def_field, hfix] at h4
    rw [iterate_succ_apply']
    have h5 : 0 < |G^[m] w - e| := abs_pos.2 (sub_ne_zero.2 (hne m))
    have h6 := h4.trans_le (le_abs_self _)
    rw [abs_div, lt_div_iff₀ h5, one_mul] at h6
    exact h6.le
  have h4 : ∀ k, |G^[N] w - e| ≤ |G^[N + k] w - e| := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (h3 _ (Nat.le_add_right _ _))
  have h5 : Tendsto (fun k : ℕ => |G^[N + k] w - e|) atTop (𝓝 0) := by
    have := ((hw.sub_const e).abs).comp (tendsto_add_atTop_nat N)
    simp only [sub_self, abs_zero] at this
    refine this.congr fun k => ?_
    simp only [comp_apply, add_comm]
  have h6 := ge_of_tendsto' h5 h4
  exact absurd h6 (not_le.2 (abs_pos.2 (sub_ne_zero.2 (hne N))))

/-- The slope of an iterate at a point that this iterate fixes, as a power of the multiplier. -/
theorem slopes_mul_period (q η y : ℝ) (l : ℕ) :
    slopes q η (minimalPeriod (gd q η) y * l) y = multiplier q η y ^ l := by
  rw [multiplier_eq]
  induction l with
  | zero => simp [slopes_zero]
  | succ l ih =>
    have h1 : (gd q η)^[minimalPeriod (gd q η) y * l] y = y :=
      (isPeriodicPt_minimalPeriod (gd q η) y).mul_const l
    rw [Nat.mul_succ, slopes_add, h1, ih, pow_succ]

/-- Section 1: on an interval that is mapped into itself by an increasing iterate and misses the critical orbits,
every point outside the basin is fixed by that iterate. -/
theorem fixed_or_basin (D : CritData q η C p) {W : Set ℝ} {k : ℕ} (hk : 0 < k)
    (hmap : MapsTo ((gd q η)^[2 * k]) W W) (hpos' : ∀ z ∈ W, 0 < slopes q η (2 * k) z)
    (hmono : StrictMonoOn ((gd q η)^[2 * k]) W) {w : ℝ} (hw : w ∈ W) :
    w ∈ basin q η p ∨ (gd q η)^[2 * k] w = w := by
  set G := (gd q η)^[2 * k] with hG
  have hcont : Continuous G := continuous_iterate q η _
  have hmem : ∀ m : ℕ, G^[m] w ∈ W := fun m => hmap.iterate m hw
  have hit : ∀ (m : ℕ) (z : ℝ), G^[m] z = (gd q η)^[2 * k * m] z := fun m z => by rw [hG, ← iterate_mul]
  have hbd : ∀ m : ℕ, |G^[m] w| ≤ max |w| (C + η) := fun m => by rw [hit]; exact D.iterate_bounded w _
  obtain ⟨e, he⟩ : ∃ e, Tendsto (fun m : ℕ => G^[m] w) atTop (𝓝 e) := by
    rcases le_total w (G w) with h | h
    · have hmon : Monotone fun m : ℕ => G^[m] w := by
        refine monotone_nat_of_le_succ fun m => ?_
        induction m with
        | zero => simpa using h
        | succ m ih =>
          simp only [iterate_succ_apply'] at ih ⊢
          exact hmono.monotoneOn (hmem m) (by simpa [iterate_succ_apply'] using hmem (m + 1)) ih
      exact ⟨_, tendsto_atTop_ciSup hmon ⟨max |w| (C + η), by rintro _ ⟨m, rfl⟩; exact (abs_le.1 (hbd m)).2⟩⟩
    · have hmon : Antitone fun m : ℕ => G^[m] w := by
        refine antitone_nat_of_succ_le fun m => ?_
        induction m with
        | zero => simpa using h
        | succ m ih =>
          simp only [iterate_succ_apply'] at ih ⊢
          exact hmono.monotoneOn (by simpa [iterate_succ_apply'] using hmem (m + 1)) (hmem m) ih
      exact ⟨_, tendsto_atTop_ciInf hmon ⟨-max |w| (C + η), by rintro _ ⟨m, rfl⟩; exact (abs_le.1 (hbd m)).1⟩⟩
  have hfix : G e = e := isFixedPt_of_tendsto_iterate he hcont.continuousAt
  have hper : IsPeriodicPt (gd q η) (2 * k) e := hfix
  have hpos : 0 < minimalPeriod (gd q η) e := hper.minimalPeriod_pos (by omega)
  by_cases heO : e ∈ orbit q η p
  · left
    refine mem_basin_of_subseq (m := 2 * k) (by omega) heO (he.congr fun m => hit m w)
  · right
    have hrep := D.repelling hpos heO
    obtain ⟨l, hl⟩ := hper.minimalPeriod_dvd
    have hl0 : l ≠ 0 := by rintro rfl; omega
    have hs : |slopes q η (2 * k) e| = |multiplier q η e| ^ l := by rw [hl, slopes_mul_period, abs_pow]
    have h1 : 1 < |slopes q η (2 * k) e| := hs ▸ one_lt_pow₀ hrep hl0
    have hder := hasDerivAt_iterate q η (2 * k) e
    -- the slope at the limit is nonnegative
    have h2 : 0 ≤ slopes q η (2 * k) e := by
      have h3 : ∀ m : ℕ, 0 ≤ slopes q η (2 * k) (G^[m] w) := fun m => (hpos' _ (hmem m)).le
      exact ge_of_tendsto' (((continuous_slopes q η (2 * k)).tendsto e).comp he) h3
    rw [abs_of_nonneg h2] at h1
    obtain ⟨m, hm⟩ := eventually_eq_of_expanding hder hfix h1 he
    have heW : e ∈ W := hm ▸ hmem m
    have hinj : ∀ j : ℕ, G^[j] w = e → w = e := by
      intro j
      induction j with
      | zero => exact id
      | succ j ih =>
        intro h
        rw [iterate_succ_apply'] at h
        exact ih (hmono.injOn (hmem j) heW (h.trans hfix.symm))
    rw [hinj m hm]
    exact hfix

/-- Section 1: the interior of the basin is dense. -/
theorem dense_interior (D : CritData q η C p) : Dense (interior (basin q η p)) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hdis : ∀ z ∈ U, z ∉ interior (basin q η p) := fun z hz hz' => by
    have : z ∈ U ∩ interior (basin q η p) := ⟨hz, hz'⟩
    rw [hempty] at this; exact this
  obtain ⟨x, hxU, hx⟩ : ∃ x ∈ U, x ∉ basin q η p := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := hUne
    exact hdis z hz (mem_interior.2 ⟨U, h, hU, hz⟩)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  set V := Metric.ball x δ₁ with hV
  have hVpre : IsPreconnected V := (convex_ball x δ₁).isPreconnected
  obtain ⟨y, r, K, hr, hK, -, htimes⟩ := D.branch_times hx
  set ρ := min (r / 2) (r * δ₁ / (2 * K)) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  -- the image of the ball contains a ball of fixed radius
  have hcover : ∀ n, |(gd q η)^[n] x - y| < ρ / 2 → (∃ a b s, x ∈ Ioo a b ∧ b - a ≤ K ∧ (s = 1 ∨ s = -1) ∧
      Branch (fun z => s * ((gd q η)^[n] z - y)) (fun z => s * slopes q η n z) a b r) →
      Metric.ball y (ρ / 2) ⊆ (gd q η)^[n] '' V := by
    rintro n hn ⟨a, b, s, hxab, hab, hs, B⟩ w hw
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have habs : ∀ u : ℝ, |s * u| = |u| := fun u => by
      rcases hs with rfl | rfl
      · rw [one_mul]
      · rw [neg_one_mul, abs_neg]
    have hr2 : ρ ≤ r / 2 := min_le_left _ _
    have h1 : |w - (gd q η)^[n] x| < ρ := by
      have := abs_sub_le w y ((gd q η)^[n] x)
      rw [abs_sub_comm y] at this
      linarith
    obtain ⟨z, hz, hz', hz''⟩ := B.cover (x := x) (w := s * (w - y)) hxab
      (by simp only [habs]; linarith)
      (by simp only [← mul_sub, habs, sub_sub_sub_cancel_right]; linarith)
    have h2 : (gd q η)^[n] z = w := by
      have h3 : s * (s * ((gd q η)^[n] z - y)) = s * (s * (w - y)) := by rw [hz']
      rw [← mul_assoc, ← mul_assoc, hs2, one_mul, one_mul] at h3
      linarith
    refine ⟨z, ?_, h2⟩
    simp only [← mul_sub, habs, sub_sub_sub_cancel_right] at hz''
    rw [hV, Metric.mem_ball, Real.dist_eq]
    have h4 : |w - (gd q η)^[n] x| < r * δ₁ / (2 * K) := h1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    have h5 : 2 * (b - a) * |w - (gd q η)^[n] x| ≤ 2 * K * |w - (gd q η)^[n] x| := by gcongr
    have h6 : r * |z - x| < r * δ₁ := by linarith
    exact lt_of_mul_lt_mul_left h6 hr.le
  have hr2 : ρ / 2 < r / 2 := by have : ρ ≤ r / 2 := min_le_left _ _; linarith
  obtain ⟨i, -, a, b, s, h1, h2, h3, h4, h5⟩ := htimes (ρ / 2) (half_pos hρ0) 0
  have hci := hcover i h3 ⟨a, b, s, h1, h2, h4, h5 (h3.trans hr2)⟩
  obtain ⟨i', hi', a, b, s, h1, h2, h3, h4, h5⟩ := htimes (ρ / 2) (half_pos hρ0) (i + 1)
  have hci' := hcover i' h3 ⟨a, b, s, h1, h2, h4, h5 (h3.trans hr2)⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ i' = i + k := ⟨i' - i, by omega, by omega⟩
  -- the union of the images along the progression
  set W := ⋃ j : ℕ, (gd q η)^[i + j * k] '' V with hW
  have hyb : y ∈ Metric.ball y (ρ / 2) := Metric.mem_ball_self (half_pos hρ0)
  have hWpre : IsPreconnected W := by
    refine IsPreconnected.iUnion_of_chain (fun j => hVpre.image _ (continuous_iterate q η _).continuousOn)
      fun j => ?_
    have e : Order.succ j = j + 1 := rfl
    rw [e]
    obtain ⟨u, hu, hu'⟩ := hci hyb
    obtain ⟨v, hv, hv'⟩ := hci' hyb
    refine ⟨(gd q η)^[j * k] y, ⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩
    · rw [add_comm, iterate_add_apply, hu']
    · rw [show i + (j + 1) * k = j * k + (i + k) by ring, iterate_add_apply, hv']
  have hWord : W.OrdConnected := hWpre.ordConnected
  have hWint : ∀ z ∈ W, z ∉ interior (basin q η p) := by
    intro z hz h
    obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hz
    exact hdis u (hball hu) (interior_basin_of_iterate _ h)
  have hWne : ∀ n, ∀ z ∈ W, slopes q η n z ≠ 0 := by
    intro n z hz h
    obtain ⟨i', -, h' | h'⟩ := D.interior_of_slopes_zero h
    · exact hWint z hz (interior_basin_of_iterate n (h' ▸ D.int_right _))
    · exact hWint z hz (interior_basin_of_iterate n (h' ▸ D.int_left _))
  have hmap : MapsTo ((gd q η)^[k]) W W := by
    intro z hz
    obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hz
    refine mem_iUnion.2 ⟨j + 1, u, hu, ?_⟩
    rw [show i + (j + 1) * k = k + (i + j * k) by ring, iterate_add_apply]
  have hmap2 : MapsTo ((gd q η)^[2 * k]) W W := by
    rw [two_mul, iterate_add]; exact hmap.comp hmap
  have hpos : ∀ z ∈ W, 0 < slopes q η (2 * k) z := by
    intro z hz
    rw [two_mul, slopes_add]
    rcases iterate_strict hWord k (hWne k) with h | h
    · exact mul_pos (h.1 z hz) (h.1 _ (hmap hz))
    · exact mul_pos_of_neg_of_neg (h.1 z hz) (h.1 _ (hmap hz))
  have hmono : StrictMonoOn ((gd q η)^[2 * k]) W := by
    rcases iterate_strict hWord (2 * k) (hWne _) with h | h
    · exact h.2
    · exact absurd (h.1 _ (mem_iUnion.2 ⟨0, by simpa using hci hyb⟩))
        (not_lt.2 (hpos _ (mem_iUnion.2 ⟨0, by simpa using hci hyb⟩)).le)
  have hsub : Metric.ball y (ρ / 2) ⊆ W := fun z hz =>
    mem_iUnion.2 ⟨0, by have := hci hz; rwa [zero_mul, add_zero]⟩
  -- all points of the ball are fixed by the iterate
  have hid : ∀ z ∈ Metric.ball y (ρ / 2), (gd q η)^[2 * k] z = z := by
    intro z hz
    by_contra hne
    refine hWint z (hsub hz) (mem_interior.2
      ⟨Metric.ball y (ρ / 2) ∩ {z | (gd q η)^[2 * k] z ≠ z}, fun u hu => ?_, ?_, hz, hne⟩)
    · exact (D.fixed_or_basin hk hmap2 hpos hmono (hsub hu.1)).resolve_right hu.2
    · exact Metric.isOpen_ball.inter (isOpen_ne_fun (continuous_iterate q η _) continuous_id)
  have hone : ∀ z ∈ Metric.ball y (ρ / 2), slopes q η (2 * k) z = 1 := by
    intro z hz
    have h1 : (gd q η)^[2 * k] =ᶠ[𝓝 z] id :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hid
    exact (hasDerivAt_iterate q η (2 * k) z).unique ((hasDerivAt_id z).congr_of_eventuallyEq h1)
  have hy' : y + ρ / 4 ∈ Metric.ball y (ρ / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  obtain ⟨n', hn'⟩ : ∃ n', 2 * k = n' + 1 := ⟨2 * k - 1, by omega⟩
  have h6 := slopes_mul_lt D.eta hWord n' (hn' ▸ hWne (2 * k)) (hsub hyb) (hsub hy') (by linarith)
  rw [← hn', hone _ hyb, hone _ hy', hid _ hyb, hid _ hy'] at h6
  linarith

theorem measurableSet_basin (q η p : ℝ) : MeasurableSet (basin q η p) :=
  measurableSet_tendsto (𝓝 0)
    fun n => ((Metric.continuous_infDist_pt _).comp (continuous_iterate q η n)).measurable

/-- Section 1: near a start outside the basin there are arbitrarily short intervals that contain it and in which
the basin has at least a fixed part of the length. -/
theorem exists_short (D : CritData q η C p) {x : ℝ} (hx : x ∉ basin q η p) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ d₀ : ℝ, 0 < d₀ → ∃ α β u v, α < β ∧ β - α < d₀ ∧ x ∈ Icc α β ∧ α ≤ u ∧ u ≤ v ∧ v ≤ β ∧
      θ * (β - α) ≤ v - u ∧ Icc u v ⊆ basin q η p := by
  obtain ⟨y, r, K, hr, hK, hrO, htimes⟩ := D.branch_times hx
  obtain ⟨c, hcI, hcb⟩ := D.dense_interior.exists_mem_open (Metric.isOpen_ball (x := y) (ε := r))
    ⟨y, Metric.mem_ball_self hr⟩
  obtain ⟨l, hl, hlsub⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter Metric.isOpen_ball) c ⟨hcI, hcb⟩
  refine ⟨l / (10 * r), by positivity, fun d₀ hd₀ => ?_⟩
  obtain ⟨z, hzI, hzb⟩ := D.dense_interior.exists_mem_open (Metric.isOpen_ball (x := x) (ε := d₀ / 20))
    ⟨x, Metric.mem_ball_self (by linarith)⟩
  rw [Metric.mem_ball, Real.dist_eq] at hzb
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((tendsto_of_mem_basin (interior_subset hzI)).eventually (gt_mem_nhds hr))
  obtain ⟨n, hn, a, b, s, hxab, -, hsm, hs, hB⟩ := htimes (r / 2) (half_pos hr) n₀
  have B := hB hsm
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : ∀ u : ℝ, |s * u| = |u| := fun u => by
    rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, abs_neg]
  obtain ⟨α, β, haα, hαβ, hβb, hα, hβ, hval, hlip⟩ := B.middle
  have hαI : α ∈ Ioo a b := ⟨haα, hαβ.trans hβb⟩
  have hβI : β ∈ Ioo a b := ⟨haα.trans hαβ, hβb⟩
  have hHx : |s * ((gd q η)^[n] x - y)| < r / 2 := by rw [habs]; exact hsm
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hHx
  have hαx : α < x := (B.lt_iff hαI hxab).1 (by linarith)
  have hxβ : x < β := (B.lt_iff hxab hβI).1 (by linarith)
  have hxI : x ∈ Icc α β := ⟨hαx.le, hxβ.le⟩
  have h1 := hlip α ⟨le_rfl, hαβ.le⟩ x hxI hαx.le
  have h2 := hlip x hxI β ⟨hαβ.le, le_rfl⟩ hxβ.le
  have h3 : 0 < β - α := by linarith
  rw [hα] at h1
  rw [hβ] at h2
  have h4 : β - α ≤ 20 * (x - α) := by
    have : (β - α) * (r / 2) ≤ 10 * r * (x - α) := le_trans (by gcongr; linarith) h1
    nlinarith
  have h5 : β - α ≤ 20 * (β - x) := by
    have : (β - α) * (r / 2) ≤ 10 * r * (β - x) := le_trans (by gcongr; linarith) h2
    nlinarith
  have hshort : β - α < d₀ := by
    by_contra h
    push Not at h
    obtain ⟨h6, h7⟩ := abs_lt.1 hzb
    have h8 := hval z ⟨by linarith, by linarith⟩
    simp only [habs] at h8
    have h9 := Metric.infDist_le_infDist_add_dist (s := orbit q η p) (x := y) (y := (gd q η)^[n] z)
    rw [dist_comm, Real.dist_eq] at h9
    linarith [hn₀ n hn]
  -- the part with values near the point c
  have hcr : ∀ w, |w - c| < l → w ∈ interior (basin q η p) ∧ |w - y| < r := fun w hw => by
    have := hlsub (Metric.mem_ball.2 (by rwa [Real.dist_eq]) : w ∈ Metric.ball c l)
    exact ⟨this.1, by have := Metric.mem_ball.1 this.2; rwa [Real.dist_eq] at this⟩
  have hw1 : |s * (c - y) - l / 2| < r := by
    have := (hcr (c - s * (l / 2)) (by
      rw [sub_sub_cancel_left, abs_neg, habs, abs_of_pos (by linarith)]; linarith)).2
    rw [← habs] at this
    have e : s * (c - s * (l / 2) - y) = s * (c - y) - s * s * (l / 2) := by ring
    rwa [e, hs2, one_mul] at this
  have hw2 : |s * (c - y) + l / 2| < r := by
    have := (hcr (c + s * (l / 2)) (by
      rw [add_sub_cancel_left, habs, abs_of_pos (by linarith)]; linarith)).2
    rw [← habs] at this
    have e : s * (c + s * (l / 2) - y) = s * (c - y) + s * s * (l / 2) := by ring
    rwa [e, hs2, one_mul] at this
  obtain ⟨hw11, hw12⟩ := abs_lt.1 hw1
  obtain ⟨hw21, hw22⟩ := abs_lt.1 hw2
  obtain ⟨u, huI, hu⟩ := B.exists_eq (w := s * (c - y) - l / 2) (by linarith) (by linarith)
  obtain ⟨v, hvI, hv⟩ := B.exists_eq (w := s * (c - y) + l / 2) (by linarith) (by linarith)
  have hαu : α < u := (B.lt_iff hαI huI).1 (by simp only [hα, hu]; linarith)
  have huv : u < v := (B.lt_iff huI hvI).1 (by simp only [hv, hu]; linarith)
  have hvβ : v < β := (B.lt_iff hvI hβI).1 (by simp only [hβ, hv]; linarith)
  refine ⟨α, β, u, v, hαβ, hshort, hxI, hαu.le, huv.le, hvβ.le, ?_, fun w hw => ?_⟩
  · have := hlip u ⟨hαu.le, (huv.trans hvβ).le⟩ v ⟨(hαu.trans huv).le, hvβ.le⟩ huv.le
    simp only [hu, hv] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · have hwI : w ∈ Ioo a b := ⟨huI.1.trans_le hw.1, hw.2.trans_lt hvI.2⟩
    have h6 := B.strict.monotoneOn (Ioo_subset_Icc_self huI) (Ioo_subset_Icc_self hwI) hw.1
    have h7 := B.strict.monotoneOn (Ioo_subset_Icc_self hwI) (Ioo_subset_Icc_self hvI) hw.2
    simp only [hu, hv] at h6 h7
    refine (basin_iterate_iff n).1 (interior_subset (hcr _ ?_).1)
    rw [← habs, show s * ((gd q η)^[n] w - c) = s * ((gd q η)^[n] w - y) - s * (c - y) by ring, abs_lt]
    constructor <;> linarith

/-- The basin criterion of Section 1: the basin has full measure. -/
theorem captures (D : CritData q η C p) : Captures q η p := by
  set A := (basin q η p)ᶜ with hA
  have hAm : MeasurableSet A := (measurableSet_basin q η p).compl
  by_contra hcap
  have hA0 : volume A ≠ 0 := hcap
  have hne : (volume.restrict A) ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  have : NeZero (volume.restrict A) := ⟨hne⟩
  obtain ⟨x, hxd, hxA⟩ := ((IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure ℝ))
    A 1).and (ae_restrict_mem hAm)).exists
  obtain ⟨θ, hθ, hshort⟩ := D.exists_short hxA
  choose α β u v h1 h2 h3 h4 h5 h6 h7 h8 using fun m : ℕ => hshort (1 / ((m : ℝ) + 1)) (by positivity)
  have hball : ∀ m, Metric.closedBall ((α m + β m) / 2) ((β m - α m) / 2) = Icc (α m) (β m) := fun m => by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
  have hlim := hxd (l := atTop) (fun m => (α m + β m) / 2) (fun m => (β m - α m) / 2)
    (tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun m => by linarith [h1 m])
      (fun m => (by linarith [h1 m, h2 m] : (β m - α m) / 2 ≤ 1 / ((m : ℝ) + 1)))
      tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun m => by
        change 0 < _; linarith [h1 m]⟩)
    (Eventually.of_forall fun m => by rw [one_mul, hball]; exact h3 m)
  simp only [hball] at hlim
  have hbound : ∀ m, volume (A ∩ Icc (α m) (β m)) / volume (Icc (α m) (β m)) ≤ ENNReal.ofReal (1 - θ) := by
    intro m
    have h9 : 0 < β m - α m := by linarith [h1 m]
    have h10 : A ∩ Icc (α m) (β m) ⊆ Icc (α m) (β m) \ Icc (u m) (v m) := fun z hz =>
      ⟨hz.2, fun h => hz.1 (h8 m h)⟩
    have h11 : volume (Icc (α m) (β m) \ Icc (u m) (v m)) = ENNReal.ofReal ((β m - α m) - (v m - u m)) := by
      rw [measure_sdiff (Icc_subset_Icc (h4 m) (h6 m)) measurableSet_Icc.nullMeasurableSet (by simp),
        Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_sub _ (by linarith [h5 m])]
    rw [Real.volume_Icc]
    refine ENNReal.div_le_of_le_mul ?_
    calc volume (A ∩ Icc (α m) (β m)) ≤ _ := measure_mono h10
      _ = ENNReal.ofReal ((β m - α m) - (v m - u m)) := h11
      _ ≤ ENNReal.ofReal ((1 - θ) * (β m - α m)) := ENNReal.ofReal_le_ofReal (by linarith [h7 m])
      _ = _ := ENNReal.ofReal_mul' h9.le
  have h12 := le_of_tendsto' hlim hbound
  have h13 : ENNReal.ofReal (1 - θ) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  exact absurd h12 (not_le.2 h13)

end CritData

end LogisticCycles
