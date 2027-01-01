/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Examples
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Measure

/-!
# Convergence, countable basins, and the two-point case

General facts on convergence, on the critical point and on countable basins, and then the label `1/2` of Section 2.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

/-! ## General facts -/

/-- Iterates converge to a point of a compact invariant set when each step brings them strictly closer to it. -/
theorem tendsto_of_closer {G : ℝ → ℝ} (hG : Continuous G) {K : Set ℝ} (hK : IsCompact K) (hmap : MapsTo G K K)
    {e : ℝ} (hc : ∀ z ∈ K, z ≠ e → |G z - e| < |z - e|) (hfix : G e = e) {z : ℝ} (hz : z ∈ K) :
    Tendsto (fun m : ℕ => G^[m] z) atTop (𝓝 e) := by
  have hmem : ∀ m : ℕ, G^[m] z ∈ K := fun m => hmap.iterate m hz
  have hanti : Antitone fun m : ℕ => |G^[m] z - e| := by
    refine antitone_nat_of_succ_le fun m => ?_
    rw [iterate_succ_apply']
    by_cases h : G^[m] z = e
    · rw [h, hfix]
    · exact (hc _ (hmem m) h).le
  have hl := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  set l := ⨅ m : ℕ, |G^[m] z - e| with hldef
  obtain ⟨y, hyK, φ, hφ, hy⟩ := hK.tendsto_subseq hmem
  have h1 : |y - e| = l :=
    tendsto_nhds_unique ((hy.sub_const e).abs) (hl.comp hφ.tendsto_atTop)
  have h2 : |G y - e| = l := by
    have h3 := ((((hG.tendsto y).comp hy).sub_const e).abs)
    refine tendsto_nhds_unique h3 ?_
    refine ((hl.comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop).congr fun k => ?_
    simp only [comp_apply, iterate_succ_apply']
  have h3 : y = e := by
    by_contra h
    exact absurd (hc y hyK h) (by rw [h1, h2]; exact lt_irrefl _)
  have h4 : l = 0 := by rw [← h1, h3, sub_self, abs_zero]
  rw [h4] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  exact hl

/-- For a step size above four there is a positive critical point. -/
theorem exists_crit {η : ℝ} (hη : 4 < η) : ∃ C : ℝ, 0 < C ∧ slope η C = 0 := by
  have h1 : 1 < η / 4 := by linarith
  have h2 : 1 < √(η / 4) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  refine ⟨2 * Real.arcosh √(η / 4), by linarith [Real.arcosh_pos h2], ?_⟩
  rw [slope_eq_cosh, mul_div_cancel_left₀ _ (two_ne_zero), Real.cosh_arcosh h2.le, Real.sq_sqrt (by linarith)]
  field_simp
  ring

/-- Section 6: only countably many starts reach a given point, since the map is injective on three intervals. -/
theorem countable_fiber {q η : ℝ} (hη : 4 < η) (y : ℝ) : {z | gd q η z = y}.Countable := by
  obtain ⟨C, hC, hsC⟩ := exists_crit hη
  have hne : ∀ z, z ≠ C → z ≠ -C → slope η z ≠ 0 := fun z h1 h2 h => by
    rcases abs_eq_of_slope_zero (by linarith) hsC h with h' | h'
    · exact h1 h'
    · exact h2 h'
  have h1 : InjOn (gd q η) (Iio (-C)) :=
    fun _ hx _ hy he => by_contra fun hd => gd_injOn hη ordConnected_Iio (fun z hz => hne z (by linarith [mem_Iio.1 hz]) (ne_of_lt hz)) hx hy hd he
  have h2 : InjOn (gd q η) (Ioo (-C) C) :=
    fun _ hx _ hy he => by_contra fun hd => gd_injOn hη ordConnected_Ioo (fun z hz => hne z (ne_of_lt hz.2) (ne_of_gt hz.1)) hx hy hd he
  have h3 : InjOn (gd q η) (Ioi C) :=
    fun _ hx _ hy he => by_contra fun hd => gd_injOn hη ordConnected_Ioi (fun z hz => hne z (ne_of_gt hz) (by linarith [mem_Ioi.1 hz])) hx hy hd he
  have hs : ∀ I : Set ℝ, InjOn (gd q η) I → ({z | gd q η z = y} ∩ I).Countable := fun I hI =>
    Set.Subsingleton.countable fun u hu v hv => hI hu.2 hv.2 (hu.1.trans hv.1.symm)
  refine Set.Countable.mono (fun z hz => ?_) ((((hs _ h1).union (hs _ h2)).union (hs _ h3)).union
    ((Set.countable_singleton C).union (Set.countable_singleton (-C))))
  rcases lt_trichotomy z (-C) with h | h | h
  · exact Or.inl (Or.inl (Or.inl ⟨hz, h⟩))
  · exact Or.inr (Or.inr h)
  · rcases lt_trichotomy z C with h' | h' | h'
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h, h'⟩))
    · exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr ⟨hz, h'⟩)

theorem countable_preimage {q η : ℝ} (hη : 4 < η) (n : ℕ) (y : ℝ) : {z | (gd q η)^[n] z = y}.Countable := by
  induction n generalizing y with
  | zero => exact (Set.countable_singleton y).mono fun z hz => hz
  | succ n ih =>
    have : {z | (gd q η)^[n + 1] z = y} ⊆ ⋃ w ∈ {w | gd q η w = y}, {z | (gd q η)^[n] z = w} := by
      intro z hz
      rw [mem_ofPred_eq, iterate_succ_apply'] at hz
      exact mem_biUnion (show (gd q η)^[n] z ∈ {w | gd q η w = y} from hz) rfl
    exact ((countable_fiber hη y).biUnion fun w _ => ih w).mono this

/-- Section 6: a strictly repelling cycle attracts only countably many starts. -/
theorem countable_basin {q η p : ℝ} (hη : 4 < η) (hp : 0 < minimalPeriod (gd q η) p)
    (hm : ∀ x ∈ orbit q η p, 1 < |multiplier q η x|) : (basin q η p).Countable := by
  have hsub : basin q η p ⊆ ⋃ e ∈ orbit q η p, ⋃ n : ℕ, {z | (gd q η)^[n] z = e} := by
    intro z hz
    obtain ⟨j, hj⟩ := (basin_iff_phase q η p z hp).1 hz
    set P := minimalPeriod (gd q η) p with hP
    set e := (gd q η)^[j] p with he
    have heO : e ∈ orbit q η p := ⟨j, rfl⟩
    have hper : IsPeriodicPt (gd q η) P e := (isPeriodicPt_minimalPeriod (gd q η) p).apply_iterate j
    have hepos : 0 < minimalPeriod (gd q η) e := hper.minimalPeriod_pos hp
    obtain ⟨l, hl⟩ := hper.minimalPeriod_dvd
    have hl0 : l ≠ 0 := by rintro rfl; omega
    have hs : 1 < slopes q η (2 * P) e := by
      have h1 : 2 * P = minimalPeriod (gd q η) e * (2 * l) := by rw [hl]; ring
      rw [h1, CritData.slopes_mul_period, pow_mul, ← sq_abs]
      have h2 := hm e heO
      exact one_lt_pow₀ (one_lt_pow₀ h2 two_ne_zero) hl0
    have hfix : (gd q η)^[2 * P] e = e := by
      have := hper.const_mul 2
      exact this
    have hlim : Tendsto (fun m : ℕ => ((gd q η)^[2 * P])^[m] z) atTop (𝓝 e) := by
      have h1 : Tendsto (fun m : ℕ => 2 * P * m) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
      have h2 := (hj.comp h1).add_const e
      rw [zero_add] at h2
      refine h2.congr fun m => ?_
      simp only [comp_apply]
      have h3 : (gd q η)^[2 * P * m + j] p = e := by
        rw [iterate_add_apply]
        have := (hper.const_mul 2).mul_const m
        exact this
      rw [h3, sub_add_cancel, ← iterate_mul]
    obtain ⟨m, hm'⟩ := CritData.eventually_eq_of_expanding (hasDerivAt_iterate q η (2 * P) e) hfix hs hlim
    rw [← iterate_mul] at hm'
    exact mem_biUnion heO (mem_iUnion.2 ⟨_, hm'⟩)
  refine Set.Countable.mono hsub ?_
  exact ((countable_range _).biUnion fun e _ => countable_iUnion fun n => countable_preimage hη n e)

/-- Section 6: if every cycle of least period `N` is strictly repelling, the step size is not `N`-locked. -/
theorem not_locked_of_repelling {q η : ℝ} {N : ℕ} (hη : 4 < η) (hN : 0 < N)
    (h : ∀ x, minimalPeriod (gd q η) x = N → 1 < |multiplier q η x|) : ¬ Locked q η N := by
  rintro ⟨p, hp, hcap⟩
  have hp0 : 0 < minimalPeriod (gd q η) p := by omega
  have h1 : (basin q η p).Countable := by
    refine countable_basin hη hp0 ?_
    rintro _ ⟨j, rfl⟩
    exact h _ (by rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1 hp0) j, hp])
  have h2 : volume (basin q η p) = 0 := h1.measure_zero _
  have h3 : volume (basin q η p)ᶜ = 0 := hcap
  have h4 : volume (univ : Set ℝ) ≤ 0 := by
    rw [← union_compl_self (basin q η p)]
    exact (measure_union_le _ _).trans (by rw [h2, h3, add_zero])
  simp at h4

/-! ## The label one half -/

theorem mul_deriv_sig_lt {z : ℝ} (hz : 0 < z) : z * (sig z * (1 - sig z)) < sig z - 1 / 2 := by
  have hc := Real.cosh_pos (z / 2)
  have h1 : sig z - 1 / 2 = Real.sinh (z / 2) / (2 * Real.cosh (z / 2)) := by
    rw [sig_eq, ← Real.cosh_add_sinh]; field_simp; ring
  rw [sig_mul_eq, h1, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 : z / 2 < Real.sinh (z / 2) := Real.self_lt_sinh_iff.2 (by linarith)
  have h3 := Real.one_le_cosh (z / 2)
  have h4 : z / 2 < Real.sinh (z / 2) * Real.cosh (z / 2) := by nlinarith
  nlinarith

/-- Section 2: the quotient `(σ(z) - 1/2) / z` decreases strictly on the positive axis. -/
theorem ratio_strictAnti : StrictAntiOn (fun z => (sig z - 1 / 2) / z) (Ioi 0) := by
  have hd : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt (fun z => (sig z - 1 / 2) / z)
      ((sig z * (1 - sig z) * z - (sig z - 1 / 2) * 1) / z ^ 2) z := fun z hz =>
    ((hasDerivAt_sig z).sub_const _).fun_div (hasDerivAt_id' z) (ne_of_gt hz)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    fun z hz => ?_
  rw [interior_Ioi] at hz
  rw [(hd z hz).deriv]
  have := mul_deriv_sig_lt (mem_Ioi.1 hz)
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hz 2)

/-- Section 2: the point `s₀` and its properties. -/
theorem exists_half_point {η : ℝ} (hη : 8 < η) : ∃ s : ℝ, 0 < s ∧ gd (1 / 2) η s = -s ∧ |slope η s| < 1 ∧
    ∀ z, 0 < z → z ≠ s → |-gd (1 / 2) η z - s| < |z - s| := by
  have hd : HasDerivAt (fun z => η * (sig z - 1 / 2) - 2 * z) (η * (sig 0 * (1 - sig 0)) - 2) 0 := by
    have := (((hasDerivAt_sig 0).sub_const (1 / 2)).const_mul η).fun_sub ((hasDerivAt_id' (0 : ℝ)).const_mul 2)
    rwa [mul_one] at this
  obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z, 0 < z ∧ 0 < η * (sig z - 1 / 2) - 2 * z := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds (show 0 < _ by
      rw [sig_zero]; linarith))
    have h2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < _root_.slope (fun z => η * (sig z - 1 / 2) - 2 * z) 0 z :=
      h1.filter_mono (nhdsWithin_mono (0 : ℝ) fun x hx => ne_of_gt hx)
    obtain ⟨z, hz, hz0⟩ := (h2.and self_mem_nhdsWithin).exists
    refine ⟨z, hz0, ?_⟩
    rw [slope_def_field, sig_zero] at hz
    simp only [sub_self, mul_zero, sub_zero] at hz
    have := mul_pos hz (mem_Ioi.1 hz0)
    rwa [div_mul_cancel₀ _ (ne_of_gt hz0)] at this
  have hsig : ∀ z, sig z < 1 := fun z => by have := sig_pos (-z); rw [sig_neg] at this; linarith
  have hneg : η * (sig (max z₁ η) - 1 / 2) - 2 * max z₁ η < 0 := by
    have := hsig (max z₁ η)
    have h2 := le_max_right z₁ η
    nlinarith
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' (le_max_left z₁ η)
    (f := fun z => η * (sig z - 1 / 2) - 2 * z)
    ((((continuous_sig.sub continuous_const).const_mul η).sub (continuous_const.mul continuous_id)).continuousOn)
    ⟨hneg.le, hz₁'.le⟩
  have hs0 : 0 < s := hz₁.trans_le hs.1
  simp only at hs'
  have hη0 : 0 < η := by linarith
  have hbelow : ∀ z, 0 < z → z < s → 2 * z < η * (sig z - 1 / 2) := fun z hz hzs => by
    have := ratio_strictAnti (mem_Ioi.2 hz) (mem_Ioi.2 hs0) hzs
    simp only at this
    rw [div_lt_div_iff₀ hs0 hz] at this
    have h1 : η * ((sig s - 1 / 2) * z) < η * ((sig z - 1 / 2) * s) := by gcongr
    have h2 : (2 * z) * s < (η * (sig z - 1 / 2)) * s := by nlinarith
    exact lt_of_mul_lt_mul_right h2 hs0.le
  have habove : ∀ z, s < z → η * (sig z - 1 / 2) < 2 * z := fun z hzs => by
    have hz : 0 < z := hs0.trans hzs
    have := ratio_strictAnti (mem_Ioi.2 hs0) (mem_Ioi.2 hz) hzs
    simp only at this
    rw [div_lt_div_iff₀ hz hs0] at this
    have h1 : η * ((sig z - 1 / 2) * s) < η * ((sig s - 1 / 2) * z) := by gcongr
    have h2 : (η * (sig z - 1 / 2)) * s < (2 * z) * s := by nlinarith
    exact lt_of_mul_lt_mul_right h2 hs0.le
  have hG : ∀ z, -gd (1 / 2) η z = η * (sig z - 1 / 2) - z := fun z => by unfold gd; ring
  refine ⟨s, hs0, ?_, ?_, fun z hz hne => ?_⟩
  · have := hG s; linarith
  · have h1 := mul_deriv_sig_lt hs0
    have h2 : 0 < sig s * (1 - sig s) := mul_pos (sig_pos s) (by linarith [hsig s])
    have h3 : s * (η * (sig s * (1 - sig s))) < s * 2 := by nlinarith
    have h4 := lt_of_mul_lt_mul_left h3 hs0.le
    have h5 : 0 < η * (sig s * (1 - sig s)) := by positivity
    unfold slope
    rw [abs_lt]; constructor <;> linarith
  · rw [hG]
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hbelow z hz h
      have h2 : η * (sig z - 1 / 2) < η * (sig s - 1 / 2) := by
        have := sig_strictMono h; gcongr
      rw [abs_of_neg (by linarith : z - s < 0), abs_lt]; constructor <;> linarith
    · have h1 := habove z h
      have h2 : η * (sig s - 1 / 2) < η * (sig z - 1 / 2) := by
        have := sig_strictMono h; gcongr
      rw [abs_of_pos (by linarith : 0 < z - s), abs_lt]; constructor <;> linarith

/-- Section 2: above the step size eight the two-cycle attracts almost every start. -/
theorem half_cycle {η : ℝ} (hη : 8 < η) : ∃ p : ℝ, minimalPeriod (gd (1 / 2) η) p = 2 ∧
    |multiplier (1 / 2) η p| < 1 ∧ Captures (1 / 2) η p ∧ SignCount (1 / 2) η p 1 2 ∧
    ∀ x : ℝ, 0 < minimalPeriod (gd (1 / 2) η) x → x ∉ orbit (1 / 2) η p → 1 < |multiplier (1 / 2) η x| := by
  obtain ⟨s, hs, hFs, hslope, hcl⟩ := exists_half_point hη
  obtain ⟨C, hC, hsC⟩ := exists_crit (by linarith : 4 < η)
  have hη0 : 0 < η := by linarith
  set F := gd (1 / 2) η with hF
  have hodd : ∀ z, F (-z) = -F z := gd_half_neg η
  have hFs' : F (-s) = s := by rw [hodd, hFs, neg_neg]
  have h2 : F^[2] s = s := by simp only [iterate_succ_apply, iterate_zero_apply]; rw [hFs, hFs']
  have hmin : minimalPeriod F s = 2 := by
    have hdvd : minimalPeriod F s ∣ 2 := IsPeriodicPt.minimalPeriod_dvd h2
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
    · rw [minimalPeriod_eq_one_iff_isFixedPt] at h
      have : F s = s := h
      linarith
    · exact h
  have horb : orbit (1 / 2) η s = {s, -s} := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      have : ∀ k : ℕ, F^[k] s = s ∨ F^[k] s = -s := by
        intro k
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [iterate_succ_apply']
          rcases ih with h | h
          · right; rw [h, hFs]
          · left; rw [h, hFs']
      exact this k
    · rintro (rfl | h)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by rw [mem_singleton_iff.1 h]; exact hFs⟩
  have hmult : |multiplier (1 / 2) η s| < 1 := by
    rw [multiplier_eq, hmin, slopes_succ, slopes_succ, slopes_zero, one_mul]
    simp only [iterate_one, iterate_zero_apply]
    rw [show gd (1 / 2) η s = -s from hFs, slope_neg, abs_mul]
    nlinarith [abs_nonneg (slope η s)]
  have hopen : IsOpen (basin (1 / 2) η s) := basin_open_of_attracting (by rw [hmin]; norm_num) hmult
  -- the positive critical point
  set G := fun z => -F z with hGdef
  have hGc : Continuous G := (continuous_gd _ _).neg
  have hGs : G s = s := by simp only [hGdef, hFs, neg_neg]
  have hGC : 0 < G C ∧ Tendsto (fun m : ℕ => G^[m] C) atTop (𝓝 s) := by
    have hslpos : ∀ z, 0 < z → z < C → slope η z < 0 := fun z hz hzC => by
      rw [← hsC]; exact slope_lt_of_abs hη0 (by rwa [abs_of_pos hz, abs_of_pos hC])
    have hmono : StrictMonoOn G (Icc 0 C) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 C) hGc.continuousOn fun z hz => ?_
      rw [interior_Icc] at hz
      have : HasDerivAt G (-slope η z) z := (hasDerivAt_gd_slope _ η z).neg
      rw [this.deriv]
      linarith [hslpos z hz.1 hz.2]
    have hG0 : G 0 = 0 := by simp only [hGdef, hF, gd_half_zero, neg_zero]
    refine ⟨by have := hmono ⟨le_rfl, hC.le⟩ ⟨hC.le, le_rfl⟩ hC; rwa [hG0] at this, ?_⟩
    have hcl' : ∀ z, 0 < z → z ≠ s → |G z - s| < |z - s| := hcl
    rcases le_total s C with h | h
    · refine tendsto_of_closer hGc (isCompact_Icc (a := s) (b := C)) (fun z hz => ?_)
        (fun z hz hne => hcl' z (hs.trans_le hz.1) hne) hGs ⟨h, le_rfl⟩
      have h1 : s ≤ G z := by
        have := hmono.monotoneOn ⟨hs.le, h⟩ ⟨hs.le.trans hz.1, hz.2⟩ hz.1
        rwa [hGs] at this
      refine ⟨h1, ?_⟩
      rcases eq_or_ne z s with rfl | hne
      · rw [hGs]; exact h
      · have := hcl' z (hs.trans_le hz.1) hne
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hz.1])] at this
        linarith [hz.2]
    · refine tendsto_of_closer hGc (isCompact_Icc (a := C) (b := 2 * s - C)) (fun z hz => ?_)
        (fun z hz hne => hcl' z (hC.trans_le hz.1) hne) hGs ⟨le_rfl, by linarith⟩
      rcases eq_or_ne z s with rfl | hne
      · rw [hGs]; exact ⟨h, by linarith⟩
      · have h1 := (hcl' z (hC.trans_le hz.1) hne).le.trans
          (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩ : |z - s| ≤ s - C)
        obtain ⟨h3, h4⟩ := abs_le.1 h1
        exact ⟨by linarith, by linarith⟩
  have hGF : ∀ (m : ℕ) (z : ℝ), F^[2 * m] z = G^[2 * m] z := by
    intro m z
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      simp only [iterate_succ_apply']
      rw [ih]
      simp only [hGdef, hodd, neg_neg]
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have hCb : C ∈ basin (1 / 2) η s := by
    refine mem_basin_of_subseq (m := 2) (by norm_num) ⟨0, rfl⟩ ?_
    refine (hGC.2.comp h2m).congr fun m => ?_
    simp only [comp_apply]; exact (hGF m C).symm
  have hCb' : -C ∈ basin (1 / 2) η s := by
    refine mem_basin_of_subseq (m := 2) (by norm_num) (e := -s) ⟨1, hFs⟩ ?_
    refine (hGC.2.comp h2m).neg.congr fun m => ?_
    simp only [comp_apply]
    rw [← hGF]
    have : ∀ k : ℕ, F^[k] (-C) = -F^[k] C := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hodd]
    exact (this _).symm
  have D : CritData (1 / 2) η C s :=
    { q_pos := by norm_num
      q_lt := by norm_num
      eta := by linarith
      C_pos := hC
      slope_C := hsC
      per := by change 0 < minimalPeriod F s; rw [hmin]; norm_num
      right := by have := hGC.1; simp only [hGdef] at this; change F C < C; linarith
      left := by have := hGC.1; simp only [hGdef] at this; change -C < F (-C); rw [hodd]; linarith
      int_right := fun j => by rw [hopen.interior_eq]; exact (basin_iterate_iff j).2 hCb
      int_left := fun j => by rw [hopen.interior_eq]; exact (basin_iterate_iff j).2 hCb' }
  refine ⟨s, hmin, hmult, D.captures, ⟨?_, ?_⟩, fun x hx hxO => D.repelling hx hxO⟩
  · rw [horb]
    have : ({s, -s} : Set ℝ) ∩ Ioi 0 = {s} := by
      ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Ioi]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · linarith
      · rintro rfl; exact ⟨Or.inl rfl, hs⟩
    rw [this, ncard_singleton]
  · rw [horb]
    have : ({s, -s} : Set ℝ) ∩ Iio 0 = {-s} := by
      ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Iio]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · linarith
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, by linarith⟩
    rw [this, ncard_singleton]

theorem label_half : ((1 : ℕ) : ℝ) / (2 : ℕ) = 1 / 2 := by norm_num

theorem mem_goodSet_half : (8 : ℝ) ∈ goodSet 1 2 := by
  refine ⟨by norm_num, fun η hη => ?_⟩
  obtain ⟨p, hp, -, hcap, -⟩ := half_cycle hη
  rw [label_half]
  exact ⟨p, hp, hcap⟩

theorem threshold_half : threshold 1 2 = 8 :=
  le_antisymm (csInf_le ⟨8, fun _ hb => eight_le_of_mem hb⟩ mem_goodSet_half)
    (le_csInf ⟨8, mem_goodSet_half⟩ fun _ hb => eight_le_of_mem hb)

/-- For the label `1 / 2` the threshold is `8`, and no two-cycle exists for a step size in `(0, 8]`. -/
theorem two_point_threshold :
    threshold 1 2 = 8 ∧
    ∀ η : ℝ, 0 < η → η ≤ 8 → ∀ z : ℝ, minimalPeriod (gd (1 / 2) η) z ≠ 2 :=
  ⟨threshold_half, fun _ h0 h8 z => no_two_cycle h0 h8 z⟩

end LogisticCycles
