/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Fold
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Two

/-!
# Locking from the fold on

Section 5: from the fold on there is a cycle of least period `N` with the right sign count, and both critical
points enter an interval that converges to it. So the basin criterion applies.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

variable {a N r : ℕ} {h u : ℝ}

/-! ## The points of a cycle -/

/-- Section 4: in the indexing of the first passage, the second passage at the time `j` has the index
`-1 - k'`, where `k'` is its index after reflection. -/
theorem idx_second (X : Ctx a N r) (j : ℕ) : idx a N (N - r + j) = -1 - idx (N - a) N j := by
  have ⟨_, ha, haN, _⟩ := X.red
  have ⟨_, hb, hbN, _⟩ := X.second.red
  obtain ⟨h1, h2⟩ := idx_mem hb hbN j
  rw [Nat.cast_sub haN.le] at h1 h2
  rw [idx_eq_iff ha haN _ (by omega) (by omega)]
  have h3 := dvd_idx (N - a) N j
  have h4 : (N : ℤ) ∣ ((a * (N - r) + 1 : ℕ) : ℤ) := by exact_mod_cast X.first.dvd
  push_cast [Nat.cast_sub haN.le, Nat.cast_sub X.lt.le] at h3 h4 ⊢
  have e : ((N : ℤ) - r + j) * a - (-1 - idx (N - a) N j) =
      (a * (N - r) + 1) - (j * (N - a) - idx (N - a) N j) + N * j := by ring
  rw [e]
  exact dvd_add (dvd_sub h4 h3) (Dvd.intro _ rfl)

/-- The offsets that a point of a cycle may have in the first phase. -/
structure Zone (a N r : ℕ) (h u : ℝ) : Prop where
  /-- the lower end -/
  low : -(1 / 4) ≤ u
  /-- the upper end -/
  high : u ≤ band N h + 43 / 100
  /-- the first image is not below `-1/4` -/
  mid : -(1 / 4) ≤ Pass a N (N - r) h u

/-- Section 4: the position at every time of one period, by the sign of the index. -/
theorem position_all (X : Ctx a N r) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) (hZ : Zone a N r h u) {i : ℕ}
    (hi : 0 < i) (hiN : i < N) :
    (0 ≤ idx a N i → turn (N * h) + h - 2 / 5 < (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u)) ∧
      (idx a N i < 0 → (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u) < 0) := by
  have ht := turn_gt (eta_ge X.three hh)
  have hu := adm_of_le X.three hh hw hZ.low (le_max_of_le_right hZ.high)
  have hv : Adm N h (Pass a N (N - r) h u) := adm_of_le X.three hh hw hZ.mid
    (le_max_of_le_right (by linarith [pass_lt X.first X.three hh hu]))
  rcases lt_trichotomy i (N - r) with h1 | h1 | h1
  · obtain ⟨h2, h3⟩ := position X.first X.three hh hu hi h1
    exact ⟨fun h0 => by linarith [h2 h0], fun h0 => by linarith [h3 h0]⟩
  · subst h1
    rw [X.first.idx_eq, iterate_pos]
    exact ⟨fun h0 => absurd h0 (by norm_num), fun _ => by linarith [hZ.mid]⟩
  · obtain ⟨j, hj, rfl⟩ : ∃ j, 0 < j ∧ i = N - r + j := ⟨i - (N - r), by omega, by omega⟩
    have hjr : j < r := by have := X.lt; omega
    obtain ⟨h2, h3⟩ := position X.second X.three hh hv hj hjr
    have h4 := iterate_reflect (((N - a : ℕ) : ℝ) / N) (N * h) j (turn (N * h) + Pass a N (N - r) h u)
    rw [label_compl X.red, sub_sub_cancel] at h4
    rw [label_compl X.red] at h2 h3
    rw [add_comm (N - r) j, iterate_add_apply, iterate_pos, h4, add_comm j, idx_second X]
    exact ⟨fun h0 => by linarith [h3 (by omega)], fun h0 => by linarith [h2 (by omega)]⟩

/-- Only one point of the cycle lies in the first phase. -/
theorem not_mem_zone (X : Ctx a N r) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) (hZ : Zone a N r h u) {i : ℕ}
    (hi : 0 < i) (hiN : i < N) {x : ℝ} (hx : -(1 / 4) ≤ x) (hx' : x ≤ band N h + 43 / 100) :
    (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u) ≠ turn (N * h) + x := by
  intro he
  have ht := turn_gt (eta_ge X.three hh)
  have hd := (tail_turn_bounds X.three hh).1
  obtain ⟨h1, h2⟩ := position_all X hh hw hZ hi hiN
  rw [he] at h1 h2
  rcases le_or_gt 0 (idx a N i) with h0 | h0
  · have := h1 h0; unfold band at hx'; linarith
  · linarith [h2 h0]

theorem cycle_period (X : Ctx a N r) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) (hZ : Zone a N r h u)
    (hfix : Ret a N r h u = u) : minimalPeriod (gd ((a : ℝ) / N) (N * h)) (turn (N * h) + u) = N := by
  have h1 : IsPeriodicPt (gd ((a : ℝ) / N) (N * h)) N (turn (N * h) + u) := by
    change (gd ((a : ℝ) / N) (N * h))^[N] (turn (N * h) + u) = _
    rw [iterate_ret X, hfix]
  have hN : 0 < N := by have := X.three; omega
  have h2 := h1.minimalPeriod_le hN
  refine le_antisymm h2 (not_lt.1 fun h3 => ?_)
  exact not_mem_zone X hh hw hZ (h1.minimalPeriod_pos hN) h3 hZ.low hZ.high
    (isPeriodicPt_minimalPeriod (gd ((a : ℝ) / N) (N * h)) _)

theorem orbit_eq_image {q η p : ℝ} (hN : 0 < N) (hp : minimalPeriod (gd q η) p = N) (P : ℝ → Prop) :
    orbit q η p ∩ {z | P z} = (fun i : ℕ => (gd q η)^[i] p) '' {i | i < N ∧ P ((gd q η)^[i] p)} := by
  ext z
  constructor
  · rintro ⟨⟨k, rfl⟩, hz⟩
    have h1 : (gd q η)^[k % N] p = (gd q η)^[k] p := by rw [← hp]; exact iterate_mod_minimalPeriod_eq
    refine ⟨k % N, ⟨Nat.mod_lt _ hN, ?_⟩, h1⟩
    rw [h1]; exact hz
  · rintro ⟨i, ⟨-, hz⟩, rfl⟩
    exact ⟨⟨i, rfl⟩, hz⟩

theorem cycle_signs (X : Ctx a N r) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) (hZ : Zone a N r h u)
    (hfix : Ret a N r h u = u) : SignCount ((a : ℝ) / N) (N * h) (turn (N * h) + u) a N := by
  have hN : 0 < N := by have := X.three; omega
  have hp := cycle_period X hh hw hZ hfix
  have ht := turn_gt (eta_ge X.three hh)
  set F := gd ((a : ℝ) / N) (N * h) with hF
  set p := turn (N * h) + u with hpdef
  have hsign : ∀ i < N, (0 ≤ idx a N i → 0 < F^[i] p) ∧ (idx a N i < 0 → F^[i] p < 0) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [idx_zero]
      refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩
      change 0 < turn (N * h) + u
      linarith [hZ.low]
    · obtain ⟨h1, h2⟩ := position_all X hh hw hZ h0 hi
      exact ⟨fun h => by have := h1 h; linarith, h2⟩
  have hinj : Set.InjOn (fun i : ℕ => F^[i] p) {i | i < N} := by
    intro i hi j hj hij
    have := iterate_injOn_Iio_minimalPeriod (f := F) (x := p)
    rw [hp] at this
    exact this hi hj hij
  have hcard := card_nonneg_idx X.red
  constructor
  · have h1 : orbit ((a : ℝ) / N) (N * h) p ∩ Ioi 0 = _ := orbit_eq_image hN hp (fun z => 0 < z)
    have h2 : {i | i < N ∧ 0 < F^[i] p} = ((Finset.range N).filter fun i => 0 ≤ idx a N i : Set ℕ) := by
      ext i
      simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, h3⟩
        refine ⟨hi, not_lt.1 fun h4 => ?_⟩
        exact absurd ((hsign i hi).2 h4) (not_lt.2 h3.le)
      · rintro ⟨hi, h3⟩; exact ⟨hi, (hsign i hi).1 h3⟩
    rw [h1, h2, InjOn.ncard_image (hinj.mono fun i hi => by
      simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi; exact hi.1), ncard_coe_finset, hcard]
  · have h1 : orbit ((a : ℝ) / N) (N * h) p ∩ Iio 0 = _ := orbit_eq_image hN hp (fun z => z < 0)
    have h2 : {i | i < N ∧ F^[i] p < 0} = ((Finset.range N).filter fun i => ¬ 0 ≤ idx a N i : Set ℕ) := by
      ext i
      simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, h3⟩
        refine ⟨hi, fun h4 => ?_⟩
        exact absurd ((hsign i hi).1 h4) (not_lt.2 h3.le)
      · rintro ⟨hi, h3⟩; exact ⟨hi, (hsign i hi).2 (not_le.1 h3)⟩
    rw [h1, h2, InjOn.ncard_image (hinj.mono fun i hi => by
      simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi; exact hi.1), ncard_coe_finset]
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => 0 ≤ idx a N i)
    rw [Finset.card_range] at h3
    omega

/-! ## From an attracting interval to the basin criterion -/

theorem gd_crit_lt (hN : 3 ≤ N) (haN : a < N) (hh : 6 ≤ h) {C : ℝ} (hC : 0 < C) (hs : slope (N * h) C = 0) :
    gd ((a : ℝ) / N) (N * h) C < C := by
  have hη := eta_ge hN hh
  have h1 := gd_index (a := a) (by omega : 0 < N) h C 0 0
  simp only [Int.cast_zero, zero_mul, zero_add, add_zero, nextIdx, visit, le_refl, ite_true] at h1
  have h2 : 1 / 2 < sig C := by rw [← sig_zero]; exact sig_strictMono hC
  have h3 : tail (N * h) C * sig C = 1 := by
    rw [slope_eq_den, den] at hs
    rw [tail_eq]; linarith
  have h4 : tail (N * h) C < 2 := by
    have := tail_pos (by linarith : 0 < N * h) C
    nlinarith
  have h5 : ((a : ℝ) - N) * h ≤ -1 * h := by
    have : (a : ℝ) + 1 ≤ N := by exact_mod_cast haN
    gcongr; linarith
  rw [h1]; push_cast; linarith

theorem iterate_ret_mul (X : Ctx a N r) (h x : ℝ) (k : ℕ) :
    (gd ((a : ℝ) / N) (N * h))^[N * k] (turn (N * h) + x) = turn (N * h) + (Ret a N r h)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, add_comm, iterate_add_apply, ih, iterate_ret X, iterate_succ_apply']

/-- Section 5: both critical points enter an interval whose offsets converge to `u`. -/
theorem crit_of_interval (X : Ctx a N r) (hh : 6 ≤ h) (hp : 0 < minimalPeriod (gd ((a : ℝ) / N) (N * h))
    (turn (N * h) + u)) {l m : ℝ} (hmap : MapsTo (Ret a N r h) (Ioo l m) (Ioo l m))
    (hconv : ∀ x ∈ Ioo l m, Tendsto (fun k : ℕ => (Ret a N r h)^[k] x) atTop (𝓝 u))
    (hc : ∀ c, 9 / 20 < c → c < 9 / 10 → (∀ x, -(1 / 4) ≤ x → x < c → 1 < den (N * h) (turn (N * h) + x)) →
      Ret a N r h c ∈ Ioo l m ∧ Pass (N - a) N r h c ∈ Ioo l m) :
    ∃ C, CritData ((a : ℝ) / N) (N * h) C (turn (N * h) + u) := by
  have hη := eta_ge X.three hh
  have ht := turn_gt hη
  have ⟨_, ha, haN, _⟩ := X.red
  have hN0 : (0 : ℝ) < N := by have : 0 < N := by omega
                               exact_mod_cast this
  obtain ⟨c, hc1, hc2, hcs, hcD⟩ := exists_crit_offset hη
  obtain ⟨hc3, hc4⟩ := hc c hc1 hc2 hcD
  set q := (a : ℝ) / N with hq
  set B := basin q (N * h) (turn (N * h) + u) with hB
  have hint : ∀ x ∈ Ioo l m, turn (N * h) + x ∈ interior B := by
    intro x hx
    refine mem_interior.2 ⟨(fun z => z - turn (N * h)) ⁻¹' Ioo l m, fun z hz => ?_,
      isOpen_Ioo.preimage (continuous_id.sub continuous_const), by
        change turn (N * h) + x - turn (N * h) ∈ Ioo l m; rwa [add_sub_cancel_left]⟩
    refine mem_basin_of_subseq (m := N) (by omega) (mem_orbit_self _ _ _) ?_
    have h1 := (hconv _ hz).const_add (turn (N * h))
    refine h1.congr fun k => ?_
    rw [← iterate_ret_mul X, add_sub_cancel]
  have hstay : ∀ x ∈ Ioo l m, ∀ k : ℕ, (Ret a N r h)^[k] x ∈ Ioo l m := fun x hx k => hmap.iterate k hx
  refine ⟨turn (N * h) + c, ?_, ?_, by linarith, by linarith, hcs, hp, gd_crit_lt X.three haN hh (by linarith) hcs,
    ?_, fun j => ?_, fun j => ?_⟩
  · rw [hq]; have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  · rw [hq, div_lt_one hN0]; exact_mod_cast haN
  · have h1 := gd_crit_lt (a := N - a) X.three (by omega) hh (by linarith) hcs
    have h2 := gd_reflect (((N - a : ℕ) : ℝ) / N) (N * h) (turn (N * h) + c)
    rw [label_compl X.red, sub_sub_cancel] at h2
    rw [label_compl X.red] at h1
    rw [h2]; linarith
  · refine interior_basin_of_iterate (N * (j + 1) - j) ?_
    have hle : j ≤ N * (j + 1) := by nlinarith
    rw [← iterate_add_apply, Nat.sub_add_cancel hle, iterate_ret_mul X, iterate_succ_apply]
    exact hint _ (hstay _ hc3 j)
  · refine interior_basin_of_iterate (N * j + r - j) ?_
    have hle : j ≤ N * j + r := by nlinarith
    rw [← iterate_add_apply, Nat.sub_add_cancel hle, iterate_add_apply, iterate_neg X, iterate_ret_mul X]
    exact hint _ (hstay _ hc4 j)

/-! ## The band -/

/-- The cycle at a step size from the fold on: an offset in the first phase that is fixed, with the hypotheses of
the basin criterion. -/
structure LockAt (a N r : ℕ) (h u : ℝ) : Prop where
  /-- the offset is in the first phase -/
  zone : Zone a N r h u
  /-- the offset is fixed -/
  fix : Ret a N r h u = u
  /-- the basin criterion applies -/
  crit : ∃ C, CritData ((a : ℝ) / N) (N * h) C (turn (N * h) + u)

/-- Section 5, locking in the band at the largest fixed offset. -/
theorem lock_of_top (X : Ctx a N r) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) (hw' : band N h ≤ 1 / 50)
    (hu : u ∈ Dom a N r h) (hfix : Ret a N r h u = u) (hbel : ∀ b, u < b → b ≤ 9 / 20 → Ret a N r h b < b) :
    LockAt a N r h u := by
  have hv := pass_dom X hh hw hw' hu
  have hu9 := (interior_of_le X hh hw hw' hu hfix.ge).2.1
  have hZ : Zone a N r h u := by
    refine ⟨hu.1, ?_, hu.2.2⟩
    have := pass_lt X.second X.three hh (adm_of_mem X.three hh hw hv.1 hv.2.le)
    have h2 : Pass (N - a) N r h (Pass a N (N - r) h u) = u := hfix
    linarith
  have hp := cycle_period X hh hw hZ hfix
  have hin : ∀ x, u < x → x ≤ 9 / 20 → Ret a N r h x ∈ Ioo u (9 / 20) := by
    intro x hx hx'
    have hxD := dom_of_ge X hh hw hu hx.le hx'
    have h1 := ret_strictMono X hh hw hw' hu hxD hx
    rw [hfix] at h1
    exact ⟨h1, ret_lt X hh hw hw' hxD⟩
  have hcR : Continuous (Ret a N r h) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_ret X h x).continuousAt
  refine ⟨hZ, hfix, crit_of_interval X hh (by rw [hp]; have := X.three; omega) (l := u) (m := 9 / 20)
    (fun x hx => hin x hx.1 hx.2.le) (fun x hx => ?_) fun c hc1 hc2 hcD => ?_⟩
  · refine tendsto_of_closer hcR (isCompact_Icc (a := u) (b := 9 / 20)) (fun z hz => ?_) (fun z hz hne => ?_) hfix
      ⟨hx.1.le, hx.2.le⟩
    · rcases hz.1.eq_or_lt with h1 | h1
      · rw [← h1, hfix]; exact ⟨le_rfl, hu9.le⟩
      · exact Ioo_subset_Icc_self (hin z h1 hz.2)
    · have h1 : u < z := lt_of_le_of_ne hz.1 hne.symm
      have h2 := (hin z h1 hz.2).1
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith [hbel z h1 hz.2]
  · have hcA : Adm N h c := adm_of_le X.three hh hw (by linarith) (le_max_of_le_left hc2.le)
    have h1 := pass_strictMono_crit X.first X.three hh hw hc2.le hcD ⟨hu.1, by linarith⟩ ⟨by linarith, le_rfl⟩
      (by linarith : u < c)
    have h2 := pass_strictMono_crit X.second X.three hh hw hc2.le hcD ⟨hv.1, by linarith⟩ ⟨by linarith, le_rfl⟩
      (by linarith : Pass a N (N - r) h u < c)
    have h3 := pass_lt X.first X.three hh hcA
    have h4 := pass_lt X.second X.three hh hcA
    have h5 : Pass (N - a) N r h (Pass a N (N - r) h u) = u := hfix
    rw [h5] at h2
    have h6 : Pass a N (N - r) h c ≤ 9 / 20 := by linarith
    have h7 := pass_strictMono X.second X.three hh hw ⟨hv.1, hv.2.le⟩ ⟨by linarith, h6⟩ h1
    rw [h5] at h7
    have h8 := pass_lt X.second X.three hh (adm_of_mem X.three hh hw (by linarith) h6)
    exact ⟨⟨h7, by unfold Ret; linarith⟩, h2, by linarith⟩

/-! ## Above the band -/

section

variable {s : ℕ} (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h) (hw : 1 / 50 ≤ band N h)

include hN hh hw

theorem adm_big (hu : u ∈ Icc (1 / 50) (band N h + 21 / 50)) : Adm N h u :=
  adm_of_le hN hh (by linarith) (by linarith [hu.1]) (le_max_of_le_right (by linarith [hu.2]))

include hT

/-- Section 5: for `w ≥ 0.02` a passage maps the interval `J₁` strictly inside itself. -/
theorem pass_big (hu : u ∈ Icc (1 / 50) (band N h + 21 / 50)) :
    Pass a N s h u ∈ Ioo (1 / 50) (band N h + 21 / 50) := by
  have hadm := adm_big hN hh hw hu
  refine ⟨?_, by linarith [pass_lt hT hN hh hadm]⟩
  have h1 := (abs_le.1 (pass_near hT hN hh hadm)).1
  have h2 := small_eps hh
  rcases le_total u (9 / 20) with h3 | h3
  · have h4 := (humpAt_quad hN hh (by linarith [hu.1]) h3).1
    have h5 := hu.1
    nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h3)]
  · have h5 := (humpAt_quad (u := 9 / 20) hN hh (by norm_num) le_rfl).1
    have h6 := humpAt_add_mono hN hh h3
    linarith [hu.2]

theorem passD_big (hu : u ∈ Icc (1 / 50) (band N h + 21 / 50)) :
    |(den (N * h) (turn (N * h) + u) - 1) * prodQ a N s h u| < 1 := by
  have hη := eta_ge hN hh
  obtain ⟨h1, h2⟩ := prodQ_bounds hT hN hh (adm_big hN hh hw hu)
  have h3 := den_lt_two hη (by linarith [hu.1] : 0 < u)
  have h4 := den_pos (by linarith : 0 < N * h) (turn (N * h) + u)
  have h5 : |den (N * h) (turn (N * h) + u) - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h6 : 0 < prodQ a N s h u := by linarith [small_eps hh]
  rw [abs_mul, abs_of_pos h6]
  nlinarith [abs_nonneg (den (N * h) (turn (N * h) + u) - 1)]

theorem pass_closer {x y : ℝ} (hx : x ∈ Icc (1 / 50) (band N h + 21 / 50))
    (hy : y ∈ Icc (1 / 50) (band N h + 21 / 50)) (hxy : x ≠ y) :
    |Pass a N s h x - Pass a N s h y| < |x - y| := by
  have key : ∀ x y, x ∈ Icc (1 / 50) (band N h + 21 / 50) → y ∈ Icc (1 / 50) (band N h + 21 / 50) → x < y →
      |Pass a N s h x - Pass a N s h y| < |x - y| := by
    intro x y hx hy hxy
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (Pass a N s h)
      (fun u => (den (N * h) (turn (N * h) + u) - 1) * prodQ a N s h u) hxy
      (fun z _ => (hasDerivAt_pass hT h z).continuousAt.continuousWithinAt) (fun z _ => hasDerivAt_pass hT h z)
    have h1 := passD_big hT hN hh hw (u := c) ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    rw [hc', abs_div, div_lt_one (abs_pos.2 (by linarith))] at h1
    rwa [abs_sub_comm, abs_sub_comm x]
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · exact key x y hx hy h1
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x hy hx h1

end

/-- Section 5, locking for `w ≥ 0.02` by contraction. -/
theorem lock_big (X : Ctx a N r) (hh : 6 ≤ h) (hw : 1 / 50 ≤ band N h) :
    ∃ u, LockAt a N r h u ∧ |retD a N h u| < 1 := by
  set J := Icc (1 / 50) (band N h + 21 / 50) with hJ
  have hP₁ := fun u (hu : u ∈ J) => pass_big X.first X.three hh hw hu
  have hP₂ := fun u (hu : u ∈ J) => pass_big X.second X.three hh hw hu
  have hR : ∀ u ∈ J, Ret a N r h u ∈ Ioo (1 / 50) (band N h + 21 / 50) := fun u hu =>
    hP₂ _ (Ioo_subset_Icc_self (hP₁ u hu))
  have hcl : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → |Ret a N r h x - Ret a N r h y| < |x - y| := by
    intro x hx y hy hxy
    have h1 := pass_closer X.first X.three hh hw hx hy hxy
    by_cases h2 : Pass a N (N - r) h x = Pass a N (N - r) h y
    · unfold Ret; rw [h2, sub_self, abs_zero]; exact abs_pos.2 (sub_ne_zero.2 hxy)
    · exact (pass_closer X.second X.three hh hw (Ioo_subset_Icc_self (hP₁ x hx)) (Ioo_subset_Icc_self (hP₁ y hy))
        h2).trans h1
  have hcR : Continuous (Ret a N r h) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_ret X h x).continuousAt
  have hle : (1 / 50 : ℝ) ≤ band N h + 21 / 50 := by linarith
  have h0 : (0 : ℝ) ∈ Icc (Ret a N r h (band N h + 21 / 50) - (band N h + 21 / 50))
      (Ret a N r h (1 / 50) - 1 / 50) :=
    ⟨by linarith [(hR _ ⟨hle, le_rfl⟩).2], by linarith [(hR _ ⟨le_rfl, hle⟩).1]⟩
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' hle (f := fun x => Ret a N r h x - x)
    (hcR.sub continuous_id).continuousOn h0
  have hfix : Ret a N r h u = u := by simp only at hu'; linarith
  have hZ : Zone a N r h u := ⟨by linarith [hu.1], by linarith [hu.2], by linarith [(hP₁ u hu).1]⟩
  have hp := cycle_period X hh (by linarith) hZ hfix
  refine ⟨u, ⟨hZ, hfix, crit_of_interval X hh (by rw [hp]; have := X.three; omega) (l := 1 / 50)
    (m := band N h + 21 / 50) (fun x hx => hR x (Ioo_subset_Icc_self hx)) (fun x hx => ?_)
    fun c hc1 hc2 hcD => ?_⟩, ?_⟩
  · refine tendsto_of_closer hcR (isCompact_Icc (a := 1 / 50) (b := band N h + 21 / 50))
      (fun z hz => Ioo_subset_Icc_self (hR z hz)) (fun z hz hne => ?_) hfix (Ioo_subset_Icc_self hx)
    have := hcl z hz u hu hne
    rwa [hfix] at this
  · have hw0 : -(1 / 50) ≤ band N h := by linarith
    have hcA : Adm N h c := adm_of_le X.three hh hw0 (by linarith) (le_max_of_le_left hc2.le)
    have key : ∀ {b s : ℕ}, IsTurn b N s → Pass b N s h c ∈ Ioo (1 / 50) (band N h + 21 / 50) := by
      intro b s hT
      have h1 := pass_strictMono_crit hT X.three hh hw0 hc2.le hcD ⟨by norm_num, hc1.le⟩ ⟨by linarith, le_rfl⟩ hc1
      have h2 := pass_right_gt hT X.three hh hw0
      exact ⟨by linarith, by linarith [pass_lt hT X.three hh hcA]⟩
    exact ⟨hP₂ _ (Ioo_subset_Icc_self (key X.first)), key X.second⟩
  · rw [retD_eq X, abs_mul]
    have h1 := passD_big X.first X.three hh hw hu
    have h2 := passD_big X.second X.three hh hw (Ioo_subset_Icc_self (hP₁ u hu))
    have h3 := abs_nonneg ((den (N * h) (turn (N * h) + u) - 1) * prodQ a N (N - r) h u)
    have h4 := abs_nonneg ((den (N * h) (turn (N * h) + Pass a N (N - r) h u) - 1) *
      prodQ (N - a) N r h (Pass a N (N - r) h u))
    nlinarith

/-- Section 5: from the fold on there is a cycle to which the basin criterion applies. -/
theorem FoldAt.exists_lock (X : Ctx a N r) (hF : FoldAt a N r h u) {h' : ℝ} (hhh : h ≤ h') :
    ∃ u', LockAt a N r h' u' ∧ (h < h' → |retD a N h' u'| < 1) ∧ (h' = h → u' = u) := by
  have h6 : 6 ≤ h' := hF.six.le.trans hhh
  have hwm := (band_strictMono X.three).monotoneOn hF.six.le h6 hhh
  have hw : -(1 / 50) ≤ band N h' := hF.low.le.trans hwm
  rcases le_total (band N h') (1 / 50) with hw' | hw'
  · have h1 := ret_param_ge X hF.six.le hF.low.le hhh hw' hF.dom
    rw [hF.fix] at h1
    obtain ⟨v, huv, hvD, hvfix, hbel, hv1⟩ := exists_top X h6 hw hw' h1.1 (by linarith [h1.2])
    refine ⟨v, lock_of_top X h6 hw hw' hvD hvfix hbel, fun hlt => ?_, fun e => ?_⟩
    · have h2 := retD_pos X h6 hw hw' hvD
      rw [abs_of_pos h2]
      refine lt_of_le_of_ne hv1 fun h3 => ?_
      have h4 := ret_le_of_fold X h6 hw hw' hvD hvfix h3 h1.1
      linarith [h1.2]
    · subst e
      exact fixed_unique X h6 hw hw' hF.le hvD hvfix hF.dom hF.fix
  · obtain ⟨v, hv, hv'⟩ := lock_big X h6 hw'
    refine ⟨v, hv, fun _ => hv', fun e => ?_⟩
    rw [e] at hw'
    linarith [hF.high]

end LogisticCycles
