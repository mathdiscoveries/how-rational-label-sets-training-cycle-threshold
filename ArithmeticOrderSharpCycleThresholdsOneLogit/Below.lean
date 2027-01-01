/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Lock

/-!
# Why the fold is the last threshold

Section 6: just below the fold every cycle of least period `N` is strictly repelling, so the step size is not
locked. Therefore the threshold is `N h` at the fold.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

variable {a N r : ℕ} {h u : ℝ}

/-- Section 6: the upper bound for periodic points. The bound on both sides is `abs_periodic_le`. -/
theorem periodic_le {q η K x : ℝ} (hη : 0 < η) (hq : q < 1) (hK : ∀ z, K < z → q < sig z)
    (hx : 0 < minimalPeriod (gd q η) x) : x ≤ K + η := by
  by_contra hlt
  push Not at hlt
  set P := minimalPeriod (gd q η) x with hP
  have hper : (gd q η)^[P] x = x := isPeriodicPt_minimalPeriod _ _
  have key : ∀ k, k ≤ P → x ≤ (gd q η)^[P - k] x ∧ (0 < k → x < (gd q η)^[P - k] x) := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, hper]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
    | succ k ih =>
      intro hk
      have h1 := (ih (by omega)).1
      have e : P - k = P - (k + 1) + 1 := by omega
      rw [e, iterate_succ_apply'] at h1
      set y := (gd q η)^[P - (k + 1)] x
      have h2 : gd q η y ≤ y + η := by
        unfold gd
        have := sig_pos y
        nlinarith
      have h3 : gd q η y < y := by
        unfold gd
        have := hK y (by linarith)
        nlinarith
      exact ⟨by linarith, fun _ => by linarith⟩
  have := (key P le_rfl).2 hx
  rw [Nat.sub_self] at this
  exact lt_irrefl _ this

theorem exists_sig_gt {q : ℝ} (hq : q < 1) : ∃ K, ∀ z, K < z → q < sig z := by
  rcases le_or_gt q 0 with h | h
  · exact ⟨0, fun z _ => h.trans_lt (sig_pos z)⟩
  · refine ⟨-Real.log (1 / q - 1), fun z hz => ?_⟩
    have h1 : 0 < 1 / q - 1 := by rw [sub_pos, lt_div_iff₀ h]; linarith
    have h2 : Real.exp (-z) < 1 / q - 1 := by
      rw [← Real.exp_log h1]; exact Real.exp_lt_exp.2 (by linarith)
    rw [sig, lt_inv_comm₀ h (by positivity), ← one_div]
    linarith

theorem abs_periodic_le {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ K, ∀ η x, 0 < η → η ≤ M → 0 < minimalPeriod (gd q η) x → |x| ≤ K := by
  obtain ⟨K₁, h1⟩ := exists_sig_gt hq1
  obtain ⟨K₂, h2⟩ := exists_sig_gt (by linarith : 1 - q < 1)
  refine ⟨max K₁ K₂ + M, fun η x hη hηM hx => ?_⟩
  have h3 := periodic_le hη hq1 h1 hx
  have h4 := periodic_le hη (by linarith) h2 (by rwa [minimalPeriod_reflect] : 0 < minimalPeriod (gd (1 - q) η) (-x))
  have h5 := le_max_left K₁ K₂
  have h6 := le_max_right K₁ K₂
  rw [abs_le]; constructor <;> linarith

theorem continuous_slopes_joint (q : ℝ) (n : ℕ) : Continuous fun x : ℝ × ℝ => slopes q x.1 n x.2 := by
  induction n with
  | zero => simp only [slopes_zero]; exact continuous_const
  | succ n ih =>
    simp only [slopes_succ]
    have h1 := continuous_iterate_joint q n
    refine ih.mul ?_
    unfold slope
    exact continuous_const.sub (continuous_fst.mul
      ((continuous_sig.comp h1).mul (continuous_const.sub (continuous_sig.comp h1))))

theorem label_pos (hred : Red a N) : 0 < (a : ℝ) / N ∧ (a : ℝ) / N < 1 := by
  obtain ⟨h1, h2, h3, -⟩ := hred
  have hN : (0 : ℝ) < N := by have : 0 < N := by omega
                              exact_mod_cast this
  have ha : (0 : ℝ) < a := by exact_mod_cast h2
  exact ⟨by positivity, by rw [div_lt_one hN]; exact_mod_cast h3⟩

/-- A nonrepelling point of a return belongs to the cycle to which the basin criterion applies. -/
theorem mem_orbit_of_slopes_le {q η C p x : ℝ} (D : CritData q η C p) (hN : 0 < N)
    (hx : (gd q η)^[N] x = x) (hs : |slopes q η N x| ≤ 1) : x ∈ orbit q η p := by
  by_contra hxO
  have hper : IsPeriodicPt (gd q η) N x := hx
  have h1 := D.repelling (hper.minimalPeriod_pos hN) hxO
  obtain ⟨l, hl⟩ := hper.minimalPeriod_dvd
  have hl0 : l ≠ 0 := by rintro rfl; omega
  rw [hl, CritData.slopes_mul_period, abs_pow] at hs
  exact absurd hs (not_le.2 (one_lt_pow₀ h1 hl0))

theorem tendsto_pass {ι : Type*} {l : Filter ι} {x y : ι → ℝ} (a s : ℕ) (hN : 3 ≤ N) (h6 : 6 < h)
    (hx : Tendsto x l (𝓝 h)) (hy : Tendsto y l (𝓝 u)) :
    Tendsto (fun i => Pass a N s (x i) (y i)) l (𝓝 (Pass a N s h u)) := by
  have h1 : ContinuousAt (fun x : ℝ × ℝ => Pass a N s x.1 x.2) (h, u) :=
    (continuousOn_pass a s hN).continuousAt (prod_mem_nhds (Ici_mem_nhds h6) univ_mem)
  exact h1.tendsto.comp (hx.prodMk_nhds hy)

theorem FoldAt.iterate_back (X : Ctx a N r) (hF : FoldAt a N r h u) {i : ℕ} {z : ℝ}
    (hi : (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u) = z) :
    (gd ((a : ℝ) / N) (N * h))^[N * i - i] z = turn (N * h) + u := by
  have hN : 0 < N := by have := X.three; omega
  have hle : i ≤ N * i := Nat.le_mul_of_pos_left _ hN
  rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hle, iterate_ret_mul X, iterate_fixed hF.fix]

/-- Section 6: near the fold, from below, all cycles of least period `N` are strictly repelling. -/
theorem FoldAt.eventually_repelling (X : Ctx a N r) (hF : FoldAt a N r h u) :
    ∀ᶠ x in 𝓝[<] h, ∀ z, minimalPeriod (gd ((a : ℝ) / N) (N * x)) z = N →
      1 < |multiplier ((a : ℝ) / N) (N * x) z| := by
  by_contra hcon
  rw [not_eventually] at hcon
  have hN : 0 < N := by have := X.three; omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hq0, hq1⟩ := label_pos X.red
  set q := (a : ℝ) / N with hq
  -- the bad step sizes and one bad point for each
  set Bad := {x : ℝ | ¬ ∀ z, minimalPeriod (gd q (N * x)) z = N → 1 < |multiplier q (N * x) z|} with hBad
  have hch : ∀ x, ∃ z, x ∈ Bad → minimalPeriod (gd q (N * x)) z = N ∧ |multiplier q (N * x) z| ≤ 1 := by
    intro x
    by_cases hx : x ∈ Bad
    · have hx' := hx
      rw [hBad, mem_ofPred_eq] at hx'
      push Not at hx'
      obtain ⟨z, h1, h2⟩ := hx'
      exact ⟨z, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using hch
  have hne : (𝓝[<] h ⊓ 𝓟 Bad).NeBot := frequently_iff_neBot.1 hcon
  set U := Ultrafilter.of (𝓝[<] h ⊓ 𝓟 Bad) with hU
  have hUle : (U : Filter ℝ) ≤ 𝓝[<] h ⊓ 𝓟 Bad := Ultrafilter.of_le _
  have hUbad : ∀ᶠ x in (U : Filter ℝ), x ∈ Bad := (hUle.trans inf_le_right) (mem_principal_self _)
  have hUlt : ∀ᶠ x in (U : Filter ℝ), x < h := (hUle.trans inf_le_left) self_mem_nhdsWithin
  have hUid : Tendsto (fun x => x) (U : Filter ℝ) (𝓝 h) := (hUle.trans inf_le_left).trans nhdsWithin_le_nhds
  have hU6 : ∀ᶠ x in (U : Filter ℝ), 6 < x := hUid.eventually (lt_mem_nhds hF.six)
  -- the points converge along the ultrafilter
  obtain ⟨K, hK⟩ := abs_periodic_le (M := N * h) hq0 hq1
  have hgK : ∀ᶠ x in (U : Filter ℝ), g x ∈ Icc (-K) K := by
    filter_upwards [hUbad, hUlt, hU6] with x h1 h2 h3
    obtain ⟨h4, -⟩ := hg x h1
    exact abs_le.1 (hK (N * x) (g x) (by positivity) (by gcongr) (by rw [h4]; exact hN))
  obtain ⟨z, -, hz⟩ := isCompact_iff_ultrafilter_le_nhds'.1 (isCompact_Icc (a := -K) (b := K)) (U.map g) hgK
  have hzt : Tendsto g (U : Filter ℝ) (𝓝 z) := hz
  have hpair : Tendsto (fun x => ((N : ℝ) * x, g x)) (U : Filter ℝ) (𝓝 (N * h, z)) :=
    (hUid.const_mul _).prodMk_nhds hzt
  have hlimit : ∀ n, Tendsto (fun x => (gd q (N * x))^[n] (g x)) (U : Filter ℝ) (𝓝 ((gd q (N * h))^[n] z)) :=
    fun n => ((continuous_iterate_joint q n).tendsto (N * h, z)).comp hpair
  have hzN : (gd q (N * h))^[N] z = z := by
    refine tendsto_nhds_unique (hlimit N) (hzt.congr' ?_)
    filter_upwards [hUbad] with x h1
    have := isPeriodicPt_minimalPeriod (gd q (N * x)) (g x)
    rw [(hg x h1).1] at this
    exact this.symm
  have hzs : |slopes q (N * h) N z| ≤ 1 := by
    have h1 := (((continuous_slopes_joint q N).tendsto (N * h, z)).comp hpair).abs
    refine le_of_tendsto h1 ?_
    filter_upwards [hUbad] with x h2
    obtain ⟨h3, h4⟩ := hg x h2
    rw [multiplier_eq, h3] at h4
    exact h4
  -- the limit is on the cycle of the fold
  obtain ⟨u', hL, -, he⟩ := hF.exists_lock X le_rfl
  rw [he rfl] at hL
  obtain ⟨C, D⟩ := hL.crit
  obtain ⟨i, hi⟩ := mem_orbit_of_slopes_le D hN hzN hzs
  have hback := hF.iterate_back X hi
  -- the corresponding offsets below the fold
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, ∀ x, b x = (gd q (N * x))^[N * i - i] (g x) - turn (N * x) := ⟨_, fun _ => rfl⟩
  have hturn : Tendsto (fun x : ℝ => turn (N * x)) (U : Filter ℝ) (𝓝 (turn (N * h))) :=
    ((hasDerivAt_turn X.three hF.six.le).continuousAt.tendsto).comp hUid
  have hbt : Tendsto b (U : Filter ℝ) (𝓝 u) := by
    have h1 := (hlimit (N * i - i)).sub hturn
    rw [hback, add_sub_cancel_left] at h1
    exact h1.congr fun x => (hb x).symm
  obtain ⟨i1, i2, i3⟩ := interior_of_le X hF.six.le hF.low.le hF.high.le hF.dom hF.fix.ge
  have hPt := tendsto_pass a (N - r) X.three hF.six hUid hbt
  have hbandt : Tendsto (band N) (U : Filter ℝ) (𝓝 (band N h)) :=
    (hasDerivAt_band X.three hF.six.le).continuousAt.tendsto.comp hUid
  obtain ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7⟩ := (((hUbad.and hUlt).and (hU6.and
    (hbandt.eventually (lt_mem_nhds hF.low)))).and (((hbt.eventually (lt_mem_nhds i1)).and
    (hbt.eventually (gt_mem_nhds i2))).and (hPt.eventually (lt_mem_nhds i3)))).exists
  have h8 := hF.lt_below X h3.le h4.le h2 (b := b x) ⟨h5.le, h6.le, h7.le⟩
  have h9 : Ret a N r x (b x) = b x := by
    have h10 : IsPeriodicPt (gd q (N * x)) N (g x) := by
      have := isPeriodicPt_minimalPeriod (gd q (N * x)) (g x)
      rwa [(hg x h1).1] at this
    have h11 := h10.apply_iterate (N * i - i)
    rw [ret_eq X, hb, add_sub_cancel]
    rw [show (gd (↑a / ↑N) (↑N * x))^[N] ((gd q (↑N * x))^[N * i - i] (g x)) = _ from h11]
  linarith

/-- Section 5: `FoldAt.exists_lock` in terms of the step size `η = N h'`. -/
theorem FoldAt.locked (X : Ctx a N r) (hF : FoldAt a N r h u) {η : ℝ} (hη : N * h ≤ η) :
    ∃ v, LockAt a N r (η / N) v ∧ (N * h < η → |retD a N (η / N) v| < 1) ∧ (η = N * h → v = u) := by
  have hN0 : (0 : ℝ) < N := by have : 0 < N := by have := X.three; omega
                               exact_mod_cast this
  obtain ⟨v, h1, h2, h3⟩ := hF.exists_lock X (h' := η / N) (by rwa [le_div_iff₀ hN0, mul_comm])
  refine ⟨v, h1, fun h4 => h2 (by rwa [lt_div_iff₀ hN0, mul_comm]), fun h4 => h3 ?_⟩
  rw [h4]; field_simp

theorem mul_div_label (hN : 0 < N) (η : ℝ) : (N : ℝ) * (η / N) = η := by
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

theorem FoldAt.mem_goodSet (X : Ctx a N r) (hF : FoldAt a N r h u) : N * h ∈ goodSet a N := by
  have hN : 0 < N := by have := X.three; omega
  refine ⟨by linarith [eta_ge X.three hF.six.le], fun η hη => ?_⟩
  obtain ⟨v, hL, -⟩ := hF.locked X hη.le
  have hh : h ≤ η / N := by rw [le_div_iff₀ (by exact_mod_cast hN), mul_comm]; exact hη.le
  have h6 := hF.six.le.trans hh
  have hw := hF.low.le.trans ((band_strictMono X.three).monotoneOn hF.six.le h6 hh)
  obtain ⟨C, D⟩ := hL.crit
  have h1 := cycle_period X h6 hw hL.zone hL.fix
  have h2 := D.captures
  rw [mul_div_label hN] at h1 h2
  exact ⟨_, h1, h2⟩

theorem FoldAt.exists_failure (X : Ctx a N r) (hF : FoldAt a N r h u) :
    ∃ δ : ℝ, 0 < δ ∧ δ < N * h ∧ ∀ η : ℝ, N * h - δ < η → η < N * h →
      (∀ x : ℝ, minimalPeriod (gd ((a : ℝ) / N) η) x = N → 1 < |multiplier ((a : ℝ) / N) η x|) ∧
      ¬ Locked ((a : ℝ) / N) η N := by
  have hN : 0 < N := by have := X.three; omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hF.eventually_repelling X)
  have hη := eta_ge X.three hF.six.le
  have hl0 : l < h := hl
  refine ⟨min (N * (h - l)) 10, lt_min (mul_pos hN0 (by linarith)) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), fun η h1 h2 => ?_⟩
  have h3 : η / N ∈ Ioo l h := by
    constructor
    · rw [lt_div_iff₀ hN0]; have := min_le_left (N * (h - l)) 10; linarith
    · rw [div_lt_iff₀ hN0]; linarith
  have h4 := hl' h3
  rw [mem_ofPred_eq, mul_div_label hN] at h4
  exact ⟨h4, not_locked_of_repelling (by have := min_le_right (N * (h - l)) 10; linarith) hN h4⟩

/-- Section 6: the threshold is `N h` at the fold. -/
theorem FoldAt.threshold_eq (X : Ctx a N r) (hF : FoldAt a N r h u) : threshold a N = N * h := by
  have hm := hF.mem_goodSet X
  refine le_antisymm (csInf_le ⟨0, fun b hb => hb.1.le⟩ hm) (le_csInf ⟨_, hm⟩ fun b hb => ?_)
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ, -, hfail⟩ := hF.exists_failure X
  obtain ⟨η, h1, h2⟩ := exists_between (max_lt hlt (by linarith : N * h - δ < N * h))
  exact (hfail η ((le_max_right _ _).trans_lt h1) h2).2 (hb.2 η ((le_max_left _ _).trans_lt h1))

theorem exists_ctx (hN : 3 ≤ N) (hred : Red a N) : ∃ r, Ctx a N r := by
  obtain ⟨r, ⟨h1, h2, h3⟩, -⟩ := inverse_exists_unique a N hred
  exact ⟨r, hN, hred, h1, h2, h3⟩

/-- For `N ≥ 3`, just below the threshold every cycle of least period `N` is strictly repelling, and the step
size is not `N`-locked. -/
theorem failure_below_threshold (a N : ℕ) (hN : 3 ≤ N) (hred : Red a N) :
    ∃ δ : ℝ, 0 < δ ∧ δ < threshold a N ∧
      ∀ η : ℝ, threshold a N - δ < η → η < threshold a N →
        (∀ x : ℝ, minimalPeriod (gd ((a : ℝ) / N) η) x = N → 1 < |multiplier ((a : ℝ) / N) η x|) ∧
        ¬ Locked ((a : ℝ) / N) η N := by
  obtain ⟨r, X⟩ := exists_ctx hN hred
  obtain ⟨h, u, hF⟩ := exists_fold X
  rw [hF.threshold_eq X]
  exact hF.exists_failure X

/-- Above the threshold there is an attracting cycle of least period `N` with a basin of full measure. It has
`a` positive and `N - a` negative points, and every other periodic orbit is strictly repelling. -/
theorem full_measure_cycle (a N : ℕ) (hred : Red a N) :
    (goodSet a N).Nonempty ∧ 0 < threshold a N ∧
    ∀ η : ℝ, threshold a N < η → ∃ p : ℝ,
      minimalPeriod (gd ((a : ℝ) / N) η) p = N ∧
      |multiplier ((a : ℝ) / N) η p| < 1 ∧
      Captures ((a : ℝ) / N) η p ∧
      SignCount ((a : ℝ) / N) η p a N ∧
      ∀ x : ℝ, 0 < minimalPeriod (gd ((a : ℝ) / N) η) x → x ∉ orbit ((a : ℝ) / N) η p →
        1 < |multiplier ((a : ℝ) / N) η x| := by
  rcases Nat.lt_or_ge N 3 with hN | hN
  · obtain ⟨h1, h2, h3, -⟩ := hred
    obtain rfl : N = 2 := by omega
    obtain rfl : a = 1 := by omega
    rw [threshold_half, label_half]
    exact ⟨⟨8, mem_goodSet_half⟩, by norm_num, fun η hη => half_cycle hη⟩
  · obtain ⟨r, X⟩ := exists_ctx hN hred
    obtain ⟨h, u, hF⟩ := exists_fold X
    have hN' : 0 < N := by omega
    rw [hF.threshold_eq X]
    refine ⟨⟨_, hF.mem_goodSet X⟩, by linarith [eta_ge hN hF.six.le], fun η hη => ?_⟩
    obtain ⟨v, hL, hs, -⟩ := hF.locked X hη.le
    have hh : h ≤ η / N := by rw [le_div_iff₀ (by exact_mod_cast hN'), mul_comm]; exact hη.le
    have h6 := hF.six.le.trans hh
    have hw := hF.low.le.trans ((band_strictMono X.three).monotoneOn hF.six.le h6 hh)
    obtain ⟨C, D⟩ := hL.crit
    have h1 := cycle_period X h6 hw hL.zone hL.fix
    have h2 := D.captures
    have h3 := cycle_signs X h6 hw hL.zone hL.fix
    have h4 := hs hη
    have h5 := fun x => D.repelling (y := x)
    unfold retD at h4
    rw [mul_div_label hN'] at h1 h2 h3 h4 h5
    refine ⟨_, h1, ?_, h2, h3, h5⟩
    rw [multiplier_eq, h1]
    exact h4

end LogisticCycles
