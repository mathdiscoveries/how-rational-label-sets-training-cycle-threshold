/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Below

/-!
# The saddle-node at the threshold

Section 5: at the fold the displacement `P(z, η) = F^N(z) - z` satisfies `P = P_z = 0` and `P_zz P_η < 0` at every
point of the cycle, and the attracting cycle above the fold depends continuously on the step size.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

variable {a N r : ℕ} {h u : ℝ}

/-! ## Derivatives of the iterates -/

/-- The derivative of the `n`-th iterate in the step size. -/
def paramD (q η : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, z => (q - sig ((gd q η)^[n] z)) + slope η ((gd q η)^[n] z) * paramD q η n z

theorem hasDerivAt_param (q η : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (fun η => (gd q η)^[n] z) (paramD q η n z) η := by
  induction n with
  | zero => exact hasDerivAt_const η z
  | succ n ih =>
    have h1 : (fun η => (gd q η)^[n + 1] z) = fun η => (gd q η)^[n] z + η * (q - sig ((gd q η)^[n] z)) := by
      funext η; rw [iterate_succ_apply']; rfl
    rw [h1, paramD]
    have h2 := ih.fun_add ((hasDerivAt_id' η).fun_mul (((hasDerivAt_sig _).comp η ih).const_sub q))
    refine h2.congr_deriv ?_
    unfold slope; simp only [comp_apply]; ring

/-- The first step split off, in place of the last one. -/
theorem paramD_first (q η : ℝ) (n : ℕ) (z : ℝ) :
    paramD q η (n + 1) z = paramD q η n (gd q η z) + slopes q η n (gd q η z) * (q - sig z) := by
  induction n with
  | zero => simp [paramD, slopes_zero]
  | succ n ih =>
    rw [paramD, ih, paramD, slopes_succ, iterate_succ_apply]; ring

/-- Section 5: the parameter derivative of a return is carried along a cycle of multiplier one. -/
theorem paramD_step {q η x : ℝ} {N : ℕ} (hfix : (gd q η)^[N] x = x) (hone : slopes q η N (gd q η x) = 1) :
    paramD q η N (gd q η x) = slope η x * paramD q η N x := by
  have h1 := paramD_first q η N x
  rw [paramD, hfix, hone] at h1
  linarith

theorem slopes_comm (q η : ℝ) (N : ℕ) (z : ℝ) :
    slopes q η N (gd q η z) * slope η z = slope η ((gd q η)^[N] z) * slopes q η N z := by
  have h1 := slopes_add q η 1 N z
  have h2 := slopes_add q η N 1 z
  rw [add_comm 1 N, h2] at h1
  simp only [slopes_succ, slopes_zero, iterate_zero_apply, iterate_one, one_mul] at h1
  linarith

theorem exists_deriv_slopes (q η : ℝ) (n : ℕ) (z : ℝ) : ∃ c, HasDerivAt (slopes q η n) c z := by
  induction n with
  | zero =>
    have : slopes q η 0 = fun _ => 1 := funext (slopes_zero q η)
    exact ⟨0, by rw [this]; exact hasDerivAt_const z 1⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 : slopes q η (n + 1) = fun z => slopes q η n z * slope η ((gd q η)^[n] z) :=
      funext (slopes_succ q η n)
    rw [h1]
    exact ⟨_, hc.fun_mul ((hasDerivAt_slope η _).comp z (hasDerivAt_iterate q η n z))⟩

/-- Section 5: the second derivative of a return is carried along a cycle of multiplier one. -/
theorem second_step {q η x c c' : ℝ} {N : ℕ} (hfix : (gd q η)^[N] x = x) (hone : slopes q η N x = 1)
    (hs : slope η x ≠ 0) (hc : HasDerivAt (slopes q η N) c x) (hc' : HasDerivAt (slopes q η N) c' (gd q η x)) :
    slopes q η N (gd q η x) = 1 ∧ c' * slope η x = c := by
  have h1 : slopes q η N (gd q η x) = 1 := by
    have := slopes_comm q η N x
    rw [hfix, hone, mul_one] at this
    exact mul_right_cancel₀ hs (by rw [this, one_mul])
  refine ⟨h1, ?_⟩
  have hd := hasDerivAt_slope η x
  set s' := -(η * (sig x * (1 - sig x) * (1 - 2 * sig x))) with hs'
  have hl := (hc'.comp x (hasDerivAt_gd_slope q η x)).fun_mul hd
  have hr : HasDerivAt (fun z => slope η ((gd q η)^[N] z) * slopes q η N z)
      (s' * slopes q η N x * slopes q η N x + slope η ((gd q η)^[N] x) * c) x := by
    have h2 : HasDerivAt (slope η) s' ((gd q η)^[N] x) := by rw [hfix]; exact hd
    exact (h2.comp x (hasDerivAt_iterate q η N x)).fun_mul hc
  have heq : (fun z => (slopes q η N ∘ gd q η) z * slope η z) =
      fun z => slope η ((gd q η)^[N] z) * slopes q η N z := funext fun z => slopes_comm q η N z
  rw [heq] at hl
  have h3 := hl.unique hr
  simp only [comp_apply] at h3
  rw [hfix, hone, h1] at h3
  have h4 : c' * slope η x * slope η x = c * slope η x := by linear_combination h3
  exact mul_right_cancel₀ hs h4

/-! ## The signs at the fold point -/

/-- Section 5: the second derivative is negative at the fold offset. -/
theorem FoldAt.second_neg (X : Ctx a N r) (hF : FoldAt a N r h u) {c : ℝ}
    (hc : HasDerivAt (slopes ((a : ℝ) / N) (N * h) N) c (turn (N * h) + u)) : c < 0 := by
  have hone : slopes ((a : ℝ) / N) (N * h) N (turn (N * h) + u) = 1 := hF.retD_one X
  have h1 : HasDerivAt (retD a N h) c u := by
    have := hc.comp u ((hasDerivAt_id' u).const_add (turn (N * h)))
    rwa [mul_one] at this
  have h2 := tendsto_gauge (hasDerivAt_ret X h) h1 (by rw [show retD a N h u = 1 from hone]; norm_num)
  rw [show retD a N h u = 1 from hone] at h2
  obtain ⟨i1, i2, i3⟩ := interior_of_le X hF.six.le hF.low.le hF.high.le hF.dom hF.fix.ge
  -- a point of the domain on the left
  have hev : ∀ᶠ x in 𝓝[<] u, x ∈ Dom a N r h := by
    have e1 : ∀ᶠ x in 𝓝 u, -(1 / 4) < x := lt_mem_nhds i1
    have e3 : ∀ᶠ x in 𝓝 u, -(1 / 4) < Pass a N (N - r) h x :=
      (hasDerivAt_pass X.first h u).continuousAt.eventually (lt_mem_nhds i3)
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e3, self_mem_nhdsWithin] with x x1 x3 x2
    exact ⟨x1.le, (le_of_lt x2).trans i2.le, x3.le⟩
  obtain ⟨x₀, hx₀, hx₀u⟩ := (hev.and self_mem_nhdsWithin).exists
  have hx₀u' : x₀ < u := hx₀u
  have hpos : 0 < 1 / (Ret a N r h x₀ - u) - 1 / (x₀ - u) := by
    have h3 : Ret a N r h x₀ < x₀ := lt_of_le_of_ne (hF.le x₀ hx₀) fun e =>
      hx₀u'.ne (fixed_unique X hF.six.le hF.low.le hF.high.le hF.le hx₀ e hF.dom hF.fix)
    have := one_div_lt_one_div_of_neg_of_lt (by linarith : x₀ - u < 0) (by linarith : Ret a N r h x₀ - u < x₀ - u)
    linarith
  have h4 : 1 / (Ret a N r h x₀ - u) - 1 / (x₀ - u) ≤ -c / (2 * 1) := by
    have h2' : Tendsto (gauge 1 (Ret a N r h) u) (𝓝[<] u) (𝓝 (-c / (2 * 1))) :=
      h2.mono_left (nhdsWithin_mono u fun x hx => ne_of_lt hx)
    refine ge_of_tendsto h2' ?_
    filter_upwards [hev, Ioo_mem_nhdsLT hx₀u'] with x hx hx'
    have := ret_gauge X hF.six.le hF.low.le hF.high.le hF.dom hF.fix (hF.retD_one X) hx₀ hx hx₀u'.ne hx'.2.ne hx'.1
    unfold gauge
    rw [hF.fix]
    exact this.le
  linarith

/-- Section 5: the parameter derivative is positive at the fold offset. -/
theorem FoldAt.param_pos (X : Ctx a N r) (hF : FoldAt a N r h u) :
    0 < paramD ((a : ℝ) / N) (N * h) N (turn (N * h) + u) := by
  have hN0 : (0 : ℝ) < N := by have : 0 < N := by have := X.three; omega
                               exact_mod_cast this
  set p := turn (N * h) + u with hp
  have ht := hasDerivAt_turn X.three hF.six.le
  have h1 : HasDerivAt (fun x : ℝ => (gd ((a : ℝ) / N) (N * x))^[N] p) (paramD ((a : ℝ) / N) (N * h) N p * N) h := by
    have h2 : HasDerivAt (fun x : ℝ => (N : ℝ) * x) N h := by
      simpa using (hasDerivAt_id' h).const_mul (N : ℝ)
    exact (hasDerivAt_param ((a : ℝ) / N) (N * h) N p).comp h h2
  have h2 : HasDerivAt (fun x : ℝ => Ret a N r h (p - turn (N * x)) - (p - turn (N * x))) 0 h := by
    have e1 : HasDerivAt (fun x : ℝ => p - turn (N * x)) (-turnD N h) h := ht.const_sub p
    have e2 : HasDerivAt (Ret a N r h) 1 (p - turn (N * h)) := by
      rw [hp, add_sub_cancel_left]
      exact (hasDerivAt_ret X h u).congr_deriv (hF.retD_one X)
    refine ((e2.comp h e1).fun_sub e1).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun x : ℝ => (gd ((a : ℝ) / N) (N * x))^[N] p -
      (Ret a N r h (p - turn (N * x)) - (p - turn (N * x))) - 29 / 100 * (x - h))
      (paramD ((a : ℝ) / N) (N * h) N p * N - 0 - 29 / 100 * 1) h :=
    (h1.fun_sub h2).fun_sub (((hasDerivAt_id' h).sub_const h).const_mul _)
  -- the difference quotients from the right are nonnegative
  have hval : (gd ((a : ℝ) / N) (N * h))^[N] p = p := by rw [hp, iterate_ret X, hF.fix]
  obtain ⟨i1, i2, i3⟩ := interior_of_le X hF.six.le hF.low.le hF.high.le hF.dom hF.fix.ge
  have hoff : ContinuousAt (fun x : ℝ => p - turn (N * x)) h := (ht.const_sub p).continuousAt
  have hoff' : p - turn (N * h) = u := by rw [hp, add_sub_cancel_left]
  have hev : ∀ᶠ x in 𝓝[>] h, h < x ∧ band N x ≤ 1 / 50 ∧ p - turn (N * x) ∈ Dom a N r h := by
    have e0 : ∀ᶠ x in 𝓝 h, band N x < 1 / 50 :=
      (hasDerivAt_band X.three hF.six.le).continuousAt.eventually (gt_mem_nhds hF.high)
    have e1 : ∀ᶠ x in 𝓝 h, -(1 / 4) < p - turn (N * x) :=
      hoff.eventually (lt_mem_nhds (by simp only [hoff']; exact i1))
    have e2 : ∀ᶠ x in 𝓝 h, p - turn (N * x) < 9 / 20 :=
      hoff.eventually (gt_mem_nhds (by simp only [hoff']; exact i2))
    have e3 : ∀ᶠ x in 𝓝 h, -(1 / 4) < Pass a N (N - r) h (p - turn (N * x)) := by
      have c1 : ContinuousAt (Pass a N (N - r) h) (p - turn (N * h)) := (hasDerivAt_pass X.first h _).continuousAt
      exact (c1.comp (f := fun x : ℝ => p - turn (N * x)) hoff).eventually
        (lt_mem_nhds (by simp only [comp_apply]; rw [hoff']; exact i3))
    filter_upwards [nhdsWithin_le_nhds e0, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3,
      self_mem_nhdsWithin] with x x0 x1 x2 x3 x4
    exact ⟨x4, x0.le, x1.le, x2.le, x3.le⟩
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h3).mono_left
    (show 𝓝[>] h ≤ 𝓝[≠] h from nhdsWithin_mono h fun x hx => ne_of_gt hx)
  have h5 : 0 ≤ paramD ((a : ℝ) / N) (N * h) N p * N - 0 - 29 / 100 * 1 := by
    refine ge_of_tendsto h4 ?_
    filter_upwards [hev] with x ⟨x1, x2, x3⟩
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith)
    have e1 := (ret_param_ge X hF.six.le hF.low.le x1.le x2 x3).2
    have e2 := iterate_ret X x (p - turn (N * x))
    rw [add_sub_cancel] at e2
    rw [hval, e2, hoff', hF.fix]
    linarith
  have h6 : 0 < paramD ((a : ℝ) / N) (N * h) N p * N := by linarith
  exact pos_of_mul_pos_left h6 hN0.le

/-- Section 5: the signs hold along the whole cycle. -/
theorem FoldAt.signs (X : Ctx a N r) (hF : FoldAt a N r h u) (i : ℕ) :
    let x := (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u)
    (gd ((a : ℝ) / N) (N * h))^[N] x = x ∧ slopes ((a : ℝ) / N) (N * h) N x = 1 ∧
      ∃ c, HasDerivAt (slopes ((a : ℝ) / N) (N * h) N) c x ∧ c * paramD ((a : ℝ) / N) (N * h) N x < 0 := by
  have hN : 0 < N := by have := X.three; omega
  induction i with
  | zero =>
    obtain ⟨c, hc⟩ := exists_deriv_slopes ((a : ℝ) / N) (N * h) N (turn (N * h) + u)
    refine ⟨by rw [iterate_zero_apply, iterate_ret X, hF.fix], hF.retD_one X, c, hc, ?_⟩
    exact mul_neg_of_neg_of_pos (hF.second_neg X hc) (hF.param_pos X)
  | succ i ih =>
    simp only [iterate_succ_apply'] at ih ⊢
    set x := (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u)
    obtain ⟨h1, h2, c, hc, h3⟩ := ih
    have hs : slope (N * h) x ≠ 0 := by
      have h4 : slopes ((a : ℝ) / N) (N * h) N x ≠ 0 := by rw [h2]; norm_num
      exact (slopes_ne_zero_iff _ _ _ _).1 h4 0 hN
    obtain ⟨c', hc'⟩ := exists_deriv_slopes ((a : ℝ) / N) (N * h) N (gd ((a : ℝ) / N) (N * h) x)
    obtain ⟨h5, h6⟩ := second_step h1 h2 hs hc hc'
    refine ⟨?_, h5, c', hc', ?_⟩
    · rw [← iterate_succ_apply, iterate_succ_apply', h1]
    · rw [paramD_step h1 h5, ← mul_assoc, h6]; exact h3

/-! ## The continuous branch -/

theorem tendsto_ret {ι : Type*} {l : Filter ι} {x y : ι → ℝ} (a r : ℕ) (hN : 3 ≤ N) (h6 : 6 < h)
    (hx : Tendsto x l (𝓝 h)) (hy : Tendsto y l (𝓝 u)) :
    Tendsto (fun i => Ret a N r (x i) (y i)) l (𝓝 (Ret a N r h u)) :=
  tendsto_pass (N - a) r hN h6 hx (tendsto_pass a (N - r) hN h6 hx hy)

/-- Section 5: a choice of the fixed offsets from the fold on is continuous. Limits of fixed offsets are
nonrepelling fixed offsets in the first phase, and there is only one. -/
theorem FoldAt.continuous_choice (X : Ctx a N r) (hF : FoldAt a N r h u) {v : ℝ → ℝ}
    (hv : ∀ x, h ≤ x → LockAt a N r x (v x) ∧ |retD a N x (v x)| ≤ 1) : ContinuousOn v (Ici h) := by
  intro x₀ hx₀
  have h6 : 6 < x₀ := hF.six.trans_le hx₀
  have hN : 0 < N := by have := X.three; omega
  have hbc : ContinuousAt (band N) x₀ := (hasDerivAt_band X.three h6.le).continuousAt
  have hw : -(1 / 50) ≤ band N x₀ :=
    hF.low.le.trans ((band_strictMono X.three).monotoneOn hF.six.le h6.le hx₀)
  have hmem : ∀ᶠ x in 𝓝[Ici h] x₀, h ≤ x := self_mem_nhdsWithin
  refine (isCompact_Icc (a := -(1 / 4)) (b := band N x₀ + 1)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hmem, nhdsWithin_le_nhds (hbc.eventually (gt_mem_nhds (by linarith : band N x₀ < band N x₀ + 1 / 2)))]
      with x hx hx'
    have := (hv x hx).1.zone
    exact ⟨this.low, by linarith [this.high]⟩
  · intro y _ hy
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hy
    have hUid : Tendsto (fun x => x) (U : Filter ℝ) (𝓝 x₀) := hU.trans nhdsWithin_le_nhds
    have hUm : ∀ᶠ x in (U : Filter ℝ), h ≤ x := hU hmem
    have hP := tendsto_pass a (N - r) X.three h6 hUid hUy
    have hR := tendsto_ret a r X.three h6 hUid hUy
    have hturn : Tendsto (fun x : ℝ => turn (N * x)) (U : Filter ℝ) (𝓝 (turn (N * x₀))) :=
      ((hasDerivAt_turn X.three h6.le).continuousAt.tendsto).comp hUid
    have hZ : Zone a N r x₀ y := by
      refine ⟨ge_of_tendsto hUy ?_, ?_, ge_of_tendsto hP ?_⟩
      · filter_upwards [hUm] with x hx using (hv x hx).1.zone.low
      · refine le_of_tendsto_of_tendsto hUy ((hbc.tendsto.comp hUid).add_const _) ?_
        filter_upwards [hUm] with x hx using (hv x hx).1.zone.high
      · filter_upwards [hUm] with x hx using (hv x hx).1.zone.mid
    have hfix : Ret a N r x₀ y = y := by
      refine tendsto_nhds_unique hR (hUy.congr' ?_)
      filter_upwards [hUm] with x hx using (hv x hx).1.fix.symm
    have hs : |retD a N x₀ y| ≤ 1 := by
      have h1 : Tendsto (fun x => ((N : ℝ) * x, turn (N * x) + v x)) (U : Filter ℝ)
          (𝓝 (N * x₀, turn (N * x₀) + y)) := (hUid.const_mul _).prodMk_nhds (hturn.add hUy)
      have h2 := (((continuous_slopes_joint ((a : ℝ) / N) N).tendsto _).comp h1).abs
      refine le_of_tendsto h2 ?_
      filter_upwards [hUm] with x hx using (hv x hx).2
    have hL := (hv x₀ hx₀).1
    obtain ⟨C, D⟩ := hL.crit
    obtain ⟨k, hk⟩ := mem_orbit_of_slopes_le D hN (by rw [iterate_ret X, hfix]) hs
    have hp := cycle_period X h6.le hw hL.zone hL.fix
    have hk' : (gd ((a : ℝ) / N) (N * x₀))^[k % N] (turn (N * x₀) + v x₀) = turn (N * x₀) + y := by
      have h1 : (gd ((a : ℝ) / N) (N * x₀))^[k % N] (turn (N * x₀) + v x₀) =
          (gd ((a : ℝ) / N) (N * x₀))^[k] (turn (N * x₀) + v x₀) := by
        have := iterate_mod_minimalPeriod_eq (f := gd ((a : ℝ) / N) (N * x₀)) (x := turn (N * x₀) + v x₀) (n := k)
        rwa [hp] at this
      rw [h1]; exact hk
    rcases Nat.eq_zero_or_pos (k % N) with h0 | h0
    · rw [h0, iterate_zero_apply] at hk'; linarith
    · exact absurd hk' (not_mem_zone X h6.le hw hL.zone h0 (Nat.mod_lt _ hN) hZ.low hZ.high)

/-- For `N ≥ 3` the threshold `E` itself is `N`-locked, with the same sign count, and the cycle arises there in a
nondegenerate saddle-node: at each point of the cycle `P = P_z = 0` and `P_zz P_η < 0`. The number `γ(E)` is a
point of this cycle. The function `γ` is continuous on `[E, ∞)`, and for every `η > E` the number `γ(η)` is a
point of the attracting cycle with a basin of full measure. -/
theorem saddle_node_at_threshold (a N : ℕ) (hN : 3 ≤ N) (hred : Red a N) :
    ∃ γ : ℝ → ℝ,
      minimalPeriod (gd ((a : ℝ) / N) (threshold a N)) (γ (threshold a N)) = N ∧
      Captures ((a : ℝ) / N) (threshold a N) (γ (threshold a N)) ∧
      SignCount ((a : ℝ) / N) (threshold a N) (γ (threshold a N)) a N ∧
      (∀ x ∈ orbit ((a : ℝ) / N) (threshold a N) (γ (threshold a N)),
        displacement ((a : ℝ) / N) N x (threshold a N) = 0 ∧
        deriv (fun z => displacement ((a : ℝ) / N) N z (threshold a N)) x = 0 ∧
        deriv (deriv fun z => displacement ((a : ℝ) / N) N z (threshold a N)) x *
          deriv (fun η => displacement ((a : ℝ) / N) N x η) (threshold a N) < 0) ∧
      ContinuousOn γ (Ici (threshold a N)) ∧
      ∀ η : ℝ, threshold a N < η →
        minimalPeriod (gd ((a : ℝ) / N) η) (γ η) = N ∧
        |multiplier ((a : ℝ) / N) η (γ η)| < 1 ∧
        Captures ((a : ℝ) / N) η (γ η) := by
  obtain ⟨r, X⟩ := exists_ctx hN hred
  obtain ⟨h, u, hF⟩ := exists_fold X
  have hN' : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN'
  rw [hF.threshold_eq X]
  have hch : ∀ x, ∃ v, h ≤ x → LockAt a N r x v ∧ (h < x → |retD a N x v| < 1) ∧ (x = h → v = u) := by
    intro x
    by_cases hx : h ≤ x
    · obtain ⟨v, hv⟩ := hF.exists_lock X hx
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose v hv using hch
  have hvh : v h = u := (hv h le_rfl).2.2 rfl
  have hv1 : ∀ x, h ≤ x → LockAt a N r x (v x) ∧ |retD a N x (v x)| ≤ 1 := by
    intro x hx
    refine ⟨(hv x hx).1, ?_⟩
    rcases hx.eq_or_lt with h1 | h1
    · subst h1; rw [hvh, hF.retD_one X, abs_one]
    · exact ((hv x hx).2.1 h1).le
  have hcont := hF.continuous_choice X hv1
  have hdiv : ∀ η, N * h ≤ η → h ≤ η / N := fun η hη => by rwa [le_div_iff₀ hN0, mul_comm]
  have hsix : ∀ η, N * h ≤ η → 6 ≤ η / N := fun η hη => hF.six.le.trans (hdiv η hη)
  have hNh : N * h / N = h := by field_simp
  have hband : ∀ η, N * h ≤ η → -(1 / 50) ≤ band N (η / N) := fun η hη =>
    hF.low.le.trans ((band_strictMono X.three).monotoneOn hF.six.le (hsix η hη) (hdiv η hη))
  have hγ : turn (N * h) + v (N * h / N) = turn (N * h) + u := by rw [hNh, hvh]
  have hLu := (hv1 h le_rfl).1
  rw [hvh] at hLu
  refine ⟨fun η => turn η + v (η / N), ?_, ?_, ?_, ?_, ?_, fun η hη => ⟨?_, ?_, ?_⟩⟩
  · simp only [hγ]; exact cycle_period X hF.six.le hF.low.le hLu.zone hLu.fix
  · simp only [hγ]; obtain ⟨C, D⟩ := hLu.crit; exact D.captures
  · simp only [hγ]; exact cycle_signs X hF.six.le hF.low.le hLu.zone hLu.fix
  · simp only [hγ]
    rintro _ ⟨i, rfl⟩
    obtain ⟨h1, h2, c, hc, h3⟩ := hF.signs X i
    simp only
    set x := (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u)
    have hd : deriv (fun z => displacement ((a : ℝ) / N) N z (N * h)) =
        fun z => slopes ((a : ℝ) / N) (N * h) N z - 1 := by
      funext z
      exact ((hasDerivAt_iterate _ _ N z).fun_sub (hasDerivAt_id' z)).deriv
    refine ⟨by unfold displacement; rw [h1, sub_self], by rw [hd]; simp only [h2, sub_self], ?_⟩
    rw [hd, (hc.sub_const 1).deriv]
    have h4 : deriv (fun η => displacement ((a : ℝ) / N) N x η) (N * h) = paramD ((a : ℝ) / N) (N * h) N x :=
      ((hasDerivAt_param _ _ N x).sub_const x).deriv
    rw [h4]; exact h3
  · have h1 : ContinuousOn turn (Ici (N * h)) := by
      refine Real.continuousOn_arcosh.comp (by fun_prop) fun η hη => ?_
      have : N * h ≤ η := hη
      have := eta_ge X.three hF.six.le
      rw [mem_Ici]; linarith
    exact h1.add (hcont.comp (by fun_prop) fun η hη => hdiv η hη)
  · have := cycle_period X (hsix η hη.le) (hband η hη.le) (hv1 _ (hdiv η hη.le)).1.zone (hv1 _ (hdiv η hη.le)).1.fix
    rwa [mul_div_label hN'] at this
  · have h1 := cycle_period X (hsix η hη.le) (hband η hη.le) (hv1 _ (hdiv η hη.le)).1.zone
      (hv1 _ (hdiv η hη.le)).1.fix
    have h2 := (hv _ (hdiv η hη.le)).2.1 (by rwa [lt_div_iff₀ hN0, mul_comm])
    rw [mul_div_label hN'] at h1
    unfold retD at h2
    rw [mul_div_label hN'] at h2
    rw [multiplier_eq, h1]; exact h2
  · obtain ⟨C, D⟩ := (hv1 _ (hdiv η hη.le)).1.crit
    have := D.captures
    rwa [mul_div_label hN'] at this

end LogisticCycles
