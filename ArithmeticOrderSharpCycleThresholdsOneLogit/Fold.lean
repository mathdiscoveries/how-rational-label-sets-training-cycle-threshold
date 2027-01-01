/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Passage
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Phase
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Schwarz

/-!
# The return map and its fold

Section 5: the return map `Ret` is the composition of the two passages. In the band `|w| ≤ 0.02` there is one
step size `N h` at which its graph touches the diagonal, and it touches it at one point with slope one. In place
of the text's strict concavity the proofs use the two inequalities of `Schwarz`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-- The text's `T(u, h)`: the return map in the offset. -/
def Ret (a N r : ℕ) (h u : ℝ) : ℝ := Pass (N - a) N r h (Pass a N (N - r) h u)

/-- The standing data: a reduced label with `N ≥ 3` and the inverse `r` of its numerator. -/
structure Ctx (a N r : ℕ) : Prop where
  /-- the denominator is at least three -/
  three : 3 ≤ N
  /-- the label is reduced -/
  red : Red a N
  /-- the inverse is positive -/
  pos : 0 < r
  /-- the inverse is below `N` -/
  lt : r < N
  /-- the inverse is an inverse -/
  inv : a * r ≡ 1 [MOD N]

variable {a N r s : ℕ} {h u : ℝ}

theorem Ctx.first (X : Ctx a N r) : IsTurn a N (N - r) := isTurn_first X.red X.pos X.lt X.inv

theorem Ctx.second (X : Ctx a N r) : IsTurn (N - a) N r := isTurn_second X.red X.pos X.lt X.inv

/-! ## Values of a passage in the band -/

section

variable (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h)

include hT hN hh

theorem pass_near (hu : Adm N h u) :
    |Pass a N s h u - (band N h + humpAt N h u)| ≤ 22 / 5 * Real.exp (-h) := by
  rw [pass_eq hT hN hh, sub_sub_cancel_left, abs_neg]
  exact abs_err_le hT hN hh hu

theorem pass_lt (hu : Adm N h u) : Pass a N s h u < band N h + 411 / 1000 := by
  have h1 := (abs_le.1 (pass_near hT hN hh hu)).2
  linarith [small_eps hh, humpAt_le hN hh hu.1]

theorem pass_left_lt (hw : -(1 / 50) ≤ band N h) (hw' : band N h ≤ 1 / 50) :
    Pass a N s h (-(1 / 4)) < -(1 / 4) := by
  have h1 := (abs_le.1 (pass_near hT hN hh (adm_of_mem hN hh hw le_rfl (by norm_num)))).2
  have h2 : humpAt N h (-(1 / 4)) ≤ -(57 / 200) := by
    have h3 : (1284 / 1000 : ℝ) ≤ Real.exp (1 / 4) :=
      le_exp_of _ (by norm_num) 7 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    refine hump_le_of (Real.exp_pos _).le (exp_neg_turn_lt (eta_ge hN hh)).le ?_ ?_ <;>
      · rw [neg_neg]; linarith
  linarith [small_eps hh]

theorem pass_right_gt (hw : -(1 / 50) ≤ band N h) : 19 / 100 < Pass a N s h (9 / 20) := by
  have h1 := (abs_le.1 (pass_near hT hN hh (adm_of_mem hN hh hw (by norm_num) le_rfl))).1
  have h2 := (humpAt_quad (u := 9 / 20) hN hh (by norm_num) le_rfl).1
  linarith [small_eps hh]

theorem pass_le_add (hw : -(1 / 50) ≤ band N h) (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) :
    Pass a N s h u ≤ band N h + u + 22 / 5 * Real.exp (-h) := by
  have h1 := (abs_le.1 (pass_near hT hN hh (adm_of_mem hN hh hw h2 h3))).2
  linarith [humpAt_le_self hN hh h2]

theorem passD_pos (hw : -(1 / 50) ≤ band N h) (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) :
    0 < (den (N * h) (turn (N * h) + u) - 1) * prodQ a N s h u := by
  have h4 := (prodQ_bounds hT hN hh (adm_of_mem hN hh hw h2 h3)).1
  have h5 := (den_bounds (eta_ge hN hh) h2 h3).1
  exact mul_pos (by linarith) (by linarith [small_eps hh])

theorem pass_strictMono (hw : -(1 / 50) ≤ band N h) :
    StrictMonoOn (Pass a N s h) (Icc (-(1 / 4)) (9 / 20)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (hasDerivAt_pass hT h x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(hasDerivAt_pass hT h x).deriv]
  exact passD_pos hT hN hh hw (interior_subset hx).1 (interior_subset hx).2

/-- A passage increases up to the critical offset. -/
theorem pass_strictMono_crit (hw : -(1 / 50) ≤ band N h) {c : ℝ} (hc : c ≤ 9 / 10)
    (hD : ∀ u, -(1 / 4) ≤ u → u < c → 1 < den (N * h) (turn (N * h) + u)) :
    StrictMonoOn (Pass a N s h) (Icc (-(1 / 4)) c) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (hasDerivAt_pass hT h x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_pass hT h x).deriv]
  have h4 := (prodQ_bounds hT hN hh (adm_of_le hN hh hw hx.1.le
    (le_max_of_le_left (hx.2.le.trans hc)))).1
  exact mul_pos (by linarith [hD x hx.1.le hx.2]) (by linarith [small_eps hh])

end

/-! ## The return map -/

/-- From the negative side, `r` steps are the second passage. -/
theorem iterate_neg (X : Ctx a N r) (h v : ℝ) :
    (gd ((a : ℝ) / N) (N * h))^[r] (-(turn (N * h) + v)) = turn (N * h) + Pass (N - a) N r h v := by
  have h1 := iterate_reflect (((N - a : ℕ) : ℝ) / N) (N * h) r (turn (N * h) + v)
  rw [label_compl X.red, sub_sub_cancel] at h1
  rw [h1, Pass, label_compl X.red]; ring

theorem iterate_pos (a N s : ℕ) (h u : ℝ) :
    (gd ((a : ℝ) / N) (N * h))^[s] (turn (N * h) + u) = -(turn (N * h) + Pass a N s h u) := by
  rw [Pass]; ring

/-- `Ret` is the `N`-th iterate in the offset. -/
theorem iterate_ret (X : Ctx a N r) (h u : ℝ) :
    (gd ((a : ℝ) / N) (N * h))^[N] (turn (N * h) + u) = turn (N * h) + Ret a N r h u := by
  have h1 : N = r + (N - r) := by have := X.lt; omega
  calc (gd ((a : ℝ) / N) (N * h))^[N] (turn (N * h) + u)
      = (gd ((a : ℝ) / N) (N * h))^[r + (N - r)] (turn (N * h) + u) := by rw [← h1]
    _ = _ := by rw [iterate_add_apply, iterate_pos, iterate_neg X, Ret]

theorem ret_eq (X : Ctx a N r) (h u : ℝ) :
    Ret a N r h u = (gd ((a : ℝ) / N) (N * h))^[N] (turn (N * h) + u) - turn (N * h) := by
  rw [iterate_ret X]; ring

/-- The derivative of the return map in the offset. -/
def retD (a N : ℕ) (h u : ℝ) : ℝ := slopes ((a : ℝ) / N) (N * h) N (turn (N * h) + u)

theorem hasDerivAt_ret (X : Ctx a N r) (h u : ℝ) : HasDerivAt (Ret a N r h) (retD a N h u) u := by
  have h1 : Ret a N r h = fun u => (gd ((a : ℝ) / N) (N * h))^[N] (turn (N * h) + u) - turn (N * h) :=
    funext (ret_eq X h)
  rw [h1]
  refine (((hasDerivAt_iterate _ (N * h) N (turn (N * h) + u)).comp u
    ((hasDerivAt_id' u).const_add (turn (N * h)))).sub_const (turn (N * h))).congr_deriv ?_
  rw [mul_one, retD]

theorem retD_eq (X : Ctx a N r) (h u : ℝ) : retD a N h u =
    (den (N * h) (turn (N * h) + Pass a N (N - r) h u) - 1) * prodQ (N - a) N r h (Pass a N (N - r) h u) *
      ((den (N * h) (turn (N * h) + u) - 1) * prodQ a N (N - r) h u) :=
  (hasDerivAt_ret X h u).unique ((hasDerivAt_pass X.second h _).comp u (hasDerivAt_pass X.first h u))

/-- The offsets `u` of `[-1/4, 9/20]` whose first image is at least `-1/4`: the domain `[L, 9/20]` of the text. -/
def Dom (a N r : ℕ) (h : ℝ) : Set ℝ := {u | -(1 / 4) ≤ u ∧ u ≤ 9 / 20 ∧ -(1 / 4) ≤ Pass a N (N - r) h u}

section

variable (X : Ctx a N r) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) (hw' : band N h ≤ 1 / 50)

include X hh hw hw'

theorem pass_dom (hu : u ∈ Dom a N r h) :
    -(1 / 4) ≤ Pass a N (N - r) h u ∧ Pass a N (N - r) h u < 9 / 20 :=
  ⟨hu.2.2, by linarith [pass_lt X.first X.three hh (adm_of_mem X.three hh hw hu.1 hu.2.1)]⟩

theorem ret_lt (hu : u ∈ Dom a N r h) : Ret a N r h u < 9 / 20 := by
  have h1 := pass_dom X hh hw hw' hu
  have := pass_lt X.second X.three hh (adm_of_mem X.three hh hw h1.1 h1.2.le)
  unfold Ret; linarith

theorem retD_pos (hu : u ∈ Dom a N r h) : 0 < retD a N h u := by
  have h1 := pass_dom X hh hw hw' hu
  rw [retD_eq X]
  exact mul_pos (passD_pos X.second X.three hh hw h1.1 h1.2.le) (passD_pos X.first X.three hh hw hu.1 hu.2.1)

omit hw' in
theorem dom_ordConnected : (Dom a N r h).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2.1, hx.2.2.trans ?_⟩⟩
  exact (pass_strictMono X.first X.three hh hw).monotoneOn ⟨hx.1, hx.2.1⟩
    ⟨hx.1.trans hz.1, hz.2.trans hy.2.1⟩ hz.1

omit hw' in
theorem dom_of_ge {x : ℝ} (hu : u ∈ Dom a N r h) (hux : u ≤ x) (hx : x ≤ 9 / 20) : x ∈ Dom a N r h :=
  ⟨hu.1.trans hux, hx, hu.2.2.trans ((pass_strictMono X.first X.three hh hw).monotoneOn ⟨hu.1, hu.2.1⟩
    ⟨hu.1.trans hux, hx⟩ hux)⟩

theorem ret_strictMono : StrictMonoOn (Ret a N r h) (Dom a N r h) := by
  intro x hx y hy hxy
  have h1 := pass_dom X hh hw hw' hx
  have h2 := pass_dom X hh hw hw' hy
  exact pass_strictMono X.second X.three hh hw ⟨h1.1, h1.2.le⟩ ⟨h2.1, h2.2.le⟩
    (pass_strictMono X.first X.three hh hw ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ hxy)

/-- An offset that does not move down is in the interior of the domain. -/
theorem interior_of_le (hu : u ∈ Dom a N r h) (hle : u ≤ Ret a N r h u) :
    -(1 / 4) < u ∧ u < 9 / 20 ∧ -(1 / 4) < Pass a N (N - r) h u := by
  have h1 := pass_left_lt X.first X.three hh hw hw'
  have h2 := pass_left_lt X.second X.three hh hw hw'
  refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_lt hle (ret_lt X hh hw hw' hu),
    lt_of_le_of_ne hu.2.2 fun e => ?_⟩
  · have := hu.2.2; rw [← e] at this; linarith
  · unfold Ret at hle; rw [← e] at hle; linarith [hu.1]

/-- The first inequality of `Schwarz` for the return map. -/
theorem retD_mul_lt {x y : ℝ} (hx : x ∈ Dom a N r h) (hy : y ∈ Dom a N r h) (hxy : x ≠ y) :
    retD a N h x * retD a N h y * (x - y) ^ 2 < (Ret a N r h x - Ret a N r h y) ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := X.three; omega⟩
  have hη : 4 < N * h := by linarith [eta_ge X.three hh]
  set I := (fun z => z - turn (N * h)) ⁻¹' Dom a N r h with hI
  have hIo : I.OrdConnected := by
    refine ⟨fun p hp q hq z hz => ?_⟩
    exact (dom_ordConnected X hh hw).out hp hq ⟨sub_le_sub_right hz.1 _, sub_le_sub_right hz.2 _⟩
  have hne : ∀ z ∈ I, slopes ((a : ℝ) / N) (N * h) (n + 1) z ≠ 0 := fun z hz => by
    have h1 := retD_pos X hh hw hw' hz
    rw [retD, add_sub_cancel] at h1
    rw [← hn]; exact h1.ne'
  have hm : ∀ x, x ∈ Dom a N r h → turn (N * h) + x ∈ I := fun x hx => by
    change turn (N * h) + x - turn (N * h) ∈ Dom a N r h; rwa [add_sub_cancel_left]
  have h2 := slopes_mul_lt hη hIo n hne (hm x hx) (hm y hy) (by simpa using hxy)
  rw [← hn] at h2
  rw [ret_eq X, ret_eq X, sub_sub_sub_cancel_right]
  rwa [add_sub_add_left_eq_sub] at h2

/-- The second inequality of `Schwarz` for the return map, at a fixed offset of slope one. -/
theorem ret_gauge {x y : ℝ} (hu : u ∈ Dom a N r h) (hfix : Ret a N r h u = u) (hone : retD a N h u = 1)
    (hx : x ∈ Dom a N r h) (hy : y ∈ Dom a N r h) (hxu : x ≠ u) (hyu : y ≠ u) (hxy : x < y) :
    1 / (Ret a N r h x - u) - 1 / (x - u) < 1 / (Ret a N r h y - u) - 1 / (y - u) := by
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := X.three; omega⟩
  have hη : 4 < N * h := by linarith [eta_ge X.three hh]
  set I := (fun z => z - turn (N * h)) ⁻¹' Dom a N r h with hI
  have hIo : I.OrdConnected := by
    refine ⟨fun p hp q hq z hz => ?_⟩
    exact (dom_ordConnected X hh hw).out hp hq ⟨sub_le_sub_right hz.1 _, sub_le_sub_right hz.2 _⟩
  have hne : ∀ z ∈ I, slopes ((a : ℝ) / N) (N * h) (n + 1) z ≠ 0 := fun z hz => by
    have h1 := retD_pos X hh hw hw' hz
    rw [retD, add_sub_cancel] at h1
    rw [← hn]; exact h1.ne'
  have hm : ∀ x, x ∈ Dom a N r h → turn (N * h) + x ∈ I := fun x hx => by
    change turn (N * h) + x - turn (N * h) ∈ Dom a N r h; rwa [add_sub_cancel_left]
  have h2 := gauge_lt hη hIo n hne (hm u hu) (hm x hx) (hm y hy) (by simpa using hxu) (by simpa using hyu)
    (by linarith)
  rw [← hn] at h2
  unfold gauge at h2
  have h3 : slopes ((a : ℝ) / N) (N * h) N (turn (N * h) + u) = 1 := hone
  have h4 : ∀ x, (gd ((a : ℝ) / N) (N * h))^[N] (turn (N * h) + x) -
      (gd ((a : ℝ) / N) (N * h))^[N] (turn (N * h) + u) = Ret a N r h x - u := fun x => by
    rw [iterate_ret X, iterate_ret X, hfix]; ring
  rw [h3, h4, h4, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at h2
  exact h2

/-- Section 5: a fixed offset of slope one lies at a point where the graph of the return map touches the
diagonal from below. -/
theorem ret_le_of_fold (hu : u ∈ Dom a N r h) (hfix : Ret a N r h u = u) (hone : retD a N h u = 1) {b : ℝ}
    (hb : b ∈ Dom a N r h) : Ret a N r h b ≤ b := by
  by_contra hlt
  push Not at hlt
  have hbu : b ≠ u := fun e => by rw [e, hfix] at hlt; exact lt_irrefl _ hlt
  -- the left end of the domain
  have hc : ContinuousOn (Pass a N (N - r) h) (Icc (-(1 / 4)) b) := fun x _ =>
    (hasDerivAt_pass X.first h x).continuousAt.continuousWithinAt
  obtain ⟨l, hl, hl'⟩ := intermediate_value_Icc hb.1 hc
    ⟨(pass_left_lt X.first X.three hh hw hw').le, hb.2.2⟩
  have hlD : l ∈ Dom a N r h := ⟨hl.1, hl.2.trans hb.2.1, hl'.ge⟩
  have hRl : Ret a N r h l < l := by
    unfold Ret; rw [hl']; linarith [pass_left_lt X.second X.three hh hw hw', hl.1]
  have hlu : l < u := by
    have h1 : l ≤ u := by
      by_contra h
      push Not at h
      have := pass_strictMono X.first X.three hh hw ⟨hu.1, hu.2.1⟩ ⟨hlD.1, hlD.2.1⟩ h
      linarith [hu.2.2]
    exact lt_of_le_of_ne h1 fun e => by rw [e, hfix] at hRl; exact lt_irrefl _ hRl
  have hlb : l < b := lt_of_le_of_ne hl.2 fun e => by rw [e] at hRl; exact lt_irrefl _ (hRl.trans hlt)
  have hg := ret_gauge X hh hw hw' hu hfix hone hlD hb hlu.ne hbu hlb
  have h1 : 1 / (l - u) < 1 / (Ret a N r h l - u) :=
    one_div_lt_one_div_of_neg_of_lt (by linarith) (by linarith)
  have h2 : 1 / (Ret a N r h b - u) < 1 / (b - u) := by
    rcases lt_or_gt_of_ne hbu with h3 | h3
    · have h4 : Ret a N r h b < u := by
        have := ret_strictMono X hh hw hw' hb hu h3; rwa [hfix] at this
      exact one_div_lt_one_div_of_neg_of_lt (by linarith) (by linarith)
    · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

/-- Where the return map stays below the diagonal, it has slope one at each fixed offset. -/
theorem retD_eq_one (hle : ∀ b ∈ Dom a N r h, Ret a N r h b ≤ b) (hu : u ∈ Dom a N r h)
    (hfix : Ret a N r h u = u) : retD a N h u = 1 := by
  obtain ⟨h1, h2, h3⟩ := interior_of_le X hh hw hw' hu hfix.ge
  have hev : ∀ᶠ x in 𝓝 u, x ∈ Dom a N r h := by
    have e1 : ∀ᶠ x in 𝓝 u, -(1 / 4) < x := lt_mem_nhds h1
    have e2 : ∀ᶠ x in 𝓝 u, x < 9 / 20 := gt_mem_nhds h2
    have e3 : ∀ᶠ x in 𝓝 u, -(1 / 4) < Pass a N (N - r) h x :=
      (hasDerivAt_pass X.first h u).continuousAt.eventually (lt_mem_nhds h3)
    filter_upwards [e1, e2, e3] with x x1 x2 x3 using ⟨x1.le, x2.le, x3.le⟩
  have hmax : IsLocalMax (fun x => Ret a N r h x - x) u := by
    filter_upwards [hev] with x hx
    have := hle x hx
    simp only [hfix]; linarith
  have := hmax.hasDerivAt_eq_zero ((hasDerivAt_ret X h u).fun_sub (hasDerivAt_id' u))
  linarith

theorem fixed_unique (hle : ∀ b ∈ Dom a N r h, Ret a N r h b ≤ b) {u' : ℝ} (hu : u ∈ Dom a N r h)
    (hfix : Ret a N r h u = u) (hu' : u' ∈ Dom a N r h) (hfix' : Ret a N r h u' = u') : u = u' := by
  by_contra hne
  have h1 := retD_mul_lt X hh hw hw' hu hu' hne
  rw [retD_eq_one X hh hw hw' hle hu hfix, retD_eq_one X hh hw hw' hle hu' hfix', hfix, hfix'] at h1
  linarith

/-- The largest fixed offset, when some offset does not move down. -/
theorem exists_top (hu : u ∈ Dom a N r h) (hle : u ≤ Ret a N r h u) :
    ∃ v, u ≤ v ∧ v ∈ Dom a N r h ∧ Ret a N r h v = v ∧ (∀ b, v < b → b ≤ 9 / 20 → Ret a N r h b < b) ∧
      retD a N h v ≤ 1 := by
  have hcR : Continuous (Ret a N r h) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_ret X h x).continuousAt
  have hK : IsCompact (Icc u (9 / 20) ∩ {x | x ≤ Ret a N r h x}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_id hcR)
  obtain ⟨v, hv, hmax⟩ := hK.exists_isGreatest ⟨u, ⟨le_rfl, hu.2.1⟩, hle⟩
  have hvD : v ∈ Dom a N r h := dom_of_ge X hh hw hu hv.1.1 hv.1.2
  have hbel : ∀ b, v < b → b ≤ 9 / 20 → Ret a N r h b < b := fun b hb hb' => by
    by_contra hlt
    exact absurd (hmax ⟨⟨hv.1.1.trans hb.le, hb'⟩, not_lt.1 hlt⟩) (not_le.2 hb)
  have hv9 := (interior_of_le X hh hw hw' hvD hv.2).2.1
  have hfix : Ret a N r h v = v := by
    refine le_antisymm ?_ hv.2
    have h1 : Tendsto (Ret a N r h) (𝓝[>] v) (𝓝 (Ret a N r h v)) :=
      hcR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℝ => z) (𝓝[>] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [Ioo_mem_nhdsGT hv9] with z hz using (hbel z hz.1 hz.2.le).le
  refine ⟨v, hv.1.1, hvD, hfix, hbel, ?_⟩
  have h1 : Tendsto (_root_.slope (Ret a N r h) v) (𝓝[>] v) (𝓝 (retD a N h v)) :=
    (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_ret X h v)).mono_left
      (nhdsWithin_mono v fun x hx => ne_of_gt hx)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hv9] with z hz
  rw [slope_def_field, hfix, div_le_one (by linarith [hz.1])]
  linarith [hbel z hz.1 hz.2.le]

end

/-! ## Dependence on the step size -/

/-- Section 5: the return map increases with the step size, on its domain. -/
theorem ret_param_ge (X : Ctx a N r) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) {h' : ℝ} (hhh : h ≤ h')
    (hw' : band N h' ≤ 1 / 50) (hu : u ∈ Dom a N r h) :
    u ∈ Dom a N r h' ∧ Ret a N r h u + 29 / 100 * (h' - h) ≤ Ret a N r h' u := by
  have hh' : 6 ≤ h' := hh.trans hhh
  have hmono := (band_strictMono X.three).monotoneOn hh hh' hhh
  have h1 := pass_param_ge X.first X.three hh hw hhh hu.1 hu.2.1
  have h2 : u ∈ Dom a N r h' := ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩
  refine ⟨h2, ?_⟩
  have h3 := pass_dom X hh hw (hmono.trans hw') hu
  have h4 := pass_dom X hh' (hw.trans hmono) hw' h2
  have h5 := pass_param_ge X.second X.three hh hw hhh h3.1 h3.2.le
  have h6 := (pass_strictMono X.second X.three hh' (hw.trans hmono)).monotoneOn ⟨h3.1, h3.2.le⟩
    ⟨h4.1, h4.2.le⟩ (by linarith)
  unfold Ret
  linarith

theorem continuous_iterate_joint (q : ℝ) (n : ℕ) : Continuous fun x : ℝ × ℝ => (gd q x.1)^[n] x.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have : (fun x : ℝ × ℝ => (gd q x.1)^[n + 1] x.2) =
        fun x : ℝ × ℝ => (gd q x.1)^[n] x.2 + x.1 * (q - sig ((gd q x.1)^[n] x.2)) := by
      funext x; rw [iterate_succ_apply']; rfl
    rw [this]
    exact ih.add (continuous_fst.mul (continuous_const.sub (continuous_sig.comp ih)))

theorem continuousOn_turn (hN : 3 ≤ N) : ContinuousOn (fun h : ℝ => turn (N * h)) (Ici 6) :=
  fun _ hx => (hasDerivAt_turn hN hx).continuousAt.continuousWithinAt

theorem continuousOn_pass (a s : ℕ) (hN : 3 ≤ N) :
    ContinuousOn (fun x : ℝ × ℝ => Pass a N s x.1 x.2) (Ici 6 ×ˢ univ) := by
  have h1 : ContinuousOn (fun x : ℝ × ℝ => turn (N * x.1)) (Ici 6 ×ˢ univ) :=
    (continuousOn_turn hN).comp continuousOn_fst fun x hx => hx.1
  have h2 : ContinuousOn (fun x : ℝ × ℝ => ((N : ℝ) * x.1, turn (N * x.1) + x.2)) (Ici 6 ×ˢ univ) :=
    (continuousOn_const.mul continuousOn_fst).prodMk (h1.add continuousOn_snd)
  exact ((continuous_iterate_joint ((a : ℝ) / N) s).comp_continuousOn h2).neg.sub h1

theorem continuousOn_ret (a r : ℕ) (hN : 3 ≤ N) :
    ContinuousOn (fun x : ℝ × ℝ => Ret a N r x.1 x.2) (Ici 6 ×ˢ univ) :=
  (continuousOn_pass (N - a) r hN).comp (continuousOn_fst.prodMk (continuousOn_pass a (N - r) hN))
    fun _ hx => ⟨hx.1, mem_univ _⟩

/-- The data of the fold in the band. -/
structure FoldAt (a N r : ℕ) (h u : ℝ) : Prop where
  /-- the scaled step size is above six -/
  six : 6 < h
  /-- the band, lower end -/
  low : -(1 / 50) < band N h
  /-- the band, upper end -/
  high : band N h < 1 / 50
  /-- the offset is in the domain -/
  dom : u ∈ Dom a N r h
  /-- the offset is fixed -/
  fix : Ret a N r h u = u
  /-- the return map stays below the diagonal -/
  le : ∀ b ∈ Dom a N r h, Ret a N r h b ≤ b

/-- Section 5: the fold exists. -/
theorem exists_fold (X : Ctx a N r) : ∃ h u, FoldAt a N r h u := by
  obtain ⟨h₁, h16, hw₁⟩ := exists_band_eq X.three (v := -(1 / 50)) le_rfl
  obtain ⟨h₂, h26, hw₂⟩ := exists_band_eq X.three (v := 1 / 50) (by norm_num)
  have h12 : h₁ < h₂ := by
    by_contra h
    have := (band_strictMono X.three).monotoneOn (mem_Ici.2 h26.le) (mem_Ici.2 h16.le) (not_lt.1 h)
    linarith
  have hband : ∀ h ∈ Icc h₁ h₂, 6 ≤ h ∧ -(1 / 50) ≤ band N h ∧ band N h ≤ 1 / 50 := fun h hh => by
    have h6 : 6 ≤ h := h16.le.trans hh.1
    have e1 := (band_strictMono X.three).monotoneOn (mem_Ici.2 h16.le) (mem_Ici.2 h6) hh.1
    have e2 := (band_strictMono X.three).monotoneOn (mem_Ici.2 h6) (mem_Ici.2 h26.le) hh.2
    exact ⟨h6, by linarith, by linarith⟩
  -- the compact set of pairs with an offset that does not move down
  set K : Set (ℝ × ℝ) := (Icc h₁ h₂ ×ˢ Icc (-(1 / 4)) (9 / 20)) ∩
    {x | -(1 / 4) ≤ Pass a N (N - r) x.1 x.2 ∧ x.2 ≤ Ret a N r x.1 x.2} with hK
  have hsub : Icc h₁ h₂ ×ˢ Icc (-(1 / 4) : ℝ) (9 / 20) ⊆ Ici 6 ×ˢ univ := fun x hx =>
    ⟨(hband _ hx.1).1, mem_univ _⟩
  have hKc : IsCompact K := by
    have h1 := (continuousOn_pass a (N - r) X.three).mono hsub
    have h2 := (continuousOn_ret a r X.three).mono hsub
    have hc : IsClosed (Icc h₁ h₂ ×ˢ Icc (-(1 / 4) : ℝ) (9 / 20)) := isClosed_Icc.prod isClosed_Icc
    have e1 := h1.preimage_isClosed_of_isClosed hc (isClosed_Ici (a := -(1 / 4 : ℝ)))
    have e2 := (h2.sub continuousOn_snd).preimage_isClosed_of_isClosed hc (isClosed_Ici (a := (0 : ℝ)))
    have : K = (Icc h₁ h₂ ×ˢ Icc (-(1 / 4) : ℝ) (9 / 20) ∩ (fun x : ℝ × ℝ => Pass a N (N - r) x.1 x.2) ⁻¹'
        Ici (-(1 / 4))) ∩ (Icc h₁ h₂ ×ˢ Icc (-(1 / 4) : ℝ) (9 / 20) ∩
        ((fun x : ℝ × ℝ => Ret a N r x.1 x.2) - Prod.snd) ⁻¹' Ici 0) := by
      ext x
      simp only [hK, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, Pi.sub_apply, sub_nonneg]
      tauto
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (this ▸ e1.inter e2) fun x hx => hx.1
  -- at the upper end zero moves up
  have hup : (0 : ℝ) ∈ Dom a N r h₂ ∧ 0 < Ret a N r h₂ 0 := by
    have hw0 : -(1 / 50) ≤ band N h₂ := by linarith
    have hadm := adm_of_mem X.three h26.le hw0 (u := 0) (by norm_num) (by norm_num)
    have e1 := abs_le.1 (pass_near X.first X.three h26.le hadm)
    have e0 : humpAt N h₂ 0 = 0 := hump_zero _
    rw [e0] at e1
    have e2 := small_eps h26.le
    have hv1 : 9 / 1000 ≤ Pass a N (N - r) h₂ 0 := by linarith [e1.1]
    have hv2 : Pass a N (N - r) h₂ 0 ≤ 31 / 1000 := by linarith [e1.2]
    refine ⟨⟨by norm_num, by norm_num, by linarith⟩, ?_⟩
    have e3 := (abs_le.1 (pass_near X.second X.three h26.le
      (adm_of_mem X.three h26.le hw0 (by linarith) (by linarith) : Adm N h₂ (Pass a N (N - r) h₂ 0)))).1
    have e4 := (humpAt_quad X.three h26.le (by linarith : -(1 / 4) ≤ Pass a N (N - r) h₂ 0) (by linarith)).1
    unfold Ret
    nlinarith
  obtain ⟨h, ⟨⟨h', u⟩, hx, rfl⟩, hmin⟩ := (hKc.image continuous_fst).exists_isLeast
    ⟨h₂, (h₂, 0), ⟨⟨⟨h12.le, le_rfl⟩, by norm_num, by norm_num⟩, hup.1.2.2, hup.2.le⟩, rfl⟩
  simp only at hmin
  obtain ⟨⟨hh, hu⟩, hP, hR⟩ := hx
  simp only at hh hu hP hR
  obtain ⟨h6, hw, hw'⟩ := hband h' hh
  have huD : u ∈ Dom a N r h' := ⟨hu.1, hu.2, hP⟩
  have hlow : h₁ < h' := by
    refine lt_of_le_of_ne hh.1 fun e => ?_
    subst e
    have e1 := pass_dom X h6 hw hw' huD
    have e2 := pass_le_add X.first X.three h6 hw hu.1 hu.2
    have e3 := pass_le_add X.second X.three h6 hw e1.1 e1.2.le
    unfold Ret at hR
    linarith [small_eps h6]
  have hle : ∀ b ∈ Dom a N r h', Ret a N r h' b ≤ b := by
    intro b hb
    by_contra hlt
    push Not at hlt
    obtain ⟨-, -, b3⟩ := interior_of_le X h6 hw hw' hb hlt.le
    have hnhds : Ici (6 : ℝ) ×ˢ univ ∈ 𝓝 (h', b) :=
      prod_mem_nhds (Ici_mem_nhds (h16.trans hlow)) univ_mem
    have hline : ContinuousAt (fun h : ℝ => (h, b)) h' := (continuous_id.prodMk continuous_const).continuousAt
    have c1 : ContinuousAt (fun h => Pass a N (N - r) h b) h' :=
      ContinuousAt.comp (f := fun h : ℝ => (h, b)) ((continuousOn_pass a (N - r) X.three).continuousAt hnhds) hline
    have c2 : ContinuousAt (fun h => Ret a N r h b) h' :=
      ContinuousAt.comp (f := fun h : ℝ => (h, b)) ((continuousOn_ret a r X.three).continuousAt hnhds) hline
    have ev := ((c1.eventually (lt_mem_nhds b3)).and (c2.eventually (lt_mem_nhds hlt))).and (lt_mem_nhds hlow)
    obtain ⟨x, ⟨⟨x1, x2⟩, x3⟩, x4⟩ :=
      ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Iio h' ∈ 𝓝[<] h')).exists
    have := hmin ⟨(x, b), ⟨⟨⟨x3.le, (le_of_lt x4).trans hh.2⟩, hb.1, hb.2.1⟩, x1.le, x2.le⟩, rfl⟩
    exact absurd this (not_le.2 x4)
  have hhigh : h' < h₂ := by
    refine lt_of_le_of_ne hh.2 fun e => ?_
    subst e
    exact absurd (hle 0 hup.1) (not_le.2 hup.2)
  have b1 := (band_strictMono X.three) (mem_Ici.2 h16.le) (mem_Ici.2 h6) hlow
  have b2 := (band_strictMono X.three) (mem_Ici.2 h6) (mem_Ici.2 h26.le) hhigh
  exact ⟨h', u, h16.trans hlow, by linarith, by linarith, huD, le_antisymm (hle u huD) hR, hle⟩

/-- Below the fold no offset of the band stays or moves up. -/
theorem FoldAt.lt_below (X : Ctx a N r) (hF : FoldAt a N r h u) {h' b : ℝ} (h6 : 6 ≤ h')
    (hw : -(1 / 50) ≤ band N h') (hlt : h' < h) (hb : b ∈ Dom a N r h') : Ret a N r h' b < b := by
  have h1 := ret_param_ge X h6 hw hlt.le hF.high.le hb
  have h2 := hF.le b h1.1
  linarith [h1.2]

/-- Section 5: the fold is the only pair in the band with a fixed offset of slope one. -/
theorem FoldAt.unique (X : Ctx a N r) (hF : FoldAt a N r h u) {h' u' : ℝ} (h6 : 6 ≤ h')
    (hw : -(1 / 50) ≤ band N h') (hw' : band N h' ≤ 1 / 50) (hu' : u' ∈ Dom a N r h')
    (hfix : Ret a N r h' u' = u') (hone : retD a N h' u' = 1) : h' = h ∧ u' = u := by
  have h1 : h' = h := by
    rcases lt_trichotomy h' h with h2 | h2 | h2
    · exact absurd hfix (hF.lt_below X h6 hw h2 hu').ne
    · exact h2
    · have h3 := ret_param_ge X hF.six.le hF.low.le h2.le hw' hF.dom
      have h4 := ret_le_of_fold X h6 hw hw' hu' hfix hone h3.1
      rw [hF.fix] at h3
      linarith [h3.2]
  subst h1
  exact ⟨rfl, fixed_unique X h6 hw hw' hF.le hu' hfix hF.dom hF.fix⟩

theorem FoldAt.retD_one (X : Ctx a N r) (hF : FoldAt a N r h u) : retD a N h u = 1 :=
  retD_eq_one X hF.six.le hF.low.le hF.high.le hF.le hF.dom hF.fix

end LogisticCycles
