/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Saddle

/-!
# The first correction from the other visits

Section 7: at the fold `w` is of the size `e^(-h)`, and the visits at the indices `-2` and `1` give its leading term
up to `160 e^(-2 h)`. This identifies the fold and shows that the extreme numerators have the smallest threshold.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

variable {a N r s : ℕ} {h u : ℝ}

theorem exp_two_mul (h : ℝ) : Real.exp (-2 * h) = Real.exp (-h) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-! ## The size of `w` -/

/-- Zero is in the domain. -/
theorem zero_mem_dom (X : Ctx a N r) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) : (0 : ℝ) ∈ Dom a N r h := by
  have h1 := (abs_le.1 (pass_near X.first X.three hh (adm_of_mem X.three hh hw (u := 0) (by norm_num)
    (by norm_num)))).1
  have e0 : humpAt N h 0 = 0 := hump_zero _
  rw [e0] at h1
  exact ⟨by norm_num, by norm_num, by linarith [small_eps hh]⟩

/-- Estimate (5): `|w| ≤ 4.4 e^(-h)` at the fold. -/
theorem FoldAt.abs_band_le (X : Ctx a N r) (hF : FoldAt a N r h u) : |band N h| ≤ 22 / 5 * Real.exp (-h) := by
  have h6 := hF.six.le
  have hw := hF.low.le
  have hs := small_eps h6
  rw [abs_le]
  constructor
  · have h1 := pass_dom X h6 hw hF.high.le hF.dom
    have h2 := pass_le_add X.first X.three h6 hw hF.dom.1 hF.dom.2.1
    have h3 := pass_le_add X.second X.three h6 hw h1.1 h1.2.le
    have h4 : Pass (N - a) N r h (Pass a N (N - r) h u) = u := hF.fix
    linarith
  · by_contra hlt
    push Not at hlt
    have h0 := zero_mem_dom X h6 hw
    have h1 := abs_le.1 (pass_near X.first X.three h6 (adm_of_mem X.three h6 hw (u := 0) (by norm_num)
      (by norm_num)))
    have e0 : humpAt N h 0 = 0 := hump_zero _
    rw [e0] at h1
    have hv := pass_dom X h6 hw hF.high.le h0
    have hh := hF.high
    have h2 := (abs_le.1 (pass_near X.second X.three h6 (adm_of_mem X.three h6 hw hv.1 hv.2.le))).1
    have h3 := (humpAt_quad X.three h6 hv.1 hv.2.le).1
    have h4 := hF.le 0 h0
    unfold Ret at h4
    set v := Pass a N (N - r) h 0
    have hv0 : 0 < v := by linarith [h1.1]
    have hv1 : v < 1 / 20 := by linarith [h1.2]
    nlinarith

/-! ## Which passage contains the indices of type one -/

theorem typ_eq_one {k : ℤ} (hk : typ k = 1) : k = 1 ∨ k = -2 := by
  unfold typ at hk; split_ifs at hk <;> omega

theorem two_le_typ {k : ℤ} (h1 : 1 ≤ typ k) (h2 : k ≠ 1) (h3 : k ≠ -2) : 2 ≤ typ k := by
  rcases Nat.lt_or_ge (typ k) 2 with h | h
  · rcases typ_eq_one (by omega : typ k = 1) with h | h <;> contradiction
  · exact h

theorem Ctx.dvd (X : Ctx a N r) : (N : ℤ) ∣ a * r - 1 := by
  have h1 : (N : ℤ) ∣ ((a * r : ℕ) : ℤ) - (1 : ℕ) := (Nat.modEq_iff_dvd.1 X.inv.symm)
  push_cast at h1; exact h1

/-- Section 7: for `r < N / 2` the first passage visits the index `-2`, at the time `N - 2 r`. -/
theorem idx_neg_two (X : Ctx a N r) (h2 : 2 * r < N) (ha : a + 2 ≤ N) : idx a N (N - 2 * r) = -2 := by
  have ⟨_, ha1, haN, _⟩ := X.red
  rw [idx_eq_iff ha1 haN _ (by omega) (by omega)]
  have h1 := X.dvd
  push_cast [Nat.cast_sub h2.le]
  have e : ((N : ℤ) - 2 * r) * a - -2 = N * a - 2 * (a * r - 1) := by ring
  rw [e]
  exact dvd_sub (Dvd.intro _ rfl) (Dvd.dvd.mul_left h1 2)

/-- Section 7: the index `1`, when `a ≥ 2`, is visited at the time `r`. -/
theorem idx_one (X : Ctx a N r) (ha : 2 ≤ a) : idx a N r = 1 := by
  have ⟨_, ha1, haN, _⟩ := X.red
  rw [idx_eq_iff ha1 haN _ (by omega) (by omega)]
  have h1 := X.dvd
  rwa [mul_comm (r : ℤ)]

/-- Section 7: for `2 r < N` the second passage has no visit of type one. -/
theorem second_typ (X : Ctx a N r) (h2 : 2 * r < N) : ∀ k ∈ idxList (N - a) N (r - 1), 2 ≤ typ k := by
  have ⟨_, ha1, haN, _⟩ := X.red
  have hT := X.second
  have hr := X.pos
  intro k hk
  have h1 := hT.typ_pos (i := r - 1) (by omega) k hk
  obtain ⟨j, hj, hjr, rfl⟩ := mem_idxList.1 hk
  have h3 := dvd_idx (N - a) N j
  have h4 := X.dvd
  have hcop : IsCoprime (N : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.2 X.red.2.2.2.symm
  push_cast [Nat.cast_sub haN.le] at h3
  refine two_le_typ h1 (fun e => ?_) fun e => ?_
  · rw [e] at h3
    have h5 : (N : ℤ) ∣ (j + r) * a := by
      have : ((j : ℤ) + r) * a = j * N - (j * (N - a) - 1) + (a * r - 1) := by ring
      rw [this]; exact dvd_add (dvd_sub (Dvd.intro_left _ rfl) h3) h4
    have := Int.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right h5)
    omega
  · rw [e] at h3
    have h5 : (N : ℤ) ∣ (2 * r - j) * a := by
      have : (2 * (r : ℤ) - j) * a = 2 * (a * r - 1) - j * N + (j * (N - a) - -2) := by ring
      rw [this]; exact dvd_add (dvd_sub (Dvd.dvd.mul_left h4 2) (Dvd.intro_left _ rfl)) h3
    have := Int.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right h5)
    omega

theorem first_two_of_lt (X : Ctx a N r) (h2 : 2 * r < N) : a + 2 ≤ N := by
  have ⟨_, ha1, haN, _⟩ := X.red
  by_contra hlt
  have ha : a = N - 1 := by omega
  have h1 := X.dvd
  have hr := X.pos
  rw [ha] at h1
  push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at h1
  have h3 : (N : ℤ) ∣ r + 1 := by
    have : (r : ℤ) + 1 = N * r - ((N - 1) * r - 1) := by ring
    rw [this]; exact dvd_sub (Dvd.intro _ rfl) h1
  have := Int.le_of_dvd (by omega) h3
  omega

/-! ## The two leading terms -/

/-- The text's `S = d(t + h) - I d(t + d₀ + h)`. -/
def lead (a N : ℕ) (h : ℝ) : ℝ := tail (N * h) (turn (N * h) + h) -
  innerFlag a N * tail (N * h) (turn (N * h) + tail (N * h) (turn (N * h)) + h)

theorem abs_humpAt_le (hN : 3 ≤ N) (hh : 6 ≤ h) (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) :
    |humpAt N h u| ≤ 32 / 25 * |u| := by
  obtain ⟨h4, h5⟩ := humpAt_quad hN hh h2 h3
  rcases le_total 0 u with h0 | h0
  · rw [abs_of_nonneg h0, abs_le]; constructor <;> nlinarith
  · rw [abs_of_nonpos h0, abs_le]; constructor <;> nlinarith

/-- The mean value bound for a tail near an argument `t + y`. -/
theorem tail_near (hN : 3 ≤ N) (hh : 6 ≤ h) {y x k : ℝ} (hk : ∀ z, min 0 x ≤ z → Real.exp (-(y + z)) ≤ k) :
    |tail (N * h) (turn (N * h) + y + x) - tail (N * h) (turn (N * h) + y)| ≤ 2645 / 1000 * k * |x| := by
  have hη := eta_ge hN hh
  have hB : N * h * Real.exp (-turn (N * h)) ≤ 2645 / 1000 := by
    have h1 := exp_neg_turn_lt hη
    have h0 := Real.exp_pos (-turn (N * h))
    rw [eta_mul_exp_turn (by linarith)]; nlinarith
  have hd : ∀ z ∈ uIcc 0 x, ‖-den (N * h) (turn (N * h) + y + z)‖ ≤ 2645 / 1000 * k := by
    intro z hz
    have hz' : min 0 x ≤ z := hz.1
    rw [norm_neg, Real.norm_of_nonneg (den_pos (by linarith) _).le]
    refine (den_le_tail (by linarith) _).trans ((tail_le_exp (by linarith) _).trans ?_)
    have e : Real.exp (-(turn (N * h) + y + z)) = Real.exp (-turn (N * h)) * Real.exp (-(y + z)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul hB (hk z hz') (Real.exp_pos _).le (by norm_num)
  have h1 := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => tail (N * h) (turn (N * h) + y + z))
    (fun z _ => by
      have := (hasDerivAt_tail (N * h) (turn (N * h) + y + z)).comp z
        ((hasDerivAt_id' z).const_add (turn (N * h) + y))
      rw [mul_one] at this
      exact this.hasDerivWithinAt) hd left_mem_uIcc right_mem_uIcc
  simpa using h1

theorem exp_small {x b k : ℝ} (h1 : -x ≤ b) (h2 : Real.exp b ≤ k) : Real.exp (-x) ≤ k :=
  (Real.exp_le_exp.2 h1).trans h2

/-- Estimate (6) for the first passage. -/
theorem first_passage (X : Ctx a N r) (h2r : 2 * r < N) (hh : 6 ≤ h) (hw : |band N h| ≤ 22 / 5 * Real.exp (-h))
    (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) :
    |Pass a N (N - r) h u - (band N h + humpAt N h u) - lead a N h| ≤
      7 * Real.exp (-h) * |u| + 44 * Real.exp (-h) ^ 2 := by
  have hη := eta_ge X.three hh
  have hs := small_eps hh
  have hε0 := Real.exp_pos (-h)
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  have hadm := adm_of_mem X.three hh (by linarith : -(1 / 50) ≤ band N h) h2 h3
  have hT := X.first
  have hsm : N - r - 1 < N - r := by have := hT.pos; omega
  set l := idxList a N (N - r - 1) with hl
  have hnod : l.Nodup := idxList_nodup X.red (by have := hT.lt; omega)
  have hty := hT.typ_pos hsm
  have h4 := wtSum_passage hT X.three hh hadm hsm
  obtain ⟨E, hE, hrun⟩ := run_eq_sum (by linarith : 0 < N * h) l hnod (zero_add_small hh h4)
  rw [zero_add] at hrun
  have hE' : ∀ k ∈ l, |E k| ≤ 22 / 5 * Real.exp (-h) := fun k hk => by
    have := hE k hk; rw [abs_zero, zero_add] at this; exact this.trans h4
  rw [pass_eq hT X.three hh]
  change |band N h + humpAt N h u - run (N * h) h (base N h u) l 0 - (band N h + humpAt N h u) - lead a N h| ≤ _
  -- the visits of type at least two
  have hsplit : ∀ P : Finset ℤ, P ⊆ l.toFinset → (∀ k ∈ l.toFinset \ P, 2 ≤ typ k) →
      |∑ k ∈ l.toFinset, (visit (N * h) h (base N h u) k (E k) - E k) -
        ∑ k ∈ P, (visit (N * h) h (base N h u) k (E k) - E k)| ≤ 22 / 5 * Real.exp (-h) ^ 2 := by
    intro P hP hP2
    rw [← Finset.sum_sdiff hP, add_sub_cancel_right]
    calc |∑ k ∈ l.toFinset \ P, (visit (N * h) h (base N h u) k (E k) - E k)|
        ≤ ∑ k ∈ l.toFinset \ P, |visit (N * h) h (base N h u) k (E k) - E k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ l.toFinset \ P, Real.exp (3 / 250) * wt (N * h) h (base N h u) k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_visit_sub (by linarith)]
          exact term_le (by linarith)
            ((hE' k (List.mem_toFinset.1 (Finset.mem_sdiff.1 hk).1)).trans (by linarith)) k
      _ = Real.exp (3 / 250) * wtSum (N * h) h (base N h u) (l.toFinset \ P).toList := by
          rw [← Finset.mul_sum, wtSum, Finset.sum_map_toList]
      _ ≤ _ := wtSum_small X.three hh hadm _ (Finset.nodup_toList _) 2
          fun k hk => hP2 k (Finset.mem_toList.1 hk)
  have ha2 := first_two_of_lt X h2r
  have hr := X.pos
  have hm2 : (-2 : ℤ) ∈ l := mem_idxList.2 ⟨N - 2 * r, by omega, by omega, idx_neg_two X h2r ha2⟩
  have hH := abs_humpAt_le X.three hh h2 h3
  have hHb : -(8 / 25) ≤ humpAt N h u := by have := hadm.2; have := (humpAt_quad X.three hh h2 h3).1; nlinarith
  have hHt := humpAt_le X.three hh h2
  have hd0 := tail_turn_bounds X.three hh
  -- the visit at the index `-2`
  have hneg : |-(visit (N * h) h (base N h u) (-2) (E (-2)) - E (-2)) - tail (N * h) (turn (N * h) + h)| ≤
      38 / 10 * Real.exp (-h) * (32 / 25 * |u| + 44 / 5 * Real.exp (-h)) := by
    have e1 := hE' _ hm2
    obtain ⟨e2, e3⟩ := abs_le.1 e1
    have e4 : -(visit (N * h) h (base N h u) (-2) (E (-2)) - E (-2)) =
        tail (N * h) (turn (N * h) + h + (band N h + humpAt N h u - E (-2))) := by
      unfold visit
      rw [ite_eq_right (by norm_num)]
      have : -(((-2 : ℤ) : ℝ) * h + base N h u + E (-2)) =
          turn (N * h) + h + (band N h + humpAt N h u - E (-2)) := by
        push_cast; linarith [sub_base_eq X.three hh u]
      rw [this]; ring
    have e5 : |band N h + humpAt N h u - E (-2)| ≤ 32 / 25 * |u| + 44 / 5 * Real.exp (-h) := by
      calc _ ≤ |band N h + humpAt N h u| + |E (-2)| := abs_sub _ _
        _ ≤ |band N h| + |humpAt N h u| + |E (-2)| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by linarith
    have e6 : ∀ z, min 0 (band N h + humpAt N h u - E (-2)) ≤ z →
        Real.exp (-(h + z)) ≤ 143 / 100 * Real.exp (-h) := by
      intro z hz
      have e7 : -(7 / 20) ≤ z := le_trans (le_min (by norm_num) (by linarith)) hz
      have e8 : Real.exp (-z) ≤ 143 / 100 := exp_small (b := 7 / 20) (by linarith)
        (exp_le_of _ (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      rw [neg_add, Real.exp_add, mul_comm]
      gcongr
    rw [e4]
    refine (tail_near X.three hh e6).trans ?_
    have : 0 ≤ |u| := abs_nonneg u
    nlinarith
  have hlow : ∀ k ∈ l, k ≤ (a : ℤ) - 1 := fun k hk => by
    obtain ⟨j, -, -, rfl⟩ := mem_idxList.1 hk
    exact (idx_mem X.red.2.1 X.red.2.2.1 j).2
  have hu0 := abs_nonneg u
  rcases Nat.lt_or_ge a 2 with ha | ha
  · -- the numerator one
    have ha1 : a = 1 := by have := X.red.2.1; omega
    have hflag : innerFlag a N = 0 := by unfold innerFlag; rw [ite_eq_left (Or.inl ha1)]
    have e1 := hsplit {-2} (Finset.singleton_subset_iff.2 (List.mem_toFinset.2 hm2)) fun k hk => by
      obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.1 hk
      have hk1' := List.mem_toFinset.1 hk1
      refine two_le_typ (hty k hk1') (fun e => ?_) fun e => hk2 (Finset.mem_singleton.2 e)
      have := hlow k hk1'; omega
    rw [Finset.sum_singleton] at e1
    rw [hrun, lead, hflag, zero_mul, sub_zero]
    set σ := ∑ k ∈ l.toFinset, (visit (N * h) h (base N h u) k (E k) - E k)
    set τ := visit (N * h) h (base N h u) (-2) (E (-2)) - E (-2)
    have e2 : band N h + humpAt N h u - σ - (band N h + humpAt N h u) - tail (N * h) (turn (N * h) + h) =
        (-τ - tail (N * h) (turn (N * h) + h)) - (σ - τ) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ((add_le_add hneg e1).trans ?_)
    nlinarith [mul_nonneg hε0.le hu0]
  · -- the interior numerators
    have hflag : innerFlag a N = 1 := by
      unfold innerFlag; rw [ite_eq_right (by omega)]
    have hm1 : (1 : ℤ) ∈ l := mem_idxList.2 ⟨r, hr, by omega, idx_one X ha⟩
    have hP : ({1, -2} : Finset ℤ) ⊆ l.toFinset := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact List.mem_toFinset.2 hm1
      · rw [Finset.mem_singleton.1 hk]; exact List.mem_toFinset.2 hm2
    have e1 := hsplit {1, -2} hP fun k hk => by
      obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.1 hk
      refine two_le_typ (hty k (List.mem_toFinset.1 hk1)) (fun e => hk2 ?_) fun e => hk2 ?_
      · rw [e]; exact Finset.mem_insert_self _ _
      · rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.sum_pair (by norm_num)] at e1
    -- the visit at the index `1`
    have hpos : |visit (N * h) h (base N h u) 1 (E 1) - E 1 -
        tail (N * h) (turn (N * h) + (tail (N * h) (turn (N * h)) + h))| ≤
        56 / 100 * Real.exp (-h) * (32 / 25 * |u| + 22 / 5 * Real.exp (-h)) := by
      have e1 := hE' _ hm1
      obtain ⟨e2, e3⟩ := abs_le.1 e1
      have e4 : visit (N * h) h (base N h u) 1 (E 1) - E 1 =
          tail (N * h) (turn (N * h) + (tail (N * h) (turn (N * h)) + h) + (E 1 - humpAt N h u)) := by
        unfold visit
        rw [ite_eq_left (by norm_num)]
        have : ((1 : ℤ) : ℝ) * h + base N h u + E 1 =
            turn (N * h) + (tail (N * h) (turn (N * h)) + h) + (E 1 - humpAt N h u) := by
          push_cast; linarith [base_eq X.three hh u]
        rw [this]; ring
      have e5 : |E 1 - humpAt N h u| ≤ 32 / 25 * |u| + 22 / 5 * Real.exp (-h) :=
        (abs_sub _ _).trans (by linarith)
      have e6 : ∀ z, min 0 (E 1 - humpAt N h u) ≤ z →
          Real.exp (-(tail (N * h) (turn (N * h)) + h + z)) ≤ 21 / 100 * Real.exp (-h) := by
        intro z hz
        have e7 : -(411 / 1000) ≤ z := le_trans (le_min (by norm_num) (by linarith)) hz
        have e8 : Real.exp (-(tail (N * h) (turn (N * h)) + z)) ≤ 21 / 100 := by
          refine (Real.exp_le_exp.2 (by linarith : _ ≤ -(1589 / 1000 : ℝ))).trans ?_
          have h7 : (4.77 : ℝ) ≤ Real.exp (1589 / 1000) :=
            le_exp_of _ (by norm_num) 8 (by norm_num [Finset.sum_range_succ, Nat.factorial])
          rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
          linarith
        have e9 : Real.exp (-(tail (N * h) (turn (N * h)) + h + z)) =
            Real.exp (-(tail (N * h) (turn (N * h)) + z)) * Real.exp (-h) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e9]
        gcongr
      rw [e4]
      refine (tail_near X.three hh e6).trans ?_
      nlinarith
    rw [hrun, lead, hflag, one_mul, add_assoc]
    set σ := ∑ k ∈ l.toFinset, (visit (N * h) h (base N h u) k (E k) - E k)
    set τ := visit (N * h) h (base N h u) (-2) (E (-2)) - E (-2)
    set τ' := visit (N * h) h (base N h u) 1 (E 1) - E 1
    set S₁ := tail (N * h) (turn (N * h) + h)
    set S₂ := tail (N * h) (turn (N * h) + (tail (N * h) (turn (N * h)) + h))
    have e2 : band N h + humpAt N h u - σ - (band N h + humpAt N h u) - (S₁ - S₂) =
        (-τ - S₁) - (τ' - S₂) - (σ - (τ' + τ)) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hneg hpos)) e1).trans ?_)
    nlinarith [mul_nonneg hε0.le hu0]

/-- Estimate (6) for the second passage. -/
theorem second_passage (X : Ctx a N r) (h2r : 2 * r < N) (hh : 6 ≤ h) (hu : Adm N h u) :
    |Pass (N - a) N r h u - (band N h + humpAt N h u)| ≤ 22 / 5 * Real.exp (-h) ^ 2 := by
  have hT := X.second
  have hη := eta_ge X.three hh
  have hr := X.pos
  have hs := small_eps hh
  have h1 := wtSum_small X.three hh hu (idxList (N - a) N (r - 1))
    (idxList_nodup hT.red (by have := hT.lt; omega)) 2 (second_typ X h2r)
  have hε0 := Real.exp_pos (-h)
  have h3 : 22 / 5 * Real.exp (-h) ^ 2 ≤ 22 / 5 * Real.exp (-h) := by nlinarith [exp_neg_lt hh]
  have h2 := abs_run_sub_le (by linarith : 0 < N * h) _ (zero_add_small hh (h1.trans h3))
  rw [sub_zero] at h2
  rw [pass_eq hT X.three hh, sub_sub_cancel_left, abs_neg]
  exact h2.trans h1

/-! ## The bound with the constant 160 -/

/-- Section 7, for the orientation `r < N / 2`. -/
theorem FoldAt.lead_bound_of_lt (X : Ctx a N r) (h2r : 2 * r < N) (hF : FoldAt a N r h u) :
    |2 * band N h + lead a N h| ≤ 160 * Real.exp (-h) ^ 2 := by
  have h6 := hF.six.le
  have hw := hF.low.le
  have hw5 := hF.abs_band_le X
  have hs := small_eps h6
  have hε := exp_neg_lt h6
  have hε0 := Real.exp_pos (-h)
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw5
  rw [abs_le]
  constructor
  · -- sum the two equations of the cycle
    have hv := pass_dom X h6 hw hF.high.le hF.dom
    have h1 := (abs_le.1 (first_passage X h2r h6 hw5 hF.dom.1 hF.dom.2.1)).2
    have h2 := (abs_le.1 (second_passage X h2r h6 (adm_of_mem X.three h6 hw hv.1 hv.2.le))).2
    have h3 := (humpAt_quad X.three h6 hF.dom.1 hF.dom.2.1).2
    have h4 := (humpAt_quad X.three h6 hv.1 hv.2.le).2
    have h5 : Pass (N - a) N r h (Pass a N (N - r) h u) = u := hF.fix
    rw [h5] at h2
    have h7 : 7 * Real.exp (-h) * |u| ≤ 2 / 5 * u ^ 2 + 31 * Real.exp (-h) ^ 2 := by
      have := sq_abs u
      nlinarith [sq_nonneg (2 / 5 * |u| - 7 / 2 * Real.exp (-h))]
    nlinarith [sq_nonneg (Pass a N (N - r) h u)]
  · -- test the return map at zero
    have h0 := zero_mem_dom X h6 hw
    have hv := pass_dom X h6 hw hF.high.le h0
    have h1 := (abs_le.1 (first_passage X h2r h6 hw5 h0.1 h0.2.1)).1
    have h2 := (abs_le.1 (second_passage X h2r h6 (adm_of_mem X.three h6 hw hv.1 hv.2.le))).1
    have h3 := abs_le.1 (pass_near X.first X.three h6 (adm_of_mem X.three h6 hw h0.1 h0.2.1))
    have h4 := (humpAt_quad X.three h6 hv.1 hv.2.le).1
    have e0 : humpAt N h 0 = 0 := hump_zero _
    have h5 := hF.le 0 h0
    unfold Ret at h5
    rw [e0] at h1 h3
    rw [abs_zero] at h1
    set v := Pass a N (N - r) h 0
    have h7 : v ^ 2 ≤ (44 / 5 * Real.exp (-h)) ^ 2 := by
      apply sq_le_sq'
      · linarith [h3.1]
      · linarith [h3.2]
    nlinarith

theorem innerFlag_compl (hred : Red a N) : innerFlag (N - a) N = innerFlag a N := by
  obtain ⟨h1, h2, h3, -⟩ := hred
  unfold innerFlag
  refine if_congr ?_ rfl rfl
  omega

theorem Ctx.two_mul_ne (X : Ctx a N r) : 2 * r ≠ N := by
  intro e
  have h1 := X.dvd
  have h3 := X.three
  have h2 : (r : ℤ) ∣ a * r - 1 := (Dvd.intro_left (2 : ℤ) (by exact_mod_cast e)).trans h1
  have h4 : (r : ℤ) ∣ 1 := by
    have := dvd_sub (Dvd.intro_left (a : ℤ) rfl : (r : ℤ) ∣ a * r) h2
    simpa using this
  have := Int.le_of_dvd one_pos h4
  omega

theorem Ctx.compl (X : Ctx a N r) : Ctx (N - a) N (N - r) :=
  ⟨X.three, red_compl X.red, by have := X.lt; omega, by have := X.lt; have := X.pos; omega,
    inverse_compl X.red.2.2.1 X.lt X.inv⟩

theorem FoldAt.h_eq (X : Ctx a N r) (hF : FoldAt a N r h u) : h = threshold a N / N := by
  have hN0 : (N : ℝ) ≠ 0 := by have := X.three; positivity
  rw [hF.threshold_eq X]; field_simp

/-- Section 7: the bound at the fold, for every numerator. -/
theorem FoldAt.lead_bound (X : Ctx a N r) (hF : FoldAt a N r h u) :
    |2 * band N h + lead a N h| ≤ 160 * Real.exp (-h) ^ 2 := by
  rcases Nat.lt_or_ge (2 * r) N with h1 | h1
  · exact hF.lead_bound_of_lt X h1
  · have h2 := X.two_mul_ne
    obtain ⟨h', u', hF'⟩ := exists_fold X.compl
    have h3 : h' = h := by rw [hF'.h_eq X.compl, hF.h_eq X, threshold_reflection a N X.red]
    subst h3
    have h5 := X.lt
    have h4 := hF'.lead_bound_of_lt X.compl (by omega)
    unfold lead at h4 ⊢
    rwa [innerFlag_compl X.red] at h4

/-- For `N ≥ 3` exactly one pair `(h, z)` solves the equations of the fold. It has `h > 6`, the threshold is
`N h`, and `2 w + d(t + h) - I d(t + d(t) + h)` is at most `160 e^(-2 h)` in absolute value. -/
theorem fold_characterization (a N r : ℕ) (hN : 3 ≤ N) (hred : Red a N) (hr : 0 < r) (hrN : r < N)
    (har : a * r ≡ 1 [MOD N]) :
    (∃! x : ℝ × ℝ, IsFold a N r x.1 x.2) ∧
    ∀ h z : ℝ, IsFold a N r h z →
      6 < h ∧ threshold a N = N * h ∧
      |2 * band N h + tail (N * h) (turn (N * h) + h)
          - innerFlag a N * tail (N * h) (turn (N * h) + tail (N * h) (turn (N * h)) + h)|
        ≤ 160 * Real.exp (-2 * h) := by
  have X : Ctx a N r := ⟨hN, hred, hr, hrN, har⟩
  obtain ⟨h₀, u₀, hF⟩ := exists_fold X
  have huniq : ∀ h z, IsFold a N r h z → h = h₀ ∧ z = turn (N * h₀) + u₀ := by
    intro h z hI
    have hw := abs_le.1 hI.band_le
    have e : turn (N * h) + (z - turn (N * h)) = z := by ring
    have h1 : z - turn (N * h) ∈ Dom a N r h := by
      refine ⟨by have := hI.first.1; linarith, hI.first.2, ?_⟩
      have := hI.second.1
      unfold Pass; rw [e]; linarith
    have h2 : Ret a N r h (z - turn (N * h)) = z - turn (N * h) := by
      rw [ret_eq X, e, hI.returns]
    have h3 : retD a N h (z - turn (N * h)) = 1 := by
      rw [retD, e, ← hI.slope]; exact (hasDerivAt_iterate _ _ N z).deriv.symm
    obtain ⟨h4, h5⟩ := hF.unique X hI.six_le hw.1 hw.2 h1 h2 h3
    subst h4
    exact ⟨rfl, by linarith⟩
  have hex : IsFold a N r h₀ (turn (N * h₀) + u₀) := by
    have hv := pass_dom X hF.six.le hF.low.le hF.high.le hF.dom
    refine ⟨hF.six.le, abs_le.2 ⟨hF.low.le, hF.high.le⟩, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_cancel_left]; exact ⟨by have := hF.dom.1; linarith, hF.dom.2.1⟩
    · exact ⟨by have := hv.1; unfold Pass at this; linarith, by have := hv.2; unfold Pass at this; linarith⟩
    · rw [iterate_ret X, hF.fix]
    · rw [(hasDerivAt_iterate _ _ N _).deriv]; exact hF.retD_one X
  refine ⟨⟨(h₀, turn (N * h₀) + u₀), hex, fun y hy => ?_⟩, fun h z hI => ?_⟩
  · obtain ⟨h1, h2⟩ := huniq _ _ hy
    exact Prod.ext h1 h2
  · obtain ⟨rfl, -⟩ := huniq _ _ hI
    refine ⟨hF.six, hF.threshold_eq X, ?_⟩
    have := hF.lead_bound X
    rw [exp_two_mul, add_sub_assoc]; exact this

/-! ## The extreme numerators -/

/-- The text's `U(h) = 2 w + d(t + h)`. -/
def upperU (N : ℕ) (h : ℝ) : ℝ := 2 * band N h + tail (N * h) (turn (N * h) + h)

theorem tail_turn_h (hN : 3 ≤ N) (hh : 6 ≤ h) {y : ℝ} (hy : 0 ≤ y) :
    tail (N * h) (turn (N * h) + y + h) ≤ 2645 / 1000 * Real.exp (-h) := by
  have hη := eta_ge hN hh
  have hB : N * h * Real.exp (-turn (N * h)) ≤ 2645 / 1000 := by
    have h1 := exp_neg_turn_lt hη
    have h0 := Real.exp_pos (-turn (N * h))
    rw [eta_mul_exp_turn (by linarith)]; nlinarith
  refine (tail_le_exp (by linarith) _).trans ?_
  have h1 : Real.exp (-(turn (N * h) + y + h)) ≤ Real.exp (-turn (N * h)) * Real.exp (-h) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc N * h * Real.exp (-(turn (N * h) + y + h)) ≤ N * h * (Real.exp (-turn (N * h)) * Real.exp (-h)) := by
        have : 0 < N * h := by linarith
        gcongr
    _ = N * h * Real.exp (-turn (N * h)) * Real.exp (-h) := by ring
    _ ≤ _ := by gcongr

/-- The derivative of `U`, compared with `2 w_h`. -/
theorem hasDerivAt_upperU (hN : 3 ≤ N) (hh : 6 ≤ h) :
    ∃ U' : ℝ, HasDerivAt (upperU N) U' h ∧ |U' - 2 * factorW N h| ≤ 4 * Real.exp (-h) := by
  have hη := eta_ge hN hh
  have h1 := ((hasDerivAt_turn hN hh).fun_add (hasDerivAt_id' h))
  have h2 := hasDerivAt_tail_move (N := N) (by linarith : h ≠ 0) h1
  refine ⟨_, ((hasDerivAt_band hN hh).const_mul 2).fun_add h2, ?_⟩
  rw [add_sub_cancel_left]
  have h3 := tail_turn_h hN hh (y := 0) le_rfl
  rw [add_zero] at h3
  have h4 := den_le_tail (by linarith : 0 < N * h) (turn (N * h) + h)
  have h5 := den_pos (by linarith : 0 < N * h) (turn (N * h) + h)
  obtain ⟨h6, h7⟩ := turnD_bounds hN hh
  have h8 : 0 < tail (N * h) (turn (N * h) + h) / h := div_pos (by linarith) (by linarith)
  have h9 : tail (N * h) (turn (N * h) + h) / h ≤ 1 / 6 * tail (N * h) (turn (N * h) + h) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 < tail (N * h) (turn (N * h) + h) := by linarith
    nlinarith
  have hε0 := Real.exp_pos (-h)
  rw [abs_le]
  constructor <;> nlinarith

theorem upperU_strictMono (hN : 3 ≤ N) : StrictMonoOn (upperU N) (Ici 6) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 6) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨U', hU, -⟩ := hasDerivAt_upperU hN (mem_Ici.1 hx)
    exact hU.continuousAt.continuousWithinAt
  · have hx6 : 6 ≤ x := interior_subset hx
    obtain ⟨U', hU, hU'⟩ := hasDerivAt_upperU hN hx6
    rw [hU.deriv]
    have := (abs_le.1 hU').1
    linarith [(factorW_bounds hN hx6).1, exp_neg_lt hx6]

/-- Section 7: `h > 7.5` at the fold when `N ≥ 5`. -/
theorem FoldAt.seven_half (X : Ctx a N r) (hN : 5 ≤ N) (hF : FoldAt a N r h u) : 15 / 2 < h := by
  by_contra hlt
  push Not at hlt
  have h1 := (band_strictMono X.three).monotoneOn (mem_Ici.2 hF.six.le) (mem_Ici.2 (by norm_num : (6 : ℝ) ≤ 15 / 2)) hlt
  have hN5 : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 14 / 5 ≤ turn (N * (15 / 2)) := by
    have h3 : 0 ≤ turn (N * (15 / 2)) := Real.arcosh_nonneg (by linarith)
    have h4 : Real.cosh (14 / 5) ≤ Real.cosh (turn (N * (15 / 2))) := by
      rw [cosh_turn (by linarith), Real.cosh_eq]
      have h5 : Real.exp (7 / 10) ≤ 20138 / 10000 := exp_le_of _ (by norm_num) (by norm_num) 8 (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have h6 : Real.exp (14 / 5) = Real.exp (7 / 10) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h7 : Real.exp (14 / 5) ≤ 1645 / 100 := by
        rw [h6]
        calc _ ≤ (20138 / 10000 : ℝ) ^ 4 := by gcongr
          _ ≤ _ := by norm_num
      have h8 : Real.exp (-(14 / 5)) ≤ 3 / 20 :=
        (Real.exp_le_exp.2 (by norm_num : -(14 / 5 : ℝ) ≤ -(19 / 10))).trans (by
          rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]; linarith [exp_nineteen_tenths.1])
      linarith
    rw [Real.cosh_le_cosh, abs_of_nonneg h3, abs_of_pos (by norm_num)] at h4
    exact h4
  have h3 := band_le_of_turn X.three (by norm_num) (by norm_num) h2
  linarith [hF.low, Real.exp_pos (-(14 / 5 : ℝ))]

theorem lead_one : lead 1 N h = tail (N * h) (turn (N * h) + h) := by
  unfold lead innerFlag; rw [ite_eq_left (Or.inl rfl)]; ring

theorem second_tail_ge (hN : 3 ≤ N) (hh : 6 ≤ h) :
    19 / 100 * Real.exp (-h) ≤ tail (N * h) (turn (N * h) + tail (N * h) (turn (N * h)) + h) := by
  have hη := eta_ge hN hh
  have h0 := Real.exp_pos (-turn (N * h))
  have h1 := exp_neg_turn_lt hη
  have hε0 := Real.exp_pos (-h)
  have hε := exp_neg_lt hh
  rw [add_assoc, tail_turn_add (by linarith), le_div_iff₀ (by positivity)]
  have h2 : Real.exp (-(tail (N * h) (turn (N * h)) + h)) =
      Real.exp (-tail (N * h) (turn (N * h))) * Real.exp (-h) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : 1 / 10 ≤ Real.exp (-tail (N * h) (turn (N * h))) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (by linarith [(tail_turn_bounds hN hh).2] : -(23 / 10 : ℝ) ≤ _))
    have h4 : Real.exp (23 / 40) ≤ 17782 / 10000 := exp_le_of _ (by norm_num) (by norm_num) 7 (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h5 : Real.exp (23 / 10) = Real.exp (23 / 40) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h6 : Real.exp (23 / 10) ≤ 10 := by
      rw [h5]
      calc _ ≤ (17782 / 10000 : ℝ) ^ 4 := by gcongr
        _ ≤ _ := by norm_num
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h6
  have h4 : Real.exp (-tail (N * h) (turn (N * h))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [(tail_turn_bounds hN hh).1]
  rw [h2]
  set ρ := Real.exp (-turn (N * h))
  set κ := Real.exp (-tail (N * h) (turn (N * h)))
  set ε := Real.exp (-h)
  have h5 : ρ * (κ * ε) ≤ 1 / 100 := by
    have : κ * ε ≤ 1 * (1 / 400) := by gcongr
    nlinarith [mul_pos (Real.exp_pos (-tail (N * h) (turn (N * h)))) hε0]
  have h6 : 2 * (1 / 10 * ε) ≤ 2 * (1 + ρ) ^ 2 * (κ * ε) := by
    have : 1 / 10 * ε ≤ κ * ε := by gcongr
    have h7 : 0 < κ * ε := by positivity
    have h8 : 1 * (κ * ε) ≤ (1 + ρ) ^ 2 * (κ * ε) := by gcongr; nlinarith
    linarith
  nlinarith

/-- For `N ≥ 3` the numerators `1` and `N - 1` have the same threshold, and it is strictly smaller than that of
every other numerator coprime to `N`. -/
theorem extreme_numerators (N : ℕ) (hN : 3 ≤ N) :
    threshold 1 N = threshold (N - 1) N ∧
    ∀ a : ℕ, 1 < a → a < N - 1 → Nat.Coprime a N → threshold 1 N < threshold a N := by
  have hred1 : Red 1 N := ⟨by omega, le_rfl, by omega, Nat.coprime_one_left N⟩
  refine ⟨threshold_reflection 1 N hred1, fun a ha haN hcop => ?_⟩
  have hred : Red a N := ⟨by omega, by omega, by omega, hcop⟩
  have hN5 : 5 ≤ N := by
    by_contra hlt
    have h1 : N = 4 := by omega
    have h2 : a = 2 := by omega
    subst h1; subst h2
    exact absurd hcop (by decide)
  obtain ⟨r, X⟩ := exists_ctx hN hred
  obtain ⟨r', X'⟩ := exists_ctx hN hred1
  obtain ⟨h, u, hF⟩ := exists_fold X
  obtain ⟨h', u', hF'⟩ := exists_fold X'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [hF.threshold_eq X, hF'.threshold_eq X']
  refine mul_lt_mul_of_pos_left ?_ hN0
  by_contra hlt
  push Not at hlt
  have h1 := (upperU_strictMono hN).monotoneOn (mem_Ici.2 hF.six.le) (mem_Ici.2 hF'.six.le) hlt
  have h2 := (abs_le.1 (hF.lead_bound X)).1
  have h3 := (abs_le.1 (hF'.lead_bound X')).2
  rw [lead_one] at h3
  have hflag : innerFlag a N = 1 := by
    have h4 : ¬ (a = 1 ∨ a = N - 1) := by omega
    unfold innerFlag; rw [ite_eq_right h4]
  unfold lead at h2
  rw [hflag, one_mul] at h2
  have h4 := second_tail_ge hN hF.six.le
  have h5 : Real.exp (-h') ^ 2 ≤ Real.exp (-h) ^ 2 := by
    have : Real.exp (-h') ≤ Real.exp (-h) := Real.exp_le_exp.2 (by linarith)
    gcongr
  have h6 : Real.exp (-h) < 58 / 100000 := by
    refine (Real.exp_lt_exp.2 (by linarith [hF.seven_half X hN5] : -h < -(15 / 2))).trans ?_
    have h7 : (2116 / 1000 : ℝ) ≤ Real.exp (3 / 4) :=
      le_exp_of _ (by norm_num) 9 (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h8 : Real.exp (15 / 2) = Real.exp (3 / 4) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num), h8]
    calc (58 / 100000 : ℝ)⁻¹ < (2116 / 1000) ^ 10 := by norm_num
      _ ≤ _ := by gcongr
  unfold upperU at h1
  have hε0 := Real.exp_pos (-h)
  nlinarith

end LogisticCycles
