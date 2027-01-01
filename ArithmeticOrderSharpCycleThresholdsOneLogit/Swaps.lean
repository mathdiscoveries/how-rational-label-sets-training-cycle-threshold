/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Runs

/-!
# Comparing two orders of the same visits

Section 10, in a different form. Instead of moving single visits one after another, the difference of two runs is
written as one sum over the common visits. To leading order this sum only sees the pairs whose order differs. The
first part is about finite sums. The second part prepares its use for the runs in `Compare`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-! ## The finite sum -/

/-- `1` when `m` comes before `k` only in the first order, `-1` when only in the second, `0` otherwise. -/
def swap {ι : Type*} (b b' : ι → ι → Prop) [DecidableRel b] [DecidableRel b'] (m k : ι) : ℝ :=
  (if b m k then 1 else 0) - (if b' m k then 1 else 0)

/-- Replaces the insertion and exchange steps of Section 10. The numbers `x k`, `x' k` are the terms of the
visits in the two runs, `E k`, `E' k` the incoming errors, `W k` the majorants and `s k` the signs. -/
theorem swap_sum {ι : Type*} [DecidableEq ι] (C : Finset ι) (b b' : ι → ι → Prop) [DecidableRel b]
    [DecidableRel b'] (W s x x' E E' : ι → ℝ) {ω o σ : ℝ} (hW : ∀ k ∈ C, 0 ≤ W k)
    (hs : ∀ k, |s k| = 1) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 100) (ho : 0 ≤ o) (hσ : ∑ k ∈ C, W k ≤ σ)
    (hσ1 : σ ≤ 1 / 100)
    (h1 : ∀ k ∈ C, |x k - W k| ≤ ω * W k) (h1' : ∀ k ∈ C, |x' k - W k| ≤ ω * W k)
    (h2 : ∀ k ∈ C, |s k * (x k - x' k) + W k * (E k - E' k)| ≤ ω * W k * |E k - E' k|)
    (h3 : ∀ k ∈ C, |E k - E' k - ∑ m ∈ C, ((if b m k then s m * x m else 0) - (if b' m k then s m * x' m else 0))|
      ≤ o) :
    |∑ k ∈ C, s k * (x k - x' k) + ∑ k ∈ C, ∑ m ∈ C, swap b b' m k * s m * W m * W k| ≤
      103 / 100 * o * σ + (ω + 103 / 100 * (102 / 100 * σ + ω)) * ∑ k ∈ C, ∑ m ∈ C, |swap b b' m k| * W m * W k := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ k ∈ C, W k * |E k - E' k| := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ k ∈ C, ∑ m ∈ C, |swap b b' m k| * W m * W k := ⟨_, rfl⟩
  rw [← hP]
  have hσ0 : 0 ≤ σ := (Finset.sum_nonneg hW).trans hσ
  have hY0 : 0 ≤ Y := by
    rw [hY]; exact Finset.sum_nonneg fun k hk => mul_nonneg (hW k hk) (abs_nonneg _)
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun m hm =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (hW m hm)) (hW k hk)
  -- the change of one term
  have hx : ∀ m ∈ C, |s m * (x m - x' m)| ≤ (1 + ω) * (W m * |E m - E' m|) := by
    intro m hm
    have h4 := h2 m hm
    have h5 : |W m * (E m - E' m)| = W m * |E m - E' m| := by rw [abs_mul, abs_of_nonneg (hW m hm)]
    calc |s m * (x m - x' m)| = |(s m * (x m - x' m) + W m * (E m - E' m)) - W m * (E m - E' m)| := by
          congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ ω * W m * |E m - E' m| + W m * |E m - E' m| := by rw [h5]; gcongr
      _ = _ := by ring
  -- one summand of the incoming error
  have hterm : ∀ k, ∀ m ∈ C, |((if b m k then s m * x m else 0) - (if b' m k then s m * x' m else 0)) -
      swap b b' m k * s m * W m| ≤ ω * (|swap b b' m k| * W m) + (1 + ω) * (W m * |E m - E' m|) := by
    intro k m hm
    have h0 : 0 ≤ (1 + ω) * (W m * |E m - E' m|) := by
      have := hW m hm; positivity
    have h01 : 0 ≤ ω * W m := mul_nonneg hω (hW m hm)
    unfold swap
    by_cases hb : b m k <;> by_cases hb' : b' m k <;> simp only [hb, hb', ite_true, ite_false]
    · have := hx m hm
      rw [mul_sub] at this
      simp only [sub_self, zero_mul, sub_zero, abs_zero, mul_zero, zero_add]
      exact this
    · have h4 : |s m * x m - 0 - (1 - 0) * s m * W m| ≤ ω * W m := by
        have : s m * x m - 0 - (1 - 0) * s m * W m = s m * (x m - W m) := by ring
        rw [this, abs_mul, hs, one_mul]; exact h1 m hm
      simp only [sub_zero, abs_one, one_mul] at h4 ⊢
      linarith
    · have h4 : |0 - s m * x' m - (0 - 1) * s m * W m| ≤ ω * W m := by
        have : 0 - s m * x' m - (0 - 1) * s m * W m = -(s m * (x' m - W m)) := by ring
        rw [this, abs_neg, abs_mul, hs, one_mul]; exact h1' m hm
      have h5 : |(0 : ℝ) - 1| = 1 := by norm_num
      rw [h5, one_mul]
      linarith
    · simp only [sub_self, zero_mul, abs_zero, mul_zero, zero_add]
      exact h0
  have hΔ : ∀ k ∈ C, |E k - E' k - ∑ m ∈ C, swap b b' m k * s m * W m| ≤
      o + ω * (∑ m ∈ C, |swap b b' m k| * W m) + (1 + ω) * Y := by
    intro k hk
    have h4 := h3 k hk
    have h5 : |∑ m ∈ C, ((if b m k then s m * x m else 0) - (if b' m k then s m * x' m else 0)) -
        ∑ m ∈ C, swap b b' m k * s m * W m| ≤ ω * (∑ m ∈ C, |swap b b' m k| * W m) + (1 + ω) * Y := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hterm k)).trans (le_of_eq ?_))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hY]
    calc _ ≤ _ := abs_sub_le _ (∑ m ∈ C, ((if b m k then s m * x m else 0) - (if b' m k then s m * x' m else 0))) _
      _ ≤ _ := by linarith
  have hΔ' : ∀ k ∈ C, |E k - E' k| ≤ o + (1 + ω) * (∑ m ∈ C, |swap b b' m k| * W m) + (1 + ω) * Y := by
    intro k hk
    have h4 := hΔ k hk
    have h5 : |∑ m ∈ C, swap b b' m k * s m * W m| ≤ ∑ m ∈ C, |swap b b' m k| * W m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [abs_mul, abs_mul, hs, mul_one, abs_of_nonneg (hW m hm)]
    have h6 := abs_sub_abs_le_abs_sub (E k - E' k) (∑ m ∈ C, swap b b' m k * s m * W m)
    linarith
  have hYle : Y ≤ o * σ + (1 + ω) * P + (1 + ω) * σ * Y := by
    calc Y ≤ ∑ k ∈ C, W k * (o + (1 + ω) * (∑ m ∈ C, |swap b b' m k| * W m) + (1 + ω) * Y) :=
          hY.le.trans (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hΔ' k hk) (hW k hk))
      _ = (o + (1 + ω) * Y) * (∑ k ∈ C, W k) + (1 + ω) * P := by
          rw [hP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have : ∑ m ∈ C, |swap b b' m k| * W m * W k = (∑ m ∈ C, |swap b b' m k| * W m) * W k := by
            rw [Finset.sum_mul]
          rw [this]; ring
      _ ≤ (o + (1 + ω) * Y) * σ + (1 + ω) * P := by gcongr
      _ = _ := by ring
  have hY2 : Y ≤ 103 / 100 * (o * σ + P) := by
    have h4 : (1 + ω) * σ ≤ 102 / 10000 := by nlinarith
    have h5 : (1 + ω) * σ * Y ≤ 102 / 10000 * Y := by gcongr
    have h6 : (1 + ω) * P ≤ 101 / 100 * P := by gcongr; linarith
    have h7 : 0 ≤ o * σ := by positivity
    linarith
  -- the total
  have hA : |∑ k ∈ C, s k * (x k - x' k) + ∑ k ∈ C, W k * (E k - E' k)| ≤ ω * Y := by
    rw [← Finset.sum_add_distrib, hY, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [← mul_assoc]; exact h2 k hk
  have hB : |∑ k ∈ C, W k * (E k - E' k) - ∑ k ∈ C, ∑ m ∈ C, swap b b' m k * s m * W m * W k| ≤
      o * σ + ω * P + (1 + ω) * σ * Y := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k ∈ C, W k * (o + ω * (∑ m ∈ C, |swap b b' m k| * W m) + (1 + ω) * Y) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          have : W k * (E k - E' k) - ∑ m ∈ C, swap b b' m k * s m * W m * W k =
              W k * (E k - E' k - ∑ m ∈ C, swap b b' m k * s m * W m) := by
            rw [mul_sub (W k) (E k - E' k), Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun m _ => by ring
          rw [this, abs_mul, abs_of_nonneg (hW k hk)]
          exact mul_le_mul_of_nonneg_left (hΔ k hk) (hW k hk)
      _ = (o + (1 + ω) * Y) * (∑ k ∈ C, W k) + ω * P := by
          rw [hP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have : ∑ m ∈ C, |swap b b' m k| * W m * W k = (∑ m ∈ C, |swap b b' m k| * W m) * W k := by
            rw [Finset.sum_mul]
          rw [this]; ring
      _ ≤ (o + (1 + ω) * Y) * σ + ω * P := by gcongr
      _ = _ := by ring
  have hC : |∑ k ∈ C, s k * (x k - x' k) + ∑ k ∈ C, ∑ m ∈ C, swap b b' m k * s m * W m * W k| ≤
      ω * Y + (o * σ + ω * P + (1 + ω) * σ * Y) := by
    have : ∑ k ∈ C, s k * (x k - x' k) + ∑ k ∈ C, ∑ m ∈ C, swap b b' m k * s m * W m * W k =
        (∑ k ∈ C, s k * (x k - x' k) + ∑ k ∈ C, W k * (E k - E' k)) -
          (∑ k ∈ C, W k * (E k - E' k) - ∑ k ∈ C, ∑ m ∈ C, swap b b' m k * s m * W m * W k) := by ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add hA hB)
  refine hC.trans ?_
  have h7 : 0 ≤ o * σ := by positivity
  have h8 : ω + (1 + ω) * σ ≤ ω + 102 / 100 * σ := by nlinarith
  have h9 : (ω + (1 + ω) * σ) * Y ≤ (ω + 102 / 100 * σ) * (103 / 100 * (o * σ + P)) :=
    mul_le_mul h8 hY2 hY0 (by positivity)
  have h10 : (ω + 102 / 100 * σ) * (103 / 100 * (o * σ)) ≤ 1 / 47 * (o * σ) := by
    have : (ω + 102 / 100 * σ) * (103 / 100) ≤ 1 / 47 := by nlinarith
    nlinarith
  nlinarith

/-! ## The runs in terms of their incoming errors -/

/-- The sign with which a visit enters the error. -/
def sgn (k : ℤ) : ℝ := if 0 ≤ k then 1 else -1

theorem abs_sgn (k : ℤ) : |sgn k| = 1 := by unfold sgn; split_ifs <;> simp

variable {η h R : ℝ}

theorem visit_sub (k : ℤ) (e : ℝ) : visit η h R k e - e = sgn k * term η h R k e := by
  rw [visit_eq]; unfold sgn; split_ifs <;> ring

/-- `m` comes before `k` in the list. -/
def Before (l : List ℤ) (m k : ℤ) : Prop := l.idxOf m < l.idxOf k

instance (l : List ℤ) : DecidableRel (Before l) := fun _ _ => Nat.decLt _ _

theorem wtSum_append (l l' : List ℤ) : wtSum η h R (l ++ l') = wtSum η h R l + wtSum η h R l' := by
  simp [wtSum]

/-- The incoming errors of a run, with their recursion. -/
theorem exists_errors (hη : 0 < η) {δ : ℝ} (l : List ℤ) (hl : l.Nodup)
    (hsm : Real.exp δ * wtSum η h R l ≤ δ) :
    ∃ E : ℤ → ℝ, (∀ k ∈ l, |E k| ≤ Real.exp δ * wtSum η h R l) ∧
      run η h R l 0 = ∑ k ∈ l.toFinset, sgn k * term η h R k (E k) ∧
      ∀ k ∈ l, E k = ∑ m ∈ l.toFinset, if Before l m k then sgn m * term η h R m (E m) else 0 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | append_singleton l j ih =>
    obtain ⟨hl1, -, hl2⟩ := List.nodup_append.1 hl
    have hjl : j ∉ l := fun h => hl2 j h j (List.mem_singleton_self j) rfl
    have h0 : 0 ≤ Real.exp δ * wtSum η h R [j] := mul_nonneg (Real.exp_pos δ).le (wtSum_nonneg hη _)
    rw [wtSum_append, mul_add] at hsm ⊢
    have h0' : 0 ≤ Real.exp δ * wtSum η h R l := mul_nonneg (Real.exp_pos δ).le (wtSum_nonneg hη _)
    obtain ⟨E, hE1, hE2, hE3⟩ := ih hl1 (by linarith)
    set E' : ℤ → ℝ := fun k => if k = j then run η h R l 0 else E k with hE'
    have hEl : ∀ k ∈ l, E' k = E k := fun k hk => by
      have : k ≠ j := fun e => hjl (e ▸ hk)
      simp only [hE', this, ite_false]
    have hEj : E' j = run η h R l 0 := by simp [hE']
    have hfin : (l ++ [j]).toFinset = insert j l.toFinset := by ext x; simp
    have hjl' : j ∉ l.toFinset := by simpa using hjl
    have hsum : ∑ m ∈ l.toFinset, sgn m * term η h R m (E' m) = run η h R l 0 := by
      rw [hE2]; exact Finset.sum_congr rfl fun m hm => by rw [hEl m (List.mem_toFinset.1 hm)]
    have hidl : ∀ k ∈ l, (l ++ [j]).idxOf k = l.idxOf k := fun k hk => List.idxOf_append_of_mem hk
    have hidj : (l ++ [j]).idxOf j = l.length := by
      rw [List.idxOf_append_of_notMem hjl]; simp
    refine ⟨E', fun k hk => ?_, ?_, fun k hk => ?_⟩
    · rcases List.mem_append.1 hk with hk | hk
      · rw [hEl k hk]; linarith [hE1 k hk]
      · rw [List.mem_singleton.1 hk, hEj]
        have h1 := abs_run_sub_le (h := h) (R := R) hη l (e := 0) (δ := δ) (by rw [abs_zero, zero_add]; linarith)
        rw [sub_zero] at h1; linarith
    · rw [run_append, hfin, Finset.sum_insert hjl', hsum, hEj, run_cons, run_nil]
      linarith [visit_sub (η := η) (h := h) (R := R) j (run η h R l 0)]
    · rw [hfin, Finset.sum_insert hjl']
      rcases List.mem_append.1 hk with hk | hk
      · have h1 : ¬ Before (l ++ [j]) j k := by
          unfold Before; rw [hidj, hidl k hk]; exact not_lt.2 (List.idxOf_lt_length_of_mem hk).le
        rw [ite_eq_right h1, zero_add, hEl k hk, hE3 k hk]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := List.mem_toFinset.1 hm
        rw [hEl m hm']
        have h2 : Before (l ++ [j]) m k ↔ Before l m k := by unfold Before; rw [hidl k hk, hidl m hm']
        simp only [h2]
      · rw [List.mem_singleton.1 hk, hEj, ite_eq_right (by unfold Before; exact lt_irrefl _), zero_add, ← hsum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := List.mem_toFinset.1 hm
        have h1 : Before (l ++ [j]) m j := by
          unfold Before; rw [hidj, hidl m hm']; exact List.idxOf_lt_length_of_mem hm'
        rw [ite_eq_left h1]

/-! ## The size of one term -/

/-- One term differs from its majorant by a small relative error. -/
theorem term_den_near (hη : 0 < η) {k : ℤ} {e θ τ : ℝ} (he : |e| ≤ θ) (hθ : θ ≤ 1 / 100)
    (hw : wt η h R k ≤ τ * η) (hτ : τ ≤ 1 / 100) :
    |term η h R k e - wt η h R k| ≤ (102 / 100 * θ + 102 / 100 * τ) * wt η h R k ∧
      |den η (k * h + R + e) - wt η h R k| ≤ (102 / 100 * θ + 204 / 100 * τ) * wt η h R k := by
  have hw0 := wt_pos (h := h) (R := R) hη k
  -- the common shape
  obtain ⟨z, g, hz, hterm, hden, hg⟩ : ∃ z g : ℝ, |g| ≤ θ ∧ term η h R k e = tail η z ∧
      den η (k * h + R + e) = den η z ∧ η * Real.exp (-z) = wt η h R k * Real.exp g := by
    by_cases hk : 0 ≤ k
    · refine ⟨k * h + R + e, -e, by rwa [abs_neg], by unfold term; rw [ite_eq_left hk], rfl, ?_⟩
      unfold wt; rw [ite_eq_left hk, mul_assoc, ← Real.exp_add]; congr 2; ring
    · refine ⟨-(k * h + R + e), e, he, by unfold term; rw [ite_eq_right hk], (den_neg _ _).symm, ?_⟩
      unfold wt; rw [ite_eq_right hk, mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨g1, g2⟩ := abs_le.1 hz
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hz
  have e1 : Real.exp g ≤ 1 + 101 / 100 * θ := by
    refine (Real.exp_le_exp.2 g2).trans ?_
    have := Real.exp_bound' hθ0 (by linarith) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    nlinarith
  have e2 : 1 - θ ≤ Real.exp g := by have := Real.add_one_le_exp g; linarith
  have hz0 := Real.exp_pos (-z)
  have hτ0 : 0 < τ := by
    by_contra h0
    have : τ * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hη.le
    linarith
  have e3 : Real.exp (-z) ≤ 101 / 100 * (101 / 100 * τ) := by
    have h1 : η * Real.exp (-z) ≤ η * (101 / 100 * (101 / 100 * τ)) := by
      rw [hg]
      calc wt η h R k * Real.exp g ≤ (τ * η) * (1 + 101 / 100 * θ) := by gcongr
        _ ≤ _ := by have : 0 < τ * η := by positivity
                    nlinarith
    exact le_of_mul_le_mul_left h1 hη
  rw [hterm, hden]
  set W := wt η h R k
  set y := Real.exp (-z)
  have t1 : tail η z = W * Real.exp g / (1 + y) := by rw [tail_eq_exp, hg]
  have t2 : den η z = W * Real.exp g / (1 + y) / (1 + y) := by
    have : den η z = tail η z * sig z := by rw [tail_eq, den]; ring
    rw [this, t1, div_eq_mul_inv (W * Real.exp g / (1 + y))]; rfl
  have hx1 : 0 < W * Real.exp g := by positivity
  have u1 : W * Real.exp g / (1 + y) ≤ W * Real.exp g := div_le_self hx1.le (by linarith)
  have u2 : W * Real.exp g * (1 - y) ≤ W * Real.exp g / (1 + y) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg hx1.le (sq_nonneg y)]
  have u3 : W * Real.exp g / (1 + y) / (1 + y) ≤ W * Real.exp g / (1 + y) :=
    div_le_self (by positivity) (by linarith)
  have u4 : W * Real.exp g / (1 + y) * (1 - y) ≤ W * Real.exp g / (1 + y) / (1 + y) := by
    have : 0 < W * Real.exp g / (1 + y) := by positivity
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg this.le (sq_nonneg y)]
  have v1 : W * Real.exp g ≤ W * (1 + 101 / 100 * θ) := by gcongr
  have v2 : W * (1 - θ) ≤ W * Real.exp g := by gcongr
  have hyτ : y ≤ 1021 / 1000 * τ := by linarith
  have v3 : W * (1 - θ - y) ≤ W * Real.exp g / (1 + y) := by
    refine le_trans ?_ u2
    nlinarith [mul_nonneg hw0.le (mul_nonneg hθ0 hz0.le), mul_le_mul_of_nonneg_right v2 (by linarith : 0 ≤ 1 - y)]
  have v4 : W * (1 - θ - 2 * y) ≤ W * Real.exp g / (1 + y) / (1 + y) := by
    refine le_trans ?_ u4
    have h1 := mul_le_mul_of_nonneg_right v3 (by linarith : 0 ≤ 1 - y)
    have h2 : 0 ≤ W * (y * (θ + y)) := by positivity
    nlinarith
  rw [t2, t1]
  have hWθ : 0 ≤ W * θ := by positivity
  have hWy : W * y ≤ W * (1021 / 1000 * τ) := by gcongr
  have hWτ : 0 ≤ W * τ := by positivity
  constructor
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

theorem hasDerivAt_sgn_term (k : ℤ) (e : ℝ) :
    HasDerivAt (fun e => sgn k * term η h R k e) (-den η (k * h + R + e)) e := by
  have h1 : (fun e => sgn k * term η h R k e) = fun e => visit η h R k e - e := funext fun e => (visit_sub k e).symm
  rw [h1]
  refine ((hasDerivAt_visit k e).fun_sub (hasDerivAt_id' e)).congr_deriv ?_
  ring

/-- The change of one term with its incoming error. -/
theorem sgn_term_sub (hη : 0 < η) {k : ℤ} {e e' θ τ : ℝ} (he : |e| ≤ θ) (he' : |e'| ≤ θ) (hθ : θ ≤ 1 / 100)
    (hw : wt η h R k ≤ τ * η) (hτ : τ ≤ 1 / 100) :
    |sgn k * (term η h R k e - term η h R k e') + wt η h R k * (e - e')| ≤
      (102 / 100 * θ + 204 / 100 * τ) * wt η h R k * |e - e'| := by
  have h1 := (convex_uIcc e' e).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun e => sgn k * term η h R k e + wt η h R k * e)
    (f' := fun e => -den η (k * h + R + e) + wt η h R k * 1) (C := (102 / 100 * θ + 204 / 100 * τ) * wt η h R k)
    (fun z _ => ((hasDerivAt_sgn_term k z).fun_add ((hasDerivAt_id' z).const_mul _)).hasDerivWithinAt)
    (fun z hz => by
      have hz' : |z| ≤ θ := by
        have := abs_le_max_abs_abs hz.1 hz.2
        obtain ⟨a1, a2⟩ := abs_le.1 he
        obtain ⟨b1, b2⟩ := abs_le.1 he'
        rw [abs_le]
        exact ⟨(le_min b1 a1).trans hz.1, hz.2.trans (max_le b2 a2)⟩
      have := (term_den_near hη hz' hθ hw hτ).2
      rw [mul_one, Real.norm_eq_abs, neg_add_eq_sub, abs_sub_comm]
      exact this)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; ring

end LogisticCycles
