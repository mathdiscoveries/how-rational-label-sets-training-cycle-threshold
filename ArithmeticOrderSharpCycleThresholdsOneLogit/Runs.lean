/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Param

/-!
# The passages as runs over integer lists

Sections 4 and 10: along the orbit every point has the form `k h + R + e`, with an integer index `k` and a small
error `e`. One step of the map changes `e` by one tail term. So a passage is a fold over the list of its indices.
Here are the exact identities, the size of the error, and its derivatives.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-! ## One visit and a list of visits -/

/-- The error after a step from the position `k h + R + e`. -/
def visit (η h R : ℝ) (k : ℤ) (e : ℝ) : ℝ :=
  if 0 ≤ k then e + tail η (k * h + R + e) else e - tail η (-(k * h + R + e))

/-- The error after the steps from all positions of a list. -/
def run (η h R : ℝ) (l : List ℤ) (e : ℝ) : ℝ := l.foldl (fun e k => visit η h R k e) e

/-- The derivative of `run` in the incoming error. -/
def runD (η h R : ℝ) : List ℤ → ℝ → ℝ
  | [], _ => 1
  | k :: l, e => (1 - den η (k * h + R + e)) * runD η h R l (visit η h R k e)

/-- The index after a step from the index `k`, for the label `a / N`. -/
def nextIdx (a N : ℕ) (k : ℤ) : ℤ := if 0 ≤ k then k + a - N else k + a

/-- The majorant of the term at the index `k`. -/
def wt (η h R : ℝ) (k : ℤ) : ℝ := if 0 ≤ k then η * Real.exp (-(k * h + R)) else η * Real.exp (k * h + R)

/-- The type of an index: both `j` and `-1 - j` have the type `j`. -/
def typ (k : ℤ) : ℕ := if 0 ≤ k then k.toNat else (-1 - k).toNat

@[simp] theorem run_nil (η h R e : ℝ) : run η h R [] e = e := rfl

@[simp] theorem run_cons (η h R e : ℝ) (k : ℤ) (l : List ℤ) :
    run η h R (k :: l) e = run η h R l (visit η h R k e) := rfl

theorem run_append (η h R e : ℝ) (l l' : List ℤ) :
    run η h R (l ++ l') e = run η h R l' (run η h R l e) := List.foldl_append

theorem runD_append (η h R e : ℝ) (l l' : List ℤ) :
    runD η h R (l ++ l') e = runD η h R l e * runD η h R l' (run η h R l e) := by
  induction l generalizing e with
  | nil => simp [runD]
  | cons k l ih => simp only [List.cons_append, runD, run_cons, ih, mul_assoc]

/-- Section 4: the exact rule for one step. -/
theorem gd_index {a N : ℕ} (hN : 0 < N) (h R : ℝ) (k : ℤ) (e : ℝ) :
    gd ((a : ℝ) / N) (N * h) (k * h + R + e) = nextIdx a N k * h + R + visit (N * h) h R k e := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold visit nextIdx gd
  split_ifs with hk
  · rw [tail_eq]; push_cast; field_simp; ring
  · rw [tail_eq, sig_neg]; push_cast; field_simp; ring

/-- The indices of the orbit that starts at the index `0`. -/
def idx (a N : ℕ) (i : ℕ) : ℤ := (nextIdx a N)^[i] 0

theorem idx_zero (a N : ℕ) : idx a N 0 = 0 := rfl

theorem idx_succ (a N i : ℕ) : idx a N (i + 1) = nextIdx a N (idx a N i) := iterate_succ_apply' _ _ _

/-- The list of the indices at the times `1, …, i`. -/
def idxList (a N i : ℕ) : List ℤ := (List.range i).map fun j => idx a N (j + 1)

theorem idxList_succ (a N i : ℕ) : idxList a N (i + 1) = idxList a N i ++ [idx a N (i + 1)] := by
  unfold idxList; rw [List.range_succ, List.map_append]; rfl

/-- Section 4: the exact positions along the orbit. The first step starts at `x`, and `R = x + d(x)`. -/
theorem iterate_eq_run {a N : ℕ} (hN : 0 < N) (h x : ℝ) (i : ℕ) :
    (gd ((a : ℝ) / N) (N * h))^[i + 1] x = idx a N (i + 1) * h + (x + tail (N * h) x) +
      run (N * h) h (x + tail (N * h) x) (idxList a N i) 0 := by
  induction i with
  | zero =>
    have h1 := gd_index (a := a) hN h x 0 0
    simp only [Int.cast_zero, zero_mul, zero_add, add_zero] at h1
    rw [zero_add, iterate_one, h1, idx_succ, idx_zero]
    simp [idxList, visit]
    ring
  | succ i ih =>
    rw [iterate_succ_apply', ih, gd_index hN, ← idx_succ, idxList_succ, run_append]
    rfl

theorem slopes_eq_runD {a N : ℕ} (hN : 0 < N) (h x : ℝ) (i : ℕ) :
    slopes ((a : ℝ) / N) (N * h) (i + 1) x = (1 - den (N * h) x) *
      runD (N * h) h (x + tail (N * h) x) (idxList a N i) 0 := by
  induction i with
  | zero => rw [slopes_succ, slopes_zero, one_mul]; simp [idxList, runD, slope_eq_den]
  | succ i ih =>
    rw [slopes_succ, ih, iterate_eq_run hN, slope_eq_den, idxList_succ, runD_append, mul_assoc]
    simp [runD]

/-! ## Majorants -/

section

variable {η h R : ℝ}

theorem wt_pos (hη : 0 < η) (k : ℤ) : 0 < wt η h R k := by
  unfold wt; split_ifs <;> positivity

/-- The term of a visit, without its sign. -/
def term (η h R : ℝ) (k : ℤ) (e : ℝ) : ℝ :=
  if 0 ≤ k then tail η (k * h + R + e) else tail η (-(k * h + R + e))

theorem visit_eq (k : ℤ) (e : ℝ) :
    visit η h R k e = if 0 ≤ k then e + term η h R k e else e - term η h R k e := by
  unfold visit term; split_ifs <;> rfl

theorem abs_visit_sub (hη : 0 < η) (k : ℤ) (e : ℝ) : |visit η h R k e - e| = term η h R k e := by
  have h1 : 0 < term η h R k e := by unfold term; split_ifs <;> exact tail_pos hη _
  rw [visit_eq]; split_ifs
  · rw [add_sub_cancel_left, abs_of_pos h1]
  · rw [sub_sub_cancel_left, abs_neg, abs_of_pos h1]

theorem term_le (hη : 0 < η) {δ e : ℝ} (he : |e| ≤ δ) (k : ℤ) :
    term η h R k e ≤ Real.exp δ * wt η h R k := by
  obtain ⟨h1, h2⟩ := abs_le.1 he
  unfold term wt
  split_ifs
  · refine (tail_le_exp hη _).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    gcongr; linarith
  · refine (tail_le_exp hη _).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    gcongr; linarith

theorem den_le_term (hη : 0 < η) (k : ℤ) (e : ℝ) : den η (k * h + R + e) ≤ term η h R k e := by
  unfold term; split_ifs
  · exact den_le_tail hη _
  · exact den_le_tail_neg hη _

/-- The sum of the majorants of a list. -/
def wtSum (η h R : ℝ) (l : List ℤ) : ℝ := (l.map (wt η h R)).sum

theorem wtSum_nonneg (hη : 0 < η) (l : List ℤ) : 0 ≤ wtSum η h R l :=
  List.sum_nonneg fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact (wt_pos hη k).le

theorem wtSum_cons (k : ℤ) (l : List ℤ) : wtSum η h R (k :: l) = wt η h R k + wtSum η h R l := by
  simp [wtSum]

/-- Section 4: the accumulated error, for a small sum of the majorants. -/
theorem abs_run_sub_le (hη : 0 < η) {δ : ℝ} (l : List ℤ) {e : ℝ}
    (he : |e| + Real.exp δ * wtSum η h R l ≤ δ) :
    |run η h R l e - e| ≤ Real.exp δ * wtSum η h R l := by
  induction l generalizing e with
  | nil => simp [wtSum]
  | cons k l ih =>
    rw [wtSum_cons, mul_add] at he ⊢
    have h0 : 0 ≤ Real.exp δ * wtSum η h R l := mul_nonneg (Real.exp_pos δ).le (wtSum_nonneg hη l)
    have h0' : 0 ≤ Real.exp δ * wt η h R k := mul_nonneg (Real.exp_pos δ).le (wt_pos hη k).le
    have h1 : |visit η h R k e - e| ≤ Real.exp δ * wt η h R k := by
      rw [abs_visit_sub hη]; exact term_le hη (by linarith) k
    have h2 : |visit η h R k e| ≤ |e| + Real.exp δ * wt η h R k := by
      have := abs_sub_abs_le_abs_sub (visit η h R k e) e
      linarith
    have h3 := ih (e := visit η h R k e) (by linarith)
    rw [run_cons]
    calc |run η h R l (visit η h R k e) - e| ≤ |run η h R l (visit η h R k e) - visit η h R k e| +
          |visit η h R k e - e| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

/-- Section 4: the product of the factors `1 - D` along a list is between `1` minus the majorant and `1`. -/
theorem runD_bounds (hη : 0 < η) {δ : ℝ} (hδ : δ < 1) (l : List ℤ) {e : ℝ}
    (he : |e| + Real.exp δ * wtSum η h R l ≤ δ) :
    1 - Real.exp δ * wtSum η h R l ≤ runD η h R l e ∧ runD η h R l e ≤ 1 ∧ 0 < runD η h R l e := by
  induction l generalizing e with
  | nil => simp [wtSum, runD]
  | cons k l ih =>
    rw [wtSum_cons, mul_add] at he ⊢
    have h0 : 0 ≤ Real.exp δ * wtSum η h R l := mul_nonneg (Real.exp_pos δ).le (wtSum_nonneg hη l)
    have h0' : 0 ≤ Real.exp δ * wt η h R k := mul_nonneg (Real.exp_pos δ).le (wt_pos hη k).le
    have h1 : term η h R k e ≤ Real.exp δ * wt η h R k := term_le hη (by linarith) k
    have h2 : |visit η h R k e| ≤ |e| + Real.exp δ * wt η h R k := by
      have := abs_sub_abs_le_abs_sub (visit η h R k e) e
      rw [abs_visit_sub hη] at this
      linarith
    obtain ⟨h3, h4, h5⟩ := ih (e := visit η h R k e) (by linarith)
    have h6 := den_le_term (h := h) (R := R) hη k e
    have h7 := den_pos hη (k * h + R + e)
    have h8 := abs_nonneg e
    rw [runD]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · exact mul_pos (by linarith) h5

theorem hasDerivAt_visit (k : ℤ) (e : ℝ) :
    HasDerivAt (visit η h R k) (1 - den η (k * h + R + e)) e := by
  have h1 : HasDerivAt (fun e => (k : ℝ) * h + R + e) 1 e := (hasDerivAt_id' e).const_add _
  by_cases hk : 0 ≤ k
  · have h2 : visit η h R k = fun e => e + tail η (k * h + R + e) := by
      funext e; unfold visit; rw [ite_eq_left hk]
    rw [h2]
    refine ((hasDerivAt_id' e).fun_add ((hasDerivAt_tail η _).comp e h1)).congr_deriv ?_
    ring
  · have h2 : visit η h R k = fun e => e - tail η (-(k * h + R + e)) := by
      funext e; unfold visit; rw [ite_eq_right hk]
    rw [h2]
    refine ((hasDerivAt_id' e).fun_sub ((hasDerivAt_tail η _).comp e h1.fun_neg)).congr_deriv ?_
    rw [den_neg]; ring

/-- The final error is the sum of the signed terms, each at some small error. -/
theorem run_eq_sum (hη : 0 < η) {δ : ℝ} (l : List ℤ) (hl : l.Nodup) {e : ℝ}
    (he : |e| + Real.exp δ * wtSum η h R l ≤ δ) :
    ∃ E : ℤ → ℝ, (∀ k ∈ l, |E k| ≤ |e| + Real.exp δ * wtSum η h R l) ∧
      run η h R l e = e + ∑ k ∈ l.toFinset, (visit η h R k (E k) - E k) := by
  induction l generalizing e with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons k l ih =>
    rw [wtSum_cons, mul_add] at he ⊢
    have h0 : 0 ≤ Real.exp δ * wtSum η h R l := mul_nonneg (Real.exp_pos δ).le (wtSum_nonneg hη l)
    have h0' : 0 ≤ Real.exp δ * wt η h R k := mul_nonneg (Real.exp_pos δ).le (wt_pos hη k).le
    have h1 : |visit η h R k e - e| ≤ Real.exp δ * wt η h R k := by
      rw [abs_visit_sub hη]; exact term_le hη (by linarith) k
    have h2 : |visit η h R k e| ≤ |e| + Real.exp δ * wt η h R k := by
      have := abs_sub_abs_le_abs_sub (visit η h R k e) e
      linarith
    obtain ⟨hkl, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨E, hE, hrun⟩ := ih hl' (e := visit η h R k e) (by linarith)
    refine ⟨fun j => if j = k then e else E j, fun j hj => ?_, ?_⟩
    · dsimp only
      split_ifs with hjk
      · linarith
      · have := hE j ((List.mem_cons.1 hj).resolve_left hjk)
        linarith
    · rw [run_cons, hrun, List.toFinset_cons, Finset.sum_insert (by simpa using hkl)]
      dsimp only
      rw [ite_eq_left rfl]
      have : ∑ j ∈ l.toFinset, (visit η h R j (if j = k then e else E j) - (if j = k then e else E j)) =
          ∑ j ∈ l.toFinset, (visit η h R j (E j) - E j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≠ k := fun h => hkl (h ▸ List.mem_toFinset.1 hj)
        rw [ite_eq_right this]
      rw [this]; ring

/-! ## Summing the majorants over the types -/

theorem wt_eq (k : ℤ) : wt η h R k =
    (if 0 ≤ k then η * Real.exp (-R) else η * Real.exp (-(h - R))) * Real.exp (-h) ^ typ k := by
  unfold wt typ
  split_ifs with hk
  · rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
    rw [this]; congr 2; ring
  · rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    have : (((-1 - k).toNat : ℕ) : ℝ) = -1 - (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [this]; congr 2; ring

/-- Section 4, estimate (3): a sum over distinct indices of types at least `j₀` is at most a sum over the types.
The weights `f` allow for the factors that occur in the derivative in `h`. -/
theorem sum_wt_le (hη : 0 < η) (s : Finset ℤ) (j₀ : ℕ) (hs : ∀ k ∈ s, j₀ ≤ typ k) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) {S : ℝ} (hS : ∀ M, ∑ j ∈ Finset.Ico j₀ M, f j * Real.exp (-h) ^ j ≤ S) :
    ∑ k ∈ s, wt η h R k * f (typ k) ≤ (η * Real.exp (-R) + η * Real.exp (-(h - R))) * S := by
  set M := s.sup typ + 1 with hM
  have hty : ∀ k ∈ s, typ k ∈ Finset.Ico j₀ M := fun k hk =>
    Finset.mem_Ico.2 ⟨hs k hk, Nat.lt_succ_of_le (Finset.le_sup (f := typ) hk)⟩
  have key : ∀ (P : ℤ → Prop) [DecidablePred P] (A : ℝ), 0 ≤ A →
      (∀ k ∈ s, P k → wt η h R k = A * Real.exp (-h) ^ typ k) →
      (∀ k ∈ s, ∀ k' ∈ s, P k → P k' → typ k = typ k' → k = k') →
      ∑ k ∈ s with P k, wt η h R k * f (typ k) ≤ A * S := by
    intro P _ A hA hwt hinj
    calc ∑ k ∈ s with P k, wt η h R k * f (typ k)
        = ∑ k ∈ s with P k, A * (f (typ k) * Real.exp (-h) ^ typ k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
          rw [hwt k h1 h2]; ring
      _ = ∑ j ∈ (s.filter P).image typ, A * (f j * Real.exp (-h) ^ j) := by
          rw [Finset.sum_image]
          intro k hk k' hk' hkk
          simp only [Finset.coe_filter, mem_ofPred_eq] at hk hk'
          exact hinj k hk.1 k' hk'.1 hk.2 hk'.2 hkk
      _ ≤ ∑ j ∈ Finset.Ico j₀ M, A * (f j * Real.exp (-h) ^ j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by
            have := hf j; positivity
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
          exact hty k (Finset.mem_filter.1 hk).1
      _ = A * ∑ j ∈ Finset.Ico j₀ M, f j * Real.exp (-h) ^ j := by rw [Finset.mul_sum]
      _ ≤ A * S := by gcongr; exact hS M
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => 0 ≤ k), add_mul]
  refine add_le_add (key _ _ (by positivity) (fun k _ hk => by rw [wt_eq, ite_eq_left hk]) ?_)
    (key _ _ (by positivity) (fun k _ hk => by rw [wt_eq, ite_eq_right hk]) ?_)
  · intro k _ k' _ hk hk' h1
    unfold typ at h1; rw [ite_eq_left hk, ite_eq_left hk'] at h1; omega
  · intro k _ k' _ hk hk' h1
    unfold typ at h1; rw [ite_eq_right hk, ite_eq_right hk'] at h1; omega

theorem geom_Ico_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (j₀ M : ℕ) :
    ∑ j ∈ Finset.Ico j₀ M, x ^ j ≤ x ^ j₀ / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  rw [Finset.sum_Ico_eq_sum_range, le_div_iff₀ h1]
  have h2 : ∑ j ∈ Finset.range (M - j₀), x ^ (j₀ + j) = x ^ j₀ * ∑ j ∈ Finset.range (M - j₀), x ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_add _ _ _
  rw [h2, mul_assoc]
  have h3 := geom_sum_mul_neg x (M - j₀)
  rw [h3]
  have : 0 ≤ x ^ (M - j₀) := by positivity
  have h4 : 0 ≤ x ^ j₀ := by positivity
  nlinarith

/-- Section 4, estimate (3), without weights. -/
theorem wtSum_le (hη : 0 < η) (hh : 0 < h) (l : List ℤ) (hl : l.Nodup) (j₀ : ℕ) (hs : ∀ k ∈ l, j₀ ≤ typ k) :
    wtSum η h R l ≤ (η * Real.exp (-R) + η * Real.exp (-(h - R))) *
      (Real.exp (-h) ^ j₀ / (1 - Real.exp (-h))) := by
  have h1 := sum_wt_le (R := R) hη l.toFinset j₀ (fun k hk => hs k (List.mem_toFinset.1 hk)) (fun _ => 1)
    (fun _ => zero_le_one) (S := Real.exp (-h) ^ j₀ / (1 - Real.exp (-h))) (h := h) fun M => by
      simp only [one_mul]
      exact geom_Ico_le (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith) j₀ M
  simp only [mul_one] at h1
  rwa [List.sum_toFinset _ hl] at h1

end

/-! ## The derivative in the step size -/

theorem hasDerivAt_tail_comp {N h x' : ℝ} {x : ℝ → ℝ} (hh : h ≠ 0) (hx : HasDerivAt x x' h) :
    HasDerivAt (fun h => tail (N * h) (x h)) (tail (N * h) (x h) / h - den (N * h) (x h) * x') h := by
  have h1 : (fun h => tail (N * h) (x h)) = fun h => N * h * (1 - sig (x h)) := by
    funext h; rw [tail_eq]
  rw [h1]
  have h2 := ((hasDerivAt_id' h).const_mul N).fun_mul (((hasDerivAt_sig (x h)).comp h hx).const_sub 1)
  refine h2.congr_deriv ?_
  rw [tail_eq, den]; simp only [comp_apply]; field_simp; ring

/-- Section 4: the derivative of the accumulated error in `h`, with its bound. -/
theorem hasDerivAt_run_param {N h : ℝ} (hN : 0 < N) (hh : 0 < h) {δ : ℝ} (hδ : δ < 1) {R : ℝ → ℝ} {R' : ℝ}
    (hR : HasDerivAt R R' h) (l : List ℤ) {e : ℝ → ℝ} {e' : ℝ} (he' : HasDerivAt e e' h)
    (he : |e h| + Real.exp δ * wtSum (N * h) h (R h) l ≤ δ) :
    ∃ E' : ℝ, HasDerivAt (fun h => run (N * h) h (R h) l (e h)) E' h ∧
      |E'| ≤ |e'| + (l.map fun k => Real.exp δ * wt (N * h) h (R h) k * (1 / h + |(k : ℝ)| + |R'|)).sum := by
  have hη : 0 < N * h := mul_pos hN hh
  induction l generalizing e e' with
  | nil => exact ⟨e', he', by simp⟩
  | cons k l ih =>
    rw [wtSum_cons, mul_add] at he
    have h0 : 0 ≤ Real.exp δ * wtSum (N * h) h (R h) l :=
      mul_nonneg (Real.exp_pos δ).le (wtSum_nonneg hη l)
    have h0' : 0 ≤ Real.exp δ * wt (N * h) h (R h) k := mul_nonneg (Real.exp_pos δ).le (wt_pos hη k).le
    have h1 : term (N * h) h (R h) k (e h) ≤ Real.exp δ * wt (N * h) h (R h) k := term_le hη (by linarith) k
    have h2 : |visit (N * h) h (R h) k (e h)| ≤ |e h| + Real.exp δ * wt (N * h) h (R h) k := by
      have := abs_sub_abs_le_abs_sub (visit (N * h) h (R h) k (e h)) (e h)
      rw [abs_visit_sub hη] at this
      linarith
    have h6 := den_le_term (h := h) (R := R h) hη k (e h)
    have h7 := den_pos hη (k * h + R h + e h)
    have h8 := abs_nonneg (e h)
    have hX : HasDerivAt (fun h => (k : ℝ) * h + R h + e h) (k + R' + e') h := by
      refine (((hasDerivAt_id' h).const_mul (k : ℝ)).fun_add hR |>.fun_add he').congr_deriv ?_
      ring
    -- one visit
    obtain ⟨v', hv, hv'⟩ : ∃ v', HasDerivAt (fun h => visit (N * h) h (R h) k (e h)) v' h ∧
        |v'| ≤ |e'| + Real.exp δ * wt (N * h) h (R h) k * (1 / h + |(k : ℝ)| + |R'|) := by
      have hbd : ∀ s : ℝ, (s = 1 ∨ s = -1) →
          |(1 - den (N * h) (k * h + R h + e h)) * e' + s * (term (N * h) h (R h) k (e h) / h) -
            den (N * h) (k * h + R h + e h) * (k + R')| ≤
          |e'| + Real.exp δ * wt (N * h) h (R h) k * (1 / h + |(k : ℝ)| + |R'|) := by
        intro s hs
        set D := den (N * h) (k * h + R h + e h)
        set τ := term (N * h) h (R h) k (e h)
        have hτ : 0 < τ := h7.trans_le h6
        have e1 : |(1 - D) * e'| ≤ |e'| := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - D)]
          nlinarith [abs_nonneg e']
        have e2 : |s * (τ / h)| = τ * (1 / h) := by
          have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
          rw [abs_mul, this, one_mul, abs_of_pos (by positivity), mul_one_div]
        have e3 : |D * (k + R')| ≤ τ * (|(k : ℝ)| + |R'|) := by
          rw [abs_mul, abs_of_pos h7]
          have := abs_add_le (k : ℝ) R'
          gcongr
        have e4 : τ * (1 / h + |(k : ℝ)| + |R'|) ≤
            Real.exp δ * wt (N * h) h (R h) k * (1 / h + |(k : ℝ)| + |R'|) := by gcongr
        calc _ ≤ |(1 - D) * e' + s * (τ / h)| + |D * (k + R')| := abs_sub _ _
          _ ≤ |(1 - D) * e'| + |s * (τ / h)| + |D * (k + R')| := by gcongr; exact abs_add_le _ _
          _ ≤ |e'| + τ * (1 / h) + τ * (|(k : ℝ)| + |R'|) := by rw [e2]; gcongr
          _ = |e'| + τ * (1 / h + |(k : ℝ)| + |R'|) := by ring
          _ ≤ _ := by linarith
      by_cases hk : 0 ≤ k
      · refine ⟨_, ?_, hbd 1 (Or.inl rfl)⟩
        have h3 : (fun h => visit (N * h) h (R h) k (e h)) =
            fun h => e h + tail (N * h) (k * h + R h + e h) := by
          funext h; unfold visit; rw [ite_eq_left hk]
        rw [h3]
        refine (he'.fun_add (hasDerivAt_tail_comp hh.ne' hX)).congr_deriv ?_
        unfold term; rw [ite_eq_left hk]; ring
      · refine ⟨_, ?_, hbd (-1) (Or.inr rfl)⟩
        have h3 : (fun h => visit (N * h) h (R h) k (e h)) =
            fun h => e h - tail (N * h) (-(k * h + R h + e h)) := by
          funext h; unfold visit; rw [ite_eq_right hk]
        rw [h3]
        refine (he'.fun_sub (hasDerivAt_tail_comp hh.ne' hX.fun_neg)).congr_deriv ?_
        unfold term; rw [ite_eq_right hk, den_neg]; ring
    obtain ⟨E', hE, hE'⟩ := ih hv (by linarith)
    refine ⟨E', hE, hE'.trans ?_⟩
    rw [List.map_cons, List.sum_cons]
    linarith

end LogisticCycles
