/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Times

/-!
# The two runs of one passage

Section 10 for one passage: the difference of the accumulated errors for two labels at the same step size and the
same input, to the leading order `e^(-J h)`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-- `1` when the index is visited, `0` otherwise. -/
def ind (l : List ℤ) (k : ℤ) : ℝ := if k ∈ l then 1 else 0

/-- The number of ordered pairs of common visits with opposite signs and the sum `J` of the types. -/
def leadCount (J : ℕ) (C : Finset ℤ) : ℕ := ((C ×ˢ C).filter fun x => Lead J x.1 x.2).card

/-- The leading pairs, listed by the type of the visit with a nonnegative index. -/
theorem leadCount_eq (J : ℕ) (C : Finset ℤ) (hC : ∀ k ∈ C, 1 ≤ typ k) : leadCount J C =
    2 * ((Finset.Ico 1 J).filter fun j : ℕ => (j : ℤ) ∈ C ∧ (-1 - ((J : ℤ) - j)) ∈ C).card := by
  set D := (Finset.Ico 1 J).filter fun j : ℕ => (j : ℤ) ∈ C ∧ (-1 - ((J : ℤ) - j)) ∈ C with hD
  have h1 : ((C ×ˢ C).filter fun x => Lead J x.1 x.2) =
      D.image (fun j : ℕ => ((j : ℤ), (-1 - ((J : ℤ) - j)))) ∪
        D.image (fun j : ℕ => ((-1 - ((J : ℤ) - j)), (j : ℤ))) := by
    ext ⟨m, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image, hD, Finset.mem_Ico,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hm, hk⟩, hs, hsg⟩
      have h1 := hC m hm
      have h2 := hC k hk
      have hsZ : (typ m : ℤ) + typ k = J := by exact_mod_cast hs
      rcases le_or_gt 0 m with h | h
      · have e2 := typ_neg (hsg.1 h)
        have e1 := typ_nonneg h
        have e3 : -1 - ((J : ℤ) - (typ m : ℕ)) = k := by omega
        exact Or.inl ⟨typ m, ⟨by omega, by rw [e1]; exact hm, by rw [e3]; exact hk⟩, e1, e3⟩
      · have h' : 0 ≤ k := by by_contra hc; exact absurd (hsg.2 (not_le.1 hc)) (not_le.2 h)
        have e2 := typ_nonneg h'
        have e1 := typ_neg h
        have e3 : -1 - ((J : ℤ) - (typ k : ℕ)) = m := by omega
        exact Or.inr ⟨typ k, ⟨by omega, by rw [e2]; exact hk, by rw [e3]; exact hm⟩, e3, e2⟩
    · rintro (⟨j, ⟨hj, h1, h2⟩, rfl, rfl⟩ | ⟨j, ⟨hj, h1, h2⟩, rfl, rfl⟩)
      · have e1 := typ_nonneg (k := (j : ℤ)) (by omega)
        have e2 := typ_neg (k := -1 - ((J : ℤ) - j)) (by omega)
        exact ⟨⟨h1, h2⟩, by omega, by omega⟩
      · have e1 := typ_nonneg (k := (j : ℤ)) (by omega)
        have e2 := typ_neg (k := -1 - ((J : ℤ) - j)) (by omega)
        exact ⟨⟨h2, h1⟩, by omega, by omega⟩
  unfold leadCount
  rw [h1, Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective]
  · ring
  · intro x y hxy; simp only [Prod.mk.injEq] at hxy; omega
  · intro x y hxy; simp only [Prod.mk.injEq] at hxy; omega
  · rw [Finset.disjoint_left]
    rintro ⟨m, k⟩ hx hy
    simp only [Finset.mem_image, hD, Finset.mem_filter, Finset.mem_Ico, Prod.mk.injEq] at hx hy
    obtain ⟨j, hj, rfl, rfl⟩ := hx
    obtain ⟨i, hi, h2, h3⟩ := hy
    omega

theorem leadCount_le (J : ℕ) (hJ : 1 ≤ J) (C : Finset ℤ) (hC : ∀ k ∈ C, 1 ≤ typ k) :
    (leadCount J C : ℝ) ≤ 2 * ((J : ℝ) - 1) := by
  rw [leadCount_eq J C hC]
  have h1 := Finset.card_filter_le (Finset.Ico 1 J) fun j : ℕ => (j : ℤ) ∈ C ∧ (-1 - ((J : ℤ) - j)) ∈ C
  rw [Nat.card_Ico] at h1
  have h2 : ((J - 1 : ℕ) : ℝ) = J - 1 := by push_cast [Nat.cast_sub hJ]; ring
  rw [← h2]
  exact_mod_cast Nat.mul_le_mul_left 2 h1

section

variable {η h R : ℝ}

/-- The leading pairs all have the same weight. -/
theorem sum_lead_pairs (C : Finset ℤ) (J : ℕ) :
    ∑ k ∈ C, ∑ m ∈ C, (if Lead J m k then wt η h R m * wt η h R k else 0) =
      η * Real.exp (-R) * (η * Real.exp (-(h - R))) * leadCount J C * Real.exp (-h) ^ J := by
  have h1 : ∀ m k : ℤ, Lead J m k → wt η h R m * wt η h R k =
      η * Real.exp (-R) * (η * Real.exp (-(h - R))) * Real.exp (-h) ^ J := by
    rintro m k ⟨h1, h2⟩
    rw [wt_eq, wt_eq, ← h1, pow_add]
    rcases le_or_gt 0 m with h | h
    · rw [ite_eq_left h, ite_eq_right (not_le.2 (h2.1 h))]; ring
    · have h' : 0 ≤ k := by by_contra hc; exact absurd (h2.2 (not_le.1 hc)) (not_le.2 h)
      rw [ite_eq_right (not_le.2 h), ite_eq_left h']; ring
  rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_filter,
    Finset.sum_congr rfl fun x hx => h1 x.1 x.2 (Finset.mem_filter.1 hx).2, Finset.sum_const, nsmul_eq_mul]
  unfold leadCount; ring

/-- The double sums over the common visits: the pairs of low types are the leading pairs. -/
theorem swap_pairs (hη0 : 0 < η) {l l' : List ℤ} (C : Finset ℤ) {J : ℕ} {f Q Q₁ : ℝ} (hf : |f| ≤ 1)
    (hsw : ∀ m ∈ C, ∀ k ∈ C, typ m + typ k ≤ J →
      swap (Before l) (Before l') m k * sgn m = if Lead J m k then f else 0)
    (hlead : ∑ k ∈ C, ∑ m ∈ C, (if Lead J m k then wt η h R m * wt η h R k else 0) = Q)
    (hQ₁ : Q₁ = ∑ k ∈ C, ∑ m ∈ C, (if J + 1 ≤ typ m + typ k then wt η h R m * wt η h R k else 0)) :
    (∑ k ∈ C, ∑ m ∈ C, |swap (Before l) (Before l') m k| * wt η h R m * wt η h R k ≤ Q + Q₁) ∧
      |∑ k ∈ C, ∑ m ∈ C, swap (Before l) (Before l') m k * sgn m * wt η h R m * wt η h R k - f * Q| ≤ Q₁ := by
  have hwpos : ∀ k, 0 < wt η h R k := fun k => wt_pos hη0 k
  have habs1 : ∀ m k : ℤ, |swap (Before l) (Before l') m k| ≤ 1 := by
    intro m k; unfold swap; split_ifs <;> norm_num
  have hP : ∑ k ∈ C, ∑ m ∈ C, |swap (Before l) (Before l') m k| * wt η h R m * wt η h R k ≤ Q + Q₁ := by
    rw [← hlead, hQ₁, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    have hw : 0 < wt η h R m * wt η h R k := mul_pos (hwpos m) (hwpos k)
    rw [mul_assoc]
    by_cases h1 : typ m + typ k ≤ J
    · have h2 := hsw m hm k hk h1
      have h3 : |swap (Before l) (Before l') m k| = |if Lead J m k then f else 0| := by
        rw [← h2, abs_mul, abs_sgn, mul_one]
      rw [h3, ite_eq_right (by omega : ¬ J + 1 ≤ typ m + typ k), add_zero]
      split_ifs
      · nlinarith
      · simp
    · rw [ite_eq_left (by omega : J + 1 ≤ typ m + typ k)]
      have h2 := habs1 m k
      split_ifs <;> nlinarith
  have hT : |∑ k ∈ C, ∑ m ∈ C, swap (Before l) (Before l') m k * sgn m * wt η h R m * wt η h R k -
      f * Q| ≤ Q₁ := by
    rw [← hlead, hQ₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hw : 0 < wt η h R m * wt η h R k := mul_pos (hwpos m) (hwpos k)
    by_cases h1 : typ m + typ k ≤ J
    · rw [hsw m hm k hk h1,
        ite_eq_right (by omega : ¬ J + 1 ≤ typ m + typ k)]
      split_ifs <;> simp [mul_assoc]
    · have hL : ¬ Lead J m k := fun h => h1 h.1.le
      rw [ite_eq_left (by omega : J + 1 ≤ typ m + typ k), ite_eq_right hL, mul_zero, sub_zero, mul_assoc, abs_mul,
        abs_mul, abs_sgn, mul_one, abs_of_pos hw]
      have h2 := habs1 m k
      nlinarith
  exact ⟨hP, hT⟩

/-- The sum of the error terms in the comparison of two runs. -/
theorem compare_sum {x y J a₁ a₂ s s' P T Q Q₁ f G G' F : ℝ} (h0 : 0 < x) (hx : x < 1 / 5000) (hy : 0 < y)
    (hJ1 : 1 ≤ J) (hP0 : 0 ≤ P)
    (key : |s - s' + T| ≤ 103 / 100 * (26 / 5 * y) * (13 / 5 * x) +
      (3 * x + 103 / 100 * (102 / 100 * (13 / 5 * x) + 3 * x)) * P)
    (hP : P ≤ Q * y + Q₁) (hT : |T - f * (Q * y)| ≤ Q₁) (hQ2 : Q ≤ 4 / 3 * (J - 1))
    (hhigh : Q₁ ≤ 13 / 2 * (J + 101 / 100) * (y * x)) (top : |a₁ - y * G| ≤ 52 / 5 * (y * x))
    (top' : |a₂ - y * G'| ≤ 52 / 5 * (y * x)) (hF : F = G - G' - f * Q) :
    |a₁ + s - (a₂ + s') - y * F| ≤ (12 + 19 * (J + 1)) * (y * x) := by
  have hyx : 0 < y * x := mul_pos hy h0
  have e1 : (3 * x + 103 / 100 * (102 / 100 * (13 / 5 * x) + 3 * x)) * P ≤
      (9 * x) * (4 / 3 * (J - 1) * y + 13 / 2 * (J + 101 / 100) * (y * x)) := by
    refine mul_le_mul (by linarith) (hP.trans (add_le_add ?_ hhigh)) hP0 (by positivity)
    gcongr
  have e2 : (9 * x) * (4 / 3 * (J - 1) * y + 13 / 2 * (J + 101 / 100) * (y * x)) ≤
      (12 * (J - 1) + 1 / 50 * (J + 101 / 100)) * (y * x) := by
    have h1 : 0 < (J + 101 / 100) * (y * x) := by positivity
    have h2 : (J + 101 / 100) * (y * x) * x ≤ (J + 101 / 100) * (y * x) * (1 / 5000) := by gcongr
    nlinarith
  have key2 := key.trans (add_le_add le_rfl (e1.trans e2))
  have k1 := abs_le.1 key2
  have k2 := abs_le.1 hT
  have k3 := abs_le.1 top
  have k4 := abs_le.1 top'
  rw [hF, abs_le]
  constructor <;> nlinarith

end

section

variable {η h R : ℝ} (hη : 18 ≤ η) (hε : Real.exp (-h) < 1 / 5000)
  (hS : η * Real.exp (-R) + η * Real.exp (-(h - R)) ≤ 5 / 2)

include hη hε hS

theorem sum_wt_small (s : Finset ℤ) (j : ℕ) (hs : ∀ k ∈ s, j ≤ typ k) :
    Real.exp (3 / 250) * ∑ k ∈ s, wt η h R k ≤ 13 / 5 * Real.exp (-h) ^ j ∧
      ∑ k ∈ s, wt η h R k ≤ 13 / 5 * Real.exp (-h) ^ j := by
  have h0 := Real.exp_pos (-h)
  have hj : 0 < Real.exp (-h) ^ j := by positivity
  have h1 := sum_wt_le (R := R) (h := h) (by linarith : 0 < η) s j hs (fun _ => 1) (fun _ => zero_le_one)
    (S := Real.exp (-h) ^ j / (1 - Real.exp (-h))) fun M => by
      simp only [one_mul]; exact geom_Ico_le h0.le (by linarith) j M
  simp only [mul_one] at h1
  have h2 : Real.exp (-h) ^ j / (1 - Real.exp (-h)) ≤ 1001 / 1000 * Real.exp (-h) ^ j := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : ∑ k ∈ s, wt η h R k ≤ 5 / 2 * (1001 / 1000 * Real.exp (-h) ^ j) :=
    h1.trans (mul_le_mul hS h2 (by have : 0 < 1 - Real.exp (-h) := by linarith
                                   positivity) (by norm_num))
  have h4 : 0 ≤ ∑ k ∈ s, wt η h R k := Finset.sum_nonneg fun k _ => (wt_pos (by linarith) k).le
  exact ⟨(mul_le_mul_of_nonneg_right exp_delta_le h4).trans (by linarith), by linarith⟩

theorem wt_single {k : ℤ} (hk : 1 ≤ typ k) : wt η h R k ≤ Real.exp (-h) / 6 * η := by
  have h1 := (sum_wt_small hη hε hS {k} 1 (by simpa using hk)).2
  rw [Finset.sum_singleton, pow_one] at h1
  have h0 := Real.exp_pos (-h)
  nlinarith

/-- The pairs whose types add up to more than `J`. -/
theorem sum_high_pairs (C : Finset ℤ) (hC : ∀ k ∈ C, 1 ≤ typ k) {J : ℕ} :
    ∑ k ∈ C, ∑ m ∈ C, (if J + 1 ≤ typ m + typ k then wt η h R m * wt η h R k else 0) ≤
      13 / 2 * ((J : ℝ) + 101 / 100) * Real.exp (-h) ^ (J + 1) := by
  have hη0 : 0 < η := by linarith
  have h0 := Real.exp_pos (-h)
  set x := Real.exp (-h) with hx
  have h1 : ∀ k ∈ C, ∑ m ∈ C, (if J + 1 ≤ typ m + typ k then wt η h R m * wt η h R k else 0) ≤
      13 / 5 * (wt η h R k * x ^ (J + 1 - typ k)) := by
    intro k hk
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have h2 := (sum_wt_small hη hε hS (C.filter fun m => J + 1 ≤ typ m + typ k) (J + 1 - typ k)
      fun m hm => by have := (Finset.mem_filter.1 hm).2; omega).2
    have := mul_le_mul_of_nonneg_right h2 (wt_pos (h := h) (R := R) hη0 k).le
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 := sum_wt_le (h := h) (R := R) hη0 C 1 hC (fun j => x ^ (J + 1 - j)) (fun j => by positivity)
    (S := ((J : ℝ) + 101 / 100) * x ^ (J + 1)) fun M => by
      have hg : ∀ j ∈ Finset.Ico 1 M, x ^ (J + 1 - j) * x ^ j ≤
          (if j ≤ J then x ^ (J + 1) else 0) + (if J + 1 ≤ j then x ^ j else 0) := by
        intro j _
        by_cases hj : j ≤ J
        · rw [ite_eq_left hj, ite_eq_right (by omega : ¬ J + 1 ≤ j), ← pow_add, add_zero]
          rw [show J + 1 - j + j = J + 1 by omega]
        · rw [ite_eq_right hj, ite_eq_left (by omega : J + 1 ≤ j), show J + 1 - j = 0 by omega, pow_zero, one_mul,
            zero_add]
      refine (Finset.sum_le_sum hg).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have c1 : (((Finset.Ico 1 M).filter fun j => j ≤ J).card : ℝ) ≤ J := by
        have : (Finset.Ico 1 M).filter (fun j => j ≤ J) ⊆ Finset.Ico 1 (J + 1) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢; omega
        have := Finset.card_le_card this
        rw [Nat.card_Ico] at this
        exact_mod_cast this
      have c2 : ∑ j ∈ (Finset.Ico 1 M).filter (fun j => J + 1 ≤ j), x ^ j ≤ 101 / 100 * x ^ (J + 1) := by
        have : (Finset.Ico 1 M).filter (fun j => J + 1 ≤ j) ⊆ Finset.Ico (J + 1) M := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢; omega
        refine (Finset.sum_le_sum_of_subset_of_nonneg this fun _ _ _ => by positivity).trans
          ((geom_Ico_le h0.le (by linarith) _ _).trans ?_)
        have : 0 < x ^ (J + 1) := by positivity
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have : 0 < x ^ (J + 1) := by positivity
      nlinarith
  have h3 : 0 ≤ ((J : ℝ) + 101 / 100) * x ^ (J + 1) := by positivity
  have h4 := h2.trans (mul_le_mul_of_nonneg_right hS h3)
  linarith

/-- A sum over visits of types at least `J`, to the leading order. -/
theorem sum_top (D : Finset ℤ) {J : ℕ} (hD : ∀ k ∈ D, J ≤ typ k) (x : ℤ → ℝ)
    (hx : ∀ k ∈ D, |x k - wt η h R k| ≤ 3 * Real.exp (-h) * wt η h R k) :
    |∑ k ∈ D, sgn k * x k - Real.exp (-h) ^ J * (η * Real.exp (-R) * (if (J : ℤ) ∈ D then 1 else 0) -
      η * Real.exp (-(h - R)) * (if (-1 - J : ℤ) ∈ D then 1 else 0))| ≤ 52 / 5 * Real.exp (-h) ^ (J + 1) := by
  have h0 := Real.exp_pos (-h)
  have hη0 : 0 < η := by linarith
  have h1 : |∑ k ∈ D, sgn k * x k - ∑ k ∈ D, sgn k * wt η h R k| ≤ 39 / 5 * Real.exp (-h) ^ (J + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => (?_ : _ ≤ 3 * Real.exp (-h) * wt η h R k)).trans ?_
    · rw [← mul_sub, abs_mul, abs_sgn, one_mul]; exact hx k hk
    · rw [← Finset.mul_sum]
      have := (sum_wt_small hη hε hS D J hD).2
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 * Real.exp (-h))
      rw [pow_succ]; linarith
  have h2 : |∑ k ∈ D with ¬ typ k = J, sgn k * wt η h R k| ≤ 13 / 5 * Real.exp (-h) ^ (J + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun k _ => (?_ : _ ≤ wt η h R k)) (sum_wt_small hη hε hS _ (J + 1) ?_).2
    · rw [abs_mul, abs_sgn, one_mul, abs_of_pos (wt_pos hη0 k)]
    · intro k hk
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
      have := hD k h3
      omega
  have hty : ∀ k : ℤ, typ k = J ↔ k = J ∨ k = -1 - J := by
    intro k
    rcases le_or_gt 0 k with h | h
    · have := typ_nonneg h; omega
    · have := typ_neg h; omega
  have h3 : ∑ k ∈ D with typ k = J, sgn k * wt η h R k = Real.exp (-h) ^ J *
      (η * Real.exp (-R) * (if (J : ℤ) ∈ D then 1 else 0) -
        η * Real.exp (-(h - R)) * (if (-1 - J : ℤ) ∈ D then 1 else 0)) := by
    have h4 : D.filter (fun k => typ k = J) = ({(J : ℤ), -1 - (J : ℤ)} : Finset ℤ).filter fun k => k ∈ D := by
      ext k
      simp only [Finset.mem_filter, hty, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have w1 : sgn (J : ℤ) * wt η h R J = Real.exp (-h) ^ J * (η * Real.exp (-R)) := by
      have : (0 : ℤ) ≤ J := by omega
      rw [wt_eq, sgn, ite_eq_left this, ite_eq_left this, (hty J).2 (Or.inl rfl)]; ring
    have w2 : sgn (-1 - J : ℤ) * wt η h R (-1 - J) = -(Real.exp (-h) ^ J * (η * Real.exp (-(h - R)))) := by
      have : ¬ (0 : ℤ) ≤ -1 - J := by omega
      rw [wt_eq, sgn, ite_eq_right this, ite_eq_right this, (hty (-1 - J)).2 (Or.inr rfl)]; ring
    rw [h4, Finset.sum_filter, Finset.sum_pair (by omega), w1, w2]
    split_ifs <;> ring
  rw [← Finset.sum_filter_add_sum_filter_not D (fun k => typ k = J) (fun k => sgn k * wt η h R k), h3] at h1
  have := abs_le.1 h1
  have := abs_le.1 h2
  rw [abs_le]; constructor <;> linarith

/-- Section 10 for one passage: the difference of the two accumulated errors. The leading term has the visits of
the type `J` in one of the runs and the pairs whose order differs. -/
theorem run_compare (hAB : η * Real.exp (-R) * (η * Real.exp (-(h - R))) ≤ 2 / 3) {l l' : List ℤ} (hl : l.Nodup)
    (hl' : l'.Nodup) (ht : ∀ k ∈ l, 1 ≤ typ k) (ht' : ∀ k ∈ l', 1 ≤ typ k) {J : ℕ} (hJ : 1 ≤ J)
    (hlow : ∀ k, 1 ≤ typ k → typ k < J → (k ∈ l ↔ k ∈ l')) {f : ℝ} (hf : |f| ≤ 1)
    (hsw : ∀ m ∈ l, ∀ k ∈ l, m ∈ l' → k ∈ l' → typ m + typ k ≤ J →
      swap (Before l) (Before l') m k * sgn m = if Lead J m k then f else 0) :
    |run η h R l 0 - run η h R l' 0 - Real.exp (-h) ^ J * (η * Real.exp (-R) * (ind l J - ind l' J) -
        η * Real.exp (-(h - R)) * (ind l (-1 - J) - ind l' (-1 - J)) -
        f * (η * Real.exp (-R) * (η * Real.exp (-(h - R)))) * leadCount J (l.toFinset ∩ l'.toFinset))| ≤
      (12 + 19 * ((J : ℝ) + 1)) * Real.exp (-h) ^ (J + 1) := by
  have h0 := Real.exp_pos (-h)
  have hη0 : 0 < η := by linarith
  have hsumW : ∀ l : List ℤ, l.Nodup → wtSum η h R l = ∑ k ∈ l.toFinset, wt η h R k := fun l hl => by
    rw [List.sum_toFinset _ hl]; rfl
  have hE : ∀ l : List ℤ, l.Nodup → (∀ k ∈ l, 1 ≤ typ k) →
      Real.exp (3 / 250) * wtSum η h R l ≤ 13 / 5 * Real.exp (-h) := fun l hl ht => by
    rw [hsumW l hl]
    simpa using (sum_wt_small hη hε hS l.toFinset 1 fun k hk => ht k (List.mem_toFinset.1 hk)).1
  obtain ⟨E, hE1, hE2, hE3⟩ := exists_errors (h := h) (R := R) hη0 (δ := 3 / 250) l hl (by linarith [hE l hl ht])
  obtain ⟨E', hE1', hE2', hE3'⟩ := exists_errors (h := h) (R := R) hη0 (δ := 3 / 250) l' hl'
    (by linarith [hE l' hl' ht'])
  have hEs : ∀ k ∈ l, |E k| ≤ 13 / 5 * Real.exp (-h) := fun k hk => (hE1 k hk).trans (hE l hl ht)
  have hEs' : ∀ k ∈ l', |E' k| ≤ 13 / 5 * Real.exp (-h) := fun k hk => (hE1' k hk).trans (hE l' hl' ht')
  set C := l.toFinset ∩ l'.toFinset with hC
  have hCl : ∀ k ∈ C, k ∈ l := fun k hk => List.mem_toFinset.1 (Finset.mem_inter.1 hk).1
  have hCl' : ∀ k ∈ C, k ∈ l' := fun k hk => List.mem_toFinset.1 (Finset.mem_inter.1 hk).2
  have hwpos : ∀ k, 0 < wt η h R k := fun k => wt_pos hη0 k
  -- the size of the terms
  have hom : ∀ {k : ℤ} {e : ℝ}, 1 ≤ typ k → |e| ≤ 13 / 5 * Real.exp (-h) →
      |term η h R k e - wt η h R k| ≤ 3 * Real.exp (-h) * wt η h R k := by
    intro k e hk he
    refine (term_den_near hη0 he (by linarith) (wt_single hη hε hS hk) (by linarith)).1.trans ?_
    have := hwpos k
    gcongr; linarith
  have hdom : l.toFinset \ C = l.toFinset.filter fun k => k ∉ l' := by
    ext k; simp only [hC, Finset.mem_sdiff, Finset.mem_inter, List.mem_toFinset, Finset.mem_filter]; tauto
  have hdom' : l'.toFinset \ C = l'.toFinset.filter fun k => k ∉ l := by
    ext k; simp only [hC, Finset.mem_sdiff, Finset.mem_inter, List.mem_toFinset, Finset.mem_filter]; tauto
  have hDt : ∀ k ∈ l.toFinset \ C, k ∈ l ∧ J ≤ typ k := by
    intro k hk
    rw [hdom] at hk
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    have h1 := List.mem_toFinset.1 h1
    refine ⟨h1, not_lt.1 fun h3 => h2 ((hlow k (ht k h1) h3).1 h1)⟩
  have hDt' : ∀ k ∈ l'.toFinset \ C, k ∈ l' ∧ J ≤ typ k := by
    intro k hk
    rw [hdom'] at hk
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    have h1 := List.mem_toFinset.1 h1
    refine ⟨h1, not_lt.1 fun h3 => h2 ((hlow k (ht' k h1) h3).2 h1)⟩
  have hsub : C ⊆ l.toFinset := Finset.inter_subset_left
  have hsub' : C ⊆ l'.toFinset := Finset.inter_subset_right
  -- the errors from the visits of only one run
  have hside : ∀ (D : Finset ℤ) (E : ℤ → ℝ) (P : ℤ → Prop) [DecidablePred P], (∀ k ∈ D, J ≤ typ k) →
      (∀ k ∈ D, |E k| ≤ 13 / 5 * Real.exp (-h)) →
      |∑ m ∈ D, if P m then sgn m * term η h R m (E m) else 0| ≤ 13 / 5 * Real.exp (-h) ^ J := by
    intro D E P _ h1 h2
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun m hm =>
      (?_ : _ ≤ Real.exp (3 / 250) * wt η h R m)) ?_)
    · have h3 := term_le (η := η) (h := h) (R := R) hη0 ((h2 m hm).trans (by linarith : _ ≤ (3 / 250 : ℝ))) m
      have h4 := abs_visit_sub (h := h) (R := R) hη0 m (E m)
      have h5 : 0 ≤ term η h R m (E m) := by rw [← h4]; exact abs_nonneg _
      split_ifs
      · rw [abs_mul, abs_sgn, one_mul, abs_of_nonneg h5]; exact h3
      · rw [abs_zero]; exact h5.trans h3
    · rw [← Finset.mul_sum]; exact (sum_wt_small hη hε hS D J h1).1
  -- the finite sum over the common visits
  have key := swap_sum C (Before l) (Before l') (wt η h R) sgn (fun k => term η h R k (E k))
    (fun k => term η h R k (E' k)) E E' (ω := 3 * Real.exp (-h)) (o := 26 / 5 * Real.exp (-h) ^ J)
    (σ := 13 / 5 * Real.exp (-h)) (fun k _ => (hwpos k).le) abs_sgn (by positivity) (by linarith) (by positivity)
    (by simpa using (sum_wt_small hη hε hS C 1 fun k hk => ht k (hCl k hk)).2) (by linarith)
    (fun k hk => hom (ht k (hCl k hk)) (hEs k (hCl k hk)))
    (fun k hk => hom (ht k (hCl k hk)) (hEs' k (hCl' k hk)))
    (fun k hk => by
      refine (sgn_term_sub hη0 (hEs k (hCl k hk)) (hEs' k (hCl' k hk)) (by linarith)
        (wt_single hη hε hS (ht k (hCl k hk))) (by linarith)).trans ?_
      have := hwpos k
      gcongr; linarith)
    (fun k hk => by
      rw [hE3 k (hCl k hk), hE3' k (hCl' k hk), ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub',
        Finset.sum_sub_distrib]
      have h1 := hside (l.toFinset \ C) E (fun m => Before l m k) (fun k hk => (hDt k hk).2)
        fun k hk => hEs k (hDt k hk).1
      have h2 := hside (l'.toFinset \ C) E' (fun m => Before l' m k) (fun k hk => (hDt' k hk).2)
        fun k hk => hEs' k (hDt' k hk).1
      have h1 := abs_le.1 h1
      have h2 := abs_le.1 h2
      rw [abs_le]; constructor <;> linarith)
  -- the double sums
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = η * Real.exp (-R) * (η * Real.exp (-(h - R))) * leadCount J C := ⟨_, rfl⟩
  have hlead := sum_lead_pairs (η := η) (h := h) (R := R) C J
  rw [← hQ] at hlead
  have hhigh := sum_high_pairs hη hε hS C (fun k hk => ht k (hCl k hk)) (J := J)
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = ∑ k ∈ C, ∑ m ∈ C,
    (if J + 1 ≤ typ m + typ k then wt η h R m * wt η h R k else 0) := ⟨_, rfl⟩
  rw [← hQ₁] at hhigh
  obtain ⟨hP, hT⟩ := swap_pairs (l := l) (l' := l') hη0 C hf (fun m hm k hk =>
    hsw m (hCl m hm) k (hCl k hk) (hCl' m hm) (hCl' k hk)) hlead hQ₁
  -- the visits of only one run
  have top := sum_top hη hε hS (l.toFinset \ C) (J := J) (fun k hk => (hDt k hk).2)
    (fun k => term η h R k (E k)) fun k hk => hom (ht k (hDt k hk).1) (hEs k (hDt k hk).1)
  have top' := sum_top hη hε hS (l'.toFinset \ C) (J := J) (fun k hk => (hDt' k hk).2)
    (fun k => term η h R k (E' k)) fun k hk => hom (ht' k (hDt' k hk).1) (hEs' k (hDt' k hk).1)
  have hind : ∀ k : ℤ, ((if k ∈ l.toFinset \ C then 1 else 0) - (if k ∈ l'.toFinset \ C then 1 else 0) : ℝ) =
      ind l k - ind l' k := by
    intro k
    simp only [hC, Finset.mem_sdiff, Finset.mem_inter, List.mem_toFinset, ind]
    by_cases h1 : k ∈ l <;> by_cases h2 : k ∈ l' <;> simp [h1, h2]
  rw [hE2, hE2', ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub', ← hind, ← hind]
  have hsplit : ∑ k ∈ C, sgn k * (term η h R k (E k) - term η h R k (E' k)) =
      ∑ k ∈ C, sgn k * term η h R k (E k) - ∑ k ∈ C, sgn k * term η h R k (E' k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit] at key
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hA0 : 0 < η * Real.exp (-R) * (η * Real.exp (-(h - R))) := by positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQ2 : Q ≤ 4 / 3 * ((J : ℝ) - 1) := by
    rw [hQ]
    calc _ ≤ 2 / 3 * (2 * ((J : ℝ) - 1)) :=
          mul_le_mul hAB (leadCount_le J hJ C fun k hk => ht k (hCl k hk)) (by positivity) (by norm_num)
      _ = _ := by ring
  have hpw : Real.exp (-h) ^ (J + 1) = Real.exp (-h) ^ J * Real.exp (-h) := pow_succ _ _
  rw [hpw] at hhigh top top' ⊢
  refine compare_sum h0 hε (by positivity) hJ1 (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (hwpos m).le) (hwpos k).le) key hP hT hQ2 hhigh top top' ?_
  rw [hQ]; ring

end

end LogisticCycles
