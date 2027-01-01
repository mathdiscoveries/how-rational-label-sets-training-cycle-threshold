/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Compare

/-!
# The simplest fraction and the leading pairs

Section 11: the simplest fraction `p / M` between two inverses is the only place where the integer parts of the
low multiples change, and it gives the numbers of leading pairs in the two passages.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

variable {a a' N r r' p M J : ℕ} {f : ℤ}

/-- Between the two inverses the integer parts agree below the simplest denominator. -/
theorem flr_eq_of_lt (X' : Ctx a' N r') (hrr : r < r') (hs : Simplest r r' N p M) {i : ℤ} (h0 : 0 < i) (hi : i < M)
    (hiN : i < N) : flr N r' i = flr N r i := by
  have hN : 0 < N := by omega
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := flr_spec (r := r) hN i
  obtain ⟨h3, h4⟩ := flr_spec (r := r') hN i
  have h5 := X'.flr_strict h0 hiN
  have hrr' : i * r < i * r' := by
    have : (r : ℤ) < r' := by exact_mod_cast hrr
    exact mul_lt_mul_of_pos_left this h0
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have hlt := not_le.1 hlt
    have h6 : N * (flr N r i + 1) ≤ N * flr N r' i := mul_le_mul_of_nonneg_left (by omega) hN'.le
    have hr0 : 0 ≤ i * r := by positivity
    have hg : 0 ≤ flr N r i := Int.ediv_nonneg hr0 hN'.le
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ flr N r' i)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h0.le
    have := hs.2.2.2.2 c j (by omega) (by
      have : (r : ℤ) * j < c * N := by rw [← hj, ← hc]; linarith
      exact_mod_cast this) (by
      have : (c : ℤ) * N < r' * j := by rw [← hj, ← hc]; linarith
      exact_mod_cast this)
    omega
  · have : N * flr N r i < N * (flr N r' i + 1) := by linarith
    have := lt_of_mul_lt_mul_left this hN'.le
    omega

/-- Two fractions with the smallest denominator cannot both lie between the inverses. -/
theorem no_two_simplest (X' : Ctx a' N r') (hs : Simplest r r' N p M) (hM : 2 ≤ M) {c : ℕ} (h1 : r * M < c * N)
    (h2 : (c + 1) * N < r' * M) : False := by
  have hr' := X'.lt
  have e : r' * (M - 1) + r' = r' * M := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    simp [mul_add]
  have h3 := hs.2.2.2.2 c (M - 1) (by omega) (by
    have : r * (M - 1) ≤ r * M := Nat.mul_le_mul_left r (by omega)
    omega) (by nlinarith)
  omega

/-- The integer parts at the simplest denominator. -/
theorem flr_simplest (X' : Ctx a' N r') (hs : Simplest r r' N p M) (hM : 2 ≤ M) (hp : 0 < p) :
    flr N r M = p - 1 ∧ flr N r' M = p := by
  have hN : 0 < N := by have := X'.three; omega
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨-, -, h1, h2, -⟩ := id hs
  have h1Z : (r : ℤ) * M < p * N := by exact_mod_cast h1
  have h2Z : (p : ℤ) * N < r' * M := by exact_mod_cast h2
  refine ⟨flr_eq_of hN ?_ ?_, flr_eq_of hN ?_ ?_⟩
  · by_contra hlt
    refine no_two_simplest X' hs hM (c := p - 1) ?_ ?_
    · have : (r : ℤ) * M < ((p - 1 : ℕ) : ℤ) * N := by rw [Nat.cast_sub hp]; push_cast; linarith
      exact_mod_cast this
    · rw [Nat.sub_add_cancel hp]; exact h2
  · linarith
  · linarith
  · by_contra hlt
    have h3 : ((p : ℤ) + 1) * N ≤ r' * M := by linarith
    rcases eq_or_lt_of_le h3 with h4 | h4
    · -- the upper inverse itself would be a fraction with the denominator `M`
      have h5 : N ∣ r' * M := ⟨p + 1, by
        have : r' * M = (p + 1) * N := by exact_mod_cast h4.symm
        rw [this]; ring⟩
      have h6 : N ∣ M := by
        have h7 : (N : ℤ) ∣ a' * (r' * M) - M * (a' * r' - 1) :=
          dvd_sub (Dvd.dvd.mul_left (by exact_mod_cast h5) _) (Dvd.dvd.mul_left X'.dvd _)
        have h8 : (a' : ℤ) * (r' * M) - M * (a' * r' - 1) = M := by ring
        rw [h8] at h7; exact_mod_cast h7
      obtain ⟨c, hc⟩ := h6
      -- then a fraction with a smaller denominator lies in the interval
      have hr' := X'.lt
      have e : r' * (M - 1) + r' = r' * M := by
        obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
        simp [mul_add]
      have h9 : r' * M = (p + 1) * N := by exact_mod_cast h4.symm
      have h10 := hs.2.2.2.2 p (M - 1) (by omega) (by
        have : r * (M - 1) ≤ r * M := Nat.mul_le_mul_left r (by omega)
        omega) (by nlinarith)
      omega
    · exact no_two_simplest X' hs hM h1 (by exact_mod_cast h4)

/-- Section 11, "Changes of passage": the jump of the integer parts for a pair. -/
theorem jump_of_simplest (X' : Ctx a' N r') (hrr : r < r') (hs : Simplest r r' N p M) (hM : 2 ≤ M)
    (hp : 0 < p) (hJM : J + 1 ≤ M) (hJN : J + 1 < N) : Jump N r r' J (if J + 1 = M then 1 else 0) := by
  refine ⟨fun i h0 hi => flr_eq_of_lt X' hrr hs h0 (by omega) (by omega), ?_, by split_ifs <;> norm_num⟩
  by_cases h : J + 1 = M
  · obtain ⟨h1, h2⟩ := flr_simplest X' hs hM hp
    have e : (J : ℤ) + 1 = M := by exact_mod_cast h
    rw [ite_eq_left h, e, h1, h2]; ring
  · rw [ite_eq_right h, flr_eq_of_lt X' hrr hs (by omega) (by omega) (by omega), add_zero]

/-- The jump for the complementary labels. -/
theorem Jump.compl (X : Ctx a N r) (X' : Ctx a' N r') (hj : Jump N r r' J f) (hJN : J + 1 < N) :
    Jump N (N - r) (N - r') J (-f) := by
  refine ⟨fun i h0 hi => ?_, ?_, by rw [abs_neg]; exact hj.small⟩
  · rw [X.flr_compl h0 (by omega), X'.flr_compl h0 (by omega), hj.eq i h0 hi]
  · rw [X.flr_compl (by omega) (by omega), X'.flr_compl (by omega) (by omega), hj.next]; ring

/-- The leading pairs of one passage, counted by the steps of the integer part. -/
theorem leadCount_visits (X : Ctx a N r) (X' : Ctx a' N r') (hj : Jump N r r' J f) (hJ : J + 1 < N)
    (h1 : J ≤ a) (h2 : J ≤ N - a) (h1' : J ≤ a') (h2' : J ≤ N - a') {c : ℤ}
    (hsym : ∀ i : ℤ, 0 < i → i ≤ J → flr N r i + flr N r (J + 1 - i) = c) :
    leadCount J ((visits a N r).toFinset ∩ (visits a' N r').toFinset) =
      2 * ((Finset.Ico 1 J).filter fun j : ℕ => flr N r (j + 1) ≤ flr N r j).card := by
  have ha := X.red.2.2.1
  rw [leadCount_eq _ _ fun k hk => X.visits_typ k (List.mem_toFinset.1 (Finset.mem_inter.1 hk).1)]
  congr 2
  refine Finset.filter_congr fun j hj' => ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj'
  have hmem : ∀ k : ℤ, 1 ≤ typ k → typ k < J →
      (k ∈ (visits a N r).toFinset ∩ (visits a' N r').toFinset ↔ k ∈ visits a N r) := by
    intro k hk hk'
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, ← mem_visits_low X X' hj hJ h1 h2 h1' h2' hk hk',
      and_self]
  have t1 := typ_nonneg (k := (j : ℤ)) (by omega)
  have t2 := typ_neg (k := -1 - ((J : ℤ) - j)) (by omega)
  rw [hmem _ (by omega) (by omega), hmem _ (by omega) (by omega), X.mem_visits (by omega), X.mem_visits (by omega)]
  have e1 : (-1 - ((J : ℤ) - j) + 1) = -(J - j) := by ring
  have e2 : (-1 - ((J : ℤ) - j)) = -(J + 1 - j) := by ring
  rw [e1, e2, X.flr_neg (by omega) (by omega), X.flr_neg (by omega) (by omega)]
  have s1 := hsym j (by omega) (by omega)
  have s2 := hsym (j + 1) (by omega) (by omega)
  rw [show (J : ℤ) + 1 - (j + 1) = J - j by ring] at s2
  constructor
  · rintro ⟨⟨-, -, h⟩, -⟩; exact h
  · intro h; exact ⟨⟨by omega, by omega, h⟩, by omega, by omega, by omega⟩

/-- Section 11: the numbers of leading pairs in the two passages differ by `2 (M - 2 p)`. -/
theorem leadCount_sub (X : Ctx a N r) (X' : Ctx a' N r') (hrr : r < r') (hs : Simplest r r' N p M) (hM : 3 ≤ M)
    (hp : 0 < p) (hJM : J + 1 = M) (hJN : J + 1 < N) (h1 : J ≤ a) (h2 : J ≤ N - a) (h1' : J ≤ a')
    (h2' : J ≤ N - a') :
    (leadCount J ((visits a N r).toFinset ∩ (visits a' N r').toFinset) : ℝ) -
      leadCount J ((visits (N - a) N (N - r)).toFinset ∩ (visits (N - a') N (N - r')).toFinset) =
      2 * ((M : ℝ) - 2 * p) := by
  have hN : 0 < N := by omega
  have ha := X.red.2.2.1
  have ha' := X'.red.2.2.1
  have hj := jump_of_simplest X' hrr hs (by omega) hp hJM.le hJN
  obtain ⟨g1, g2⟩ := flr_simplest X' hs (by omega) hp
  have hMZ : (J : ℤ) + 1 = M := by exact_mod_cast hJM
  have hsym : ∀ i : ℤ, 0 < i → i ≤ J → flr N r i + flr N r (J + 1 - i) = p - 1 := by
    intro i h0 hi
    have e1 := (flr_add (r := r) hN i (J + 1 - i)).1
    have e2 := (flr_add (r := r') hN i (J + 1 - i)).2
    rw [hj.eq i h0 hi, hj.eq (J + 1 - i) (by omega) (by omega)] at e2
    rw [add_sub_cancel, hMZ, g1] at e1
    rw [add_sub_cancel, hMZ, g2] at e2
    rw [hMZ]
    omega
  have hsym' : ∀ i : ℤ, 0 < i → i ≤ J → flr N (N - r) i + flr N (N - r) (J + 1 - i) = J - p := by
    intro i h0 hi
    have := hsym i h0 hi
    rw [X.flr_compl h0 (by omega), X.flr_compl (by omega) (by omega)]; omega
  rw [leadCount_visits X X' hj hJN h1 h2 h1' h2' hsym,
    leadCount_visits X.compl X'.compl (hj.compl X X' hJN) hJN h2 (by omega) h2' (by omega) hsym']
  -- the two filters are complementary
  have hc : ((Finset.Ico 1 J).filter fun j : ℕ => flr N (N - r) (j + 1) ≤ flr N (N - r) j) =
      (Finset.Ico 1 J).filter fun j : ℕ => ¬ flr N r (j + 1) ≤ flr N r j := by
    refine Finset.filter_congr fun j hj' => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj'
    rw [X.flr_compl (by omega) (by omega), X.flr_compl (by omega) (by omega)]; omega
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 J)
    (fun j : ℕ => flr N r (j + 1) ≤ flr N r j)
  -- the steps of the integer part telescope
  have h4 : (((Finset.Ico 1 J).filter fun j : ℕ => ¬ flr N r (j + 1) ≤ flr N r j).card : ℤ) = p - 1 := by
    have h5 : ∑ j ∈ Finset.Ico 1 J, (flr N r ((j + 1 : ℕ) : ℤ) - flr N r (j : ℤ)) =
        flr N r (J : ℤ) - flr N r ((1 : ℕ) : ℤ) :=
      Finset.sum_Ico_sub (fun j : ℕ => flr N r (j : ℤ)) (by omega)
    have h6 : flr N r ((1 : ℕ) : ℤ) = 0 := by
      have := X.lt
      refine flr_eq_of hN ?_ ?_ <;> push_cast <;> omega
    have h7 : flr N r (J : ℤ) = p - 1 := by
      have := hsym J (by omega) le_rfl
      rw [show (J : ℤ) + 1 - J = ((1 : ℕ) : ℤ) by push_cast; ring, h6] at this; omega
    rw [h6, h7, sub_zero] at h5
    rw [← h5, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h8 := flr_add (r := r) hN j 1
    have h6' : flr N r 1 = 0 := by exact_mod_cast h6
    rw [h6'] at h8
    split_ifs with h9 <;> omega
  rw [hc]
  have h5 := Nat.card_Ico 1 J
  have h6 : (((Finset.Ico 1 J).filter fun j : ℕ => flr N r (j + 1) ≤ flr N r j).card : ℤ) = J - p := by omega
  have h4R : (((Finset.Ico 1 J).filter fun j : ℕ => ¬ flr N r (j + 1) ≤ flr N r j).card : ℝ) = p - 1 := by
    exact_mod_cast h4
  have h6R : (((Finset.Ico 1 J).filter fun j : ℕ => flr N r (j + 1) ≤ flr N r j).card : ℝ) = J - p := by
    exact_mod_cast h6
  have hMR : (J : ℝ) + 1 = M := by exact_mod_cast hJM
  push_cast
  rw [h4R, h6R, ← hMR]; ring

/-! ## The data of a pair -/

theorem IsRep.ctx (h : IsRep a N r) (hN : 3 ≤ N) : Ctx a N r :=
  ⟨hN, h.1, h.2.2.1, by have := h.2.2.2; omega, h.2.1⟩

/-- The arithmetic facts of Section 9 about a pair. -/
theorem IsPair.facts {a a' r r' N p M : ℕ} (P : IsPair a a' r r' N p M) :
    Ctx a N r ∧ Ctx a' N r' ∧ 3 ≤ M ∧ 0 < p ∧ 2 * p < M ∧ 1 ≤ cutoff a a' N M ∧ low a N ≠ low a' N ∧
      2 * (cutoff a a' N M + 1) ≤ N ∧ cutoff a a' N M + 1 ≤ M := by
  obtain ⟨h1, h2, h3, h4⟩ := P
  have hN : 3 ≤ N := by have := h1.2.2.1; have := h1.2.2.2; omega
  obtain ⟨h5, h6, h7⟩ := (simplest_fraction a a' r r' N h1 h2 h3).2 p M h4
  obtain ⟨-, a1, a2, -⟩ := h1.1
  obtain ⟨-, a1', a2', -⟩ := h2.1
  have hne : low a N ≠ low a' N := by
    intro h
    have h8 : a' = a ∨ a' = N - a := by unfold low at h; omega
    rcases h8 with rfl | rfl
    · have := isRep_unique h1 h2; omega
    · rcases representative_unique a N hN h1.1 with h9 | h9
      · exact h9.2 ⟨r', h2⟩
      · exact h9.2 ⟨r, h1⟩
  refine ⟨h1.ctx hN, h2.ctx hN, h5, by omega, h7, ?_, hne, ?_, ?_⟩
  · unfold cutoff low; omega
  · unfold cutoff; unfold low at hne ⊢; omega
  · unfold cutoff; omega

end LogisticCycles
