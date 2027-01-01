/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.First
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Swaps

/-!
# The order of the visits

Section 11 in floor functions. The index `k` occurs at the time `k r mod N`. Both the passage of an index and the
order of two indices are inequalities between the integer parts of multiples of `r / N`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

variable {a N r : ℕ}

/-- The integer part of `k r / N`. -/
def flr (N r : ℕ) (k : ℤ) : ℤ := k * r / N

theorem flr_zero (N r : ℕ) : flr N r 0 = 0 := by simp [flr]

theorem flr_spec (hN : 0 < N) (k : ℤ) : N * flr N r k ≤ k * r ∧ k * r < N * flr N r k + N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_add_mul_ediv (k * r) N
  have h2 := Int.emod_nonneg (k * r) hN'.ne'
  have h3 := Int.emod_lt_of_pos (k * r) hN'
  unfold flr
  constructor <;> linarith

theorem flr_eq_of (hN : 0 < N) {k g : ℤ} (h1 : N * g ≤ k * r) (h2 : k * r < N * g + N) : flr N r k = g := by
  obtain ⟨h3, h4⟩ := flr_spec (r := r) hN k
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h5 : N * flr N r k < N * (g + 1) := by linarith
  have h6 : N * g < N * (flr N r k + 1) := by linarith
  have h7 := lt_of_mul_lt_mul_left h5 hN'.le
  have h8 := lt_of_mul_lt_mul_left h6 hN'.le
  omega

/-- The integer part grows by at most one more than the sum of the parts. -/
theorem flr_add (hN : 0 < N) (k l : ℤ) :
    flr N r k + flr N r l ≤ flr N r (k + l) ∧ flr N r (k + l) ≤ flr N r k + flr N r l + 1 := by
  obtain ⟨h1, h2⟩ := flr_spec (r := r) hN k
  obtain ⟨h3, h4⟩ := flr_spec (r := r) hN l
  obtain ⟨h5, h6⟩ := flr_spec (r := r) hN (k + l)
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  rw [add_mul] at h5 h6
  have h7 : N * (flr N r k + flr N r l) < N * (flr N r (k + l) + 1) := by linarith
  have h8 : N * flr N r (k + l) < N * (flr N r k + flr N r l + 2) := by linarith
  have h9 := lt_of_mul_lt_mul_left h7 hN'.le
  have h10 := lt_of_mul_lt_mul_left h8 hN'.le
  omega

/-- For `0 < k < N`, `k r / N` is not an integer. -/
theorem Ctx.not_dvd (X : Ctx a N r) {k : ℤ} (h0 : 0 < k) (hk : k < N) : ¬ (N : ℤ) ∣ k * r := by
  intro h
  have h1 : (N : ℤ) ∣ k := by
    have h2 : (N : ℤ) ∣ a * (k * r) - k * (a * r - 1) :=
      dvd_sub (Dvd.dvd.mul_left h _) (Dvd.dvd.mul_left X.dvd _)
    have h3 : (a : ℤ) * (k * r) - k * (a * r - 1) = k := by ring
    rwa [h3] at h2
  have := Int.le_of_dvd h0 h1
  omega

theorem Ctx.flr_strict (X : Ctx a N r) {k : ℤ} (h0 : 0 < k) (hk : k < N) : N * flr N r k < k * r := by
  have hN : 0 < N := by have := X.three; omega
  refine lt_of_le_of_ne (flr_spec hN k).1 fun h => X.not_dvd h0 hk ⟨_, h.symm⟩

/-- The integer part of the opposite multiple. -/
theorem Ctx.flr_neg (X : Ctx a N r) {k : ℤ} (h0 : 0 < k) (hk : k < N) : flr N r (-k) = -1 - flr N r k := by
  have hN : 0 < N := by have := X.three; omega
  have h1 := X.flr_strict h0 hk
  have h2 := (flr_spec (r := r) hN k).2
  refine flr_eq_of hN ?_ ?_ <;> nlinarith

/-- The integer part for the complementary inverse. -/
theorem Ctx.flr_compl (X : Ctx a N r) {k : ℤ} (h0 : 0 < k) (hk : k < N) :
    flr N (N - r) k = k - 1 - flr N r k := by
  have hN : 0 < N := by have := X.three; omega
  have h1 := X.flr_strict h0 hk
  have h2 := (flr_spec (r := r) hN k).2
  have h3 : ((N - r : ℕ) : ℤ) = N - r := by have := X.lt; push_cast [Nat.cast_sub this.le]; ring
  refine flr_eq_of hN ?_ ?_ <;> rw [h3] <;> nlinarith

/-- Section 11: the index `k` occurs at the time `k r mod N`. -/
theorem Ctx.idx_time (X : Ctx a N r) {k : ℤ} (h1 : (a : ℤ) - N ≤ k) (h2 : k ≤ a - 1) {i : ℕ} (hi : i < N) :
    idx a N i = k ↔ (i : ℤ) = k * r - N * flr N r k := by
  have hN : 0 < N := by have := X.three; omega
  obtain ⟨-, ha, haN, -⟩ := X.red
  rw [idx_eq_iff ha haN i h1 h2]
  obtain ⟨h3, h4⟩ := flr_spec (r := r) hN k
  have hi' : (i : ℤ) < N := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
  constructor
  · intro h
    have h5 : (N : ℤ) ∣ i - (k * r - N * flr N r k) := by
      have h6 : (i : ℤ) - (k * r - N * flr N r k) = r * (i * a - k) - i * (a * r - 1) + N * flr N r k := by ring
      rw [h6]
      exact dvd_add (dvd_sub (Dvd.dvd.mul_left h _) (Dvd.dvd.mul_left X.dvd _)) (dvd_mul_right _ _)
    have h7 := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · intro h
    have h6 : (i : ℤ) * a - k = k * (a * r - 1) - N * (flr N r k * a) := by rw [h]; ring
    rw [h6]
    exact dvd_sub (Dvd.dvd.mul_left X.dvd _) (dvd_mul_right _ _)

/-- The list of the visits of the first passage. -/
def visits (a N r : ℕ) : List ℤ := idxList a N (N - r - 1)

/-- Which indices are visited in the first passage. -/
theorem Ctx.mem_visits (X : Ctx a N r) {k : ℤ} (h0 : k ≠ 0) :
    k ∈ visits a N r ↔ (a : ℤ) - N ≤ k ∧ k ≤ a - 1 ∧ flr N r (k + 1) ≤ flr N r k := by
  have hN : 0 < N := by have := X.three; omega
  obtain ⟨-, ha, haN, -⟩ := X.red
  have hr := X.lt
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have key : flr N r (k + 1) ≤ flr N r k ↔ k * r - N * flr N r k < N - r := by
    obtain ⟨h3, h4⟩ := flr_spec (r := r) hN (k + 1)
    rw [add_mul, one_mul] at h3 h4
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hN'.le
      linarith
    · intro h
      have h5 : N * flr N r (k + 1) < N * (flr N r k + 1) := by linarith
      have := lt_of_mul_lt_mul_left h5 hN'.le
      omega
  unfold visits
  rw [mem_idxList, key]
  constructor
  · rintro ⟨j, hj, hj', hjk⟩
    obtain ⟨h1, h2⟩ := idx_mem ha haN j
    rw [hjk] at h1 h2
    have h5 := (X.idx_time h1 h2 (by omega)).1 hjk
    refine ⟨h1, h2, ?_⟩
    rw [← h5]; omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨j, hj, hjk⟩ := exists_time X.red h1 h2
    have h5 := (X.idx_time h1 h2 hj).1 hjk
    rw [← h5] at h3
    refine ⟨j, Nat.pos_of_ne_zero ?_, by omega, hjk⟩
    rintro rfl
    rw [idx_zero] at hjk
    exact h0 hjk.symm

theorem Ctx.visits_nodup (X : Ctx a N r) : (visits a N r).Nodup :=
  idxList_nodup X.red (by have := X.lt; have := X.pos; omega)

theorem Ctx.visits_typ (X : Ctx a N r) : ∀ k ∈ visits a N r, 1 ≤ typ k :=
  X.first.typ_pos (by have := X.lt; omega)

/-- The order of two visits. -/
theorem Ctx.before_iff (X : Ctx a N r) {m k : ℤ} (hm : m ∈ visits a N r) (hk : k ∈ visits a N r) :
    Before (visits a N r) m k ↔ flr N r (m - k) < flr N r m - flr N r k := by
  have hN : 0 < N := by have := X.three; omega
  obtain ⟨-, ha, haN, -⟩ := X.red
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hr := X.lt
  have hpos : ∀ k ∈ visits a N r, ((visits a N r).idxOf k : ℤ) + 1 = k * r - N * flr N r k := by
    intro k hk
    obtain ⟨j, hj, hj', hjk⟩ := mem_idxList.1 hk
    obtain ⟨h1, h2⟩ := idx_mem ha haN j
    rw [hjk] at h1 h2
    rw [← (X.idx_time h1 h2 (by omega)).1 hjk]
    have hlen : (visits a N r).length = N - r - 1 := by unfold visits idxList; simp
    have hj1 : j - 1 < (visits a N r).length := by omega
    have hget : (visits a N r)[j - 1] = k := by
      have h6 : (visits a N r)[j - 1] = idx a N (j - 1 + 1) := by simp [visits, idxList]
      rw [h6, Nat.sub_add_cancel hj, hjk]
    have h5 : (visits a N r).idxOf k = j - 1 := by
      rw [← hget]; exact X.visits_nodup.idxOf_getElem _ hj1
    rw [h5]; omega
  have h1 := hpos m hm
  have h2 := hpos k hk
  obtain ⟨h3, h4⟩ := flr_spec (r := r) hN (m - k)
  rw [sub_mul] at h3 h4
  unfold Before
  constructor
  · intro h
    have h5 : N * flr N r (m - k) < N * (flr N r m - flr N r k) := by
      have : ((visits a N r).idxOf m : ℤ) < (visits a N r).idxOf k := by exact_mod_cast h
      linarith
    exact lt_of_mul_lt_mul_left h5 hN'.le
  · intro h
    have h5 := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) hN'.le
    have : ((visits a N r).idxOf m : ℤ) < (visits a N r).idxOf k := by linarith
    exact_mod_cast this

/-! ## Two labels -/

/-- Section 11: the integer parts for the two inverses agree up to `J`, and at `J + 1` they differ by `f`. -/
structure Jump (N r r' J : ℕ) (f : ℤ) : Prop where
  /-- agreement up to `J` -/
  eq : ∀ i : ℤ, 0 < i → i ≤ J → flr N r' i = flr N r i
  /-- the difference at `J + 1` -/
  next : flr N r' (J + 1) = flr N r (J + 1) + f
  /-- the difference is at most one -/
  small : |f| ≤ 1

variable {a' r' J : ℕ} {f : ℤ}

theorem Jump.eq_all (X : Ctx a N r) (X' : Ctx a' N r') (hj : Jump N r r' J f) (hJ : J + 1 < N) {i : ℤ}
    (h1 : -(J : ℤ) ≤ i) (h2 : i ≤ J) : flr N r' i = flr N r i := by
  rcases lt_trichotomy i 0 with h | h | h
  · have h3 : i = -(-i) := by ring
    rw [h3, X.flr_neg (by omega) (by omega), X'.flr_neg (by omega) (by omega), hj.eq _ (by omega) (by omega)]
  · rw [h, flr_zero, flr_zero]
  · exact hj.eq i h h2

theorem typ_nonneg {k : ℤ} (hk : 0 ≤ k) : (typ k : ℤ) = k := by
  unfold typ; rw [ite_eq_left hk]; exact Int.toNat_of_nonneg hk

theorem typ_neg {k : ℤ} (hk : k < 0) : (typ k : ℤ) = -1 - k := by
  unfold typ; rw [ite_eq_right (not_le.2 hk)]; exact Int.toNat_of_nonneg (by omega)

/-- The pairs with opposite signs and the sum `J` of the types. -/
def Lead (J : ℕ) (m k : ℤ) : Prop := typ m + typ k = J ∧ (0 ≤ m ↔ k < 0)

instance (J : ℕ) (m k : ℤ) : Decidable (Lead J m k) := inferInstanceAs (Decidable (_ ∧ _))

/-- Section 11, "Changes within a passage": the pairs of low types whose order differs. -/
theorem swap_low (X : Ctx a N r) (X' : Ctx a' N r') (hj : Jump N r r' J f) (hJ : J + 1 < N) {m k : ℤ}
    (hm : m ∈ visits a N r) (hk : k ∈ visits a N r) (hm' : m ∈ visits a' N r') (hk' : k ∈ visits a' N r')
    (hs : typ m + typ k ≤ J) :
    swap (Before (visits a N r)) (Before (visits a' N r')) m k * sgn m = if Lead J m k then (f : ℝ) else 0 := by
  have hN : 0 < N := by omega
  have h1 := X.visits_typ m hm
  have h2 := X.visits_typ k hk
  have b1 := X.before_iff hm hk
  have b2 := X'.before_iff hm' hk'
  have hsZ : (typ m : ℤ) + typ k ≤ J := by exact_mod_cast hs
  have h1Z : (1 : ℤ) ≤ typ m := by exact_mod_cast h1
  have h2Z : (1 : ℤ) ≤ typ k := by exact_mod_cast h2
  have hadd := flr_add (r := r) hN (m - k) k
  have hadd' := flr_add (r := r') hN (m - k) k
  rw [sub_add_cancel] at hadd hadd'
  have hf := abs_le.1 hj.small
  -- when the difference is at most `J` nothing changes
  have hsame : -(J : ℤ) ≤ m - k → m - k ≤ J → -(J : ℤ) ≤ m → m ≤ J → -(J : ℤ) ≤ k → k ≤ J →
      swap (Before (visits a N r)) (Before (visits a' N r')) m k = 0 := by
    intro c1 c2 c3 c4 c5 c6
    have : Before (visits a N r) m k ↔ Before (visits a' N r') m k := by
      rw [b1, b2, hj.eq_all X X' hJ c1 c2, hj.eq_all X X' hJ c3 c4, hj.eq_all X X' hJ c5 c6]
    unfold swap
    simp only [this, sub_self]
  rcases le_or_gt 0 m with hm0 | hm0 <;> rcases le_or_gt 0 k with hk0 | hk0
  · rw [typ_nonneg hm0] at hsZ h1Z; rw [typ_nonneg hk0] at hsZ h2Z
    have hL : ¬ Lead J m k := fun h => by have := h.2.1 hm0; omega
    rw [hsame (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zero_mul, ite_eq_right hL]
  · have e1 := typ_nonneg hm0
    have e2 := typ_neg hk0
    have hsg : sgn m = 1 := by unfold sgn; rw [ite_eq_left hm0]
    by_cases hL : typ m + typ k = J
    · have hL' : Lead J m k := ⟨hL, by simp [hm0, hk0]⟩
      have hLZ : (typ m : ℤ) + typ k = J := by exact_mod_cast hL
      have hmk : m - k = J + 1 := by omega
      rw [hmk] at b1 b2 hadd hadd'
      rw [hj.next] at b2 hadd'
      rw [hj.eq_all X X' hJ (i := m) (by omega) (by omega), hj.eq_all X X' hJ (i := k) (by omega) (by omega)] at b2 hadd'
      rw [ite_eq_left hL', hsg, mul_one]
      unfold swap
      have : f = -1 ∨ f = 0 ∨ f = 1 := by omega
      rcases this with rfl | rfl | rfl
      · have c1 : ¬ Before (visits a N r) m k := by rw [b1]; omega
        have c2 : Before (visits a' N r') m k := by rw [b2]; omega
        simp [c1, c2]
      · have c1 : Before (visits a N r) m k ↔ Before (visits a' N r') m k := by rw [b1, b2]; simp
        simp [c1]
      · have c1 : Before (visits a N r) m k := by rw [b1]; omega
        have c2 : ¬ Before (visits a' N r') m k := by rw [b2]; omega
        simp [c1, c2]
    · have hL' : ¬ Lead J m k := fun h => hL h.1
      have : (typ m : ℤ) + typ k < J := by exact_mod_cast lt_of_le_of_ne hs hL
      rw [hsame (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zero_mul, ite_eq_right hL']
  · have e1 := typ_neg hm0
    have e2 := typ_nonneg hk0
    have hsg : sgn m = -1 := by unfold sgn; rw [ite_eq_right (not_le.2 hm0)]
    by_cases hL : typ m + typ k = J
    · have hL' : Lead J m k := ⟨hL, by simp [not_le.2 hm0, not_lt.2 hk0]⟩
      have hLZ : (typ m : ℤ) + typ k = J := by exact_mod_cast hL
      have hmk : m - k = -(J + 1) := by omega
      rw [hmk] at b1 b2 hadd hadd'
      rw [X'.flr_neg (by omega) (by omega), hj.next] at b2 hadd'
      rw [X.flr_neg (by omega) (by omega)] at b1 hadd
      rw [hj.eq_all X X' hJ (i := m) (by omega) (by omega), hj.eq_all X X' hJ (i := k) (by omega) (by omega)] at b2 hadd'
      rw [ite_eq_left hL', hsg]
      unfold swap
      have : f = -1 ∨ f = 0 ∨ f = 1 := by omega
      rcases this with rfl | rfl | rfl
      · have c1 : Before (visits a N r) m k := by rw [b1]; omega
        have c2 : ¬ Before (visits a' N r') m k := by rw [b2]; omega
        simp [c1, c2]
      · have c1 : Before (visits a N r) m k ↔ Before (visits a' N r') m k := by rw [b1, b2]; simp
        simp [c1]
      · have c1 : ¬ Before (visits a N r) m k := by rw [b1]; omega
        have c2 : Before (visits a' N r') m k := by rw [b2]; omega
        simp [c1, c2]
    · have hL' : ¬ Lead J m k := fun h => hL h.1
      have : (typ m : ℤ) + typ k < J := by exact_mod_cast lt_of_le_of_ne hs hL
      rw [hsame (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zero_mul, ite_eq_right hL']
  · rw [typ_neg hm0] at hsZ h1Z; rw [typ_neg hk0] at hsZ h2Z
    have hL : ¬ Lead J m k := fun h => by have := h.2.2 hk0; omega
    rw [hsame (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zero_mul, ite_eq_right hL]

/-- Section 11: below the type `J` both labels have the same visits in the passage. -/
theorem mem_visits_low (X : Ctx a N r) (X' : Ctx a' N r') (hj : Jump N r r' J f) (hJ : J + 1 < N)
    (h1 : J ≤ a) (h2 : J ≤ N - a) (h1' : J ≤ a') (h2' : J ≤ N - a') {k : ℤ} (hk : 1 ≤ typ k) (hkJ : typ k < J) :
    k ∈ visits a N r ↔ k ∈ visits a' N r' := by
  have ha := X.red.2.2.1
  have ha' := X'.red.2.2.1
  have hkZ : (1 : ℤ) ≤ typ k := by exact_mod_cast hk
  have hkJZ : (typ k : ℤ) < J := by exact_mod_cast hkJ
  have h0 : k ≠ 0 := by rintro rfl; rw [typ_nonneg le_rfl] at hkZ; omega
  have hr : -(J : ℤ) ≤ k ∧ k + 1 ≤ J := by
    rcases le_or_gt 0 k with h | h
    · rw [typ_nonneg h] at hkJZ; omega
    · rw [typ_neg h] at hkJZ; omega
  rw [X.mem_visits h0, X'.mem_visits h0, hj.eq_all X X' hJ (by omega) (by omega),
    hj.eq_all X X' hJ (i := k) (by omega) (by omega)]
  constructor <;> rintro ⟨-, -, h⟩ <;> refine ⟨by omega, by omega, h⟩

/-- Section 11, "Missing indices": the visits of the type `J`, over both passages. The second passage is the
first passage of the complementary label. -/
theorem Ctx.count_top (X : Ctx a N r) (h1 : J ≤ a) (h2 : J ≤ N - a) (hJ0 : 1 ≤ J) (hJ : J + 1 < N)
    (hJ2 : 2 * J < N) :
    ((if (J : ℤ) ∈ visits a N r then 1 else 0) + (if (J : ℤ) ∈ visits (N - a) N (N - r) then 1 else 0) : ℝ) =
        1 - (if J = low a N then 1 else 0) ∧
      ((if (-1 - J : ℤ) ∈ visits a N r then 1 else 0) +
        (if (-1 - J : ℤ) ∈ visits (N - a) N (N - r) then 1 else 0) : ℝ) = 1 := by
  have hN : 0 < N := by omega
  have ha := X.red.2.2.1
  have hr := X.lt
  have hr0 := X.pos
  have Y := X.compl
  have hsub : ((N - a : ℕ) : ℤ) = N - a := by omega
  have hc1 : (J : ℤ) ∈ visits a N r ↔ J + 1 ≤ a ∧ flr N r (J + 1) ≤ flr N r J := by
    rw [X.mem_visits (by omega)]; constructor
    · rintro ⟨-, h, h'⟩; exact ⟨by omega, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨by omega, by omega, h'⟩
  have hc2 : (J : ℤ) ∈ visits (N - a) N (N - r) ↔ J + 1 ≤ N - a ∧ flr N r J + 1 ≤ flr N r (J + 1) := by
    rw [Y.mem_visits (by omega), X.flr_compl (by omega) (by omega), X.flr_compl (by omega) (by omega)]; constructor
    · rintro ⟨-, h, h'⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h, h'⟩; exact ⟨by omega, by omega, by omega⟩
  have e1 : (-1 - J : ℤ) = -(J + 1) := by ring
  have e2 : (-1 - J + 1 : ℤ) = -J := by ring
  have hc3 : (-1 - J : ℤ) ∈ visits a N r ↔ J + 1 ≤ N - a ∧ flr N r (J + 1) ≤ flr N r J := by
    rw [X.mem_visits (by omega), e2, e1, X.flr_neg (by omega) (by omega), X.flr_neg (by omega) (by omega)]
    constructor
    · rintro ⟨h, -, h'⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h, h'⟩; exact ⟨by omega, by omega, by omega⟩
  have hc4 : (-1 - J : ℤ) ∈ visits (N - a) N (N - r) ↔ J + 1 ≤ a ∧ flr N r J + 1 ≤ flr N r (J + 1) := by
    rw [Y.mem_visits (by omega), e2, e1, Y.flr_neg (by omega) (by omega), Y.flr_neg (by omega) (by omega),
      X.flr_compl (by omega) (by omega), X.flr_compl (by omega) (by omega)]
    constructor
    · rintro ⟨h, -, h'⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h, h'⟩; exact ⟨by omega, by omega, by omega⟩
  -- the time of a missing index
  obtain ⟨c, hc⟩ := X.dvd
  have hm1 : J = a → flr N r (J + 1) ≤ flr N r J := by
    intro h
    have k1 : flr N r J = c := by
      refine flr_eq_of hN ?_ ?_ <;> rw [h] <;> linarith
    have k2 : flr N r (J + 1) = c := by
      refine flr_eq_of hN ?_ ?_ <;> rw [h, add_mul, one_mul]
      · linarith
      · have : (r : ℤ) + 1 < N := by
          by_contra hh
          have hrr : (r : ℤ) = N - 1 := by omega
          -- then `J` would be `N - 1`
          have h3 : (N : ℤ) ∣ a + 1 := by
            have : (a : ℤ) + 1 = N * a - (a * r - 1) := by rw [hrr]; ring
            rw [this]; exact dvd_sub (dvd_mul_right _ _) X.dvd
          have := Int.le_of_dvd (by omega) h3
          omega
        linarith
    omega
  have hm2 : J = N - a → flr N r J + 1 ≤ flr N r (J + 1) := by
    intro h
    have h' : (J : ℤ) = N - a := by omega
    have k1 : flr N r J = r - c - 1 := by
      refine flr_eq_of hN ?_ ?_ <;> rw [h'] <;> nlinarith
    have k2 : flr N r (J + 1) = r - c := by
      refine flr_eq_of hN ?_ ?_ <;> rw [h'] <;> nlinarith
    omega
  have hlow : J = low a N ↔ J = a ∨ J = N - a := by unfold low; omega
  simp only [hc1, hc2, hc3, hc4, hlow]
  rcases le_or_gt (flr N r (J + 1)) (flr N r J) with hf | hf
  · have hf' : ¬ flr N r J + 1 ≤ flr N r (J + 1) := by omega
    have hne : J ≠ N - a := fun h => hf' (hm2 h)
    have h3 : J + 1 ≤ N - a := by omega
    simp only [hf, hf', h3, hne, and_true, and_false, ite_false, add_zero, or_false, ite_true]
    by_cases h4 : J = a
    · have : ¬ J + 1 ≤ a := by omega
      simp [h4]
    · have : J + 1 ≤ a := by omega
      simp [h4, this]
  · have hf' : flr N r J + 1 ≤ flr N r (J + 1) := by omega
    have hf'' : ¬ flr N r (J + 1) ≤ flr N r J := by omega
    have hne : J ≠ a := fun h => hf'' (hm1 h)
    have h3 : J + 1 ≤ a := by omega
    simp only [hf', hf'', h3, hne, and_true, and_false, ite_false, zero_add, false_or, ite_true]
    by_cases h4 : J = N - a
    · have : ¬ J + 1 ≤ N - a := by omega
      simp [← h4]
    · have : J + 1 ≤ N - a := by omega
      simp [h4, this]

end LogisticCycles
