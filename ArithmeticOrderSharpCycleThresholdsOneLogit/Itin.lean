/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Fractions
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Runs

/-!
# The itinerary of the indices

Section 4: the indices along the orbit run once through the integers from `a - N` to `a - 1`. The index `-1` is
reached at the time `s` with `a s ≡ -1` modulo `N`, and in between every index has a type of at least one.
-/

@[expose] public section

namespace LogisticCycles

open Function Set

variable {a N : ℕ}

theorem idx_mem (ha : 1 ≤ a) (haN : a < N) (i : ℕ) : (a : ℤ) - N ≤ idx a N i ∧ idx a N i ≤ a - 1 := by
  induction i with
  | zero => rw [idx_zero]; omega
  | succ i ih => rw [idx_succ, nextIdx]; split_ifs <;> omega

theorem dvd_idx (a N i : ℕ) : (N : ℤ) ∣ i * a - idx a N i := by
  induction i with
  | zero => simp [idx_zero]
  | succ i ih =>
    rw [idx_succ, nextIdx]
    split_ifs
    · have : ((i + 1 : ℕ) : ℤ) * a - (idx a N i + a - N) = (i * a - idx a N i) + N := by push_cast; ring
      rw [this]; exact dvd_add ih (dvd_refl _)
    · have : ((i + 1 : ℕ) : ℤ) * a - (idx a N i + a) = i * a - idx a N i := by push_cast; ring
      rw [this]; exact ih

/-- The range and the residue determine the index. -/
theorem idx_eq_iff (ha : 1 ≤ a) (haN : a < N) (i : ℕ) {k : ℤ} (h1 : (a : ℤ) - N ≤ k) (h2 : k ≤ a - 1) :
    idx a N i = k ↔ (N : ℤ) ∣ i * a - k := by
  constructor
  · rintro rfl; exact dvd_idx a N i
  · intro h
    obtain ⟨h3, h4⟩ := idx_mem ha haN i
    have h5 := dvd_sub h (dvd_idx a N i)
    have h6 : (i : ℤ) * a - k - (i * a - idx a N i) = idx a N i - k := by ring
    rw [h6] at h5
    have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
    omega

theorem idx_injOn (h : Red a N) {i j : ℕ} (hi : i < N) (hj : j < N) (hij : idx a N i = idx a N j) : i = j := by
  obtain ⟨-, ha, haN, hcop⟩ := h
  obtain ⟨h3, h4⟩ := idx_mem ha haN j
  have h1 := (idx_eq_iff ha haN i h3 h4).1 hij
  have h2 := dvd_sub h1 (dvd_idx a N j)
  have h6 : (i : ℤ) * a - idx a N j - (j * a - idx a N j) = (i - j) * a := by ring
  rw [h6] at h2
  have h7 : IsCoprime (N : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
  have h8 := h7.dvd_of_dvd_mul_right h2
  have := Int.eq_zero_of_abs_lt_dvd h8 (by rw [abs_lt]; constructor <;> omega)
  omega

/-- Every index of the range is visited once. -/
theorem exists_time (h : Red a N) {k : ℤ} (h1 : (a : ℤ) - N ≤ k) (h2 : k ≤ a - 1) : ∃ i < N, idx a N i = k := by
  have ⟨_, ha, haN, _⟩ := h
  have hinj : Set.InjOn (idx a N) (Finset.range N : Set ℕ) := fun i hi j hj hij =>
    idx_injOn h (by simpa using hi) (by simpa using hj) hij
  have hsub : (Finset.range N).image (idx a N) ⊆ Finset.Icc ((a : ℤ) - N) (a - 1) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_Icc.2 (idx_mem ha haN i)
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc, Finset.card_range]; omega)
  have hk : k ∈ (Finset.range N).image (idx a N) := by rw [heq]; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 hk
  exact ⟨i, Finset.mem_range.1 hi, hi'⟩

/-- The number of times with a nonnegative index is `a`. -/
theorem card_nonneg_idx (h : Red a N) : ((Finset.range N).filter fun i => 0 ≤ idx a N i).card = a := by
  have ⟨_, ha, haN, _⟩ := h
  have hinj : Set.InjOn (idx a N) ((Finset.range N).filter fun i => 0 ≤ idx a N i : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi hj
    exact idx_injOn h hi.1 hj.1 hij
  rw [← Finset.card_image_of_injOn hinj]
  have : ((Finset.range N).filter fun i => 0 ≤ idx a N i).image (idx a N) = Finset.Icc 0 ((a : ℤ) - 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, ⟨-, h1⟩, rfl⟩; exact ⟨h1, (idx_mem ha haN i).2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, rfl⟩ := exists_time h (by omega) h2
      exact ⟨i, ⟨hi, h1⟩, rfl⟩
  rw [this, Int.card_Icc]; omega

theorem idx_eq_zero_iff (h : Red a N) (i : ℕ) : idx a N i = 0 ↔ N ∣ i := by
  have ⟨_, ha, haN, hcop⟩ := h
  rw [idx_eq_iff ha haN i (by omega) (by omega), sub_zero]
  constructor
  · intro h1
    have h7 : IsCoprime (N : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
    exact_mod_cast h7.dvd_of_dvd_mul_right h1
  · intro h1
    exact Dvd.dvd.mul_right (by exact_mod_cast h1) _

/-- `s` is the time at which the index `-1` is reached. -/
structure IsTurn (a N s : ℕ) : Prop where
  /-- the label is a reduced fraction -/
  red : Red a N
  /-- the time is positive -/
  pos : 0 < s
  /-- the time is less than one period -/
  lt : s < N
  /-- the congruence `a s ≡ -1` -/
  dvd : N ∣ a * s + 1

theorem IsTurn.idx_eq {s : ℕ} (h : IsTurn a N s) : idx a N s = -1 := by
  have ⟨_, ha, haN, _⟩ := h.red
  rw [idx_eq_iff ha haN s (by omega) (by omega)]
  have := h.dvd
  have h2 : (N : ℤ) ∣ ((a * s + 1 : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at h2
  have e : (s : ℤ) * a - -1 = a * s + 1 := by ring
  rw [e]; exact h2

theorem one_le_typ {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ -1) : 1 ≤ typ k := by
  unfold typ; split_ifs <;> omega

theorem idxList_nodup {i : ℕ} (h : Red a N) (hi : i < N) : (idxList a N i).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
  have hx' := List.mem_range.1 hx
  have hy' := List.mem_range.1 hy
  have := idx_injOn h (by omega) (by omega) hxy
  omega

theorem mem_idxList {i : ℕ} {k : ℤ} : k ∈ idxList a N i ↔ ∃ j, 0 < j ∧ j ≤ i ∧ idx a N j = k := by
  unfold idxList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨j, h0, hj, rfl⟩
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h0]⟩

theorem IsTurn.typ_pos {s i : ℕ} (h : IsTurn a N s) (hi : i < s) : ∀ k ∈ idxList a N i, 1 ≤ typ k := by
  intro k hk
  obtain ⟨j, h0, hj, rfl⟩ := mem_idxList.1 hk
  refine one_le_typ (fun h1 => ?_) fun h1 => ?_
  · have h2 := Nat.le_of_dvd h0 ((idx_eq_zero_iff h.red j).1 h1)
    have := h.lt; omega
  · have := idx_injOn h.red (by have := h.lt; omega) h.lt (h1.trans h.idx_eq.symm)
    omega

theorem isTurn_first {r : ℕ} (h : Red a N) (hr : 0 < r) (hrN : r < N) (har : a * r ≡ 1 [MOD N]) :
    IsTurn a N (N - r) := by
  refine ⟨h, by omega, by omega, ?_⟩
  have h1 : (N : ℤ) ∣ ((a * r : ℕ) : ℤ) - (1 : ℕ) := (Nat.modEq_iff_dvd.1 har.symm)
  have h2 : (N : ℤ) ∣ ((a * (N - r) + 1 : ℕ) : ℤ) := by
    have : ((a * (N - r) + 1 : ℕ) : ℤ) = a * N - (((a * r : ℕ) : ℤ) - (1 : ℕ)) := by
      push_cast [Nat.cast_sub hrN.le]; ring
    rw [this]; exact dvd_sub (Dvd.intro_left _ rfl) h1
  exact_mod_cast h2

theorem isTurn_second {r : ℕ} (h : Red a N) (hr : 0 < r) (hrN : r < N) (har : a * r ≡ 1 [MOD N]) :
    IsTurn (N - a) N r := by
  have h1 := isTurn_first (red_compl h) (by omega : 0 < N - r) (by omega) (inverse_compl h.2.2.1 hrN har)
  rwa [Nat.sub_sub_self hrN.le] at h1

end LogisticCycles
