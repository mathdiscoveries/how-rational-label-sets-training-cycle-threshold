/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Inverses, representatives and the simplest fraction

The arithmetic facts behind the definitions `IsRep` and `Simplest`.
-/

@[expose] public section

namespace LogisticCycles

open Function Set

/-- A numerator has exactly one inverse modulo `N` between `1` and `N - 1`. -/
theorem inverse_exists_unique (a N : ℕ) (hred : Red a N) :
    ∃! r : ℕ, 0 < r ∧ r < N ∧ a * r ≡ 1 [MOD N] := by
  obtain ⟨h2, h1, haN, hc⟩ := hred
  obtain ⟨b, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have hb1 : a * (b % N) ≡ 1 [MOD N] := by
    have h3 : a * (b % N) ≡ a * b [MOD N] := (Nat.mod_modEq b N).mul_left a
    refine h3.trans ?_
    unfold Nat.ModEq
    rw [hb.2, Nat.mod_eq_of_lt (by omega)]
  refine ⟨b % N, ⟨?_, Nat.mod_lt _ (by omega), hb1⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos (b % N) with h | h
    · rw [h, mul_zero] at hb1
      have := hb1.symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < N)] at this
      simp at this
    · exact h
  · rintro s ⟨_, hs, hs1⟩
    have h4 : a * s ≡ a * (b % N) [MOD N] := hs1.trans hb1.symm
    have h5 : s ≡ b % N [MOD N] := Nat.ModEq.cancel_left_of_coprime (by rwa [Nat.coprime_comm] at hc) h4
    have h6 := Nat.ModEq.eq_of_lt_of_lt h5 hs (Nat.mod_lt _ (by omega))
    exact h6

theorem red_compl {a N : ℕ} (h : Red a N) : Red (N - a) N := by
  obtain ⟨h2, h1, haN, hc⟩ := h
  exact ⟨h2, by omega, by omega, (Nat.coprime_self_sub_left haN.le).2 hc⟩

theorem inverse_compl {a N r : ℕ} (haN : a < N) (hrN : r < N) (h : a * r ≡ 1 [MOD N]) :
    (N - a) * (N - r) ≡ 1 [MOD N] := by
  rw [← Int.natCast_modEq_iff] at h ⊢
  push_cast [haN.le, hrN.le] at h ⊢
  refine Int.ModEq.trans ?_ h
  rw [Int.modEq_iff_dvd]
  exact ⟨a + r - N, by ring⟩

theorem isRep_unique {a N r s : ℕ} (hr : IsRep a N r) (hs : IsRep a N s) : r = s :=
  (inverse_exists_unique a N hr.1).unique ⟨hr.2.2.1, by have := hr.2.2.2; omega, hr.2.1⟩
    ⟨hs.2.2.1, by have := hs.2.2.2; omega, hs.2.1⟩

theorem isRep_inj {a a' N r : ℕ} (h : IsRep a N r) (h' : IsRep a' N r) : a = a' := by
  have hc : Nat.gcd N r = 1 := by
    rw [Nat.gcd_comm]
    exact Nat.Coprime.symm ((Nat.coprime_comm.1 (Nat.coprime_of_mul_modEq_one a (by
      have := h.2.1; rwa [mul_comm] at this))))
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime hc (h.2.1.trans h'.2.1.symm))
    h.1.2.2.1 h'.1.2.2.1

/-- For `N ≥ 3` exactly one of `a` and `N - a` is a representative. -/
theorem representative_unique (a N : ℕ) (hN : 3 ≤ N) (hred : Red a N) :
    ((∃ r : ℕ, IsRep a N r) ∧ ¬ ∃ r : ℕ, IsRep (N - a) N r) ∨
    ((∃ r : ℕ, IsRep (N - a) N r) ∧ ¬ ∃ r : ℕ, IsRep a N r) := by
  obtain ⟨r, ⟨h0, hrN, har⟩, -⟩ := inverse_exists_unique a N hred
  have haN := hred.2.2.1
  have hc := inverse_compl haN hrN har
  have u1 : ∀ s, IsRep a N s → s = r := fun s hs =>
    (inverse_exists_unique a N hred).unique ⟨hs.2.2.1, by have := hs.2.2.2; omega, hs.2.1⟩ ⟨h0, hrN, har⟩
  have u2 : ∀ s, IsRep (N - a) N s → s = N - r := fun s hs =>
    (inverse_exists_unique (N - a) N (red_compl hred)).unique
      ⟨hs.2.2.1, by have := hs.2.2.2; omega, hs.2.1⟩ ⟨by omega, by omega, hc⟩
  have hne : 2 * r ≠ N := by
    intro h
    have h1 : r ∣ a * r % N := by
      rw [Nat.dvd_mod_iff ⟨2, by omega⟩]
      exact Dvd.intro_left a rfl
    rw [har, Nat.mod_eq_of_lt (by omega)] at h1
    have := Nat.dvd_one.1 h1
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · refine Or.inl ⟨⟨r, hred, har, h0, h⟩, ?_⟩
    rintro ⟨s, hs⟩
    have := u2 s hs
    have := hs.2.2.2
    omega
  · refine Or.inr ⟨⟨N - r, red_compl hred, hc, by omega, by omega⟩, ?_⟩
    rintro ⟨s, hs⟩
    have := u1 s hs
    have := hs.2.2.2
    omega

/-- Two fractions with the same smallest denominator would leave room for one with a smaller denominator. -/
theorem simplest_num_unique {r r' N p p' M : ℕ} (hr' : r' < N) (h : Simplest r r' N p M)
    (h' : Simplest r r' N p' M) : ¬ p < p' := by
  intro hlt
  obtain ⟨hM, -, h1, h2, hmin⟩ := h
  obtain ⟨-, -, h3, h4, -⟩ := h'
  have hpM : p' < M := by
    by_contra hge
    have : M * N ≤ p' * N := Nat.mul_le_mul_right N (not_lt.1 hge)
    have : r' * M < N * M := Nat.mul_lt_mul_of_pos_right hr' hM
    nlinarith
  have hM2 : 1 < M := by omega
  have key := hmin p (M - 1) (by omega) ?_ ?_
  · omega
  · have : r * (M - 1) ≤ r * M := Nat.mul_le_mul_left r (by omega)
    omega
  · -- `p (N) < r' (M - 1)` since `p' ≥ p + 1` and `p' N < r' M`, `r' < N`
    have e : r' * (M - 1) + r' = r' * M := by
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
      simp [mul_add]
    have : (p + 1) * N ≤ p' * N := Nat.mul_le_mul_right N hlt
    nlinarith

/-- Between `θ(a) < θ(a')` there is exactly one reduced fraction `p / M` of smallest denominator, and it has
`M ≥ 3` and `0 < 2 p < M`. -/
theorem simplest_fraction (a a' r r' N : ℕ) (ha : IsRep a N r) (ha' : IsRep a' N r') (hr : r < r') :
    (∃! x : ℕ × ℕ, Simplest r r' N x.1 x.2) ∧
    ∀ p M : ℕ, Simplest r r' N p M → 3 ≤ M ∧ 0 < 2 * p ∧ 2 * p < M := by
  have hN : 0 < N := by have := ha.1.1; omega
  have hr0 := ha.2.2.1
  have h2 := ha'.2.2.2
  classical
  have hex : ∃ M : ℕ, 0 < M ∧ ∃ p : ℕ, r * M < p * N ∧ p * N < r' * M := by
    refine ⟨2 * N, by omega, r + r', ?_, ?_⟩ <;> nlinarith
  obtain ⟨hM, p, h3, h4⟩ := Nat.find_spec hex
  have hmin : ∀ p' M' : ℕ, 0 < M' → r * M' < p' * N → p' * N < r' * M' → Nat.find hex ≤ M' :=
    fun p' M' h h' h'' => Nat.find_min' hex ⟨h, p', h', h''⟩
  have hcop : Nat.Coprime p (Nat.find hex) := by
    set M := Nat.find hex
    obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd p M := ⟨_, rfl⟩
    have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right p hM
    obtain ⟨p1, hp1⟩ : g ∣ p := hg ▸ Nat.gcd_dvd_left p M
    obtain ⟨M1, hM1⟩ : g ∣ M := hg ▸ Nat.gcd_dvd_right p M
    have hM1' : 0 < M1 := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hM1; omega
    have h5 : M ≤ M1 := by
      refine hmin p1 M1 hM1' ?_ ?_
      · refine Nat.lt_of_mul_lt_mul_left (a := g) ?_
        calc g * (r * M1) = r * M := by rw [hM1]; ring
          _ < p * N := h3
          _ = g * (p1 * N) := by rw [hp1]; ring
      · refine Nat.lt_of_mul_lt_mul_left (a := g) ?_
        calc g * (p1 * N) = p * N := by rw [hp1]; ring
          _ < r' * M := h4
          _ = g * (r' * M1) := by rw [hM1]; ring
    have h6 : g ≤ 1 := by
      by_contra h
      have : 2 * M1 ≤ g * M1 := Nat.mul_le_mul_right M1 (by omega)
      omega
    rw [Nat.Coprime, ← hg]
    omega
  refine ⟨⟨(p, Nat.find hex), ⟨hM, hcop, h3, h4, hmin⟩, ?_⟩, ?_⟩
  · rintro ⟨p', M'⟩ hx
    have e : M' = Nat.find hex :=
      le_antisymm (hx.2.2.2.2 p _ hM h3 h4) (hmin p' M' hx.1 hx.2.2.1 hx.2.2.2.1)
    simp only at hx
    subst e
    have hs : Simplest r r' N p (Nat.find hex) := ⟨hM, hcop, h3, h4, hmin⟩
    have i1 := simplest_num_unique (by omega) hs hx
    have i2 := simplest_num_unique (by omega) hx hs
    have : p' = p := by omega
    rw [this]
  · rintro p' M' ⟨h5, -, h6, h7, -⟩
    have hp : 0 < p' := by
      rcases Nat.eq_zero_or_pos p' with h | h
      · subst h; simp at h6
      · exact h
    have h8 : 2 * p' < M' := by
      by_contra h
      have : M' * N ≤ 2 * p' * N := Nat.mul_le_mul_right N (not_lt.1 h)
      have : 2 * r' * M' ≤ N * M' := Nat.mul_le_mul_right M' h2.le
      nlinarith
    omega

end LogisticCycles
