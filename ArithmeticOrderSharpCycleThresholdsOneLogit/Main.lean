/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Gap
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Repel
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Saddle
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Two

/-!
# The main theorem

The four parts of the headline statement are collected from the results of the other files.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-- At the last threshold or below it, at arbitrarily small distance, there are step sizes that are not
`N`-locked. -/
theorem exists_failure_near (a N : ℕ) (hred : Red a N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, threshold a N - δ < η ∧ η ≤ threshold a N ∧ ¬ Locked ((a : ℝ) / N) η N := by
  obtain ⟨hne, h0, -⟩ := full_measure_cycle a N hred
  by_contra hcon
  push Not at hcon
  have hb : max (threshold a N - δ) (threshold a N / 2) ∈ goodSet a N := by
    refine ⟨lt_max_of_lt_right (by linarith), fun η hη => ?_⟩
    rcases le_or_gt η (threshold a N) with h | h
    · exact hcon η ((le_max_left _ _).trans_lt hη) h
    · obtain ⟨p, hp, -, hc, -⟩ := (full_measure_cycle a N hred).2.2 η h
      exact ⟨p, hp, hc⟩
  have h1 : threshold a N ≤ max (threshold a N - δ) (threshold a N / 2) := csInf_le ⟨0, fun _ hb => hb.1.le⟩ hb
  exact absurd h1 (not_le.2 (max_lt (by linarith) (by linarith)))

/-- **The cycle law.** For every reduced label `a / N` with `N ≥ 2` the last threshold `E(a, N)` is a positive
real number. Every step size above it is `N`-locked, and there are step sizes at or arbitrarily little below it
that are not. The quotient of `E(a, N)` and `2 N log N` tends to `1`, uniformly in `a`. For `N ≥ 3`, two
thresholds with the same `N` agree only for equal or complementary numerators, and the sign of `κ` orders all
the others through the inverses `r`, `r'` of the numerators modulo `N`. -/
theorem label_denominator_cycle_law :
    (∀ a N : ℕ, Red a N →
      (goodSet a N).Nonempty ∧ 0 < threshold a N ∧
      (∀ η : ℝ, threshold a N < η → Locked ((a : ℝ) / N) η N) ∧
      (∀ δ : ℝ, 0 < δ → ∃ η : ℝ, threshold a N - δ < η ∧ η ≤ threshold a N ∧
        ¬ Locked ((a : ℝ) / N) η N)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ a N : ℕ, N₀ ≤ N → Red a N →
      |threshold a N / (2 * N * Real.log N) - 1| < ε) ∧
    (∀ a a' N : ℕ, 3 ≤ N → Red a N → Red a' N →
      (threshold a N = threshold a' N ↔ a = a' ∨ a + a' = N)) ∧
    (∀ a a' r r' N p M : ℕ, 3 ≤ N → Red a N → Red a' N →
      a * r ≡ 1 [MOD N] → a' * r' ≡ 1 [MOD N] →
      0 < r → r < r' → 2 * r' < N → Simplest r r' N p M →
      kappa a a' N p M ≠ 0 ∧
      SignType.sign (threshold a' N - threshold a N) = SignType.sign (kappa a a' N p M)) := by
  refine ⟨fun a N hred => ?_, fun ε hε => ?_, equal_thresholds_iff, ?_⟩
  · obtain ⟨hne, h0, h1⟩ := full_measure_cycle a N hred
    refine ⟨hne, h0, fun η hη => ?_, exists_failure_near a N hred⟩
    obtain ⟨p, hp, -, hc, -⟩ := h1 η hη
    exact ⟨p, hp, hc⟩
  · obtain ⟨N₀, h⟩ := uniform_asymptotics ε hε
    exact ⟨N₀, fun a N hN hred => (h a N hN hred).2⟩
  · intro a a' r r' N p M _ hred hred' har har' hr hrr h2r hs
    obtain ⟨h1, h2, -⟩ := complete_ordering a a' r r' N p M
      ⟨⟨hred, har, hr, by omega⟩, ⟨hred', har', by omega, h2r⟩, hrr, hs⟩
    exact ⟨h1, h2⟩

end LogisticCycles
