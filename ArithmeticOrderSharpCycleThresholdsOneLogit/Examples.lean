/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Map

/-!
# The label `1/2`, and the examples for the tests

The map for the label `1/2` and three explicit situations: small step sizes, where every start tends to `0`,
step sizes up to `8`, where no two-cycle exists, and one step size with the two-cycle `{1, -1}`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

/-! ## The label `1/2` -/

theorem gd_half_zero (η : ℝ) : gd (1 / 2) η 0 = 0 := by simp [gd, sig_zero]

theorem gd_half_neg (η z : ℝ) : gd (1 / 2) η (-z) = -gd (1 / 2) η z := by
  unfold gd
  rw [sig_neg]
  ring

/-- Section 2: up to the step size `8` every nonzero point moves closer to `0`. -/
theorem abs_gd_half_lt {η z : ℝ} (h0 : 0 < η) (h8 : η ≤ 8) (hz : z ≠ 0) :
    |gd (1 / 2) η z| < |z| := by
  have key : ∀ x : ℝ, 0 < x → |gd (1 / 2) η x| < x := by
    intro x hx
    have h1 := sig_strictMono hx
    rw [sig_zero] at h1
    have h2 := sig_lt_tangent hx
    unfold gd
    rw [abs_lt]
    constructor
    · nlinarith
    · nlinarith
  rcases lt_or_gt_of_ne hz with h | h
  · have := key (-z) (by linarith)
    rwa [gd_half_neg, abs_neg, ← abs_of_neg h] at this
  · rw [abs_of_pos h]
    exact key z h

/-- Section 2: no two-cycle exists up to the step size `8`. -/
theorem no_two_cycle {η : ℝ} (h0 : 0 < η) (h8 : η ≤ 8) (z : ℝ) :
    minimalPeriod (gd (1 / 2) η) z ≠ 2 := by
  intro h
  have h2 : gd (1 / 2) η (gd (1 / 2) η z) = z := by
    have := isPeriodicPt_minimalPeriod (gd (1 / 2) η) z
    rw [h] at this
    exact this
  have hz : z ≠ 0 := by
    rintro rfl
    have : minimalPeriod (gd (1 / 2) η) 0 = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 (gd_half_zero η)
    omega
  have h3 := abs_gd_half_lt h0 h8 hz
  by_cases h4 : gd (1 / 2) η z = 0
  · rw [h4, gd_half_zero] at h2
    exact hz h2.symm
  · have h5 := abs_gd_half_lt h0 h8 h4
    rw [h2] at h5
    exact lt_asymm h3 h5

theorem orbit_of_fixed {q η p : ℝ} (h : gd q η p = p) : orbit q η p = {p} := by
  unfold orbit
  ext x
  simp only [mem_range, mem_singleton_iff, iterate_fixed h, exists_const]
  exact eq_comm

theorem mem_basin_of_fixed {q η p z : ℝ} (h : gd q η p = p) :
    z ∈ basin q η p ↔ Tendsto (fun n : ℕ => (gd q η)^[n] z) atTop (𝓝 p) := by
  unfold basin
  rw [mem_ofPred_eq, orbit_of_fixed h]
  simp only [Metric.infDist_singleton]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- For a step size of at most `4` the map keeps the sign and every start tends to `0`. -/
theorem tendsto_zero_of_le_four {η : ℝ} (h0 : 0 < η) (h4 : η ≤ 4) (z : ℝ) :
    Tendsto (fun n : ℕ => (gd (1 / 2) η)^[n] z) atTop (𝓝 0) := by
  have key : ∀ x : ℝ, 0 ≤ x → 0 ≤ gd (1 / 2) η x ∧ gd (1 / 2) η x ≤ x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · rw [gd_half_zero]; exact ⟨le_rfl, le_rfl⟩
    · have h1 := sig_strictMono hx
      rw [sig_zero] at h1
      have h2 := sig_lt_tangent hx
      unfold gd
      constructor <;> nlinarith
  have pos : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ => (gd (1 / 2) η)^[n] x) atTop (𝓝 0) := by
    intro x hx
    have hn : ∀ n : ℕ, 0 ≤ (gd (1 / 2) η)^[n] x := by
      intro n
      induction n with
      | zero => exact hx
      | succ n ih => rw [iterate_succ_apply']; exact (key _ ih).1
    have ha : Antitone fun n : ℕ => (gd (1 / 2) η)^[n] x := by
      refine antitone_nat_of_succ_le fun n => ?_
      rw [iterate_succ_apply']
      exact (key _ (hn n)).2
    have hb : BddBelow (range fun n : ℕ => (gd (1 / 2) η)^[n] x) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hn n⟩
    have hl := tendsto_atTop_ciInf ha hb
    set l := ⨅ n : ℕ, (gd (1 / 2) η)^[n] x
    have hf : gd (1 / 2) η l = l := isFixedPt_of_tendsto_iterate hl (continuous_gd _ _).continuousAt
    have h5 : l = 0 := by
      by_contra hne
      have := abs_gd_half_lt h0 (by linarith) hne
      rw [hf] at this
      exact lt_irrefl _ this
    rwa [h5] at hl
  rcases le_total 0 z with h | h
  · exact pos z h
  · have h1 := (pos (-z) (by linarith)).neg
    rw [neg_zero] at h1
    refine h1.congr fun n => ?_
    have h2 : Function.Semiconj (fun x : ℝ => -x) (gd (1 / 2) η) (gd (1 / 2) η) := fun x =>
      (gd_half_neg η x).symm
    have h3 := h2.iterate_right n (-z)
    simp only [neg_neg] at h3
    exact h3

/-! ## One explicit two-cycle -/

/-- The step size with `F(1) = -1` for the label `1/2`. It is about `8.66`. -/
def pairStep : ℝ := 2 / (sig 1 - 1 / 2)

theorem gd_pairStep_one : gd (1 / 2) pairStep 1 = -1 := by
  have h1 := sig_strictMono one_pos
  rw [sig_zero] at h1
  have h2 : sig 1 - 1 / 2 ≠ 0 := by linarith
  have h3 : pairStep * (sig 1 - 1 / 2) = 2 := div_mul_cancel₀ _ h2
  unfold gd
  linarith

theorem gd_pairStep_neg_one : gd (1 / 2) pairStep (-1) = 1 := by
  rw [gd_half_neg, gd_pairStep_one, neg_neg]

theorem iterate_pairStep (k : ℕ) :
    (gd (1 / 2) pairStep)^[k] 1 = 1 ∨ (gd (1 / 2) pairStep)^[k] 1 = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · rw [h, gd_pairStep_one]; exact Or.inr rfl
    · rw [h, gd_pairStep_neg_one]; exact Or.inl rfl

theorem orbit_pairStep : orbit (1 / 2) pairStep 1 = {1, -1} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact iterate_pairStep k
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, gd_pairStep_one⟩

theorem minimalPeriod_pairStep : minimalPeriod (gd (1 / 2) pairStep) 1 = 2 := by
  have h1 : IsPeriodicPt (gd (1 / 2) pairStep) 2 1 := by
    change gd (1 / 2) pairStep (gd (1 / 2) pairStep 1) = 1
    rw [gd_pairStep_one, gd_pairStep_neg_one]
  have h2 := h1.minimalPeriod_le two_pos
  have h3 := h1.minimalPeriod_pos two_pos
  have h4 : minimalPeriod (gd (1 / 2) pairStep) 1 ≠ 1 := by
    intro h
    have h5 : gd (1 / 2) pairStep 1 = 1 := minimalPeriod_eq_one_iff_isFixedPt.1 h
    rw [gd_pairStep_one] at h5
    norm_num at h5
  omega

/-! ## The parameters at the step size `8` -/

theorem turn_eight : turn 8 = 0 := by norm_num [turn]

theorem tail_eight_zero : tail 8 0 = 4 := by norm_num [tail]

theorem two_mul_four : ((2 : ℕ) : ℝ) * 4 = 8 := by norm_num

/-- A step size in `goodSet 1 2` is at least `8`, because no two-cycle exists before. -/
theorem eight_le_of_mem {b : ℝ} (hb : b ∈ goodSet 1 2) : 8 ≤ b := by
  by_contra h
  obtain ⟨p, hp, -⟩ := hb.2 8 (not_le.1 h)
  refine no_two_cycle (η := 8) (by norm_num) le_rfl p ?_
  simpa using hp

end LogisticCycles
