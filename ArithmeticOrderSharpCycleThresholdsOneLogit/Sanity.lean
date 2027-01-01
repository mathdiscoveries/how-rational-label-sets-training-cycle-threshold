/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Main
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.ModEq

/-!
# Tests of the definitions, and examples that meet the hypotheses

For each definition there are statements that hold and negated statements. For each theorem of `Challenge.lean`
with variables one theorem of the form `∃ …, True` has the binders of that theorem in the same order.

The main dynamical example is the label `1/2`: at the step size `1` every start tends to `0`, up to the step size
`8` there is no two-cycle, and at the step size `pairStep` the points `1` and `-1` form a two-cycle.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles.Sanity

open LogisticCycles
open Filter Function MeasureTheory Set Topology

/-! ## The map, orbits and basins -/

theorem sig_at_zero : sig 0 = 1 / 2 := sig_zero

theorem sig_at_zero_ne : sig 0 ≠ 0 := by rw [sig_zero]; norm_num

/-- The label `1/2` has the fixed point `0`. -/
theorem gd_fixed (η : ℝ) : gd (1 / 2) η 0 = 0 := gd_half_zero η

/-- A label above the current probability moves the logit up. -/
theorem gd_moves_up : gd 1 2 0 = 1 := by rw [gd, sig_zero]; norm_num

theorem gd_moves_up_ne : gd 1 2 0 ≠ 0 := by rw [gd_moves_up]; norm_num

theorem orbit_two_points : orbit (1 / 2) pairStep 1 = {1, -1} := orbit_pairStep

theorem not_mem_orbit : ¬ (0 : ℝ) ∈ orbit (1 / 2) pairStep 1 := by
  rw [orbit_pairStep]
  norm_num

/-- Each point of a cycle is in its basin. -/
theorem mem_basin_self : (-1 : ℝ) ∈ basin (1 / 2) pairStep 1 := by
  have h : ∀ n : ℕ, Metric.infDist ((gd (1 / 2) pairStep)^[n] (-1)) (orbit (1 / 2) pairStep 1) = 0 := by
    intro n
    refine Metric.infDist_zero_of_mem ⟨n + 1, ?_⟩
    simp only [iterate_succ_apply, gd_pairStep_one]
  change Tendsto _ _ _
  simp only [h]
  exact tendsto_const_nhds

/-- The fixed point `0` keeps the distance `1` from the two-cycle. -/
theorem zero_not_mem_basin : ¬ (0 : ℝ) ∈ basin (1 / 2) pairStep 1 := by
  intro h
  change Tendsto _ _ _ at h
  simp only [iterate_fixed (gd_half_zero pairStep)] at h
  have h0 := tendsto_nhds_unique tendsto_const_nhds h
  have hne : (orbit (1 / 2) pairStep 1).Nonempty := ⟨1, 0, rfl⟩
  have hcl : IsClosed (orbit (1 / 2) pairStep 1) := by
    rw [orbit_pairStep]
    exact (toFinite _).isClosed
  exact not_mem_orbit ((hcl.mem_iff_infDist_zero hne).2 h0)

/-! ## Multipliers and locking -/

theorem multiplier_fixed (η : ℝ) : multiplier (1 / 2) η 0 = 1 - η / 4 := by
  have h : minimalPeriod (gd (1 / 2) η) 0 = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 (gd_half_zero η)
  rw [multiplier, h, iterate_one, (hasDerivAt_gd _ _ _).deriv, sig_zero]
  ring

theorem multiplier_ne_one : multiplier (1 / 2) 4 0 ≠ 1 := by rw [multiplier_fixed]; norm_num

/-- At a small step size the fixed point `0` attracts every start. -/
theorem captures_small_step : Captures (1 / 2) 1 0 :=
  Eventually.of_forall fun z =>
    (mem_basin_of_fixed (gd_half_zero 1)).2 (tendsto_zero_of_le_four one_pos (by norm_num) z)

/-- At the step size `0` nothing moves, so the basin of a point is that point. -/
theorem not_captures_zero_step : ¬ Captures (1 / 2) 0 0 := by
  intro h
  have hid : gd (1 / 2) 0 = id := by ext x; simp [gd]
  have hb : ∀ z : ℝ, z ∈ basin (1 / 2) 0 0 → z = 0 := by
    intro z hz
    have h1 := (mem_basin_of_fixed (gd_half_zero 0)).1 hz
    rw [hid] at h1
    simp only [iterate_id, id_eq] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have h2 : ∀ᵐ z : ℝ, z ≠ 0 := by
    rw [ae_iff]
    simp
  have h3 : ∀ᵐ z : ℝ, False := by
    filter_upwards [h, h2] with z hz hz'
    exact hz' (hb z hz)
  rw [ae_iff] at h3
  simp at h3

theorem locked_small_step : Locked (1 / 2) 1 1 :=
  ⟨0, minimalPeriod_eq_one_iff_isFixedPt.2 (gd_half_zero 1), captures_small_step⟩

/-- No step size up to `8` is `2`-locked for the label `1/2`. -/
theorem not_locked_up_to_eight (η : ℝ) (h0 : 0 < η) (h8 : η ≤ 8) : ¬ Locked (1 / 2) η 2 := by
  rintro ⟨p, hp, -⟩
  exact no_two_cycle h0 h8 p hp

theorem signCount_two_cycle : SignCount (1 / 2) pairStep 1 1 2 := by
  have h1 : orbit (1 / 2) pairStep 1 ∩ Ioi 0 = {1} := by
    rw [orbit_pairStep]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · norm_num at h
    · rintro rfl
      exact ⟨Or.inl rfl, one_pos⟩
  have h2 : orbit (1 / 2) pairStep 1 ∩ Iio 0 = {-1} := by
    rw [orbit_pairStep]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Iio]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · norm_num at h
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by norm_num⟩
  exact ⟨by rw [h1, ncard_singleton], by rw [h2, ncard_singleton]⟩

/-- The cycle `{1, -1}` does not have two positive points. -/
theorem not_signCount_two : ¬ SignCount (1 / 2) pairStep 1 2 2 := fun h => by
  have := h.1.symm.trans signCount_two_cycle.1
  norm_num at this

theorem displacement_two_cycle : displacement (1 / 2) 2 1 pairStep = 0 := by
  change gd (1 / 2) pairStep (gd (1 / 2) pairStep 1) - 1 = 0
  rw [gd_pairStep_one, gd_pairStep_neg_one, sub_self]

theorem displacement_one_step_ne : displacement (1 / 2) 1 1 pairStep ≠ 0 := by
  change gd (1 / 2) pairStep 1 - 1 ≠ 0
  rw [gd_pairStep_one]
  norm_num

/-! ## The threshold -/

theorem red_two_fifths : Red 2 5 := by unfold Red; decide

theorem not_red_two_fourths : ¬ Red 2 4 := by unfold Red; decide

/-- With `b` every larger number is in the set. -/
theorem goodSet_upward (a N : ℕ) (b c : ℝ) (hb : b ∈ goodSet a N) (hc : b ≤ c) : c ∈ goodSet a N :=
  ⟨hb.1.trans_le hc, fun η h => hb.2 η (hc.trans_lt h)⟩

theorem seven_not_mem_goodSet : ¬ (7 : ℝ) ∈ goodSet 1 2 := fun h => by
  have := eight_le_of_mem h
  norm_num at this

theorem eight_mem_goodSet : (8 : ℝ) ∈ goodSet 1 2 := mem_goodSet_half

theorem threshold_half_eq : threshold 1 2 = 8 := threshold_half

theorem threshold_half_ne : threshold 1 2 ≠ 7 := by rw [threshold_half]; norm_num

/-- The bound `6 N` for the threshold, at the label `1/3`. -/
theorem threshold_third_gt : 18 < threshold 1 3 := by
  obtain ⟨r, u, -, hF⟩ := exists_fold_at (a := 1) (N := 3) le_rfl (by unfold Red; decide)
  have := hF.six
  rw [lt_div_iff₀ (by norm_num)] at this
  norm_num at this
  exact this

/-! ## The equations of the fold -/

theorem turn_at_eight : turn 8 = 0 := turn_eight

theorem turn_at_twelve_ne : turn 12 ≠ 0 := by
  have : 0 < turn 12 := Real.arcosh_pos (by norm_num)
  exact this.ne'

theorem tail_at_zero : tail 8 0 = 4 := tail_eight_zero

theorem tail_at_zero_ne : tail 8 0 ≠ 8 := by rw [tail_eight_zero]; norm_num

/-- At `N = 2` and `h = 4` the step size is `8`, so `t = 0`, `d(t) = 4` and `w = 0`. -/
theorem band_two_four : band 2 4 = 0 := by
  rw [band, two_mul_four, turn_eight, tail_eight_zero]
  norm_num

theorem band_two_four_ne : band 2 4 ≠ 4 := by rw [band_two_four]; norm_num

theorem innerFlag_ends : innerFlag 1 5 = 0 ∧ innerFlag 4 5 = 0 := by
  constructor <;> norm_num [innerFlag]

theorem innerFlag_inside : innerFlag 2 5 = 1 := by norm_num [innerFlag]

theorem innerFlag_inside_ne : innerFlag 2 5 ≠ 0 := by rw [innerFlag_inside]; norm_num

/-- A solution of the fold equations is a fixed point of `F^N` at the step size `N h`. -/
theorem isFold_displacement (a N r : ℕ) (h z : ℝ) (hf : IsFold a N r h z) :
    displacement ((a : ℝ) / N) N z (N * h) = 0 := sub_eq_zero.2 hf.returns

/-- The fold equations have a solution for the label `1/3`. -/
theorem exists_isFold : ∃ x : ℝ × ℝ, IsFold 1 3 1 x.1 x.2 :=
  (fold_characterization 1 3 1 le_rfl (by unfold Red; decide) one_pos (by norm_num) (by decide)).1.exists

/-- The condition `h ≥ 6` is part of the fold equations. -/
theorem not_isFold_small (z : ℝ) : ¬ IsFold 1 3 1 5 z := fun h => by
  have := h.six_le
  norm_num at this

/-! ## The order of the numerators -/

/-- `3 · 2 = 6 ≡ 1` modulo `5`, and `2 < 5/2`. -/
theorem isRep_three_fifths : IsRep 3 5 2 := by unfold IsRep Red; decide

/-- `2 · 3 ≡ 1` modulo `5`, but `3 > 5/2`: the numerator `2` is not the representative of `{2, 3}`. -/
theorem not_isRep_two_fifths : ¬ IsRep 2 5 3 := by unfold IsRep Red; decide

/-- The simplest fraction between `1/5` and `2/5` is `1/3`. -/
theorem simplest_third : Simplest 1 2 5 1 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun p' M' h0 h1 h2 => ?_⟩
  by_contra h
  have h3 : M' < 3 := by omega
  interval_cases M' <;> omega

/-- `1/4` also lies between `1/5` and `2/5`, but its denominator is not the smallest. -/
theorem not_simplest_fourth : ¬ Simplest 1 2 5 1 4 := fun h => by
  have := h.2.2.2.2 1 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

theorem isPair_fifths : IsPair 1 3 1 2 5 1 3 :=
  ⟨by unfold IsRep Red; decide, isRep_three_fifths, by norm_num, simplest_third⟩

/-- The order of the two inverses matters. -/
theorem not_isPair_swapped : ¬ IsPair 3 1 2 1 5 1 3 := fun h => by
  have := h.2.2.1
  norm_num at this

/-- With `N = 13` the inverses `2, 3` belong to the numerators `7, 9`, and `1/5` lies between them. -/
theorem simplest_fifth : Simplest 2 3 13 1 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun p' M' h0 h1 h2 => ?_⟩
  by_contra h
  have h3 : M' < 5 := by omega
  interval_cases M' <;> omega

theorem isPair_thirteenths : IsPair 7 9 2 3 13 1 5 :=
  ⟨by unfold IsRep Red; decide, by unfold IsRep Red; decide, by norm_num, simplest_fifth⟩

theorem low_values : low 9 13 = 4 ∧ low 4 13 = 4 := by decide

theorem low_ne : low 9 13 ≠ 9 := by decide

theorem cutoff_thirteenths : cutoff 7 9 13 5 = 4 := by decide

theorem cutoff_fifths : cutoff 1 3 5 3 = 1 := by decide

theorem cutoff_ne : cutoff 1 3 5 3 ≠ 2 := by decide

theorem coefK_thirteenths : coefK 7 9 13 1 5 = 3 := by decide

theorem coefK_ne : coefK 1 3 5 1 3 ≠ 1 := by decide

theorem coefL_fifths : coefL 1 3 5 3 = 1 := by decide

theorem coefL_thirteenths_ne : coefL 7 9 13 5 ≠ 0 := by decide

theorem kappa_values : kappa 1 3 5 1 3 = 1 ∧ kappa 7 9 13 1 5 = 11 := by decide

theorem kappa_ne : kappa 7 9 13 1 5 ≠ 0 := by decide

/-- A pair with decreasing thresholds: `N = 31`, the inverses `12, 15` and the numerators `13, 29`. -/
theorem kappa_negative : kappa 13 29 31 2 5 = -1 := by decide

theorem isPair_negative : IsPair 13 29 12 15 31 2 5 := by
  refine ⟨by unfold IsRep Red; decide, by unfold IsRep Red; decide, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun p' M' h0 h1 h2 => ?_⟩
  by_contra h
  have h3 : M' < 5 := by omega
  interval_cases M' <;> omega

/-! ## The size of the gaps -/

theorem factorB_two_four : factorB 2 4 = 8 := by
  rw [factorB, two_mul_four, turn_eight]
  norm_num

theorem factorB_ne : factorB 2 4 ≠ 0 := by rw [factorB_two_four]; norm_num

theorem factorA_two_four : factorA 2 4 = 8 * Real.exp (-4) := by
  rw [factorA, factorB_two_four, two_mul_four, turn_eight, tail_eight_zero]

theorem factorA_ne : factorA 2 4 ≠ 0 := by rw [factorA_two_four]; positivity

theorem factorW_two_four : factorW 2 4 = 0 := by
  rw [factorW, two_mul_four, turn_eight, tail_eight_zero]
  norm_num

theorem factorW_ne : factorW 2 4 ≠ 1 := by rw [factorW_two_four]; norm_num

/-- `N = 11`: the numerators `6` and `4` have the inverses `2` and `3`. -/
theorem isLower_elevenths : IsLower 6 11 ∧ IsLower 4 11 :=
  ⟨⟨by decide, 2, by unfold IsRep Red; decide, by norm_num⟩,
    ⟨by decide, 3, by unfold IsRep Red; decide, by norm_num⟩⟩

/-- `N = 11`: the numerator `3` has the inverse `4`. -/
theorem isUpper_elevenths : IsUpper 3 11 := ⟨by decide, 4, by unfold IsRep Red; decide, by norm_num⟩

/-- The numerator `9 = N - 2` is on neither side. -/
theorem not_isLower_nine : ¬ IsLower 9 11 := fun h => absurd h.1 (by decide)

theorem not_isUpper_nine : ¬ IsUpper 9 11 := fun h => absurd h.1 (by decide)

/-! ## The conditions inside the uniform limits hold for arbitrarily large `N` -/

theorem red_large (N₀ : ℕ) : ∃ a N : ℕ, N₀ ≤ N ∧ 1 < a ∧ a < N - 1 ∧ Red a N := by
  refine ⟨2, 2 * N₀ + 5, by omega, by norm_num, by omega, by omega, by norm_num, by omega, ?_⟩
  rw [Nat.coprime_two_left]
  exact ⟨N₀ + 2, by ring⟩

/-- For `N = 6 k + 11` the numerators `3 k + 6` and `2 k + 4` have the inverses `2` and `3`, and the simplest
fraction between `2/N` and `3/N` is `1/(2 k + 4)`. -/
theorem isPair_large (k : ℕ) : IsPair (3 * k + 6) (2 * k + 4) 2 3 (6 * k + 11) 1 (2 * k + 4) := by
  have cop : ∀ a r N q : ℕ, a * r = N * q + 1 → Nat.Coprime a N := by
    intro a r N q h
    have h1 := Nat.gcd_dvd_left a N
    have h2 := Nat.gcd_dvd_right a N
    have h3 : a.gcd N ∣ N * q + 1 := h ▸ h1.mul_right r
    exact Nat.dvd_one.1 ((Nat.dvd_add_right (h2.mul_right q)).1 h3)
  refine ⟨⟨⟨by omega, by omega, by omega, cop _ 2 _ 1 (by ring)⟩, ?_, by norm_num, by omega⟩,
    ⟨⟨by omega, by omega, by omega, cop _ 3 _ 1 (by ring)⟩, ?_, by norm_num, by omega⟩, by norm_num,
    by omega, Nat.coprime_one_left _, by omega, by omega, fun p' M' h0 h1 h2 => ?_⟩
  · have : (3 * k + 6) * 2 = 1 + (6 * k + 11) * 1 := by ring
    rw [this]
    exact Nat.add_mul_mod_self_left 1 _ 1
  · have : (2 * k + 4) * 3 = 1 + (6 * k + 11) * 1 := by ring
    rw [this]
    exact Nat.add_mul_mod_self_left 1 _ 1
  · by_contra h
    have h3 : M' < 2 * k + 4 := by omega
    rcases Nat.eq_zero_or_pos p' with rfl | hp
    · omega
    · nlinarith

/-! ## Examples for the hypotheses of the theorems -/

/-- Witness for `full_measure_cycle`. -/
theorem full_measure_cycle_nonvacuous : ∃ (a N : ℕ) (_ : Red a N), True := ⟨2, 5, red_two_fifths, trivial⟩

/-- Witness for `saddle_node_at_threshold`. -/
theorem saddle_node_at_threshold_nonvacuous : ∃ (a N : ℕ) (_ : 3 ≤ N) (_ : Red a N), True :=
  ⟨2, 5, by norm_num, red_two_fifths, trivial⟩

/-- Witness for `failure_below_threshold`. -/
theorem failure_below_threshold_nonvacuous : ∃ (a N : ℕ) (_ : 3 ≤ N) (_ : Red a N), True :=
  ⟨2, 5, by norm_num, red_two_fifths, trivial⟩

/-- Witness for `uniform_asymptotics`. -/
theorem uniform_asymptotics_nonvacuous : ∃ (ε : ℝ) (_ : 0 < ε), True := ⟨1, one_pos, trivial⟩

/-- Witness for `fold_characterization`. -/
theorem fold_characterization_nonvacuous :
    ∃ (a N r : ℕ) (_ : 3 ≤ N) (_ : Red a N) (_ : 0 < r) (_ : r < N) (_ : a * r ≡ 1 [MOD N]), True :=
  ⟨2, 5, 3, by norm_num, red_two_fifths, by norm_num, by norm_num, by decide, trivial⟩

/-- Witness for `extreme_numerators`. -/
theorem extreme_numerators_nonvacuous : ∃ (N : ℕ) (_ : 3 ≤ N), True := ⟨5, by norm_num, trivial⟩

/-- Witness for `extreme_gap_limit`. -/
theorem extreme_gap_limit_nonvacuous : ∃ (τ : ℝ) (_ : 0 < τ), True := ⟨1, one_pos, trivial⟩

/-- Witness for `threshold_reflection`. -/
theorem threshold_reflection_nonvacuous : ∃ (a N : ℕ) (_ : Red a N), True :=
  ⟨2, 5, red_two_fifths, trivial⟩

/-- Witness for `complete_ordering`. -/
theorem complete_ordering_nonvacuous :
    ∃ (a a' r r' N p M : ℕ) (_ : IsPair a a' r r' N p M), True :=
  ⟨7, 9, 2, 3, 13, 1, 5, isPair_thirteenths, trivial⟩

/-- Witness for `equal_thresholds_iff`. -/
theorem equal_thresholds_iff_nonvacuous :
    ∃ (a a' N : ℕ) (_ : 3 ≤ N) (_ : Red a N) (_ : Red a' N), True :=
  ⟨2, 3, 5, by norm_num, red_two_fifths, isRep_three_fifths.1, trivial⟩

/-- Witness for `distinct_thresholds`. -/
theorem distinct_thresholds_nonvacuous : ∃ (N : ℕ) (_ : 3 ≤ N), True := ⟨5, by norm_num, trivial⟩

/-- Witness for `gap_limit`. -/
theorem gap_limit_nonvacuous : ∃ (ε : ℝ) (_ : 0 < ε), True := ⟨1, one_pos, trivial⟩

/-- Witness for `gap_ratio`. -/
theorem gap_ratio_nonvacuous : ∃ (ε : ℝ) (_ : 0 < ε), True := ⟨1, one_pos, trivial⟩

/-- Witness for `basin_iff_phase`: the two-cycle `{1, -1}`. -/
theorem basin_iff_phase_nonvacuous :
    ∃ (q η p _z : ℝ) (_ : 0 < minimalPeriod (gd q η) p), True :=
  ⟨1 / 2, pairStep, 1, 0, by rw [minimalPeriod_pairStep]; norm_num, trivial⟩

/-- Witness for `inverse_exists_unique`. -/
theorem inverse_exists_unique_nonvacuous : ∃ (a N : ℕ) (_ : Red a N), True :=
  ⟨2, 5, red_two_fifths, trivial⟩

/-- Witness for `representative_unique`. -/
theorem representative_unique_nonvacuous : ∃ (a N : ℕ) (_ : 3 ≤ N) (_ : Red a N), True :=
  ⟨2, 5, by norm_num, red_two_fifths, trivial⟩

/-- Witness for `simplest_fraction`. -/
theorem simplest_fraction_nonvacuous :
    ∃ (a a' r r' N : ℕ) (_ : IsRep a N r) (_ : IsRep a' N r') (_ : r < r'), True :=
  ⟨1, 3, 1, 2, 5, by unfold IsRep Red; decide, isRep_three_fifths, by norm_num, trivial⟩

end LogisticCycles.Sanity
