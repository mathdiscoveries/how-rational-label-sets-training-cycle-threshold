/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.First

/-!
# Uniform limits

Section 8. A statement that is uniform in the label is a limit along the filter of all labels whose denominator
tends to infinity.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-! ## The filter of a uniform limit -/

/-- The filter of the indices with the property `P` whose number `n` tends to infinity. -/
def unif {ι : Type*} (n : ι → ℕ) (P : ι → Prop) : Filter ι := comap n atTop ⊓ 𝓟 {i | P i}

variable {ι : Type*} {n : ι → ℕ} {P : ι → Prop} {l : Filter ι}

theorem eventually_unif {Q : ι → Prop} :
    (∀ᶠ i in unif n P, Q i) ↔ ∃ N₀ : ℕ, ∀ i, N₀ ≤ n i → P i → Q i := by
  unfold unif
  rw [eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨N₀, h⟩; exact ⟨N₀, fun i hi hP => h _ hi i rfl hP⟩
  · rintro ⟨N₀, h⟩; exact ⟨N₀, fun m hm i hi hP => h i (hi ▸ hm) hP⟩

theorem tendsto_unif {f : ι → ℝ} {c : ℝ} :
    Tendsto f (unif n P) (𝓝 c) ↔ ∀ ε > 0, ∃ N₀ : ℕ, ∀ i, N₀ ≤ n i → P i → |f i - c| < ε := by
  rw [Metric.tendsto_nhds]
  exact forall₂_congr fun ε _ => by simp only [Real.dist_eq]; exact eventually_unif

theorem unif_top : Tendsto n (unif n P) atTop := tendsto_comap.mono_left inf_le_left

theorem unif_prop : ∀ᶠ i in unif n P, P i := eventually_unif.2 ⟨0, fun _ _ h => h⟩

/-! ## Limits along folds -/

/-- Scaled step sizes along which the denominator grows and the band is as small as at a fold. -/
structure Along (l : Filter ι) (n : ι → ℕ) (h : ι → ℝ) : Prop where
  /-- the denominators tend to infinity -/
  top : Tendsto n l atTop
  /-- the scaled step sizes are at least six -/
  six : ∀ᶠ i in l, 6 ≤ h i
  /-- the band is small -/
  bd : ∀ᶠ i in l, |band (n i) (h i)| ≤ 22 / 5 * Real.exp (-h i)

variable {h : ι → ℝ}

theorem Along.cast_top (A : Along l n h) : Tendsto (fun i => (n i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp A.top

theorem Along.three (A : Along l n h) : ∀ᶠ i in l, 3 ≤ n i := A.top.eventually_ge_atTop 3

/-- The step size tends to infinity. -/
theorem Along.eta (A : Along l n h) : Tendsto (fun i => n i * h i) l atTop := by
  refine tendsto_atTop_mono' l ?_ A.cast_top
  filter_upwards [A.six] with i h6
  have : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
  nlinarith

theorem Along.rho (A : Along l n h) : Tendsto (fun i => Real.exp (-turn (n i * h i))) l (𝓝 0) := by
  have h1 : Tendsto (fun i => 2645 / 1000 / (n i * h i)) l (𝓝 0) := A.eta.const_div_atTop _
  refine squeeze_zero' (Eventually.of_forall fun i => (Real.exp_pos _).le) ?_ h1
  filter_upwards [A.six, A.three] with i h6 h3
  have hη := eta_ge h3 h6
  have h2 := exp_neg_turn_lt hη
  have h0 := Real.exp_pos (-turn (n i * h i))
  rw [le_div_iff₀ (by linarith), mul_comm, eta_mul_exp_turn (by linarith)]
  nlinarith

theorem Along.turn_top (A : Along l n h) : Tendsto (fun i => turn (n i * h i)) l atTop := by
  have h1 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨A.rho, Eventually.of_forall fun i => mem_Ioi.2 (Real.exp_pos _)⟩))
  refine h1.congr fun i => ?_
  simp [Function.comp]

theorem Along.h_top (A : Along l n h) : Tendsto h l atTop := by
  refine tendsto_atTop_mono' l ?_ A.turn_top
  filter_upwards [A.six, A.three, A.bd, A.turn_top.eventually_ge_atTop 0] with i h6 h3 hb ht
  have h1 := (tail_turn_bounds h3 h6).1
  have h2 := (abs_le.1 hb).1
  have h4 := exp_neg_lt h6
  unfold band at h2
  linarith

theorem Along.eps (A : Along l n h) : Tendsto (fun i => Real.exp (-h i)) l (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp A.h_top

theorem Along.band_zero (A : Along l n h) : Tendsto (fun i => band (n i) (h i)) l (𝓝 0) := by
  have h1 := A.eps.const_mul (22 / 5)
  rw [mul_zero] at h1
  exact squeeze_zero_norm' A.bd h1

theorem Along.tail (A : Along l n h) : Tendsto (fun i => tail (n i * h i) (turn (n i * h i))) l (𝓝 2) := by
  have h1 := (A.rho.const_add 1).const_mul 2
  rw [add_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [A.six, A.three] with i h6 h3
  rw [tail_turn (by linarith [eta_ge h3 h6])]

theorem Along.factorB (A : Along l n h) : Tendsto (fun i => factorB (n i) (h i)) l (𝓝 2) := by
  have h1 := ((A.rho.const_add 1).pow 2).const_mul 2
  norm_num at h1
  refine h1.congr' ?_
  filter_upwards [A.six, A.three] with i h6 h3
  exact (eta_mul_exp_turn (by linarith [eta_ge h3 h6])).symm

theorem Along.factorA (A : Along l n h) : Tendsto (fun i => factorA (n i) (h i)) l (𝓝 (2 * Real.exp (-2))) :=
  A.factorB.mul ((Real.continuous_exp.tendsto _).comp A.tail.neg)

theorem Along.factorW (A : Along l n h) : Tendsto (fun i => factorW (n i) (h i)) l (𝓝 1) := by
  have h1 := (A.tail.div_atTop A.h_top).const_sub 1
  rwa [sub_zero] at h1

/-- Section 8: `h - 2 log η` tends to `2 - 2 log 2`. -/
theorem Along.sub_log (A : Along l n h) :
    Tendsto (fun i => h i - 2 * Real.log (n i * h i)) l (𝓝 (2 - 2 * Real.log 2)) := by
  have h1 : Tendsto (fun i => Real.log (1 + Real.exp (-turn (n i * h i)))) l (𝓝 0) := by
    have := (A.rho.const_add 1).log (by norm_num)
    rwa [add_zero, Real.log_one] at this
  have h2 := (((A.band_zero.add A.tail).sub (h1.const_mul 4)).sub_const (2 * Real.log 2))
  rw [zero_add, mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [A.six, A.three] with i h6 h3
  have hη := eta_ge h3 h6
  have h0 := Real.exp_pos (-turn (n i * h i))
  have h4 := congrArg Real.log (eta_mul_exp_turn (by linarith : 8 ≤ n i * h i))
  rw [Real.log_mul (x := n i * h i) (by linarith) h0.ne', Real.log_exp,
    Real.log_mul (x := 2) (by norm_num) (by positivity), Real.log_pow] at h4
  unfold band
  push_cast at h4
  linarith

/-- Section 8: `log N / h` tends to `1 / 2`. -/
theorem Along.log_div (A : Along l n h) : Tendsto (fun i => Real.log (n i) / h i) l (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun i => Real.log (h i) / h i) l (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp A.h_top
    exact this
  have h2 := A.sub_log.div_atTop A.h_top
  have h3 := ((h2.const_sub 1).sub (h1.const_mul 2)).div_const 2
  rw [mul_zero, sub_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [A.six, A.three] with i h6 h3
  have hn : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
  have hh : 0 < h i := by linarith
  rw [Real.log_mul hn.ne' hh.ne']
  field_simp
  ring

/-- Section 8: `η² e^(-h)` tends to `4 / e²`. -/
theorem Along.eta_sq (A : Along l n h) :
    Tendsto (fun i => (n i * h i) ^ 2 * Real.exp (-h i)) l (𝓝 (4 * Real.exp (-2))) := by
  have h1 := (A.factorB.pow 2).mul ((Real.continuous_exp.tendsto _).comp (A.tail.add A.band_zero).neg)
  rw [add_zero, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
  refine h1.congr fun i => ?_
  rw [Function.comp_apply]
  unfold LogisticCycles.factorB
  rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  unfold band; push_cast; ring

/-- Section 8: `e^(-h)` is asymptotically `(e N log N)^(-2)`. -/
theorem Along.eps_log (A : Along l n h) :
    Tendsto (fun i => (n i) ^ 2 * Real.log (n i) ^ 2 * Real.exp (-h i)) l (𝓝 (Real.exp (-2))) := by
  have h1 := (A.log_div.pow 2).mul A.eta_sq
  rw [show ((1 : ℝ) / 2) ^ 2 * (4 * Real.exp (-2)) = Real.exp (-2) by ring] at h1
  refine h1.congr' ?_
  filter_upwards [A.six] with i h6
  have hh : h i ≠ 0 := by linarith
  field_simp

/-- Section 8: `N e^(-h)` tends to zero. -/
theorem Along.mul_eps (A : Along l n h) : Tendsto (fun i => n i * Real.exp (-h i)) l (𝓝 0) := by
  have h1 := (A.eta_sq.div_atTop A.eta).div_atTop A.h_top
  refine h1.congr' ?_
  filter_upwards [A.six, A.three] with i h6 h3
  have hn : (n i : ℝ) ≠ 0 := by exact_mod_cast (by omega : n i ≠ 0)
  have hh : h i ≠ 0 := by linarith
  field_simp

/-- Section 12: `N ρ` tends to zero. -/
theorem Along.mul_rho (A : Along l n h) :
    Tendsto (fun i => n i * Real.exp (-turn (n i * h i))) l (𝓝 0) := by
  refine (A.factorB.div_atTop A.h_top).congr' ?_
  filter_upwards [A.six] with i h6
  have hh : h i ≠ 0 := by linarith
  unfold LogisticCycles.factorB
  field_simp

/-! ## The thresholds -/

variable {a N : ℕ}

/-- The fold of a label sits at its threshold. -/
theorem exists_fold_at (hN : 3 ≤ N) (hred : Red a N) :
    ∃ r u, Ctx a N r ∧ FoldAt a N r (threshold a N / N) u := by
  obtain ⟨r, X⟩ := exists_ctx hN hred
  obtain ⟨h, u, hF⟩ := exists_fold X
  exact ⟨r, u, X, by rw [← hF.h_eq X]; exact hF⟩

theorem along_threshold {a : ι → ℕ} (hn : Tendsto n l atTop) (hred : ∀ᶠ i in l, Red (a i) (n i)) :
    Along l n fun i => threshold (a i) (n i) / n i := by
  refine ⟨hn, ?_, ?_⟩ <;> filter_upwards [hred, hn.eventually_ge_atTop 3] with i h1 h2 <;>
    obtain ⟨r, u, X, hF⟩ := exists_fold_at h2 h1
  · exact hF.six.le
  · exact hF.abs_band_le X

/-- The scaled step size at the threshold, and the threshold itself, uniformly in the numerator. -/
theorem uniform_asymptotics (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ a N : ℕ, N₀ ≤ N → Red a N →
      |threshold a N / N - 2 * Real.log (threshold a N) - (2 - 2 * Real.log 2)| < ε ∧
      |threshold a N / (2 * N * Real.log N) - 1| < ε := by
  have A := along_threshold (l := unif (fun x : ℕ × ℕ => x.2) fun x => Red x.1 x.2) (a := fun x => x.1) unif_top
    unif_prop
  have h1 := A.sub_log
  have h2 := (A.log_div.inv₀ (by norm_num)).div_const 2
  norm_num at h2
  obtain ⟨N₁, h1⟩ := tendsto_unif.1 h1 ε hε
  obtain ⟨N₂, h2⟩ := tendsto_unif.1 h2 ε hε
  refine ⟨max (max N₁ N₂) 3, fun a N hN hred => ?_⟩
  have h3 := h1 (a, N) (by simp only; omega) hred
  have h4 := h2 (a, N) (by simp only; omega) hred
  simp only at h3 h4
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [mul_div_label (by omega)] at h3
  refine ⟨h3, ?_⟩
  convert h4 using 3
  field_simp

/-! ## The gap from the extreme numerators -/

variable {r : ℕ} {u : ℝ}

/-- The last term of the lead, at the leading order. -/
theorem second_tail_eq (N : ℕ) (h : ℝ) : tail (N * h) (turn (N * h) + tail (N * h) (turn (N * h)) + h) =
    factorA N h * Real.exp (-h) /
      (1 + Real.exp (-(turn (N * h) + tail (N * h) (turn (N * h)) + h))) := by
  rw [tail_eq_exp]
  congr 1
  unfold factorA factorB
  rw [mul_assoc (N * h * _), mul_assoc (N * h), ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- Section 8: the change of `U` between two scaled step sizes. -/
theorem upperU_sub (hN : 3 ≤ N) {h h' : ℝ} (hh : 6 ≤ h) (hhh : h ≤ h') :
    |upperU N h' - upperU N h - 2 * (h' - h)| ≤ (23 / 5 / h + 4 * Real.exp (-h)) * (h' - h) := by
  have h1 := (convex_Icc h h').norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => upperU N x - 2 * x) (f' := fun x => deriv (upperU N) x - 2)
    (C := 23 / 5 / h + 4 * Real.exp (-h))
    (fun x hx => by
      obtain ⟨U', hU, -⟩ := hasDerivAt_upperU hN (hh.trans hx.1)
      have := (hU.fun_sub ((hasDerivAt_id' x).const_mul 2)).hasDerivWithinAt (s := Icc h h')
      rw [hU.deriv]
      exact this.congr_deriv (by ring))
    (fun x hx => by
      have h6 := hh.trans hx.1
      obtain ⟨U', hU, hb⟩ := hasDerivAt_upperU hN h6
      rw [hU.deriv, Real.norm_eq_abs]
      have h2 := abs_le.1 hb
      have h3 : tail (N * x) (turn (N * x)) / x ≤ 23 / 10 / h := by
        have := tail_turn_bounds hN h6
        have h0 : (0 : ℝ) < h := by linarith
        exact div_le_div₀ (by norm_num) this.2.le h0 hx.1
      have h4 : 0 < tail (N * x) (turn (N * x)) / x :=
        div_pos (by linarith [(tail_turn_bounds hN h6).1]) (by linarith)
      have h5 : Real.exp (-x) ≤ Real.exp (-h) := Real.exp_le_exp.2 (neg_le_neg hx.1)
      unfold factorW at h2
      have h7 : 23 / 5 / h = 2 * (23 / 10 / h) := by ring
      rw [h7, abs_le]; constructor <;> linarith)
    (left_mem_Icc.2 hhh) (right_mem_Icc.2 hhh)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ h' - h)] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; ring

/-- The gap between the smallest threshold and those of the interior numerators, times `N (log N)²`, tends to
`e^(-4)`, uniformly in the numerator. -/
theorem extreme_gap_limit (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ a N : ℕ, N₀ ≤ N → 1 < a → a < N - 1 → Nat.Coprime a N →
      |N * Real.log N ^ 2 * (threshold a N - threshold 1 N) - Real.exp (-4)| < τ := by
  set P : ℕ × ℕ → Prop := fun x => 1 < x.1 ∧ x.1 < x.2 - 1 ∧ Nat.Coprime x.1 x.2 with hP
  set L := unif (fun x : ℕ × ℕ => x.2) P with hL
  have hPL : ∀ᶠ x in L, P x := unif_prop
  have hred : ∀ᶠ x in L, Red x.1 x.2 := by
    filter_upwards [hPL] with x hx
    exact ⟨by have := hx.1; have := hx.2.1; omega, hx.1.le, by have := hx.2.1; omega, hx.2.2⟩
  have hred1 : ∀ᶠ x in L, Red 1 x.2 := by
    filter_upwards [hPL] with x hx
    exact ⟨by have := hx.1; have := hx.2.1; omega, le_rfl, by have := hx.1; have := hx.2.1; omega,
      Nat.coprime_one_left _⟩
  have A := along_threshold (a := fun x : ℕ × ℕ => x.1) (n := fun x : ℕ × ℕ => x.2) (l := L) unif_top hred
  have A₁ := along_threshold (a := fun _ : ℕ × ℕ => 1) (n := fun x : ℕ × ℕ => x.2) (l := L) unif_top hred1
  set h : ℕ × ℕ → ℝ := fun x => threshold x.1 x.2 / x.2 with hh
  set e : ℕ × ℕ → ℝ := fun x => threshold 1 x.2 / x.2 with he
  -- the facts at one label
  have facts : ∀ᶠ x in L, 6 ≤ e x ∧ e x ≤ h x ∧ h x - e x ≤ 15 * Real.exp (-e x) ∧
      |upperU x.2 (h x) - upperU x.2 (e x) -
        tail (x.2 * h x) (turn (x.2 * h x) + tail (x.2 * h x) (turn (x.2 * h x)) + h x)| ≤
        320 * Real.exp (-e x) ^ 2 := by
    filter_upwards [hPL, hred, hred1, A.three] with x hx h1 h2 h3
    obtain ⟨r, u, X, hF⟩ := exists_fold_at h3 h1
    obtain ⟨r', u', X', hF'⟩ := exists_fold_at h3 h2
    have hN0 : (0 : ℝ) < x.2 := by exact_mod_cast (by omega : 0 < x.2)
    have hle : e x ≤ h x := div_le_div_of_nonneg_right
      ((extreme_numerators x.2 h3).2 x.1 hx.1 hx.2.1 hx.2.2).le hN0.le
    have h6 : 6 ≤ e x := hF'.six.le
    have hee : Real.exp (-h x) ≤ Real.exp (-e x) := Real.exp_le_exp.2 (neg_le_neg hle)
    have h0 := Real.exp_pos (-h x)
    refine ⟨h6, hle, ?_, ?_⟩
    · have b1 := (band_sub_ge h3 h6 hle).1
      have b2 := (abs_le.1 (hF.abs_band_le X)).2
      have b3 := (abs_le.1 (hF'.abs_band_le X')).1
      change band x.2 (h x) ≤ 22 / 5 * Real.exp (-h x) at b2
      change -(22 / 5 * Real.exp (-e x)) ≤ band x.2 (e x) at b3
      linarith
    · have b2 := abs_le.1 (hF.lead_bound X)
      have b3 := abs_le.1 (hF'.lead_bound X')
      rw [lead_one] at b3
      have hfl : innerFlag x.1 x.2 = 1 := by
        unfold innerFlag; rw [ite_eq_right]; have := hx.1; have := hx.2.1; omega
      unfold lead at b2
      rw [hfl, one_mul] at b2
      have hee2 : Real.exp (-h x) ^ 2 ≤ Real.exp (-e x) ^ 2 := by gcongr
      unfold upperU
      change -(160 * Real.exp (-h x) ^ 2) ≤ 2 * band x.2 (h x) + (tail (x.2 * h x) (turn (x.2 * h x) + h x) -
        tail (x.2 * h x) (turn (x.2 * h x) + tail (x.2 * h x) (turn (x.2 * h x)) + h x)) ∧
        2 * band x.2 (h x) + (tail (x.2 * h x) (turn (x.2 * h x) + h x) -
        tail (x.2 * h x) (turn (x.2 * h x) + tail (x.2 * h x) (turn (x.2 * h x)) + h x)) ≤
          160 * Real.exp (-h x) ^ 2 at b2
      change -(160 * Real.exp (-e x) ^ 2) ≤ 2 * band x.2 (e x) + tail (x.2 * e x) (turn (x.2 * e x) + e x) ∧
        2 * band x.2 (e x) + tail (x.2 * e x) (turn (x.2 * e x) + e x) ≤ 160 * Real.exp (-e x) ^ 2 at b3
      rw [abs_le]; constructor <;> linarith
  -- the gap tends to zero
  have hg0 : Tendsto (fun x => h x - e x) L (𝓝 0) := by
    have := A₁.eps.const_mul 15
    rw [mul_zero] at this
    exact squeeze_zero' (facts.mono fun x hx => by linarith [hx.2.1]) (facts.mono fun x hx => hx.2.2.1) this
  have hratio : Tendsto (fun x => Real.exp (-h x) / Real.exp (-e x)) L (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp hg0.neg
    rw [neg_zero, Real.exp_zero] at this
    refine this.congr fun x => ?_
    rw [Function.comp, ← Real.exp_sub]; congr 1; ring
  -- the last term of the lead
  have hsmall : Tendsto (fun x => Real.exp (-(turn (x.2 * h x) + tail (x.2 * h x) (turn (x.2 * h x)) + h x))) L
      (𝓝 0) := by
    have := (A.rho.mul ((Real.continuous_exp.tendsto _).comp A.tail.neg)).mul A.eps
    rw [zero_mul, zero_mul] at this
    refine this.congr fun x => ?_
    rw [Function.comp, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hV : Tendsto (fun x => tail (x.2 * h x) (turn (x.2 * h x) + tail (x.2 * h x) (turn (x.2 * h x)) + h x) /
      Real.exp (-e x)) L (𝓝 (2 * Real.exp (-2))) := by
    have := (A.factorA.div (hsmall.const_add 1) (by norm_num)).mul hratio
    rw [add_zero, div_one, mul_one] at this
    refine this.congr fun x => ?_
    rw [second_tail_eq]
    simp only [Pi.div_apply]
    have h0 := (Real.exp_pos (-h x)).ne'
    field_simp
  -- the scaled gap
  have hκ : Tendsto (fun x => (23 / 5 / e x + 4 * Real.exp (-e x)) * 15 + 320 * Real.exp (-e x)) L (𝓝 0) := by
    have := (((A₁.h_top.const_div_atTop (23 / 5)).add (A₁.eps.const_mul 4)).mul_const 15).add
      (A₁.eps.const_mul 320)
    norm_num at this
    exact this
  have hgap : Tendsto (fun x => (h x - e x) / Real.exp (-e x)) L (𝓝 (Real.exp (-2))) := by
    have hd : Tendsto (fun x => 2 * ((h x - e x) / Real.exp (-e x)) -
        tail (x.2 * h x) (turn (x.2 * h x) + tail (x.2 * h x) (turn (x.2 * h x)) + h x) / Real.exp (-e x)) L
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hκ
      filter_upwards [facts, A.three] with x hx h3
      obtain ⟨h6, hle, hg, hU⟩ := hx
      have h0 := Real.exp_pos (-e x)
      have hs := abs_le.1 (upperU_sub h3 h6 hle)
      have hU := abs_le.1 hU
      have hc : 0 ≤ 23 / 5 / e x + 4 * Real.exp (-e x) := by
        have : 0 < e x := by linarith
        positivity
      have h7 := mul_le_mul_of_nonneg_left hg hc
      have e1 : 2 * ((h x - e x) / Real.exp (-e x)) -
          tail (x.2 * h x) (turn (x.2 * h x) + tail (x.2 * h x) (turn (x.2 * h x)) + h x) / Real.exp (-e x) =
          (2 * (h x - e x) -
            tail (x.2 * h x) (turn (x.2 * h x) + tail (x.2 * h x) (turn (x.2 * h x)) + h x)) /
              Real.exp (-e x) := by ring
      rw [Real.norm_eq_abs, e1, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
      constructor <;> nlinarith
    have := (hd.add hV).div_const 2
    rw [zero_add, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this
    refine this.congr fun x => ?_
    ring
  have hfin := hgap.mul A₁.eps_log
  rw [← Real.exp_add, show (-2 + -2 : ℝ) = -4 by norm_num] at hfin
  obtain ⟨N₀, h1⟩ := tendsto_unif.1 hfin τ hτ
  refine ⟨max N₀ 3, fun a N hN h2 h3 h4 => ?_⟩
  have h5 := h1 (a, N) (by simp only; omega) ⟨h2, h3, h4⟩
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h0 := (Real.exp_pos (-(threshold 1 N / N))).ne'
  convert h5 using 3
  simp only [hh, he]
  field_simp

end LogisticCycles
