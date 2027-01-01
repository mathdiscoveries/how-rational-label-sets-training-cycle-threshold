/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Band
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Itin

/-!
# The two passages around the cycle

Section 4: the map `Pass`, which takes an offset from the turning point on one side to the offset at the visit on
the other side. It is close to `w + H(u)`. Its derivatives in the offset and in the step size are controlled.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-- The passage: `s` steps from `t + u` arrive at `-(t + Pass)`. For the label `a / N` and `s = N - r` this is
the text's `B₊`. For the label `(N - a) / N` and `s = r` it is `B₋`, by reflection. -/
def Pass (a N s : ℕ) (h u : ℝ) : ℝ :=
  -(gd ((a : ℝ) / N) (N * h))^[s] (turn (N * h) + u) - turn (N * h)

/-- The text's `H(u)` at the step size `N h`. -/
def humpAt (N : ℕ) (h u : ℝ) : ℝ := hump (Real.exp (-turn (N * h))) u

/-- The text's `R = t + u + d(t + u)`. -/
def base (N : ℕ) (h u : ℝ) : ℝ := turn (N * h) + u + tail (N * h) (turn (N * h) + u)

/-- The accumulated error of a passage. -/
def err (a N s : ℕ) (h u : ℝ) : ℝ := run (N * h) h (base N h u) (idxList a N (s - 1)) 0

/-- The offsets at which the estimates of Section 4 hold. -/
def Adm (N : ℕ) (h u : ℝ) : Prop := -(1 / 4) ≤ u ∧ -(17 / 50) ≤ band N h + humpAt N h u

variable {a N s : ℕ} {h u : ℝ}

theorem humpAt_eq (hN : 3 ≤ N) (hh : 6 ≤ h) (u : ℝ) :
    humpAt N h u = tail (N * h) (turn (N * h)) - tail (N * h) (turn (N * h) + u) - u :=
  hump_eq (by linarith [eta_ge hN hh]) u

theorem base_eq (hN : 3 ≤ N) (hh : 6 ≤ h) (u : ℝ) :
    base N h u = turn (N * h) + tail (N * h) (turn (N * h)) - humpAt N h u := by
  rw [humpAt_eq hN hh, base]; ring

theorem sub_base_eq (hN : 3 ≤ N) (hh : 6 ≤ h) (u : ℝ) :
    h - base N h u = turn (N * h) + (band N h + humpAt N h u) := by
  rw [base_eq hN hh, band]; ring

theorem humpAt_quad (hN : 3 ≤ N) (hh : 6 ≤ h) (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) :
    u - 28 / 25 * u ^ 2 ≤ humpAt N h u ∧ humpAt N h u ≤ u - 2 / 5 * u ^ 2 :=
  hump_quad (Real.exp_pos _).le (exp_neg_turn_lt (eta_ge hN hh)).le h2 h3

theorem humpAt_le_self (hN : 3 ≤ N) (hh : 6 ≤ h) (h2 : -(1 / 4) ≤ u) : humpAt N h u ≤ u :=
  hump_le_self (Real.exp_pos _).le (exp_neg_turn_lt (eta_ge hN hh)).le h2

theorem humpAt_le (hN : 3 ≤ N) (hh : 6 ≤ h) (h2 : -(1 / 4) ≤ u) : humpAt N h u ≤ 2 / 5 :=
  hump_le_two_fifths (Real.exp_pos _).le (exp_neg_turn_lt (eta_ge hN hh)).le h2

/-- `H(u) + u` increases. -/
theorem humpAt_add_mono (hN : 3 ≤ N) (hh : 6 ≤ h) {u' : ℝ} (huu : u ≤ u') :
    humpAt N h u + u ≤ humpAt N h u' + u' := by
  rw [humpAt_eq hN hh, humpAt_eq hN hh]
  have := (tail_strictAnti (by linarith [eta_ge hN hh] : 0 < N * h)).antitone
    (by linarith : turn (N * h) + u ≤ turn (N * h) + u')
  linarith

theorem adm_of_mem (hN : 3 ≤ N) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) (h2 : -(1 / 4) ≤ u)
    (h3 : u ≤ 9 / 20) : Adm N h u := by
  refine ⟨h2, ?_⟩
  have := (humpAt_quad hN hh h2 h3).1
  nlinarith

/-- Offsets above `9 / 20`. The range here contains that of the text, which ends at the critical offset or at
`w + 0.42`. -/
theorem adm_of_le (hN : 3 ≤ N) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) (h2 : -(1 / 4) ≤ u)
    (h3 : u ≤ max (9 / 10) (band N h + 43 / 100)) : Adm N h u := by
  rcases le_total u (9 / 20) with h4 | h4
  · exact adm_of_mem hN hh hw h2 h4
  · refine ⟨h2, ?_⟩
    have h5 := (humpAt_quad (u := 9 / 20) hN hh (by norm_num) le_rfl).1
    have h6 := humpAt_add_mono hN hh h4
    rcases le_max_iff.1 h3 with h7 | h7 <;> linarith

/-! ## The size of the error -/

/-- The two amplitudes of the majorant (3). -/
theorem amplitude_le (hN : 3 ≤ N) (hh : 6 ≤ h) (hu : Adm N h u) :
    N * h * Real.exp (-base N h u) + N * h * Real.exp (-(h - base N h u)) ≤ 4252 / 1000 := by
  have hη := eta_ge hN hh
  have h1 := exp_neg_turn_lt hη
  have h0 := Real.exp_pos (-turn (N * h))
  have hB : N * h * Real.exp (-turn (N * h)) ≤ 2645 / 1000 := by
    rw [eta_mul_exp_turn (by linarith)]; nlinarith
  have h2 : N * h * Real.exp (-base N h u) ≤ 2645 / 1000 * (202 / 1000) := by
    have h3 : 8 / 5 ≤ tail (N * h) (turn (N * h)) - humpAt N h u := by
      linarith [(tail_turn_bounds hN hh).1, humpAt_le hN hh hu.1]
    have h4 : Real.exp (-base N h u) = Real.exp (-turn (N * h)) *
        Real.exp (-(tail (N * h) (turn (N * h)) - humpAt N h u)) := by
      rw [← Real.exp_add, base_eq hN hh]; congr 1; ring
    have h5 : Real.exp (-(tail (N * h) (turn (N * h)) - humpAt N h u)) ≤ 202 / 1000 := by
      refine (Real.exp_le_exp.2 (neg_le_neg h3)).trans ?_
      have h6 : Real.exp (8 / 5) = Real.exp (4 / 5) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h7 : (22254 / 10000 : ℝ) ≤ Real.exp (4 / 5) :=
        le_exp_of _ (by norm_num) 8 (by norm_num [Finset.sum_range_succ, Nat.factorial])
      rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num), h6]
      nlinarith
    rw [h4, ← mul_assoc]
    gcongr
  have h3 : N * h * Real.exp (-(h - base N h u)) ≤ 2645 / 1000 * (1405 / 1000) := by
    have h4 : Real.exp (-(h - base N h u)) = Real.exp (-turn (N * h)) *
        Real.exp (-(band N h + humpAt N h u)) := by
      rw [← Real.exp_add, sub_base_eq hN hh]; congr 1; ring
    have h5 : Real.exp (-(band N h + humpAt N h u)) ≤ 1405 / 1000 := by
      refine (Real.exp_le_exp.2 (by linarith [hu.2] : _ ≤ (17 / 50 : ℝ))).trans ?_
      exact exp_le_of _ (by norm_num) (by norm_num) 6 (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [h4, ← mul_assoc]
    gcongr
  linarith

theorem exp_delta_le : Real.exp (3 / 250) ≤ 10121 / 10000 :=
  exp_le_of _ (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Estimate (3), for the types from `j₀` on. -/
theorem wtSum_small (hN : 3 ≤ N) (hh : 6 ≤ h) (hu : Adm N h u) (l : List ℤ) (hl : l.Nodup) (j₀ : ℕ)
    (hs : ∀ k ∈ l, j₀ ≤ typ k) :
    Real.exp (3 / 250) * wtSum (N * h) h (base N h u) l ≤ 22 / 5 * Real.exp (-h) ^ j₀ := by
  have hη : 0 < N * h := by linarith [eta_ge hN hh]
  have h1 := wtSum_le (R := base N h u) hη (by linarith) l hl j₀ hs
  have h2 := amplitude_le hN hh hu
  have hε := exp_neg_lt hh
  have hε0 := Real.exp_pos (-h)
  set ε := Real.exp (-h)
  have h3 : ε ^ j₀ / (1 - ε) ≤ ε ^ j₀ * (400 / 399) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 < ε ^ j₀ := by positivity
    nlinarith
  calc Real.exp (3 / 250) * wtSum (N * h) h (base N h u) l
      ≤ 10121 / 10000 * (4252 / 1000 * (ε ^ j₀ * (400 / 399))) := by
        refine mul_le_mul exp_delta_le (h1.trans ?_) (wtSum_nonneg hη l) (by norm_num)
        have : 0 ≤ ε ^ j₀ / (1 - ε) := div_nonneg (by positivity) (by linarith)
        gcongr
    _ ≤ _ := by
        have : 0 < ε ^ j₀ := by positivity
        nlinarith

theorem small_eps (hh : 6 ≤ h) : 22 / 5 * Real.exp (-h) < 11 / 1000 := by linarith [exp_neg_lt hh]

/-- The list of a passage satisfies the smallness condition of the run estimates. -/
theorem wtSum_passage (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h) (hu : Adm N h u) {i : ℕ} (hi : i < s) :
    Real.exp (3 / 250) * wtSum (N * h) h (base N h u) (idxList a N i) ≤ 22 / 5 * Real.exp (-h) := by
  have := wtSum_small hN hh hu _ (idxList_nodup hT.red (hi.trans hT.lt)) 1 (hT.typ_pos hi)
  rwa [pow_one] at this

theorem zero_add_small (hh : 6 ≤ h) {x : ℝ} (hx : x ≤ 22 / 5 * Real.exp (-h)) : |(0 : ℝ)| + x ≤ 3 / 250 := by
  rw [abs_zero, zero_add]; linarith [small_eps hh]

/-- The exact form of the passage. -/
theorem pass_eq' (hT : IsTurn a N s) (h u : ℝ) :
    Pass a N s h u = h - base N h u - turn (N * h) - err a N s h u := by
  have hN : 0 < N := hT.pos.trans hT.lt
  have h1 := iterate_eq_run (a := a) hN h (turn (N * h) + u) (s - 1)
  rw [Nat.sub_add_cancel hT.pos, hT.idx_eq] at h1
  rw [Pass, h1, err, base]; push_cast; ring

/-- The identity behind (2). -/
theorem pass_eq (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h) (u : ℝ) :
    Pass a N s h u = band N h + humpAt N h u - err a N s h u := by
  rw [pass_eq' hT]; linarith [sub_base_eq hN hh u]

theorem abs_err_le (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h) (hu : Adm N h u) :
    |err a N s h u| ≤ 22 / 5 * Real.exp (-h) := by
  have hη : 0 < N * h := by linarith [eta_ge hN hh]
  have h1 := wtSum_passage hT hN hh hu (i := s - 1) (by have := hT.pos; omega)
  have h2 := abs_run_sub_le hη _ (zero_add_small hh h1)
  rw [sub_zero] at h2
  exact h2.trans h1

/-- The product of the factors `1 - D` over the intermediate points of a passage. -/
def prodQ (a N s : ℕ) (h u : ℝ) : ℝ := runD (N * h) h (base N h u) (idxList a N (s - 1)) 0

/-- Estimate (4) for the product `Q`. -/
theorem prodQ_bounds (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h) (hu : Adm N h u) :
    1 - 22 / 5 * Real.exp (-h) ≤ prodQ a N s h u ∧ prodQ a N s h u ≤ 1 := by
  have hη : 0 < N * h := by linarith [eta_ge hN hh]
  have h1 := wtSum_passage hT hN hh hu (i := s - 1) (by have := hT.pos; omega)
  obtain ⟨h2, h3, -⟩ := runD_bounds hη (by norm_num) _ (zero_add_small hh h1)
  exact ⟨by unfold prodQ; linarith, h3⟩

/-- Formula (4) for the derivative in the offset. -/
theorem hasDerivAt_pass (hT : IsTurn a N s) (h u : ℝ) :
    HasDerivAt (Pass a N s h) ((den (N * h) (turn (N * h) + u) - 1) * prodQ a N s h u) u := by
  have h1 := (hasDerivAt_iterate ((a : ℝ) / N) (N * h) s (turn (N * h) + u)).comp u
    ((hasDerivAt_id' u).const_add (turn (N * h)))
  refine (h1.fun_neg.sub_const (turn (N * h))).congr_deriv ?_
  have h2 := slopes_eq_runD (a := a) (hT.pos.trans hT.lt) h (turn (N * h) + u) (s - 1)
  rw [Nat.sub_add_cancel hT.pos] at h2
  rw [h2, prodQ, base]; ring

/-! ## The derivative in the step size -/

theorem weighted_sum_le {x : ℝ} (hx : 0 < x) (hx1 : x < 1 / 400) (M : ℕ) :
    ∑ j ∈ Finset.Ico 1 M, ((j : ℝ) + 13 / 6) * x ^ j ≤ 16 / 5 * x := by
  have h1 : ∀ n : ℕ, (n : ℝ) + 19 / 6 ≤ 19 / 6 * 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  rw [Finset.sum_Ico_eq_sum_range]
  have h2 : ∀ n ∈ Finset.range (M - 1), (((1 + n : ℕ) : ℝ) + 13 / 6) * x ^ (1 + n) ≤
      19 / 6 * x * (2 * x) ^ n := by
    intro n _
    have h3 := h1 n
    have h4 : 0 < x ^ n := by positivity
    calc (((1 + n : ℕ) : ℝ) + 13 / 6) * x ^ (1 + n) = (n + 19 / 6) * (x * x ^ n) := by
          rw [pow_add, pow_one]; push_cast; ring
      _ ≤ 19 / 6 * 2 ^ n * (x * x ^ n) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have h3 := geom_Ico_le (by linarith : 0 ≤ 2 * x) (by linarith) 0 (M - 1)
  rw [← Finset.range_eq_Ico, pow_zero] at h3
  have h4 : 1 / (1 - 2 * x) ≤ 200 / 199 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h5 := h3.trans h4
  have h6 : 0 < 19 / 6 * x := by positivity
  nlinarith

theorem hasDerivAt_base (hN : 3 ≤ N) (hh : 6 ≤ h) (u : ℝ) : HasDerivAt (fun h => base N h u)
    (turnD N h + (tail (N * h) (turn (N * h) + u) / h - den (N * h) (turn (N * h) + u) * turnD N h)) h := by
  have h1 := (hasDerivAt_turn hN hh).add_const u
  exact h1.fun_add (hasDerivAt_tail_move (by linarith) h1)

theorem tail_lt_three (hN : 3 ≤ N) (hh : 6 ≤ h) (h2 : -(1 / 4) ≤ u) :
    tail (N * h) (turn (N * h) + u) < 3 := by
  have h3 := humpAt_eq hN hh (-(1 / 4))
  have h4 := (humpAt_quad (u := -(1 / 4)) hN hh le_rfl (by norm_num)).1
  have h5 := (tail_strictAnti (by linarith [eta_ge hN hh] : 0 < N * h)).antitone
    (by linarith : turn (N * h) + -(1 / 4) ≤ turn (N * h) + u)
  have h6 := (tail_turn_bounds hN hh).2
  norm_num at h4
  linarith

/-- Section 4: the derivative in the step size, up to the propagated error. -/
theorem hasDerivAt_pass_param (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h)
    (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) : ∃ B' : ℝ, HasDerivAt (fun h => Pass a N s h u) B' h ∧
      |B' - (1 - tail (N * h) (turn (N * h) + u) / h + (den (N * h) (turn (N * h) + u) - 2) * turnD N h)|
        ≤ 14 * Real.exp (-h) := by
  have hη := eta_ge hN hh
  have hN0 : (0 : ℝ) < N := by have : (3 : ℝ) ≤ N := by exact_mod_cast hN
                               linarith
  have hu := adm_of_mem hN hh hw h2 h3
  have hb := hasDerivAt_base hN hh u
  have hs1 := wtSum_passage hT hN hh hu (i := s - 1) (by have := hT.pos; omega)
  obtain ⟨d1, d2⟩ := den_bounds hη h2 h3
  obtain ⟨t1, t2⟩ := turnD_bounds hN hh
  have t3 := tail_lt_three hN hh h2
  have t4 : 0 < tail (N * h) (turn (N * h) + u) := tail_pos (by linarith) _
  set R' := turnD N h + (tail (N * h) (turn (N * h) + u) / h - den (N * h) (turn (N * h) + u) * turnD N h)
    with hR'
  have hR1 : |R'| ≤ 1 := by
    have e1 : tail (N * h) (turn (N * h) + u) / h ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have e2 : 0 < tail (N * h) (turn (N * h) + u) / h := by positivity
    have e3 : (den (N * h) (turn (N * h) + u) - 1) * turnD N h ≤ 157 / 100 * (23 / 100) :=
      mul_le_mul (by linarith) t2.le t1.le (by norm_num)
    have e4 : 0 < (den (N * h) (turn (N * h) + u) - 1) * turnD N h := mul_pos (by linarith) t1
    have e5 : R' = tail (N * h) (turn (N * h) + u) / h - (den (N * h) (turn (N * h) + u) - 1) * turnD N h := by
      rw [hR']; ring
    rw [e5, abs_le]; constructor <;> linarith
  obtain ⟨E', hE, hE'⟩ := hasDerivAt_run_param hN0 (by linarith : 0 < h) (δ := 3 / 250) (by norm_num) hb
    (idxList a N (s - 1)) (hasDerivAt_const h (0 : ℝ)) (zero_add_small hh hs1)
  have hfun : (fun h => Pass a N s h u) = fun h => h - base N h u - turn (N * h) - err a N s h u :=
    funext fun h => pass_eq' hT h u
  refine ⟨1 - R' - turnD N h - E', ?_, ?_⟩
  · rw [hfun]
    exact (((hasDerivAt_id' h).fun_sub hb).fun_sub (hasDerivAt_turn hN hh)).fun_sub hE
  · have e1 : 1 - R' - turnD N h - E' - (1 - tail (N * h) (turn (N * h) + u) / h +
        (den (N * h) (turn (N * h) + u) - 2) * turnD N h) = -E' := by rw [hR']; ring
    rw [e1, abs_neg]
    refine hE'.trans ?_
    rw [abs_zero, zero_add]
    have hnod : (idxList a N (s - 1)).Nodup := idxList_nodup hT.red (by have := hT.lt; omega)
    have hty := hT.typ_pos (i := s - 1) (by have := hT.pos; omega)
    set l := idxList a N (s - 1)
    have hε := exp_neg_lt hh
    have hε0 := Real.exp_pos (-h)
    calc (l.map fun k => Real.exp (3 / 250) * wt (N * h) h (base N h u) k * (1 / h + |(k : ℝ)| + |R'|)).sum
        = ∑ k ∈ l.toFinset, Real.exp (3 / 250) * wt (N * h) h (base N h u) k * (1 / h + |(k : ℝ)| + |R'|) :=
          (List.sum_toFinset _ hnod).symm
      _ ≤ ∑ k ∈ l.toFinset, Real.exp (3 / 250) * (wt (N * h) h (base N h u) k * ((typ k : ℝ) + 13 / 6)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h5 := (wt_pos (h := h) (R := base N h u) (by linarith : 0 < N * h) k)
          have h6 : 1 / h ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hh
          have h7 : |(k : ℝ)| ≤ typ k + 1 := by
            have : |k| ≤ typ k + 1 := by
              unfold typ; split_ifs with h0
              · rw [abs_of_nonneg h0]; omega
              · rw [abs_of_neg (by omega)]; omega
            exact_mod_cast this
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h5.le) (Real.exp_pos _).le
          linarith
      _ = Real.exp (3 / 250) * ∑ k ∈ l.toFinset, wt (N * h) h (base N h u) k * ((typ k : ℝ) + 13 / 6) := by
          rw [Finset.mul_sum]
      _ ≤ 10121 / 10000 * (4252 / 1000 * (16 / 5 * Real.exp (-h))) := by
          refine mul_le_mul exp_delta_le ?_ (Finset.sum_nonneg fun k _ => mul_nonneg
            (wt_pos (by linarith) k).le (by positivity)) (by norm_num)
          refine (sum_wt_le (by linarith) l.toFinset 1 (fun k hk => hty k (List.mem_toFinset.1 hk))
            (fun j => (j : ℝ) + 13 / 6) (fun j => by positivity) (weighted_sum_le hε0 hε)).trans ?_
          have := amplitude_le hN hh hu
          gcongr
      _ ≤ _ := by nlinarith

/-- Section 4: the passage increases with the step size. -/
theorem pass_param_ge (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h) (hw : -(1 / 50) ≤ band N h) {h' : ℝ}
    (hhh : h ≤ h') (h2 : -(1 / 4) ≤ u) (h3 : u ≤ 9 / 20) :
    29 / 100 * (h' - h) ≤ Pass a N s h' u - Pass a N s h u := by
  have hkey : ∀ x ∈ Icc h h', ∃ B' : ℝ, HasDerivAt (fun h => Pass a N s h u) B' x ∧ 29 / 100 ≤ B' := by
    intro x hx
    have hx6 : 6 ≤ x := hh.trans hx.1
    have hwx : -(1 / 50) ≤ band N x := hw.trans ((band_strictMono hN).monotoneOn hh hx6 hx.1)
    obtain ⟨B', hB, hB'⟩ := hasDerivAt_pass_param hT hN hx6 hwx h2 h3
    refine ⟨B', hB, ?_⟩
    obtain ⟨d1, d2⟩ := den_bounds (eta_ge hN hx6) h2 h3
    obtain ⟨t1, t2⟩ := turnD_bounds hN hx6
    have t3 := tail_lt_three hN hx6 h2
    have e1 : tail (N * x) (turn (N * x) + u) / x ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have e2 := (abs_le.1 hB').1
    have e3 := exp_neg_lt hx6
    nlinarith
  choose! B' hB hB' using hkey
  exact (convex_Icc h h').mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hB x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hB x (interior_subset hx)).deriv]; exact hB' x (interior_subset hx))
    h ⟨le_rfl, hhh⟩ h' ⟨hhh, le_rfl⟩ hhh

/-! ## The positions along a passage -/

/-- Section 4: the visits of a passage are far from the turning points, on the side given by the sign of the
index. -/
theorem position (hT : IsTurn a N s) (hN : 3 ≤ N) (hh : 6 ≤ h) (hu : Adm N h u) {i : ℕ} (hi : 0 < i)
    (his : i < s) :
    (0 ≤ idx a N i → turn (N * h) + h + 3 / 2 < (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u)) ∧
      (idx a N i < 0 → (gd ((a : ℝ) / N) (N * h))^[i] (turn (N * h) + u) < -(turn (N * h) + h - 2 / 5)) := by
  have hη := eta_ge hN hh
  have h1 := iterate_eq_run (a := a) (hT.pos.trans hT.lt) h (turn (N * h) + u) (i - 1)
  rw [Nat.sub_add_cancel hi, show turn (N * h) + u + tail (N * h) (turn (N * h) + u) = base N h u from rfl] at h1
  have h2 := wtSum_passage hT hN hh hu (i := i - 1) (by omega)
  have h3 := abs_run_sub_le (by linarith) _ (zero_add_small hh h2)
  rw [sub_zero] at h3
  obtain ⟨h4, h5⟩ := abs_le.1 (h3.trans h2)
  have h6 := small_eps hh
  have h7 := hT.typ_pos his _ (mem_idxList.2 ⟨i, hi, le_rfl, rfl⟩)
  have hR := base_eq hN hh u
  have hm := sub_base_eq hN hh u
  have hH := humpAt_le hN hh hu.1
  have hd := (tail_turn_bounds hN hh).1
  have hu2 := hu.2
  rw [h1]

  constructor
  · intro h0
    have h8 : 1 ≤ idx a N i := by unfold typ at h7; rw [ite_eq_left h0] at h7; omega
    have h9 : (1 : ℝ) ≤ idx a N i := by exact_mod_cast h8
    have h10 : 1 * h ≤ idx a N i * h := by gcongr
    linarith
  · intro h0
    have h8 : idx a N i ≤ -2 := by unfold typ at h7; rw [ite_eq_right (by omega)] at h7; omega
    have h9 : (idx a N i : ℝ) ≤ -2 := by exact_mod_cast h8
    have h10 : idx a N i * h ≤ -2 * h := by gcongr
    linarith

end LogisticCycles
