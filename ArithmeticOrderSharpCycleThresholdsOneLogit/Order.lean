/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Offsets
public import ArithmeticOrderSharpCycleThresholdsOneLogit.Pairs

/-!
# The displacements of two labels at a common step size

Estimate (10) of Section 9, and the complete order of the thresholds.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

variable {a a' N r r' p M : ℕ} {h u : ℝ}

/-- The derivative of a passage near zero offset, as in (9). -/
theorem Big.pass_transmit (G : Big N h) {s : ℕ} (hT : IsTurn a N s) {x y : ℝ} (hx : |x| ≤ 24 * Real.exp (-h))
    (hy : |y| ≤ 24 * Real.exp (-h)) :
    |Pass a N s h x - Pass a N s h y - (x - y)| ≤ 101 * Real.exp (-h) * |x - y| := by
  have h0 := Real.exp_pos (-h)
  have hε := G.eps
  have h1 := (convex_Icc (-(24 * Real.exp (-h))) (24 * Real.exp (-h))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Pass a N s h z - z)
    (f' := fun z => (den (N * h) (turn (N * h) + z) - 1) * prodQ a N s h z - 1) (C := 101 * Real.exp (-h))
    (fun z _ => ((hasDerivAt_pass hT h z).fun_sub (hasDerivAt_id' z)).hasDerivWithinAt)
    (fun z hz => by
      have hz' : |z| ≤ 24 * Real.exp (-h) := abs_le.2 hz
      obtain ⟨-, -, -, h4⟩ := G.adm hz'
      obtain ⟨q1, q2⟩ := prodQ_bounds hT G.three G.six h4
      have h5 := (abs_den_sub_two (by linarith [G.eta] : 18 ≤ N * h) (hz'.trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 4))
      have h6 := abs_le.1 h5
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith)
    (abs_le.1 hy) (abs_le.1 hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; ring

/-- The algebra of Section 11: the visits of the type `J` and the leading pairs give `A (2 B K + L)`. -/
theorem lead_algebra {A B f i i' j j' k k' l l' n n' K d d' : ℝ} (h1 : i + j = 1 - d) (h2 : i' + j' = 1 - d')
    (h3 : k + l = 1) (h4 : k' + l' = 1) (h5 : f * (n - n') = 2 * K) :
    A * (i - i') - B * (k - k') - f * (A * B) * n + (A * (j - j') - B * (l - l') - -f * (A * B) * n') =
      -(A * (2 * B * K + (d - d'))) := by
  linear_combination A * h1 - A * h2 - B * h3 + B * h4 - A * B * h5

/-- The collection of the error terms in (10). -/
theorem displace_sum {x y J D E₁ E₂ θ T₁ T₂ A B i k g n : ℝ} (h0 : 0 < x) (hx : x < 1 / 5900) (hy : 0 < y)
    (hJ1 : 1 ≤ J) (hD : D = -E₁ - E₂ + θ) (hθ : |θ| ≤ 101 * x * |E₁|)
    (e1 : |E₁ - y * T₁| ≤ (130 + 30 * (J + 1)) * (y * x)) (e2 : |E₂ - y * T₂| ≤ (130 + 30 * (J + 1)) * (y * x))
    (hT : T₁ = A * i - B * k - g * (A * B) * n) (hA0 : 0 < A) (hA : A < 271 / 1000) (hB0 : 0 < B)
    (hB : B < 2147 / 1000) (hi : |i| ≤ 1) (hk : |k| ≤ 1) (hg : |g| ≤ 1) (hn0 : 0 ≤ n) (hn : n ≤ 2 * (J - 1)) :
    |D + y * (T₁ + T₂)| ≤ (365 + 185 * (J + 1)) * (y * x) := by
  have hyx : 0 < y * x := mul_pos hy h0
  have hAB : A * B ≤ 582 / 1000 := by nlinarith
  have hAB0 : 0 < A * B := mul_pos hA0 hB0
  have t1 : |A * i| ≤ 271 / 1000 := by
    rw [abs_mul, abs_of_pos hA0]; nlinarith [abs_nonneg i]
  have t2 : |B * k| ≤ 2147 / 1000 := by
    rw [abs_mul, abs_of_pos hB0]; nlinarith [abs_nonneg k]
  have t3 : |g * (A * B) * n| ≤ 582 / 1000 * (2 * (J - 1)) := by
    rw [abs_mul, abs_mul, abs_of_pos hAB0, abs_of_nonneg hn0]
    have : |g| * (A * B) ≤ 1 * (582 / 1000) := by gcongr
    rw [one_mul] at this
    gcongr
  have t4 : |T₁| ≤ 9 / 100 + 1164 / 1000 * (J + 1) := by
    have a1 := abs_le.1 t1
    have a2 := abs_le.1 t2
    have a3 := abs_le.1 t3
    rw [hT, abs_le]; constructor <;> linarith
  have t5 : |E₁| ≤ y * (1 + 12 / 10 * (J + 1)) := by
    have a1 : |E₁| ≤ |E₁ - y * T₁| + |y * T₁| := by
      have := abs_add_le (E₁ - y * T₁) (y * T₁); rwa [sub_add_cancel] at this
    have a2 : |y * T₁| ≤ y * (9 / 100 + 1164 / 1000 * (J + 1)) := by
      rw [abs_mul, abs_of_pos hy]; gcongr
    have a3 : (130 + 30 * (J + 1)) * (y * x) ≤ (130 + 30 * (J + 1)) * (y * (1 / 5900)) := by gcongr
    nlinarith
  have t6 : |θ| ≤ (101 + 1212 / 10 * (J + 1)) * (y * x) := by
    refine hθ.trans ?_
    calc _ ≤ 101 * x * (y * (1 + 12 / 10 * (J + 1))) := by gcongr
      _ = _ := by ring
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 t6
  rw [hD, abs_le]
  constructor <;> nlinarith

/-- Estimate (10): the difference of the two displacements at a common step size. -/
theorem Big.displacement (G : Big N h) (P : IsPair a a' r r' N p M) (hu : |u| ≤ 24 * Real.exp (-h))
    (hv : |Pass a N (N - r) h u| ≤ 24 * Real.exp (-h)) (hv' : |Pass a' N (N - r') h u| ≤ 24 * Real.exp (-h)) :
    |Ret a N r h u - Ret a' N r' h u - Real.exp (-h) ^ cutoff a a' N M *
      (factorA N h * (2 * factorB N h * coefK a a' N p M + coefL a a' N M))| ≤
      (365 + 185 * ((cutoff a a' N M : ℝ) + 1)) * Real.exp (-h) ^ (cutoff a a' N M + 1) := by
  obtain ⟨X, X', hM, hp, h2p, hJ1, hne, hJN, hJM⟩ := P.facts
  have hlow1 : cutoff a a' N M ≤ a ∧ cutoff a a' N M ≤ N - a := by unfold cutoff low; omega
  have hlow2 : cutoff a a' N M ≤ a' ∧ cutoff a a' N M ≤ N - a' := by unfold cutoff low; omega
  have hL : (coefL a a' N M : ℝ) = (if cutoff a a' N M = low a N then 1 else 0) -
      (if cutoff a a' N M = low a' N then 1 else 0) := by unfold coefL; push_cast; rfl
  have hK : (coefK a a' N p M : ℝ) = if cutoff a a' N M + 1 = M then (M : ℝ) - 2 * p else 0 := by
    unfold coefK
    by_cases h : cutoff a a' N M + 1 = M
    · rw [ite_eq_left h, ite_eq_left (by omega : cutoff a a' N M = M - 1)]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ cutoff a a' N M = M - 1)]; norm_num
  obtain ⟨J, hJ⟩ : ∃ J, J = cutoff a a' N M := ⟨_, rfl⟩
  rw [← hJ] at hJ1 hJN hJM hlow1 hlow2 hL hK ⊢
  have ha := X.red.2.2.1
  have ha' := X'.red.2.2.1
  have hj := jump_of_simplest X' P.2.2.1 P.2.2.2 (by omega) hp hJM (by omega : J + 1 < N)
  have hjc := hj.compl X X' (by omega)
  have hcount : ((if J + 1 = M then (1 : ℤ) else 0 : ℤ) : ℝ) *
      ((leadCount J ((visits a N r).toFinset ∩ (visits a' N r').toFinset) : ℝ) -
      leadCount J ((visits (N - a) N (N - r)).toFinset ∩ (visits (N - a') N (N - r')).toFinset)) =
      2 * coefK a a' N p M := by
    rw [hK]
    by_cases h : J + 1 = M
    · rw [ite_eq_left h, ite_eq_left h,
        leadCount_sub X X' P.2.2.1 P.2.2.2 hM hp h (by omega) hlow1.1 hlow1.2 hlow2.1 hlow2.2]
      push_cast; ring
    · rw [ite_eq_right h, ite_eq_right h]; simp
  generalize (if J + 1 = M then (1 : ℤ) else 0) = f at *
  have e1 := G.passage_compare X X' hj hJ1 (by omega) hlow1.1 hlow1.2 hlow2.1 hlow2.2 hu
  have e2 := G.passage_compare X.compl X'.compl hjc hJ1 (by omega) hlow1.2 (by omega) hlow2.2 (by omega) hv
  rw [Nat.sub_sub_self X.lt.le, Nat.sub_sub_self X'.lt.le] at e2
  obtain ⟨c1, c2⟩ := X.count_top hlow1.1 hlow1.2 hJ1 (by omega) (by omega)
  obtain ⟨c3, c4⟩ := X'.count_top hlow2.1 hlow2.2 hJ1 (by omega) (by omega)
  have alg := lead_algebra (A := factorA N h) (B := factorB N h) c1 c3 c2 c4 hcount
  have hc := leadCount_le J hJ1 ((visits a N r).toFinset ∩ (visits a' N r').toFinset)
    fun k hk => X.visits_typ k (List.mem_toFinset.1 (Finset.mem_inter.1 hk).1)
  obtain ⟨b1, b2, b3, b4⟩ := G.factors
  have tr := G.pass_transmit X'.second hv hv'
  have p1 := pass_eq X.first G.three G.six u
  have p1' := pass_eq X'.first G.three G.six u
  have p2 := pass_eq X.second G.three G.six (Pass a N (N - r) h u)
  have p2' := pass_eq X'.second G.three G.six (Pass a N (N - r) h u)
  have hdiff : Pass a N (N - r) h u - Pass a' N (N - r') h u =
      -(err a N (N - r) h u - err a' N (N - r') h u) := by rw [p1, p1']; ring
  rw [hdiff, abs_neg] at tr
  rw [pow_succ] at e1 e2 ⊢
  have key := displace_sum (Real.exp_pos (-h)) G.eps (by positivity : 0 < Real.exp (-h) ^ J)
    (by exact_mod_cast hJ1 : (1 : ℝ) ≤ J) (D := Ret a N r h u - Ret a' N r' h u)
    (θ := Pass (N - a') N r' h (Pass a N (N - r) h u) - Pass (N - a') N r' h (Pass a' N (N - r') h u) -
      -(err a N (N - r) h u - err a' N (N - r') h u))
    (by unfold Ret; linear_combination p2 - p2') tr e1 e2 rfl (by linarith) b4 (by linarith) b2
    (abs_ind_sub _ _ _) (abs_ind_sub _ _ _) (by exact_mod_cast hj.small) (Nat.cast_nonneg _) hc
  rw [hL]
  refine le_trans (le_of_eq ?_) key
  congr 1
  have : factorA N h * (2 * factorB N h * coefK a a' N p M + ((if J = low a N then 1 else 0) -
      (if J = low a' N then 1 else 0))) = -(-(factorA N h * (2 * factorB N h * coefK a a' N p M +
        ((if J = low a N then 1 else 0) - (if J = low a' N then 1 else 0))))) := by ring
  rw [this, ← alg]
  push_cast
  simp only [ind]
  ring

/-- Estimate (8) for the other label. -/
theorem FoldAt.offset_other (X : Ctx a N r) (X' : Ctx a' N r') (G : Big N h) (hF : FoldAt a N r h u) :
    |u| ≤ 24 * Real.exp (-h) ∧ |Pass a N (N - r) h u| ≤ 24 * Real.exp (-h) ∧
      |Pass a' N (N - r') h u| ≤ 24 * Real.exp (-h) := by
  have h0 := Real.exp_pos (-h)
  obtain ⟨h1, h2⟩ := hF.offsets X
  have h3 : |u| ≤ 24 * Real.exp (-h) := by linarith
  have hadm := (G.adm h3).2.2.2
  have h4 := abs_le.1 (abs_err_le X.first G.three G.six hadm)
  have h5 := abs_le.1 (abs_err_le X'.first G.three G.six hadm)
  refine ⟨h3, by linarith, ?_⟩
  have p1 := pass_eq X.first G.three G.six u
  have p1' := pass_eq X'.first G.three G.six u
  have h6 := abs_le.1 h2
  rw [abs_le]; constructor <;> linarith

/-- The offsets of (8) are in the domain of the return map. -/
theorem Big.mem_dom (G : Big N h) (hu : |u| ≤ 24 * Real.exp (-h)) (hv : |Pass a N (N - r) h u| ≤ 24 * Real.exp (-h)) :
    u ∈ Dom a N r h := by
  obtain ⟨-, h1, h2, -⟩ := G.adm hu
  exact ⟨h1, h2, (G.adm hv).2.1⟩

/-- Section 5: above the diagonal means past the fold. -/
theorem FoldAt.lt_of_ret_gt (X : Ctx a N r) (hF : FoldAt a N r h u) {h' b : ℝ} (G : Big N h')
    (hb : b ∈ Dom a N r h') (hgt : b < Ret a N r h' b) : h < h' := by
  have hw := (G.adm (x := 0) (by rw [abs_zero]; positivity)).1
  by_contra hlt
  rcases eq_or_lt_of_le (not_lt.1 hlt) with rfl | hlt
  · exact absurd (hF.le b hb) (not_le.2 hgt)
  · exact absurd (hF.lt_below X G.six hw hlt hb) (not_lt.2 hgt.le)

/-- The arithmetic of `κ` in Section 9. -/
theorem IsPair.kappa_cases (P : IsPair a a' r r' N p M) :
    (0 < kappa a a' N p M ∧ 0 ≤ coefK a a' N p M ∧ 1 ≤ 2 * coefK a a' N p M + coefL a a' N M ∧
      ¬ low a' N < min (M - 1) (low a N)) ∨
    (kappa a a' N p M = -1 ∧ coefK a a' N p M = 0 ∧ coefL a a' N M = -1 ∧ low a' N < min (M - 1) (low a N)) := by
  obtain ⟨X, X', hM, hp, h2p, hJ1, hne, hJN, hJM⟩ := P.facts
  unfold kappa coefK coefL
  have hJ : cutoff a a' N M = min (M - 1) (min (low a N) (low a' N)) := rfl
  generalize cutoff a a' N M = J at *
  split_ifs <;> omega

/-- The size of the leading coefficient beats the error of (10). -/
theorem Big.sign_bound (G : Big N h) (P : IsPair a a' r r' N p M) :
    (365 + 185 * ((cutoff a a' N M : ℝ) + 1)) * Real.exp (-h) < factorA N h := by
  obtain ⟨X, X', hM, hp, h2p, hJ1, hne, hJN, hJM⟩ := P.facts
  have h1 := G.mul_eps
  have h2 : (2 : ℝ) * (cutoff a a' N M + 1) ≤ N := by exact_mod_cast hJN
  have h3 := G.eps
  have h4 := G.factors.2.2.1
  have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-h)).le
  linarith

/-- Section 12 for `N ≥ 7`: the sign of the gap. -/
theorem IsPair.fold_sign (P : IsPair a a' r r' N p M) (hN : 7 ≤ N) {h' u' : ℝ} (hF : FoldAt a N r h u)
    (hF' : FoldAt a' N r' h' u') :
    (0 < kappa a a' N p M → h < h') ∧ (kappa a a' N p M < 0 → h' < h) := by
  obtain ⟨X, X', -⟩ := P.facts
  have G := hF.big X hN
  have G' := hF'.big X' hN
  constructor
  · intro hκ
    rcases P.kappa_cases with ⟨-, h2, h3, -⟩ | ⟨h1, -⟩
    · obtain ⟨o1, o2, o3⟩ := hF'.offset_other X' X G'
      have key := (abs_le.1 (G'.displacement P o1 o3 o2)).1
      have hs := G'.sign_bound P
      obtain ⟨b1, b2, b3, b4⟩ := G'.factors
      refine hF.lt_of_ret_gt X G' (G'.mem_dom o1 o3) ?_
      have h2R : (0 : ℝ) ≤ coefK a a' N p M := by exact_mod_cast h2
      have h3R : (1 : ℝ) ≤ 2 * coefK a a' N p M + coefL a a' N M := by exact_mod_cast h3
      have h4 : 1 ≤ 2 * factorB N h' * coefK a a' N p M + coefL a a' N M := by nlinarith
      have h5 : factorA N h' ≤ factorA N h' * (2 * factorB N h' * coefK a a' N p M + coefL a a' N M) :=
        le_mul_of_one_le_right (by linarith) h4
      have hpow : 0 < Real.exp (-h') ^ cutoff a a' N M := by positivity
      rw [pow_succ] at key
      have h6 := mul_lt_mul_of_pos_left (hs.trans_le h5) hpow
      have := hF'.fix
      linarith
    · omega
  · intro hκ
    rcases P.kappa_cases with ⟨h1, -⟩ | ⟨-, h2, h3, -⟩
    · omega
    · obtain ⟨o1, o2, o3⟩ := hF.offset_other X X' G
      have key := (abs_le.1 (G.displacement P o1 o2 o3)).2
      have hs := G.sign_bound P
      refine hF'.lt_of_ret_gt X' G (G.mem_dom o1 o3) ?_
      rw [h2, h3] at key
      have hpow : 0 < Real.exp (-h) ^ cutoff a a' N M := by positivity
      rw [pow_succ] at key
      have h6 := mul_lt_mul_of_pos_left hs hpow
      have := hF.fix
      push_cast at key
      linarith

/-- A representative with `m(a) = 1` is the numerator `1`. -/
theorem IsRep.eq_one (h : IsRep a N r) (h1 : low a N = 1) : a = 1 ∧ r = 1 := by
  obtain ⟨⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ := h
  have ha : a = 1 ∨ a = N - 1 := by unfold low at h1; omega
  rcases ha with rfl | rfl
  · refine ⟨rfl, ?_⟩
    rw [one_mul] at h6
    have := Nat.ModEq.eq_of_lt_of_lt h6 (by omega) (by omega)
    exact this
  · exfalso
    have h9 : (N : ℤ) ∣ ((N - 1 : ℕ) : ℤ) * r - 1 := (Nat.modEq_iff_dvd.1 h6.symm).trans (by push_cast; exact dvd_rfl)
    have h10 : (N : ℤ) ∣ r + 1 := by
      have : (r : ℤ) + 1 = N * r - (((N - 1 : ℕ) : ℤ) * r - 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; exact dvd_sub (dvd_mul_right _ _) h9
    have := Int.le_of_dvd (by omega) h10
    omega

/-- The complete order: `κ` is not zero, and its sign is that of `E(a', N) - E(a, N)`. The threshold of `a'` is
the smaller one exactly when `m(a') < min(M - 1, m(a))`, and then `a' = N - m(a')`. -/
theorem complete_ordering (a a' r r' N p M : ℕ) (hpair : IsPair a a' r r' N p M) :
    kappa a a' N p M ≠ 0 ∧
    SignType.sign (threshold a' N - threshold a N) = SignType.sign (kappa a a' N p M) ∧
    (threshold a' N < threshold a N ↔ low a' N < min (M - 1) (low a N)) ∧
    (low a' N < min (M - 1) (low a N) → a' = N - low a' N) := by
  have P := hpair
  obtain ⟨X, X', hM, hp, h2p, hJ1, hne, hJN, hJM⟩ := P.facts
  have hc := P.kappa_cases
  have hκ : kappa a a' N p M ≠ 0 := by omega
  -- the order of the thresholds
  have hmain : (0 < kappa a a' N p M → threshold a N < threshold a' N) ∧
      (kappa a a' N p M < 0 → threshold a' N < threshold a N) := by
    rcases le_or_gt 7 N with hN | hN
    · obtain ⟨h, u, hF⟩ := exists_fold X
      obtain ⟨h', u', hF'⟩ := exists_fold X'
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have h1 := P.fold_sign hN hF hF'
      rw [hF.threshold_eq X, hF'.threshold_eq X']
      exact ⟨fun h => mul_lt_mul_of_pos_left (h1.1 h) hN0, fun h => mul_lt_mul_of_pos_left (h1.2 h) hN0⟩
    · -- below seven the first representative is one
      have hcop := X.red.2.2.2
      have hcop' := X'.red.2.2.2
      have ha := X.red.2.2.1
      have ha' := X'.red.2.2.1
      have hlow : low a N = 1 ∨ low a' N = 1 := by
        by_contra hcon
        have h6 : N = 6 := by unfold low at hcon hne; have := X.red.2.1; have := X'.red.2.1; omega
        subst h6
        have hh : (a = 2 ∨ a = 3 ∨ a = 4) := by unfold low at hcon; have := X.red.2.1; omega
        rcases hh with rfl | rfl | rfl <;> revert hcop <;> decide
      have h1 : a = 1 ∧ low a N = 1 := by
        rcases hlow with h | h
        · exact ⟨(P.1.eq_one h).1, h⟩
        · have := (P.2.1.eq_one h).2
          have := P.2.2.1
          have := P.1.2.2.1
          omega
      have h2 : ¬ low a' N < min (M - 1) (low a N) := by unfold low at *; have := X'.red.2.1; omega
      have h3 : 0 < kappa a a' N p M := by omega
      refine ⟨fun _ => ?_, fun h => by omega⟩
      rw [h1.1]
      refine (extreme_numerators N X.three).2 a' ?_ ?_ hcop' <;> unfold low at hne h1 <;>
        have := X'.red.2.1 <;> omega
  refine ⟨hκ, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hκ with h | h
    · rw [sign_neg h, sign_neg (sub_neg.2 (hmain.2 h))]
    · rw [sign_pos h, sign_pos (sub_pos.2 (hmain.1 h))]
  · constructor
    · intro h
      by_contra hcon
      have : 0 < kappa a a' N p M := by omega
      exact absurd (hmain.1 this) (not_lt.2 h.le)
    · intro h; exact hmain.2 (by omega)
  · intro h
    have ha' := X'.red.2.2.1
    by_contra hcon
    have hlow : low a' N = a' := by unfold low at hcon ⊢; omega
    rw [hlow] at h
    -- otherwise a fraction with the denominator `a'` separates the endpoints
    have ha2 : 2 ≤ a' := by
      by_contra hlt
      have h1 : a' = 1 := by have := X'.red.2.1; omega
      have := (P.2.1.eq_one (by rw [hlow, h1])).2
      have := P.2.2.1
      have := P.1.2.2.1
      omega
    obtain ⟨c, hc'⟩ := X'.dvd
    have hrr : (r : ℤ) < r' := by exact_mod_cast P.2.2.1
    have ha2' : (2 : ℤ) ≤ a' := by exact_mod_cast ha2
    have hN0 : (0 : ℤ) < N := by have := X.three; omega
    have hc0 : 0 ≤ c := by
      by_contra hneg
      have : (0 : ℤ) ≤ a' * r' := by positivity
      have h1 : (N : ℤ) * c ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) hN0.le
      have := X.three
      omega
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
    have := P.2.2.2.2.2.2.2 b a' (by omega) (by
      have : (r : ℤ) * a' < b * N := by nlinarith
      exact_mod_cast this) (by
      have : (b : ℤ) * N < r' * a' := by linarith
      exact_mod_cast this)
    omega

/-- Two representatives with different inverses form a pair. -/
theorem exists_pair (h1 : IsRep a N r) (h2 : IsRep a' N r') (hrr : r < r') : ∃ p M, IsPair a a' r r' N p M := by
  obtain ⟨⟨p, M⟩, h, -⟩ := (simplest_fraction a a' r r' N h1 h2 hrr).1
  exact ⟨p, M, h1, h2, hrr, h⟩

/-- For `N ≥ 3` two thresholds with the same denominator are equal exactly for equal or complementary
numerators. -/
theorem equal_thresholds_iff (a a' N : ℕ) (hN : 3 ≤ N) (hred : Red a N) (hred' : Red a' N) :
    threshold a N = threshold a' N ↔ a = a' ∨ a + a' = N := by
  have hrep : ∀ a, Red a N → ∃ b r, IsRep b N r ∧ (b = a ∨ b = N - a) ∧ threshold b N = threshold a N := by
    intro a hred
    rcases representative_unique a N hN hred with ⟨⟨r, hr⟩, -⟩ | ⟨⟨r, hr⟩, -⟩
    · exact ⟨a, r, hr, Or.inl rfl, rfl⟩
    · exact ⟨N - a, r, hr, Or.inr rfl, (threshold_reflection a N hred).symm⟩
  have ha := hred.2.2.1
  have ha' := hred'.2.2.1
  constructor
  · intro h
    obtain ⟨b, r, hb, hba, hbt⟩ := hrep a hred
    obtain ⟨b', r', hb', hba', hbt'⟩ := hrep a' hred'
    have hne : ∀ {b b' r r' : ℕ}, IsRep b N r → IsRep b' N r' → r < r' → threshold b N ≠ threshold b' N := by
      intro b b' r r' h1 h2 h3 h4
      obtain ⟨p, M, P⟩ := exists_pair h1 h2 h3
      obtain ⟨h5, h6, -⟩ := complete_ordering b b' r r' N p M P
      rw [h4, sub_self, sign_zero] at h6
      exact h5 (sign_eq_zero_iff.1 h6.symm)
    have hrr : r = r' := by
      rcases lt_trichotomy r r' with h1 | h1 | h1
      · exact absurd (by rw [hbt, hbt', h]) (hne hb hb' h1)
      · exact h1
      · exact absurd (by rw [hbt, hbt', h]) (hne hb' hb h1)
    subst hrr
    have := isRep_inj hb hb'
    omega
  · rintro (rfl | h)
    · rfl
    · have : a' = N - a := by omega
      rw [this]; exact threshold_reflection a N hred

/-- For `N ≥ 3` there are `φ(N) / 2` distinct thresholds with denominator `N`. -/
theorem distinct_thresholds (N : ℕ) (hN : 3 ≤ N) :
    2 * {y : ℝ | ∃ a : ℕ, Red a N ∧ y = threshold a N}.ncard = N.totient := by
  classical
  set S := (Finset.range N).filter fun a => N.Coprime a with hS
  have hmem : ∀ a, a ∈ S ↔ Red a N := by
    intro a
    rw [hS, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, Nat.pos_of_ne_zero ?_, h1, h2.symm⟩
      rintro rfl
      rw [Nat.coprime_zero_right] at h2; omega
    · rintro ⟨-, -, h1, h2⟩; exact ⟨h1, h2.symm⟩
  have h1 : {y : ℝ | ∃ a : ℕ, Red a N ∧ y = threshold a N} = ((S.image fun a => threshold a N : Finset ℝ) : Set ℝ) := by
    ext y
    simp only [mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hmem]
    constructor <;> rintro ⟨a, h, h'⟩ <;> exact ⟨a, h, h'.symm⟩
  rw [h1, Set.ncard_coe_finset]
  have h2 : N.totient = S.card := rfl
  rw [h2, Finset.card_eq_sum_card_image (fun a => threshold a N) S, Finset.sum_congr rfl (g := fun _ => 2),
    Finset.sum_const, smul_eq_mul, mul_comm]
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
  have hred := (hmem a).1 ha
  have haN := hred.2.2.1
  have ha0 := hred.2.1
  have hne : a ≠ N - a := by
    intro h
    have h3 : a ∣ Nat.gcd a N := Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
    rw [hred.2.2.2] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have h3 : (S.filter fun b => threshold b N = threshold a N) = {a, N - a} := by
    ext b
    rw [Finset.mem_filter, hmem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, h⟩
      have := (equal_thresholds_iff b a N hN hb hred).1 h
      omega
    · rintro (rfl | rfl)
      · exact ⟨hred, rfl⟩
      · exact ⟨red_compl hred, (threshold_reflection a N hred).symm⟩
  rw [h3, Finset.card_pair hne]

end LogisticCycles
