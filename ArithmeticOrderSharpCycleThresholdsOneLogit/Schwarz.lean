/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ArithmeticOrderSharpCycleThresholdsOneLogit.Map
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Two inequalities in place of the Schwarzian derivative

The map has a negative Schwarzian derivative for `η > 4`. The proofs use this through two inequalities for the
iterates `G = F^n`, `n ≥ 1`, on an interval on which `G' ≠ 0`.

* For `x ≠ y`: `G'(x) G'(y) (x - y)² < (G(x) - G(y))²` (`slopes_mul_lt`).
* For fixed `y` the function `b ↦ G'(y) / (G(b) - G(y)) - 1 / (b - y)` is strictly increasing on the interval
  without the point `y`, also from one side of `y` to the other (`gauge_lt`).

Both pass to compositions at once. For the map itself the first one is an explicit inequality between hyperbolic
functions, and the second follows from it by differentiation in `b`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function Set Topology

/-! ## The first inequality for the map -/

/-- The elementary inequality `sinh v < v cosh v` for `v > 0`. -/
theorem sinh_lt_mul_cosh {v : ℝ} (hv : 0 < v) : Real.sinh v < v * Real.cosh v := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (x * Real.sinh x) x := fun x => by
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    refine this.congr_deriv ?_
    simp
  have hm : StrictMonoOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hd x).deriv]
    exact mul_pos hx (Real.sinh_pos_iff.2 hx)
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hv.le) hv
  simp at this
  exact this

theorem sig_eq (z : ℝ) : sig z = Real.exp (z / 2) / (2 * Real.cosh (z / 2)) := by
  rw [sig, Real.cosh_eq]
  have h1 : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (z / 2)
  have h4 := Real.exp_pos (-(z / 2))
  rw [h1]
  field_simp
  linear_combination -Real.exp (-(z / 2)) * h2

theorem sig_mul_eq (z : ℝ) : sig z * (1 - sig z) = 1 / (4 * Real.cosh (z / 2) ^ 2) := by
  rw [← sig_neg, sig_eq, sig_eq, neg_div, Real.cosh_neg]
  have h2 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h3 := (Real.cosh_pos (z / 2)).ne'
  field_simp
  linear_combination 4 * h2

theorem sig_sub_eq (x y : ℝ) :
    sig x - sig y = Real.sinh ((x - y) / 2) / (2 * (Real.cosh (x / 2) * Real.cosh (y / 2))) := by
  have h : ∀ z, sig z = 1 / 2 + Real.sinh (z / 2) / (2 * Real.cosh (z / 2)) := fun z => by
    rw [sig_eq, ← Real.cosh_add_sinh]
    have h3 := (Real.cosh_pos (z / 2)).ne'
    field_simp
  rw [h x, h y, sub_div, Real.sinh_sub]
  have h3 := (Real.cosh_pos (x / 2)).ne'
  have h4 := (Real.cosh_pos (y / 2)).ne'
  field_simp
  ring

/-- The algebra behind the first inequality. Here `cu, cv, sv` stand for `cosh u, cosh v, sinh v`. -/
theorem schwarz_algebra {η v cu cv sv : ℝ} (hη : 4 ≤ η) (hv : 0 < v) (h1 : v < sv) (h2 : sv < v * cv)
    (hcu : 1 ≤ cu) (hcv : 1 ≤ cv) (h : cv ≤ cu ∨ 2 + 2 * cv ≤ η) :
    0 < 4 * (v * cu - sv) * (v * cv - sv) + (η - 4) * (sv ^ 2 - v ^ 2) := by
  have h3 : 0 < sv ^ 2 - v ^ 2 := by nlinarith
  rcases h with h | h
  · have h4 : 0 < v * cu - sv := by nlinarith
    have h5 : 0 < v * cv - sv := by linarith
    have : 0 < 4 * (v * cu - sv) * (v * cv - sv) := by positivity
    have : 0 ≤ (η - 4) * (sv ^ 2 - v ^ 2) := mul_nonneg (by linarith) h3.le
    linarith
  · have h4 : (2 * cv - 2) * (sv ^ 2 - v ^ 2) ≤ (η - 4) * (sv ^ 2 - v ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h3.le
    have h5 : 4 * (v - sv) * (v * cv - sv) ≤ 4 * (v * cu - sv) * (v * cv - sv) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h6 : 4 * (v - sv) * (v * cv - sv) + (2 * cv - 2) * (sv ^ 2 - v ^ 2) =
        2 * (sv - v) ^ 2 * (cv + 1) := by ring
    have h7 : 0 < 2 * (sv - v) ^ 2 * (cv + 1) := by
      have : 0 < sv - v := by linarith
      positivity
    linarith

/-- The first inequality for the map itself: `x` and `y` have the same sign, or both slopes are at most zero. -/
theorem slope_mul_lt {q η x y : ℝ} (hη : 4 ≤ η) (hxy : y < x)
    (h : 0 ≤ x * y ∨ (slope η x ≤ 0 ∧ slope η y ≤ 0)) :
    slope η x * slope η y * (x - y) ^ 2 < (gd q η x - gd q η y) ^ 2 := by
  set u := (x + y) / 2 with hu
  set v := (x - y) / 2 with hv
  have hv0 : 0 < v := by rw [hv]; linarith
  have ex : x = u + v := by rw [hu, hv]; ring
  have ey : y = u - v := by rw [hu, hv]; ring
  set cx := Real.cosh (x / 2) with hcx
  set cy := Real.cosh (y / 2) with hcy
  have hcx0 : 0 < cx := Real.cosh_pos _
  have hcy0 : 0 < cy := Real.cosh_pos _
  have e1 : 2 * (cx * cy) = Real.cosh u + Real.cosh v := by
    have h1 : u = x / 2 + y / 2 := by rw [hu]; ring
    have h2 : v = x / 2 - y / 2 := by rw [hv]; ring
    rw [h1, h2, Real.cosh_add, Real.cosh_sub]; ring
  have half : ∀ z, 2 * Real.cosh (z / 2) ^ 2 = 1 + Real.cosh z := fun z => by
    have := Real.cosh_two_mul (z / 2)
    rw [mul_div_cancel₀ z (two_ne_zero), Real.sinh_sq] at this
    linarith
  have e2 : cx ^ 2 + cy ^ 2 = 1 + Real.cosh u * Real.cosh v := by
    have h1 := half x
    have h2 := half y
    rw [ex, Real.cosh_add] at h1
    rw [ey, Real.cosh_sub] at h2
    rw [← ex] at h1
    rw [← ey] at h2
    linarith
  have hsub : sig x - sig y = Real.sinh v / (2 * (cx * cy)) := sig_sub_eq x y
  have key := schwarz_algebra (η := η) (v := v) (cu := Real.cosh u) (cv := Real.cosh v) (sv := Real.sinh v)
    hη hv0 (Real.self_lt_sinh_iff.2 hv0) (sinh_lt_mul_cosh hv0) (Real.one_le_cosh u) (Real.one_le_cosh v) ?_
  · have hF : gd q η x - gd q η y = 2 * v - η * (sig x - sig y) := by unfold gd; rw [hv]; ring
    have hp : 0 < (2 * (cx * cy)) := by positivity
    have e3 : (gd q η x - gd q η y) ^ 2 - slope η x * slope η y * (x - y) ^ 2 =
        η / (2 * (cx * cy)) ^ 2 * (4 * (v * Real.cosh u - Real.sinh v) * (v * Real.cosh v - Real.sinh v) +
          (η - 4) * (Real.sinh v ^ 2 - v ^ 2)) := by
      rw [hF, hsub]
      unfold slope
      rw [sig_mul_eq, sig_mul_eq, ← hcx, ← hcy]
      have e4 : x - y = 2 * v := by rw [hv]; ring
      rw [e4]
      have e5 : 4 * (v * Real.cosh u - Real.sinh v) * (v * Real.cosh v - Real.sinh v) +
          (η - 4) * (Real.sinh v ^ 2 - v ^ 2) =
          4 * v ^ 2 * (cx ^ 2 + cy ^ 2) - 4 * v * Real.sinh v * (2 * (cx * cy)) + η * Real.sinh v ^ 2
            - η * v ^ 2 := by rw [e1, e2]; ring
      rw [e5]
      field_simp
      ring
    have : 0 < η / (2 * (cx * cy)) ^ 2 := by positivity
    have := mul_pos this key
    rw [← e3] at this
    linarith
  · by_cases hs : 0 ≤ x * y
    · left
      rw [Real.cosh_le_cosh, ← sq_le_sq]
      have : u ^ 2 - v ^ 2 = x * y := by rw [hu, hv]; ring
      linarith
    · right
      have h' := h.resolve_left hs
      -- one of the two points has absolute value at least `v`
      have large : ∀ z : ℝ, slope η z ≤ 0 → v ≤ |z| → 2 + 2 * Real.cosh v ≤ η := by
        intro z hz hvz
        have h1 : Real.cosh v ≤ Real.cosh z := by rwa [Real.cosh_le_cosh, abs_of_pos hv0]
        unfold slope at hz
        rw [sig_mul_eq] at hz
        have h2 := half z
        have h3 : 0 < Real.cosh (z / 2) ^ 2 := by positivity
        have h4 : 4 * Real.cosh (z / 2) ^ 2 ≤ η := by
          have : 1 ≤ η * (1 / (4 * Real.cosh (z / 2) ^ 2)) := by linarith
          rwa [mul_one_div, le_div_iff₀ (by positivity), one_mul] at this
        linarith
      rcases le_total 0 u with h0 | h0
      · exact large x h'.1 (by rw [ex]; exact le_trans (by linarith) (le_abs_self _))
      · exact large y h'.2 (by rw [ey]; exact le_trans (by linarith) (neg_le_abs _))

/-! ## The sign of a nonzero continuous function -/

theorem sign_const {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ContinuousOn f I)
    (h : ∀ z ∈ I, f z ≠ 0) : (∀ z ∈ I, 0 < f z) ∨ (∀ z ∈ I, f z < 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := hcon
  have hp : IsPreconnected I := hI.isPreconnected
  obtain ⟨z, hz, hz'⟩ := hp.intermediate_value hx hy hf ⟨hx', hy'⟩
  exact h z hz hz'

/-- On an interval without critical points the first inequality holds for all pairs. -/
theorem slope_mul_lt_on {q η : ℝ} (hη : 4 < η) {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ z ∈ I, slope η z ≠ 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    slope η x * slope η y * (x - y) ^ 2 < (gd q η x - gd q η y) ^ 2 := by
  have key : ∀ x ∈ I, ∀ y ∈ I, y < x →
      slope η x * slope η y * (x - y) ^ 2 < (gd q η x - gd q η y) ^ 2 := by
    intro x hx y hy hxy
    refine slope_mul_lt hη.le hxy ?_
    by_cases hs : 0 ≤ x * y
    · exact Or.inl hs
    · right
      have h0 : (0 : ℝ) ∈ I := by
        refine hI.out hy hx ⟨?_, ?_⟩ <;> nlinarith
      have h1 : slope η 0 < 0 := by unfold slope; rw [sig_zero]; linarith
      rcases sign_const hI (continuous_slope η).continuousOn h with h2 | h2
      · exact absurd (h2 0 h0) (not_lt.2 h1.le)
      · exact ⟨(h2 x hx).le, (h2 y hy).le⟩
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · have := key y hy x hx h1
    nlinarith
  · exact key x hx y hy h1

/-! ## The second inequality for the map -/

/-- The function `b ↦ G'(y) / (G(b) - G(y)) - 1 / (b - y)`, where `d` stands for `G'(y)`. -/
def gauge (d : ℝ) (G : ℝ → ℝ) (y b : ℝ) : ℝ := d / (G b - G y) - 1 / (b - y)

/-- The limit of the gauge at `y` is `-G''(y) / (2 G'(y))`. -/
theorem tendsto_gauge {G G' : ℝ → ℝ} {c y : ℝ} (hG : ∀ z, HasDerivAt G (G' z) z)
    (hG' : HasDerivAt G' c y) (hy : G' y ≠ 0) :
    Tendsto (gauge (G' y) G y) (𝓝[≠] y) (𝓝 (-c / (2 * G' y))) := by
  -- the numerator divided by `(b - y)²`
  have h1 : Tendsto (fun b => (G' y * (b - y) - (G b - G y)) / (b - y) ^ 2) (𝓝[≠] y) (𝓝 (-c / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun b => G' y - G' b) (g' := fun b => 2 * (b - y))
      ?_ ?_ ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun b => ?_
      have := (((hasDerivAt_id b).sub_const y).const_mul (G' y)).fun_sub ((hG b).sub_const (G y))
      simpa using this
    · refine Eventually.of_forall fun b => ?_
      have := ((hasDerivAt_id b).sub_const y).fun_pow 2
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hb)
    · have h : ContinuousAt (fun b => G' y * (b - y) - (G b - G y)) y :=
        ((continuousAt_id.sub continuousAt_const).const_mul _).sub ((hG y).continuousAt.sub continuousAt_const)
      have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))
      simpa using this
    · have h : ContinuousAt (fun b : ℝ => (b - y) ^ 2) y := by fun_prop
      have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))
      simpa using this
    · have h := (hasDerivAt_iff_tendsto_slope.1 hG').const_mul (-1 / 2)
      have e : -1 / 2 * c = -c / 2 := by ring
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have : b - y ≠ 0 := sub_ne_zero.2 hb
      rw [slope_def_field]
      field_simp
      ring
  have h2 : Tendsto (fun b => (G b - G y) / (b - y)) (𝓝[≠] y) (𝓝 (G' y)) := by
    have := hasDerivAt_iff_tendsto_slope.1 (hG y)
    refine this.congr fun b => ?_
    rw [slope_def_field]
  have h3 := h1.div h2 hy
  have e : -c / 2 / G' y = -c / (2 * G' y) := by rw [div_div]
  rw [e] at h3
  refine h3.congr' ?_
  have h4 : ∀ᶠ b in 𝓝[≠] y, (G b - G y) / (b - y) ≠ 0 := h2.eventually_ne hy
  filter_upwards [self_mem_nhdsWithin, h4] with b hb hb'
  have h5 : b - y ≠ 0 := sub_ne_zero.2 hb
  have h6 : G b - G y ≠ 0 := fun h => hb' (by rw [h, zero_div])
  simp only [Pi.div_apply, gauge]
  field_simp

/-- A function of `b` that increases on both sides of `y` and has one limit at `y` increases across `y`. -/
theorem lt_of_sides {k : ℝ → ℝ} {y l a b : ℝ} (hl : Tendsto k (𝓝[≠] y) (𝓝 l)) (hay : a < y) (hyb : y < b)
    (h1 : ∀ x ∈ Ico a y, ∀ x' ∈ Ico a y, x < x' → k x < k x')
    (h2 : ∀ x ∈ Ioc y b, ∀ x' ∈ Ioc y b, x < x' → k x < k x') : k a < l ∧ l < k b := by
  have hL : Tendsto k (𝓝[<] y) (𝓝 l) := hl.mono_left (nhdsWithin_mono y fun x hx => ne_of_lt hx)
  have hR : Tendsto k (𝓝[>] y) (𝓝 l) := hl.mono_left (nhdsWithin_mono y fun x hx => ne_of_gt hx)
  constructor
  · obtain ⟨m, hm1, hm2⟩ := exists_between hay
    refine (h1 a ⟨le_rfl, hay⟩ m ⟨hm1.le, hm2⟩ hm1).trans_le (ge_of_tendsto hL ?_)
    filter_upwards [Ioo_mem_nhdsLT hm2] with x hx
    exact (h1 m ⟨hm1.le, hm2⟩ x ⟨(hm1.trans hx.1).le, hx.2⟩ hx.1).le
  · obtain ⟨m, hm1, hm2⟩ := exists_between hyb
    refine lt_of_le_of_lt (le_of_tendsto hR ?_) (h2 m ⟨hm1, hm2.le⟩ b ⟨hyb, le_rfl⟩ hm2)
    filter_upwards [Ioo_mem_nhdsGT hm1] with x hx
    exact (h2 x ⟨hx.1, (hx.2.trans hm2).le⟩ m ⟨hm1, hm2.le⟩ hx.2).le

/-- The second derivative of the map. -/
theorem hasDerivAt_slope (η z : ℝ) :
    HasDerivAt (slope η) (-(η * (sig z * (1 - sig z) * (1 - 2 * sig z)))) z := by
  have h1 := hasDerivAt_sig z
  have h2 := ((h1.mul (h1.const_sub 1)).const_mul η).const_sub 1
  refine h2.congr_deriv ?_
  ring

theorem gd_injOn {q η : ℝ} (hη : 4 < η) {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ z ∈ I, slope η z ≠ 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    gd q η x ≠ gd q η y := by
  intro he
  have h1 := slope_mul_lt_on (q := q) hη hI h hx hy hxy
  rw [he, sub_self] at h1
  have h2 : 0 < slope η x * slope η y := by
    rcases sign_const hI (continuous_slope η).continuousOn h with h2 | h2
    · exact mul_pos (h2 x hx) (h2 y hy)
    · exact mul_pos_of_neg_of_neg (h2 x hx) (h2 y hy)
  have h3 : 0 < (x - y) ^ 2 := by have := sub_ne_zero.2 hxy; positivity
  nlinarith

theorem gauge_lt_gd {q η : ℝ} (hη : 4 < η) {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ z ∈ I, slope η z ≠ 0) {y a b : ℝ} (hy : y ∈ I) (ha : a ∈ I) (hb : b ∈ I) (hay : a ≠ y)
    (hby : b ≠ y) (hab : a < b) :
    gauge (slope η y) (gd q η) y a < gauge (slope η y) (gd q η) y b := by
  have hd : ∀ x ∈ I, x ≠ y → HasDerivAt (gauge (slope η y) (gd q η) y)
      (-(slope η y * slope η x) / (gd q η x - gd q η y) ^ 2 + 1 / (x - y) ^ 2) x := by
    intro x hx hxy
    have h1 : gd q η x - gd q η y ≠ 0 := sub_ne_zero.2 (gd_injOn hη hI h hx hy hxy)
    have h2 : x - y ≠ 0 := sub_ne_zero.2 hxy
    have h3 := ((hasDerivAt_const x (slope η y)).fun_div ((hasDerivAt_gd_slope q η x).sub_const (gd q η y)) h1).sub
      ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id x).sub_const y) h2)
    refine h3.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hpos : ∀ x ∈ I, x ≠ y →
      0 < -(slope η y * slope η x) / (gd q η x - gd q η y) ^ 2 + 1 / (x - y) ^ 2 := by
    intro x hx hxy
    have h1 : 0 < (gd q η x - gd q η y) ^ 2 := by
      have := sub_ne_zero.2 (gd_injOn (q := q) hη hI h hx hy hxy); positivity
    have h2 : 0 < (x - y) ^ 2 := by have := sub_ne_zero.2 hxy; positivity
    have h3 := slope_mul_lt_on (q := q) hη hI h hx hy hxy
    have h4 : slope η y * slope η x / (gd q η x - gd q η y) ^ 2 < 1 / (x - y) ^ 2 := by
      rw [div_lt_div_iff₀ h1 h2]; linarith
    rw [neg_div]; linarith
  -- strict monotonicity on a segment that does not contain `y`
  have side : ∀ s : Set ℝ, Convex ℝ s → s ⊆ I → y ∉ s →
      StrictMonoOn (gauge (slope η y) (gd q η) y) s := by
    intro s hs hsI hys
    have hne : ∀ x ∈ s, x ≠ y := fun x hx he => hys (he ▸ hx)
    refine strictMonoOn_of_deriv_pos hs
      (fun x hx => (hd x (hsI hx) (hne x hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hd x (hsI hx') (hne x hx')).deriv]
    exact hpos x (hsI hx') (hne x hx')
  rcases lt_or_gt_of_ne hay with h1 | h1
  · rcases lt_or_gt_of_ne hby with h2 | h2
    · exact side (Icc a b) (convex_Icc a b) (hI.out ha hb) (fun hh => absurd hh.2 (not_le.2 h2))
        ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    · have hl := tendsto_gauge (hasDerivAt_gd_slope q η) (hasDerivAt_slope η y) (h y hy)
      have := lt_of_sides hl h1 h2
        (fun x hx x' hx' hh => side (Ico a y) (convex_Ico a y)
          (fun z hz => hI.out ha hy ⟨hz.1, hz.2.le⟩) (fun hh => lt_irrefl _ hh.2) hx hx' hh)
        (fun x hx x' hx' hh => side (Ioc y b) (convex_Ioc y b)
          (fun z hz => hI.out hy hb ⟨hz.1.le, hz.2⟩) (fun hh => lt_irrefl _ hh.1) hx hx' hh)
      exact this.1.trans this.2
  · exact side (Icc a b) (convex_Icc a b) (hI.out ha hb) (fun hh => absurd hh.1 (not_le.2 h1))
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-! ## The iterates -/

theorem image_ordConnected {q η : ℝ} {I : Set ℝ} (hI : I.OrdConnected) (n : ℕ) :
    ((gd q η)^[n] '' I).OrdConnected :=
  (hI.isPreconnected.image _ (continuous_iterate q η n).continuousOn).ordConnected

theorem slope_image_ne {q η : ℝ} {I : Set ℝ} {n : ℕ} (h : ∀ z ∈ I, slopes q η (n + 1) z ≠ 0) :
    ∀ w ∈ (gd q η)^[n] '' I, slope η w ≠ 0 := by
  rintro _ ⟨z, hz, rfl⟩
  exact (slopes_ne_zero_iff q η (n + 1) z).1 (h z hz) n (by omega)

theorem slopes_ne_of_succ {q η : ℝ} {I : Set ℝ} {n : ℕ} (h : ∀ z ∈ I, slopes q η (n + 1) z ≠ 0) :
    ∀ z ∈ I, slopes q η n z ≠ 0 := fun z hz => by
  have := h z hz
  rw [slopes_succ] at this
  exact left_ne_zero_of_mul this

/-- The iterate is strictly monotone on an interval without zeros of its derivative. -/
theorem iterate_strict {q η : ℝ} {I : Set ℝ} (hI : I.OrdConnected) (n : ℕ)
    (h : ∀ z ∈ I, slopes q η n z ≠ 0) :
    ((∀ z ∈ I, 0 < slopes q η n z) ∧ StrictMonoOn ((gd q η)^[n]) I) ∨
    ((∀ z ∈ I, slopes q η n z < 0) ∧ StrictAntiOn ((gd q η)^[n]) I) := by
  rcases sign_const hI (continuous_slopes q η n).continuousOn h with h1 | h1
  · refine Or.inl ⟨h1, strictMonoOn_of_deriv_pos hI.convex (continuous_iterate q η n).continuousOn
      fun x hx => ?_⟩
    rw [(hasDerivAt_iterate q η n x).deriv]
    exact h1 x (interior_subset hx)
  · refine Or.inr ⟨h1, strictAntiOn_of_deriv_neg hI.convex (continuous_iterate q η n).continuousOn
      fun x hx => ?_⟩
    rw [(hasDerivAt_iterate q η n x).deriv]
    exact h1 x (interior_subset hx)

theorem iterate_injOn {q η : ℝ} {I : Set ℝ} (hI : I.OrdConnected) (n : ℕ)
    (h : ∀ z ∈ I, slopes q η n z ≠ 0) : InjOn ((gd q η)^[n]) I := by
  rcases iterate_strict hI n h with h1 | h1
  · exact h1.2.injOn
  · exact h1.2.injOn

/-- The first inequality for the iterates. -/
theorem slopes_mul_lt {q η : ℝ} (hη : 4 < η) {I : Set ℝ} (hI : I.OrdConnected) (n : ℕ)
    (h : ∀ z ∈ I, slopes q η (n + 1) z ≠ 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    slopes q η (n + 1) x * slopes q η (n + 1) y * (x - y) ^ 2 <
      ((gd q η)^[n + 1] x - (gd q η)^[n + 1] y) ^ 2 := by
  induction n with
  | zero =>
    have h' : ∀ z ∈ I, slope η z ≠ 0 := fun z hz => by simpa [slopes] using h z hz
    simpa [slopes] using slope_mul_lt_on (q := q) hη hI h' hx hy hxy
  | succ n ih =>
    have h1 := ih (slopes_ne_of_succ h)
    have h2 : (gd q η)^[n + 1] x ≠ (gd q η)^[n + 1] y := fun he =>
      hxy (iterate_injOn hI (n + 1) (slopes_ne_of_succ h) hx hy he)
    have h3 := slope_mul_lt_on (q := q) hη (image_ordConnected (q := q) (η := η) hI (n + 1))
      (slope_image_ne h) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h2
    have h4 : 0 < slope η ((gd q η)^[n + 1] x) * slope η ((gd q η)^[n + 1] y) := by
      rcases sign_const (image_ordConnected (q := q) (η := η) hI (n + 1)) (continuous_slope η).continuousOn
        (slope_image_ne h) with h5 | h5
      · exact mul_pos (h5 _ ⟨x, hx, rfl⟩) (h5 _ ⟨y, hy, rfl⟩)
      · exact mul_pos_of_neg_of_neg (h5 _ ⟨x, hx, rfl⟩) (h5 _ ⟨y, hy, rfl⟩)
    rw [slopes_succ _ _ (n + 1) x, slopes_succ _ _ (n + 1) y, iterate_succ_apply' _ (n + 1) x,
      iterate_succ_apply' _ (n + 1) y]
    refine lt_trans ?_ h3
    have := mul_lt_mul_of_pos_left h1 h4
    linarith

/-- The second inequality for the iterates. -/
theorem gauge_lt {q η : ℝ} (hη : 4 < η) {I : Set ℝ} (hI : I.OrdConnected) (n : ℕ)
    (h : ∀ z ∈ I, slopes q η (n + 1) z ≠ 0) {y a b : ℝ} (hy : y ∈ I) (ha : a ∈ I) (hb : b ∈ I)
    (hay : a ≠ y) (hby : b ≠ y) (hab : a < b) :
    gauge (slopes q η (n + 1) y) ((gd q η)^[n + 1]) y a <
      gauge (slopes q η (n + 1) y) ((gd q η)^[n + 1]) y b := by
  induction n with
  | zero =>
    have h' : ∀ z ∈ I, slope η z ≠ 0 := fun z hz => by simpa [slopes] using h z hz
    simpa [slopes] using gauge_lt_gd (q := q) hη hI h' hy ha hb hay hby hab
  | succ n ih =>
    have h0 := slopes_ne_of_succ h
    have h1 := ih h0
    have inj := iterate_injOn hI (n + 1) h0
    set G := (gd q η)^[n + 1] with hG
    have h2 : G a ≠ G y := fun he => hay (inj ha hy he)
    have h3 : G b ≠ G y := fun he => hby (inj hb hy he)
    have e : ∀ x, G x ≠ G y → gauge (slopes q η (n + 1 + 1) y) ((gd q η)^[n + 1 + 1]) y x =
        slopes q η (n + 1) y * gauge (slope η (G y)) (gd q η) (G y) (G x) +
          gauge (slopes q η (n + 1) y) G y x := by
      intro x hx
      have e1 : ∀ w, (gd q η)^[n + 1 + 1] w = gd q η (G w) := fun w => iterate_succ_apply' _ (n + 1) w
      unfold gauge
      rw [slopes_succ _ _ (n + 1), e1, e1]
      ring
    rw [e a h2, e b h3]
    have hI' := image_ordConnected (q := q) (η := η) hI (n + 1)
    have hs := slope_image_ne h
    rcases iterate_strict hI (n + 1) h0 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · have h6 := gauge_lt_gd (q := q) hη hI' hs ⟨y, hy, rfl⟩ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h2 h3 (h5 ha hb hab)
      have := mul_lt_mul_of_pos_left h6 (h4 y hy)
      linarith
    · have h6 := gauge_lt_gd (q := q) hη hI' hs ⟨y, hy, rfl⟩ ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ h3 h2 (h5 ha hb hab)
      have := mul_lt_mul_of_neg_left h6 (h4 y hy)
      linarith

end LogisticCycles
