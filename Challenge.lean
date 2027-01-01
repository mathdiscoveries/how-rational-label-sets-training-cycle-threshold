/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Sharp cycle thresholds in one-logit gradient descent

One real logit is trained on one example with the soft label `a / N`, a reduced fraction, by gradient descent on
the cross-entropy loss with the constant step size `η`. This file states where the last threshold `E(a, N)` lies
above which a cycle of length `N` attracts almost every start, how the cycle arises there, how fast `E(a, N)`
grows, and how the thresholds with the same `N` are ordered. Each proof here is the placeholder `sorry`.
-/

@[expose] public section

noncomputable section

namespace LogisticCycles

open Filter Function MeasureTheory Set Topology

/-! ## The training map, its cycles and their basins -/

/-- The logistic function `σ(z) = 1 / (1 + e^(-z))`. -/
def sig (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

/-- One step of gradient descent on the logit `z`, for the cross-entropy loss with the soft label `q` and the
step size `η`: `F(z) = z + η (q - σ(z))`. -/
def gd (q η z : ℝ) : ℝ := z + η * (q - sig z)

/-- The set of all iterates of `p` under `F`, the time-zero iterate `p` included. If `p` has least period
`N ≥ 1`, these are the `N` points of its cycle. -/
def orbit (q η p : ℝ) : Set ℝ := Set.range fun k : ℕ => (gd q η)^[k] p

/-- The starts `z` whose iterates have a distance from the set `orbit q η p` that tends to zero. For a periodic
point `p` this is the basin of its cycle. -/
def basin (q η p : ℝ) : Set ℝ :=
  {z | Tendsto (fun n : ℕ => Metric.infDist ((gd q η)^[n] z) (orbit q η p)) atTop (𝓝 0)}

/-- The multiplier of the cycle of a periodic point `p`: the derivative at `p` of the iterate `F^m`, where `m`
is the least period of `p`. (For a point that is not periodic `minimalPeriod` is `0`, and the value is `1`.) -/
def multiplier (q η p : ℝ) : ℝ := deriv ((gd q η)^[minimalPeriod (gd q η) p]) p

/-- Lebesgue-almost every start lies in the basin of `p`. -/
def Captures (q η p : ℝ) : Prop := ∀ᵐ z : ℝ, z ∈ basin q η p

/-- The step size `η` is `N`-locked for the label `q`: some cycle of least period `N` has a basin of full
Lebesgue measure. -/
def Locked (q η : ℝ) (N : ℕ) : Prop :=
  ∃ p : ℝ, minimalPeriod (gd q η) p = N ∧ Captures q η p

/-- The cycle of `p` has exactly `a` positive and `N - a` negative points. -/
def SignCount (q η p : ℝ) (a N : ℕ) : Prop :=
  (orbit q η p ∩ Ioi 0).ncard = a ∧ (orbit q η p ∩ Iio 0).ncard = N - a

/-- The displacement `P(z, η) = F^N(z) - z` of the `N`-th iterate. -/
def displacement (q : ℝ) (N : ℕ) (z η : ℝ) : ℝ := (gd q η)^[N] z - z

/-! ## The last threshold -/

/-- `a / N` is a reduced fraction with `N ≥ 2` and `1 ≤ a < N`. -/
def Red (a N : ℕ) : Prop := 2 ≤ N ∧ 1 ≤ a ∧ a < N ∧ Nat.Coprime a N

/-- The numbers `b > 0` such that every real `η > b` is `N`-locked for the label `a / N`. -/
def goodSet (a N : ℕ) : Set ℝ := {b | 0 < b ∧ ∀ η : ℝ, b < η → Locked ((a : ℝ) / N) η N}

/-- The last threshold `E(a, N)`, the infimum of `goodSet a N`. Lean gives an empty set of real numbers the
infimum `0`, so the theorems also state that `goodSet a N` is not empty. -/
def threshold (a N : ℕ) : ℝ := sInf (goodSet a N)

/-! ## The equations of the fold -/

/-- `t = arcosh(η / 4 - 1)`. -/
def turn (η : ℝ) : ℝ := Real.arcosh (η / 4 - 1)

/-- `d(x) = η / (1 + e^x)`. -/
def tail (η x : ℝ) : ℝ := η / (1 + Real.exp x)

/-- `w = h - 2 t - d(t)` at the step size `η = N h`. -/
def band (N : ℕ) (h : ℝ) : ℝ := h - 2 * turn (N * h) - tail (N * h) (turn (N * h))

/-- The indicator `I`: it is `0` for the numerators `1` and `N - 1`, and `1` for all others. -/
def innerFlag (a N : ℕ) : ℝ := if a = 1 ∨ a = N - 1 then 0 else 1

/-- The conditions on the pair `(h, z)` that single out the fold for the label `a / N`, where `r` is the inverse
of `a` modulo `N` and `η = N h`. -/
structure IsFold (a N r : ℕ) (h z : ℝ) : Prop where
  /-- `h ≥ 6` -/
  six_le : 6 ≤ h
  /-- `|w| ≤ 0.02` -/
  band_le : |band N h| ≤ 1 / 50
  /-- `z - t` lies in `[-0.25, 0.45]` -/
  first : z - turn (N * h) ∈ Icc (-1 / 4 : ℝ) (9 / 20)
  /-- `-F^(N - r)(z) - t` lies in `[-0.25, 0.45]` -/
  second : -(gd ((a : ℝ) / N) (N * h))^[N - r] z - turn (N * h) ∈ Icc (-1 / 4 : ℝ) (9 / 20)
  /-- `F^N(z) = z` -/
  returns : (gd ((a : ℝ) / N) (N * h))^[N] z = z
  /-- `(F^N)'(z) = 1` -/
  slope : deriv ((gd ((a : ℝ) / N) (N * h))^[N]) z = 1

/-! ## The order of the numerators -/

/-- `a` represents the pair `{a, N - a}`: `a / N` is reduced, and `r` is the inverse of `a` modulo `N` with
`0 < r < N / 2`. The text writes `θ(a) = r / N`. -/
def IsRep (a N r : ℕ) : Prop := Red a N ∧ a * r ≡ 1 [MOD N] ∧ 0 < r ∧ 2 * r < N

/-- `p / M` is a reduced fraction strictly between `r / N` and `r' / N`, and no fraction strictly between them
has a smaller positive denominator. -/
def Simplest (r r' N p M : ℕ) : Prop :=
  0 < M ∧ Nat.Coprime p M ∧ r * M < p * N ∧ p * N < r' * M ∧
    ∀ p' M' : ℕ, 0 < M' → r * M' < p' * N → p' * N < r' * M' → M ≤ M'

/-- Two representatives `a`, `a'` with `θ(a) < θ(a')`, and the simplest fraction `p / M` between `θ(a)` and
`θ(a')`. -/
def IsPair (a a' r r' N p M : ℕ) : Prop :=
  IsRep a N r ∧ IsRep a' N r' ∧ r < r' ∧ Simplest r r' N p M

/-- `m(a) = min(a, N - a)`. -/
def low (a N : ℕ) : ℕ := min a (N - a)

/-- `J = min(M - 1, m(a), m(a'))`. -/
def cutoff (a a' N M : ℕ) : ℕ := min (M - 1) (min (low a N) (low a' N))

/-- `K = (M - 2 p) [J = M - 1]`. -/
def coefK (a a' N p M : ℕ) : ℤ := if cutoff a a' N M = M - 1 then (M : ℤ) - 2 * p else 0

/-- `L = [J = m(a)] - [J = m(a')]`. -/
def coefL (a a' N M : ℕ) : ℤ :=
  (if cutoff a a' N M = low a N then 1 else 0) - (if cutoff a a' N M = low a' N then 1 else 0)

/-- `κ = 4 K + L`. Its sign decides which of the two thresholds is larger. -/
def kappa (a a' N p M : ℕ) : ℤ := 4 * coefK a a' N p M + coefL a a' N M

/-! ## The size of the gaps -/

/-- `B = N h e^(-t)` at the step size `η = N h`. -/
def factorB (N : ℕ) (h : ℝ) : ℝ := N * h * Real.exp (-turn (N * h))

/-- `A = B e^(-d(t))` at the step size `η = N h`. -/
def factorA (N : ℕ) (h : ℝ) : ℝ := factorB N h * Real.exp (-tail (N * h) (turn (N * h)))

/-- `W = 1 - d(t) / h` at the step size `η = N h`. -/
def factorW (N : ℕ) (h : ℝ) : ℝ := 1 - tail (N * h) (turn (N * h)) / h

/-- The lower side: representatives with `m(a) ≥ 3` and `θ(a) < 1/3`. -/
def IsLower (a N : ℕ) : Prop := 3 ≤ low a N ∧ ∃ r : ℕ, IsRep a N r ∧ 3 * r < N

/-- The upper side: representatives with `m(a) ≥ 3` and `θ(a) > 1/3`. -/
def IsUpper (a N : ℕ) : Prop := 3 ≤ low a N ∧ ∃ r : ℕ, IsRep a N r ∧ N < 3 * r

/-! ## The summary -/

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
  sorry

/-! ## The cycle above the threshold and its birth -/

/-- Above the threshold there is an attracting cycle of least period `N` with a basin of full measure. It has
`a` positive and `N - a` negative points, and every other periodic orbit is strictly repelling. -/
theorem full_measure_cycle (a N : ℕ) (hred : Red a N) :
    (goodSet a N).Nonempty ∧ 0 < threshold a N ∧
    ∀ η : ℝ, threshold a N < η → ∃ p : ℝ,
      minimalPeriod (gd ((a : ℝ) / N) η) p = N ∧
      |multiplier ((a : ℝ) / N) η p| < 1 ∧
      Captures ((a : ℝ) / N) η p ∧
      SignCount ((a : ℝ) / N) η p a N ∧
      ∀ x : ℝ, 0 < minimalPeriod (gd ((a : ℝ) / N) η) x → x ∉ orbit ((a : ℝ) / N) η p →
        1 < |multiplier ((a : ℝ) / N) η x| := by
  sorry

/-- For the label `1 / 2` the threshold is `8`, and no two-cycle exists for a step size in `(0, 8]`. -/
theorem two_point_threshold :
    threshold 1 2 = 8 ∧
    ∀ η : ℝ, 0 < η → η ≤ 8 → ∀ z : ℝ, minimalPeriod (gd (1 / 2) η) z ≠ 2 := by
  sorry

/-- For `N ≥ 3` the threshold `E` itself is `N`-locked, with the same sign count, and the cycle arises there in a
nondegenerate saddle-node: at each point of the cycle `P = P_z = 0` and `P_zz P_η < 0`. The number `γ(E)` is a
point of this cycle. The function `γ` is continuous on `[E, ∞)`, and for every `η > E` the number `γ(η)` is a
point of the attracting cycle with a basin of full measure. -/
theorem saddle_node_at_threshold (a N : ℕ) (hN : 3 ≤ N) (hred : Red a N) :
    ∃ γ : ℝ → ℝ,
      minimalPeriod (gd ((a : ℝ) / N) (threshold a N)) (γ (threshold a N)) = N ∧
      Captures ((a : ℝ) / N) (threshold a N) (γ (threshold a N)) ∧
      SignCount ((a : ℝ) / N) (threshold a N) (γ (threshold a N)) a N ∧
      (∀ x ∈ orbit ((a : ℝ) / N) (threshold a N) (γ (threshold a N)),
        displacement ((a : ℝ) / N) N x (threshold a N) = 0 ∧
        deriv (fun z => displacement ((a : ℝ) / N) N z (threshold a N)) x = 0 ∧
        deriv (deriv fun z => displacement ((a : ℝ) / N) N z (threshold a N)) x *
          deriv (fun η => displacement ((a : ℝ) / N) N x η) (threshold a N) < 0) ∧
      ContinuousOn γ (Ici (threshold a N)) ∧
      ∀ η : ℝ, threshold a N < η →
        minimalPeriod (gd ((a : ℝ) / N) η) (γ η) = N ∧
        |multiplier ((a : ℝ) / N) η (γ η)| < 1 ∧
        Captures ((a : ℝ) / N) η (γ η) := by
  sorry

/-- For `N ≥ 3`, just below the threshold every cycle of least period `N` is strictly repelling, and the step
size is not `N`-locked. -/
theorem failure_below_threshold (a N : ℕ) (hN : 3 ≤ N) (hred : Red a N) :
    ∃ δ : ℝ, 0 < δ ∧ δ < threshold a N ∧
      ∀ η : ℝ, threshold a N - δ < η → η < threshold a N →
        (∀ x : ℝ, minimalPeriod (gd ((a : ℝ) / N) η) x = N → 1 < |multiplier ((a : ℝ) / N) η x|) ∧
        ¬ Locked ((a : ℝ) / N) η N := by
  sorry

/-- The size of the threshold, uniformly in the numerator:
`E / N - 2 log E` tends to `2 - 2 log 2`, and `E / (2 N log N)` tends to `1`. -/
theorem uniform_asymptotics (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ a N : ℕ, N₀ ≤ N → Red a N →
      |threshold a N / N - 2 * Real.log (threshold a N) - (2 - 2 * Real.log 2)| < ε ∧
      |threshold a N / (2 * N * Real.log N) - 1| < ε := by
  sorry

/-- For `N ≥ 3` exactly one pair `(h, z)` solves the equations of the fold. It has `h > 6`, the threshold is
`N h`, and `2 w + d(t + h) - I d(t + d(t) + h)` is at most `160 e^(-2 h)` in absolute value. -/
theorem fold_characterization (a N r : ℕ) (hN : 3 ≤ N) (hred : Red a N) (hr : 0 < r) (hrN : r < N)
    (har : a * r ≡ 1 [MOD N]) :
    (∃! x : ℝ × ℝ, IsFold a N r x.1 x.2) ∧
    ∀ h z : ℝ, IsFold a N r h z →
      6 < h ∧ threshold a N = N * h ∧
      |2 * band N h + tail (N * h) (turn (N * h) + h)
          - innerFlag a N * tail (N * h) (turn (N * h) + tail (N * h) (turn (N * h)) + h)|
        ≤ 160 * Real.exp (-2 * h) := by
  sorry

/-! ## The smallest thresholds -/

/-- For `N ≥ 3` the numerators `1` and `N - 1` have the same threshold, and it is strictly smaller than that of
every other numerator coprime to `N`. -/
theorem extreme_numerators (N : ℕ) (hN : 3 ≤ N) :
    threshold 1 N = threshold (N - 1) N ∧
    ∀ a : ℕ, 1 < a → a < N - 1 → Nat.Coprime a N → threshold 1 N < threshold a N := by
  sorry

/-- The gap between the smallest threshold and those of the interior numerators, times `N (log N)²`, tends to
`e^(-4)`, uniformly in the numerator. -/
theorem extreme_gap_limit (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ a N : ℕ, N₀ ≤ N → 1 < a → a < N - 1 → Nat.Coprime a N →
      |N * Real.log N ^ 2 * (threshold a N - threshold 1 N) - Real.exp (-4)| < τ := by
  sorry

/-! ## The complete order at one denominator -/

/-- Complementary labels have the same threshold. -/
theorem threshold_reflection (a N : ℕ) (hred : Red a N) : threshold a N = threshold (N - a) N := by
  sorry

/-- The complete order: `κ` is not zero, and its sign is that of `E(a', N) - E(a, N)`. The threshold of `a'` is
the smaller one exactly when `m(a') < min(M - 1, m(a))`, and then `a' = N - m(a')`. -/
theorem complete_ordering (a a' r r' N p M : ℕ) (hpair : IsPair a a' r r' N p M) :
    kappa a a' N p M ≠ 0 ∧
    SignType.sign (threshold a' N - threshold a N) = SignType.sign (kappa a a' N p M) ∧
    (threshold a' N < threshold a N ↔ low a' N < min (M - 1) (low a N)) ∧
    (low a' N < min (M - 1) (low a N) → a' = N - low a' N) := by
  sorry

/-- For `N ≥ 3` two thresholds with the same denominator are equal exactly for equal or complementary
numerators. -/
theorem equal_thresholds_iff (a a' N : ℕ) (hN : 3 ≤ N) (hred : Red a N) (hred' : Red a' N) :
    threshold a N = threshold a' N ↔ a = a' ∨ a + a' = N := by
  sorry

/-- For `N ≥ 3` there are `φ(N) / 2` distinct thresholds with denominator `N`. -/
theorem distinct_thresholds (N : ℕ) (hN : 3 ≤ N) :
    2 * {y : ℝ | ∃ a : ℕ, Red a N ∧ y = threshold a N}.ncard = N.totient := by
  sorry

/-! ## The size of the gaps -/

/-- The scaled gap of a pair is `A (2 B K + L)` with an error of at most `C (J + 1) e^(-h)`, where
`h = E(a, N) / N`. The constant `C` is the same for all pairs and all large `N`. -/
theorem gap_expansion :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ (a a' r r' N p M : ℕ) (h : ℝ), N₀ ≤ N → IsPair a a' r r' N p M →
      h = threshold a N / N →
      |2 * factorW N h * Real.exp (cutoff a a' N M * h) / N * (threshold a' N - threshold a N)
          - factorA N h * (2 * factorB N h * coefK a a' N p M + coefL a a' N M)|
        ≤ C * (cutoff a a' N M + 1) * Real.exp (-h) := by
  sorry

/-- The same scaled gap differs from `2 e^(-2) κ` by an error that tends to zero, uniformly over all pairs. -/
theorem gap_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (a a' r r' N p M : ℕ) (h : ℝ), N₀ ≤ N → IsPair a a' r r' N p M →
      h = threshold a N / N →
      |2 * factorW N h * Real.exp (cutoff a a' N M * h) / N * (threshold a' N - threshold a N)
          - 2 * Real.exp (-2) * kappa a a' N p M| < ε := by
  sorry

/-- The quotient of the gap and `κ e^(-2) N e^(-J h)` tends to `1`, uniformly over all pairs. -/
theorem gap_ratio (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (a a' r r' N p M : ℕ) (h : ℝ), N₀ ≤ N → IsPair a a' r r' N p M →
      h = threshold a N / N →
      |(threshold a' N - threshold a N) /
          (kappa a a' N p M * Real.exp (-2) * N * Real.exp (-(cutoff a a' N M * h))) - 1| < ε := by
  sorry

/-- Every threshold of the lower side is below every threshold of the upper side with the same denominator. The
gap, times `N³ (log N)⁴`, tends to `4 e^(-6)`, uniformly. -/
theorem lower_and_upper_side :
    (∀ a a' N : ℕ, IsLower a N → IsUpper a' N → threshold a N < threshold a' N) ∧
    ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℕ, ∀ a a' N : ℕ, N₀ ≤ N → IsLower a N → IsUpper a' N →
      |N ^ 3 * Real.log N ^ 4 * (threshold a' N - threshold a N) - 4 * Real.exp (-6)| < τ := by
  sorry

/-- For odd `N ≥ 5` the numerators `2` and `N - 2` have the same threshold. It is above every threshold of the
lower side and below every threshold of the upper side. The two gaps, times `N³ (log N)⁴`, tend to `3 e^(-6)` and
`e^(-6)`, uniformly. -/
theorem numerator_two :
    (∀ N : ℕ, 5 ≤ N → Odd N →
      threshold (N - 2) N = threshold 2 N ∧
      (∀ a : ℕ, IsLower a N → threshold a N < threshold 2 N) ∧
      (∀ a' : ℕ, IsUpper a' N → threshold 2 N < threshold a' N)) ∧
    ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      (∀ a : ℕ, IsLower a N →
        |N ^ 3 * Real.log N ^ 4 * (threshold 2 N - threshold a N) - 3 * Real.exp (-6)| < τ) ∧
      (∀ a' : ℕ, IsUpper a' N →
        |N ^ 3 * Real.log N ^ 4 * (threshold a' N - threshold 2 N) - Real.exp (-6)| < τ) := by
  sorry

/-! ## Facts behind the definitions -/

/-- For a periodic point `p`, a start is in the basin exactly when its iterates follow those of `p` with some
fixed shift in time, so that the difference tends to zero. -/
theorem basin_iff_phase (q η p z : ℝ) (hp : 0 < minimalPeriod (gd q η) p) :
    z ∈ basin q η p ↔
      ∃ j : ℕ, Tendsto (fun n : ℕ => (gd q η)^[n] z - (gd q η)^[n + j] p) atTop (𝓝 0) := by
  sorry

/-- A numerator has exactly one inverse modulo `N` between `1` and `N - 1`. -/
theorem inverse_exists_unique (a N : ℕ) (hred : Red a N) :
    ∃! r : ℕ, 0 < r ∧ r < N ∧ a * r ≡ 1 [MOD N] := by
  sorry

/-- For `N ≥ 3` exactly one of `a` and `N - a` is a representative. -/
theorem representative_unique (a N : ℕ) (hN : 3 ≤ N) (hred : Red a N) :
    ((∃ r : ℕ, IsRep a N r) ∧ ¬ ∃ r : ℕ, IsRep (N - a) N r) ∨
    ((∃ r : ℕ, IsRep (N - a) N r) ∧ ¬ ∃ r : ℕ, IsRep a N r) := by
  sorry

/-- Between `θ(a) < θ(a')` there is exactly one reduced fraction `p / M` of smallest denominator, and it has
`M ≥ 3` and `0 < 2 p < M`. -/
theorem simplest_fraction (a a' r r' N : ℕ) (ha : IsRep a N r) (ha' : IsRep a' N r') (hr : r < r') :
    (∃! x : ℕ × ℕ, Simplest r r' N x.1 x.2) ∧
    ∀ p M : ℕ, Simplest r r' N p M → 3 ≤ M ∧ 0 < 2 * p ∧ 2 * p < M := by
  sorry

end LogisticCycles
