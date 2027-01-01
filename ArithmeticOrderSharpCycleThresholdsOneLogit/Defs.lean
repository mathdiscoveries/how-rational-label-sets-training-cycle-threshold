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
# Definitions: gradient descent on one logit with a rational soft label

The map `F(z) = z + η (a / N - σ(z))`, its cycles and basins, the last threshold `E(a, N)`, and the arithmetic
quantities that order the thresholds with one denominator.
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

end LogisticCycles
