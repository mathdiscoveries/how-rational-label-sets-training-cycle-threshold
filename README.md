# How a rational label sets the training cycle threshold

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A classifier has one real score $z$ and is trained on one example with the cross-entropy loss. Its target probability
is $q \in (0, 1)$, and $\sigma(z) = 1/(1 + e^{-z})$. Gradient descent with the constant step size $\eta > 0$ is then
the map

$$F(z) = z + \eta\,(q - \sigma(z)).$$

Let $q = a/N$ be a reduced fraction with $N \ge 2$. The step size is *$N$-locked* if a cycle of least period $N$
attracts almost every start in the sense of Lebesgue measure. The last threshold $E(a, N)$ is the infimum of the
numbers $b > 0$ such that every $\eta > b$ is $N$-locked. The package proves:

- **The threshold is sharp.** $E(a, N)$ is finite, and above it the attracting cycle has $a$ positive and $N - a$
  negative points. For $N \ge 3$ the cycle is born at $E(a, N)$ in a saddle-node, and the step sizes just below
  $E(a, N)$ are not $N$-locked. For $N = 2$ the threshold is $8$.
- **Its size.** $E(a, N)/(2N \log N) \to 1$ as $N \to \infty$, uniformly in $a$.
- **Its order.** For a fixed $N \ge 3$ two thresholds are equal only for $a$ and $N - a$. All others are ordered by the
  sign of an integer $\kappa$. It is computed from the inverses of the two numerators modulo $N$ and from the simplest
  fraction between them.

## The compared theorems

All 22 theorems below are stated in `Challenge.lean`, listed in `comparator.json` and proved in
`ArithmeticOrderSharpCycleThresholdsOneLogit/`. No cited result is assumed. The proofs use no axioms other than
`propext`, `Classical.choice` and `Quot.sound`. Names are in the namespace `LogisticCycles`.

The summary:

1. `label_denominator_cycle_law`: in one theorem, $E(a, N)$ is a positive real number, every step size above it is
   $N$-locked, and there are step sizes at or arbitrarily little below it that are not. It also states the limit of
   $E(a, N)/(2N \log N)$ and, for $N \ge 3$, the ties and the order by the sign of $\kappa$. The sign count, the
   saddle-node, the failure at every step size just below $E(a, N)$ and the value $8$ are in theorems 2 to 5.

The cycle and its birth:

2. `full_measure_cycle`: the attracting cycle above $E(a, N)$, its sign count, and the fact that every other periodic
   orbit is strictly repelling.
3. `two_point_threshold`: $E(1, 2) = 8$, and no two-cycle exists for $0 < \eta \le 8$.
4. `saddle_node_at_threshold`: for $N \ge 3$ the step size $E(a, N)$ is itself $N$-locked. The cycle there is a
   nondegenerate saddle-node of $F^N$, and it continues to the attracting cycles above.
5. `failure_below_threshold`: for $N \ge 3$ every cycle of least period $N$ is strictly repelling just below $E(a, N)$,
   and the step size is not $N$-locked.
6. `uniform_asymptotics`: $E/N - 2 \log E \to 2 - 2 \log 2$ and $E/(2N \log N) \to 1$, uniformly in $a$.
7. `fold_characterization`: the equations that determine $E(a, N)$ for $N \ge 3$, and an approximate equation with an
   error of at most $160 e^{-2h}$, where $h = E(a, N)/N$.

The numerators at one denominator:

8. `extreme_numerators`: for $N \ge 3$ the numerators $1$ and $N - 1$ have the smallest threshold.
9. `extreme_gap_limit`: $N (\log N)^2 (E(a, N) - E(1, N)) \to e^{-4}$, uniformly over the other numerators.
10. `threshold_reflection`: $E(a, N) = E(N - a, N)$.
11. `complete_ordering`: the sign of $\kappa$ is the sign of $E(a', N) - E(a, N)$, and $\kappa \ne 0$.
12. `equal_thresholds_iff`: for $N \ge 3$ two thresholds are equal exactly if $a = a'$ or $a + a' = N$.
13. `distinct_thresholds`: for $N \ge 3$ there are $\varphi(N)/2$ distinct thresholds.

For theorem 11, let $a$ be the numerator of the class $\{a, N - a\}$ whose inverse $r$ modulo $N$ is below $N/2$, and
let $\theta(a) = r/N$. For two classes with $\theta(a) < \theta(a')$ let $p/M$ be the fraction of smallest denominator
strictly between them, $m(a) = \min(a, N - a)$ and $J = \min(M - 1, m(a), m(a'))$. Then

$$\kappa = 4K + L, \qquad K = (M - 2p)\,[J = M - 1], \qquad L = [m(a) = J] - [m(a') = J].$$

The size of the gaps, for the same pairs:

14. `gap_expansion`: the scaled gap $\frac{2W e^{Jh}}{N} (E(a', N) - E(a, N))$ is $A(2BK + L)$ up to
    $C (J + 1) e^{-h}$, with one constant $C$ for all pairs and all large $N$. Here $h = E(a, N)/N$, and $W \to 1$,
    $B \to 2$, $A \to 2e^{-2}$ as $N \to \infty$.
15. `gap_limit`: the scaled gap differs from $2 e^{-2} \kappa$ by an error that tends to zero uniformly.
16. `gap_ratio`: the gap divided by $\kappa e^{-2} N e^{-Jh}$ tends to $1$ uniformly.
17. `lower_and_upper_side`: classes with $m \ge 3$ on the two sides of $\theta = 1/3$, and the limit $4 e^{-6}$ of
    $N^3 (\log N)^4$ times their gap.
18. `numerator_two`: for odd $N \ge 5$ the class of the numerator $2$ lies between these two sides, with the limits
    $3 e^{-6}$ and $e^{-6}$.

The definitions:

19. `basin_iff_phase`: a start is in the basin of a cycle exactly if it follows a point of the cycle with a fixed shift
    in time.
20. `inverse_exists_unique`: the inverse of a numerator modulo $N$.
21. `representative_unique`: for $N \ge 3$ each class $\{a, N - a\}$ has exactly one representative.
22. `simplest_fraction`: the fraction $p/M$ exists, is unique, and has $M \ge 3$ and $0 < 2p < M$.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements, the file that exports the proofs, and the list
  of compared theorems.
- `Defs.lean` in `ArithmeticOrderSharpCycleThresholdsOneLogit/`: the definitions of the statement, the same as in
  `Challenge.lean`.
- `Map.lean`, `Phase.lean`, `Fractions.lean`: the map and its iterates, basins and reflection, inverses and fractions.
- `Schwarz.lean`, `Repel.lean`, `Branches.lean`, `Measure.lean`: a cycle that attracts both critical points attracts
  almost every start.
- `Two.lean`: the label $1/2$.
- `Param.lean`, `Band.lean`, `Runs.lean`, `Itin.lean`, `Passage.lean`: numerical bounds, and the two passages of the
  cycle between the visits nearest to zero.
- `Fold.lean`, `Lock.lean`, `Below.lean`, `Saddle.lean`: the fold, the cycle from the fold on, and the failure below it.
- `First.lean`, `Asymp.lean`: the first correction, the extreme numerators, and the uniform limits.
- `Swaps.lean`, `Times.lean`, `Compare.lean`, `Offsets.lean`, `Pairs.lean`, `Order.lean`: the comparison of two
  numerators at one step size, and the complete order.
- `Transfer.lean`, `Gap.lean`: the size of the gaps.
- `Main.lean`: theorem 1.
- `Examples.lean`, `Sanity.lean`: tests of the definitions, and examples that satisfy the hypotheses of the theorems.
- `Verify.lean`: prints the axioms of the declarations that it lists.
- `sources/target.md`, `sources/proof.md`: the written statement and proof.
- `sources/lean-proof.md`: the written proof step by step, with the Lean theorem for each step and the places where the
  Lean proof takes another route.
- `sources/litsearch.md`: the literature search.
- `sources/references-checked.md`: places opened in three cited papers.
- [BARRIERS.md](BARRIERS.md): the status of each compared theorem.

## Prior Work and Antecedents

- Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz and Georgios
  Piliouras, *Interval maps mimicking circle rotations*, `arXiv:2411.01495`. Theorem 3.3 with
  Section 4: for a label k/n in lowest terms and a sufficiently large step parameter an attracting
  n-cycle attracts almost every start, with k points on the third lap. So the existence of the cycle
  in full_measure_cycle for large step sizes is known for N ≥ 3. The parameter is not specified
  there. The last threshold, its growth and the order of the numerators are not treated. The Lean
  proof is separate. Published as doi:10.1016/j.cnsns.2025.108963. The arXiv version was read.
- Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz and Georgios Piliouras, *Family of
  chaotic maps from game theory*, `arXiv:1807.06831`. Theorem 3.9 gives the value 8 for the label
  1/2, which is two_point_threshold. Corollary 3.5 says that every periodic orbit has the center of
  mass q. The Lean proof is separate.
- Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz and Georgios Piliouras, *The route to
  chaos in routing games: When is Price of Anarchy too optimistic?*, `arXiv:1906.02486`. Theorem
  3.6: for the label 1/2 all starts converge to the fixed point up to 8, and an attracting periodic
  orbit exists above 8. For this case N = 2, two_point_threshold proves that the last threshold is 8
  and that no two-cycle exists up to 8. Lean does not state the convergence of all starts up to 8.
  Appendix A, eq. (27) has a heuristic, without error bound, for the parameter at which both
  critical points lie on one p-cycle when q is near 1/p. The Lean proof is separate.
- Sergey Kryzhevich, Yiwei Zhang and Magdalena Chmara, *Bifurcations and invariant sets for a family
  of replicator maps from evolutionary games*, `arXiv:2412.16379`. Lemma 2.1 is the symmetry between
  the labels q and 1 - q, from which threshold_reflection follows. Section 3.1 quotes that for q =
  1/2 a two-cycle attracts all points above 8 except 1/2 and its preimages. The Lean proof of the
  reflection is separate.
- Chunrui Liu, Wei Huang and Richard Yi Da Xu, *Implicit Bias of Deep Learning in the Large Learning
  Rate Phase: A Data Separability Perspective*, `doi:10.3390/app13063961`. Theorem 1, part 2:
  logistic loss on two opposite examples converges below the step size 8 and oscillates from 8 up to
  a critical value. At the step size 8 itself the map converges, by arXiv:1807.06831. This is the
  map of the case N = 2, without a statement on almost every start.
  two_point_threshold proves by another argument that the last threshold is 8 and that no two-cycle
  exists up to 8. Lean does not state the convergence below 8.
- Si Yi Meng, Antonio Orvieto, Daniel Yiming Cao and Christopher De Sa, *Gradient Descent on
  Logistic Regression with Non-Separable Data and Large Step Sizes*, `arXiv:2406.05033`. Section 3.1
  has a toy data set that gives this map with the label (n - 1)/n, and computes the two-cycle for n
  = 2. It covers the value 8 for N = 2, which two_point_threshold proves by another argument. There
  is no threshold for other n.
- Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz and Georgios
  Piliouras, *Natural Invariant Measures for Chaotic Game Dynamics: Finding Order in Chaos*,
  `arXiv:2607.21805`. Lemma 5.1 quotes the theorem of arXiv:2411.01495. The bound on the parameter
  stays unspecified.
- Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz and Georgios
  Piliouras, *Strange bifurcation diagrams*, `arXiv:2605.19756`. The same map at a fixed large
  parameter with the label varied, mostly numerical.
- Sergey Kryzhevich, Viktor Avrutin and Gunnar Söderbacka, *Bistability in a one-dimensional model
  of a two-predators-one-prey population dynamics system*, `arXiv:2108.06739`. The same map in
  population dynamics: a negative Schwarzian derivative, at most two attractors, and numerical fold
  curves for the periods 5 and 7. The written proof uses the negative Schwarzian derivative of the
  map and derives it by direct computation. Lean replaces this step by an argument of its own, the
  inequalities slopes_mul_lt and gauge_lt, on which the basin criterion behind full_measure_cycle
  rests.
- Sergey Kryzhevich and Gunnar Söderbacka, *Multiattractors in a several-predators-one-prey system*,
  `doi:10.5281/zenodo.17236371`. A review of the same map. Its Theorem 1 restates the theorem of
  arXiv:2411.01495.
- Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz
  and Georgios Piliouras, *Follow-the-Regularized-Leader Routes to Chaos in Routing Games*,
  `arXiv:2102.07974`. A class of regularizers for the same game. The Shannon entropy gives this map.
  For the label 1/2 all starts converge to the fixed point below the parameter 8 (Corollary 6.3),
  and at large parameters a two-cycle attracts all but countably many starts (Theorem 7.3).
  two_point_threshold proves by another argument that the last threshold is 8 and that no two-cycle
  exists up to 8. With this value full_measure_cycle proves for N = 2 that a two-cycle attracts
  almost every start at every step size above 8. Lean does not state the convergence below 8. For
  labels other than 1/2 the paper has period three at large parameters (Theorem 7.1).
- Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz and Georgios
  Piliouras, *Unpredictable dynamics in congestion games: memory loss can prevent chaos*,
  `arXiv:2201.10992`. The update with a discount factor σ, which is this map for σ = 0. As long as
  the interior fixed point is attracting, it attracts all interior starts (Theorem 4.7). For σ = 0
  and the label 1/2 this is the case below the parameter 8, so no two-cycle exists there.
  two_point_threshold proves by another argument that the last threshold is 8 and that no two-cycle
  exists up to 8. Lean does not state the convergence below 8. For a label q strictly between
  (1 - σ)/(2 - σ) and 1/(2 - σ) and large parameters a two-cycle attracts all but countably many starts
  (Corollary 4.14). For σ > 0 and labels outside the closed interval the map is Li-Yorke chaotic at
  large parameters (Theorem 4.21).
- Gerasimos Palaiopanos, Ioannis Panageas and Georgios Piliouras, *Multiplicative Weights Update
  with Constant Step-Size in Congestion Games: Convergence, Limit Cycles and Chaos*,
  `arXiv:1703.01138`. Two examples of the same kind of map at fixed parameters, with proofs: a limit
  cycle of length two for almost all starts (Theorem 5.3) and Li-Yorke chaos (Corollary 5.6). The
  first example is the map with the label 1/2 at the step size 10, where full_measure_cycle proves by
  another argument that a two-cycle attracts almost every start. Lean does not state the chaos.
- Si Yi Meng, Baptiste Goujaud, Antonio Orvieto and Christopher De Sa, *Gradient Descent on Logistic
  Regression: Do Large Step-Sizes Work with Data on the Sphere?*, `arXiv:2507.11228`. Theorem 1: in
  dimension one, with all examples of absolute value one and a finite minimizer, gradient descent
  converges from every start below the critical step size. Two opposite examples give the map of the
  case N = 2 with the critical step size 8, so no two-cycle exists below 8. two_point_threshold
  proves by another argument that the last threshold is 8 and that no two-cycle exists up to 8. Lean
  does not state the convergence below 8. In higher dimension the paper has stable cycles.
- Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz and Georgios
  Piliouras, *Heterogeneity, reinforcement learning, and chaos in population games*,
  `doi:10.1073/pnas.2319929121`. Learning with different rates in a population game can be unstable
  and chaotic. Only the abstract was read.
- T. Eirola, A. V. Osipov and G. Söderbacka, *Chaotic Regimes in a Dynamical System of the Type Many
  Predators One Prey*, <http://www.math.hut.fi/%7Eteirola/PS/Pedot.ps>. An early report on the
  population model with the same map. It does not treat cycles for rational labels.
- Sergey Kryzhevich and Yiwei Zhang, *Shift maps and statistical invariants for some dynamical
  systems*, `arXiv:2603.20685`. The same map: equal averages of all periodic orbits, and chaos for
  every label other than 1/2 at large parameters. It has no statement on rational labels.
- Shuang Liang and Guido Montúfar, *Gradient Descent with Large Step Sizes: Chaos and Fractal
  Convergence Region*, `arXiv:2509.25351`. Chaos of gradient descent for matrix factorization at
  large step sizes. The maps are polynomial.
- Xuxing Chen, Krishnakumar Balasubramanian, Promit Ghosal and Bhavya Agrawalla, *From Stability to
  Chaos: Analyzing Gradient Descent Dynamics in Quadratic Regression*, `arXiv:2310.01687`. Periodic
  and chaotic phases of gradient descent for quadratic regression, through a cubic map.
- David Singer, *Stable orbits and bifurcation of maps of the interval*, `doi:10.1137/0135020`.
  Singer's theorem: for a map with negative Schwarzian derivative the immediate basin of every
  attracting cycle contains a critical point or a boundary point, and neutral cycles are attracting.
  As quoted in San Martín and Correa, Theorem 4.1 (`arXiv:2409.00959`). The original was not read.
  The written proof uses this method, with a proof of its own, to show that every other cycle is
  strictly repelling. In Lean this is CritData.repelling, a step of full_measure_cycle, and the
  inequalities slopes_mul_lt and gauge_lt take the place of the derivative.
- Bernardo San Martín and Felipe Correa, *On the Use of the Schwarzian derivative in Real
  One-Dimensional Dynamics*, `arXiv:2409.00959`. Theorem 4.1 states Singer's theorem. The written
  proof uses the method of that theorem for the step that Lean proves as CritData.repelling, a step
  of full_measure_cycle.
- Michał Misiurewicz, *Absolutely continuous measures for certain maps of an interval*,
  `doi:10.1007/BF02698686`. The source of the argument that almost every start reaches the
  attracting cycle, for maps of an interval with negative Schwarzian derivative, as quoted in
  Bielawski, Chotibut, Falniowski, Misiurewicz and Piliouras, Lemma 3.2 (`arXiv:2411.01495`). The
  original was not read. The written proof treats the same measure step for this map with a density
  argument of its own. In Lean this is CritData.captures, the step of full_measure_cycle that gives
  the basin of full measure.
- Fryderyk Falniowski, *Autoreferat (summary of professional accomplishments, in Polish)*,
  <https://nauka.uek.krakow.pl/wp-content/uploads/2025/05/Autoreferat-sig-1.pdf>. A summary of the
  results for the label 1/2.

Related formalization:

- <https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2411.01495>. A Lean 4
  formalization of arXiv:2411.01495 by Google DeepMind. It proves Theorem 3.3 of that paper and its
  application to this map for all sufficiently large parameters. So the existence of the cycle in
  full_measure_cycle for large step sizes was formalized before. It has no statement on the last
  threshold, its growth or the order of the numerators. This package does not import it.

## Corrections to the search record

`sources/litsearch.md` is a dated record and stays as it was written. Six of its passages need a
correction.

- Row on arXiv:1807.06831, "the fact that the length of a cycle is a multiple of `N`": this does not
  follow. Every periodic orbit has the center of mass `q`, but that alone does not restrict the
  period. The fixed point has period one, and by Theorem 3.11 of that paper every label other than
  1/2 has orbits of period three at large parameters.
- Row on doi:10.3390/app13063961, "oscillation above it": the theorem reports oscillation from 8 up
  to a critical value only. At the step size 8 itself the map converges, by Theorem 3.9 of
  arXiv:1807.06831.
- Row on arXiv:2102.07974, "Other regularizers": the class of regularizers in that paper contains the
  Shannon entropy, which gives this map. For the label 1/2 all starts converge below the parameter 8
  (Corollary 6.3), and at large parameters a two-cycle attracts all but countably many starts (Theorem
  7.3).
- Row on arXiv:2201.10992, "the attractor for large parameters is a two-cycle": this holds for labels
  strictly between (1 - σ)/(2 - σ) and 1/(2 - σ) only, where σ is the discount factor (Corollary
  4.14). For σ > 0 and labels outside the closed interval the map is chaotic at large parameters
  (Theorem 4.21).
- Row on arXiv:1703.01138, "Two numerical examples": only the parameters are numerical. The results
  on the two examples are proved (Theorem 5.3 and Corollary 5.6).
- Last section, "OpenAlex and paywalled monographs were not searched": this was true of that search.
  OpenAlex was searched later on December 31, 2026. That search found the related formalization
  named above and arXiv:2603.20685.

## Verification

```sh
lake build ArithmeticOrderSharpCycleThresholdsOneLogit Solution
lake env lean ArithmeticOrderSharpCycleThresholdsOneLogit/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/how-rational-label-sets-training-cycle-threshold

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
