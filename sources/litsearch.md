# Prior work

The map `F(z) = z + η (q - σ(z))` is known in several fields. With `x = σ(z)` it is the multiplicative weights
update in a two-strategy congestion game with equilibrium `q` and intensity `η`. With `y = e^z` it is a population
map with a saturating density dependence. The search of 2026-12-31 covered arXiv, Google Scholar, CORE, zbMATH,
DataCite, OEIS and the list of works that cite arXiv:2411.01495 in Semantic Scholar.

## What was known

| Work | Result | Relation to the present theorems |
|---|---|---|
| Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, *Interval maps mimicking circle rotations*, arXiv:2411.01495 (doi:10.1016/j.cnsns.2025.108963) | Theorem 3.3 with Section 4: for `q = k/n` in lowest terms and a sufficiently large step parameter an attracting `n`-cycle attracts Lebesgue almost every start. It has `k` points on the third lap. Section 5 observes numerically, with a heuristic explanation, that the birth value depends little on `k`. | Gives the finiteness of `E(a, N)` and the sign count for large step sizes. The large parameter is not specified. There is no last threshold, no growth law and no order of the numerators. |
| Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, *Natural Invariant Measures for Chaotic Game Dynamics: Finding Order in Chaos*, arXiv:2607.21805 | Lemma 5.1 quotes the theorem above. | The bound on the parameter stays unspecified. |
| Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, *Family of chaotic maps from game theory*, arXiv:1807.06831 | Theorem 3.9: the value `8` for `q = 1/2`. Corollary 3.5: every periodic orbit has the center of mass `q`. | The case `N = 2`, and the fact that the length of a cycle is a multiple of `N`. |
| Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, *The route to chaos in routing games: When is Price of Anarchy too optimistic?*, arXiv:1906.02486 | Theorem 3.6: up to `8` all starts converge to the fixed point for `q = 1/2`, and above `8` there is a periodic attracting orbit. Appendix A, eq. (27): a heuristic, for `q` near `1/p`, for the parameter at which both critical points lie on one `p`-cycle. | The case `N = 2`. The heuristic suggests the size `2 p log p` for the numerator `1`. It has no error bound and concerns another event than the last threshold. |
| Sergey Kryzhevich, Yiwei Zhang, Magdalena Chmara, *Bifurcations and invariant sets for a family of replicator maps from evolutionary games*, arXiv:2412.16379 | Section 3.1 quotes, for `q = 1/2`, that above `8` a two-cycle attracts all points except `1/2` and its preimages. Lemma 2.1: the symmetry between `q` and `1 - q`. | The case `N = 2`, and the reflection that gives `E(a, N) = E(N - a, N)`. |
| Chunrui Liu, Wei Huang, Richard Yi Da Xu, *Implicit Bias of Deep Learning in the Large Learning Rate Phase: A Data Separability Perspective*, doi:10.3390/app13063961 | Theorem 1, part 2: logistic loss on two opposite examples, convergence below the step size `8` and oscillation above it. | The map for `q = 1/2`, without a statement on almost every start. |
| Si Yi Meng, Antonio Orvieto, Daniel Yiming Cao, Christopher De Sa, *Gradient Descent on Logistic Regression with Non-Separable Data and Large Step Sizes*, arXiv:2406.05033 | Section 3.1: a toy data set gives the map with `q = (n - 1)/n`. The two-cycle for `n = 2` is computed. | The same map in machine learning. No threshold for other `n`. |

## Related work

| Work | Content |
|---|---|
| Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, *Strange bifurcation diagrams*, arXiv:2605.19756 | The same map at a fixed large parameter with `q` varied, mostly numerical. |
| Sergey Kryzhevich, Viktor Avrutin, Gunnar Söderbacka, *Bistability in a one-dimensional model of a two-predators-one-prey population dynamics system*, arXiv:2108.06739 | The same map in population dynamics: negative Schwarzian derivative, at most two attractors, numerical fold curves for the periods 5 and 7. The written proof uses the negative Schwarzian derivative of the map and computes it directly. |
| Sergey Kryzhevich, Gunnar Söderbacka, *Multiattractors in a several-predators-one-prey system*, doi:10.5281/zenodo.17236371 | A review of the same map. Theorem 1 restates the theorem of arXiv:2411.01495. |
| Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, Georgios Piliouras, *Follow-the-Regularized-Leader Routes to Chaos in Routing Games*, arXiv:2102.07974 | Other regularizers. Period three for `q ≠ 1/2` and large parameters. |
| Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, *Unpredictable dynamics in congestion games: memory loss can prevent chaos*, arXiv:2201.10992 | The update with a discount factor, where the attractor for large parameters is a two-cycle. |
| Gerasimos Palaiopanos, Ioannis Panageas, Georgios Piliouras, *Multiplicative Weights Update with Constant Step-Size in Congestion Games: Convergence, Limit Cycles and Chaos*, arXiv:1703.01138 | Two numerical examples of the same kind of map. |
| Si Yi Meng, Baptiste Goujaud, Antonio Orvieto, Christopher De Sa, *Gradient Descent on Logistic Regression: Do Large Step-Sizes Work with Data on the Sphere?*, arXiv:2507.11228 | Convergence in dimension one below the critical step size, and stable cycles in higher dimension. |
| Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, *Heterogeneity, reinforcement learning, and chaos in population games*, doi:10.1073/pnas.2319929121 | Learning with different rates in a population game can be unstable and chaotic. Only the abstract was read. |

## What the search did not find

For `N ≥ 3`, none of the works found states the exact last threshold, its birth in a saddle-node, a proof that it
grows like `2 N log N`, or any order of the thresholds by their numerators. OpenAlex and paywalled monographs were
not searched. Two Russian texts of the 1990s on the population model, by Eirola, Osipov and Söderbacka, were not
obtained. The report *Chaotic Regimes in a Dynamical System of the Type Many Predators One Prey* by T. Eirola,
A. V. Osipov and G. Söderbacka (Helsinki University of Technology, 1996,
http://www.math.hut.fi/%7Eteirola/PS/Pedot.ps) was read and does not treat cycles for rational parameters.
