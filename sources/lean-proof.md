# The written proof and the Lean proof

This file follows `sources/proof.md` and names the Lean theorem for each step. Module names are those of
`ArithmeticOrderSharpCycleThresholdsOneLogit/`, and theorem names are in the namespace `LogisticCycles`. The word
**replaced** marks a step that Lean proves in another way, or in another form. No cited result is an assumption of a
Lean theorem.

Some names of the text and of the Lean files: `F` is `gd q η`, the derivative of `F^n` is `slopes q η n`, `D(x)` is
`den η x`, `d(x)` is `tail η x`, `t` is `turn η`, `w` is `band N h`, `ρ` is `Real.exp (-turn η)`, `H(u)` is
`humpAt N h u`, the maps `B₊` and `B₋` are `Pass a N (N - r) h` and `Pass (N - a) N r h`, their composition `T` is
`Ret a N r h`, and its domain `[L, 9/20]` is `Dom a N r h`.

## Section 1. A basin argument on the real line

| Step | Lean | What Lean proves |
|---|---|---|
| Negative Schwarzian derivative and its chain rule | `slopes_mul_lt`, `gauge_lt` (`Schwarz`) | **Replaced** by two inequalities for the iterates `G = F^n`, `n ≥ 1`, for `η > 4`, on an interval `I` without zeros of `G'`: `G'(x) G'(y) (x - y)² < (G(x) - G(y))²` for distinct `x, y` in `I`, and for each `y` in `I` the function `b ↦ G'(y)/(G(b) - G(y)) - 1/(b - y)` is strictly increasing on `I` with `y` removed, also from one side of `y` to the other. The first is proved for `F` with hyperbolic functions and gives the second one for `F`. Both pass to compositions. No third derivative occurs. |
| The hypotheses of the basin criterion | `CritData` (`Repel`) | The orbits of `C` and `-C` stay in the interior of the basin, `F(C) < C` and `-C < F(-C)`. |
| The endpoint sequences and the interval `J` | `CritData.exists_lt`, `CritData.exists_gt`, `CritData.preimage_right`, `CritData.preimage_left` (`Repel`), `CritData.iterate_bounded` (`Measure`) | **Replaced** in part: Lean fixes no interval `J`. For each start and each large time it takes points on both sides that reach `C` and `-C`. |
| Every other cycle is strictly repelling | `exists_fixed_right`, `exists_fixed_left`, `CritData.repelling` (`Repel`) | The same argument with `G = F^(2p)`: there would be a next fixed point of slope at least one, on one side of `y` if `G'(y) = 1` and on both sides if `G'(y) < 1`. Two fixed points contradict the first inequality when the product of their slopes is at least one. |
| Inverse branches with bounded distortion | `Branch.lower`, `Branch.upper`, `Branch.middle`, `exists_branch` (`Branches`), `CritData.branch_times` (`Measure`) | **Replaced** in part: the second inequality gives a Lipschitz bound on the middle part of a branch. The factor nine of the text is not used. |
| The set `K` has empty interior | `CritData.fixed_or_basin`, `CritData.eventually_eq_of_expanding`, `CritData.dense_interior` (`Measure`) | The interior of the basin is dense, by overlapping images of a small interval. |
| The nonconverging starts have measure zero | `CritData.exists_short`, `CritData.captures` (`Measure`) | The density argument of the text. |
| The basin is open for a strictly attracting cycle | `basin_open_of_attracting` (`Phase`) | As stated. |

## Section 2. The two-point case

| Step | Lean | What Lean proves |
|---|---|---|
| No two-cycle for `0 < η ≤ 8` | `sig_lt_tangent` (`Map`), `abs_gd_half_lt`, `no_two_cycle` (`Examples`) | Every nonzero point moves closer to zero. |
| The point `s₀` | `ratio_strictAnti`, `exists_half_point` (`Two`) | The quotient `(σ(z) - 1/2)/z` decreases strictly. The point exists for `η > 8`, with a slope below one in absolute value. |
| Convergence of the critical points | `tendsto_of_closer`, `half_cycle` (`Two`) | **Replaced** in part: each step of `-F` brings each positive point other than `s₀` strictly closer to `s₀`, in both cases for the critical point, `C ≥ s₀` and `C ≤ s₀`. The bound of the slope on `[C, M]` is not needed. |
| Conclusion | `two_point_threshold` (`Two`) | The threshold is `8`, and no two-cycle exists for `0 < η ≤ 8`. |

## Section 3. Coordinates and uniform bounds

| Step | Lean | What Lean proves |
|---|---|---|
| `ηρ = 2(1+ρ)²`, `d₀ = 2(1+ρ)`, `D(t) = 2` | `eta_mul_exp_turn`, `tail_turn` (`Param`), `den_turn` (`Band`) | As stated. |
| The bounds for `t`, `ρ`, `d₀`, `ε` | `turn_gt`, `exp_neg_turn_lt` (`Param`), `tail_turn_bounds`, `exp_neg_lt` (`Band`) | As stated. |
| `t_h` and `w_h` | `hasDerivAt_turn`, `turnD_bounds`, `hasDerivAt_band`, `factorW_bounds` (`Band`) | `0 < t_h < 0.23` and `0.61 < w_h < 1`, with `w_h = 1 - d₀/h`. |
| `w(6) < -0.02`, and `w` runs through the band | `band_six`, `exists_band_eq`, `band_strictMono` (`Band`) | As stated. |
| Display (1) | `hump_quad`, `hump_le_self`, `hump_le_two_fifths`, `den_bounds`, `exists_crit_offset` (`Param`) | **Replaced** in part by the bounds that the later steps use: `u - 1.12 u² ≤ H(u) ≤ u - 0.4 u²` and `1.27 < D(t+u) < 2.57` on `[-1/4, 9/20]`, `H ≤ 0.4`, and `9/20 < c < 9/10`. |
| Decimal bounds | `le_exp_of`, `exp_le_of` (`Param`) | Partial sums of the exponential series, checked in the kernel. |

## Section 4. The two passages around the cycle

| Step | Lean | What Lean proves |
|---|---|---|
| The representatives as indices | `gd_index`, `iterate_eq_run` (`Runs`), `idx_eq_iff`, `exists_time`, `isTurn_first`, `isTurn_second` (`Itin`) | The point at time `i` is `k h + R + e` with an index `k` between `a - N` and `a - 1`. Each index occurs once in `N` steps, and `-1` occurs at the time `N - r`. The error `e` is a recursion over the list of the indices (`run`). |
| Estimates (2) and (3) | `sum_wt_le`, `abs_run_sub_le` (`Runs`), `wtSum_small`, `pass_eq`, `abs_err_le` (`Passage`) | `Pass = w + H(u) - err` with `|err| ≤ 4.4 e^(-h)`. |
| Signs at the visits, and the sign count | `position` (`Passage`), `position_all`, `cycle_period`, `cycle_signs` (`Lock`) | A fixed offset in the domain gives a cycle of least period `N` with `a` positive and `N - a` negative points. |
| Formula (4) | `hasDerivAt_pass`, `prodQ_bounds` (`Passage`) | As stated, with `1 - 4.4 e^(-h) ≤ Q ≤ 1`. |
| Strict concavity of the maps on `J₀` | `retD_mul_lt`, `ret_gauge` (`Fold`) | **Replaced** by the two inequalities of `Schwarz`, applied to the return map. Lean does not prove concavity. |
| Increase in `h` | `hasDerivAt_run_param` (`Runs`), `hasDerivAt_pass_param`, `pass_param_ge` (`Passage`) | The derivative in `h` up to `14 e^(-h)`, and the increase by at least `0.29 (h' - h)`. |

## Section 5. A single fold followed by locking

| Step | Lean | What Lean proves |
|---|---|---|
| The unique fold in the band | `exists_fold`, `ret_le_of_fold`, `retD_eq_one`, `fixed_unique`, `FoldAt.unique` (`Fold`) | **Replaced** in part: the fold is found as the least `h` in a compact set of pairs `(h, u)` whose offset `u` does not move down, not with the maximum as a function of `h`. |
| Nothing below the fold | `FoldAt.lt_below` (`Fold`) | Below the fold in the band the graph is strictly below the diagonal. |
| The nondegenerate saddle-node | `FoldAt.second_neg`, `FoldAt.param_pos` (`Saddle`) | `P_zz < 0` and `P_h > 0` at the fold offset. |
| The same signs along the cycle | `paramD_step`, `second_step`, `FoldAt.signs` (`Saddle`) | **Replaced** in part: explicit formulas for one step along the cycle take the place of the conjugacy. |
| Locking in the band | `exists_top` (`Fold`), `crit_of_interval`, `lock_of_top` (`Lock`) | The largest fixed offset attracts both critical points, also at the fold itself. |
| Locking for `w ≥ 0.02` | `pass_big`, `pass_closer`, `lock_big` (`Lock`) | The passages map `[0.02, w + 0.42]` into its interior and bring two points strictly closer. |
| The branch of attracting cycles | `FoldAt.continuous_choice`, `saddle_node_at_threshold` (`Saddle`) | **Replaced**: a compactness argument with uniqueness gives continuity on `[E, ∞)`. The implicit function theorem is not used, and smoothness is not claimed. |

## Section 6. Why this is the last threshold

| Step | Lean | What Lean proves |
|---|---|---|
| Cycles stay bounded | `periodic_le`, `abs_periodic_le` (`Below`) | A bound that is uniform for bounded `η`. |
| All cycles of least period `N` are repelling just below the fold | `FoldAt.eventually_repelling` (`Below`) | The limit argument of the text. |
| Then the step size is not locked | `countable_basin`, `not_locked_of_repelling` (`Two`) | The basin of a strictly repelling cycle is countable. |
| Conclusion | `FoldAt.threshold_eq`, `failure_below_threshold`, `full_measure_cycle` (`Below`) | `E(a, N) = N h` at the fold. |

## Section 7. The first correction from the other visits

| Step | Lean | What Lean proves |
|---|---|---|
| Estimate (5) | `FoldAt.abs_band_le` (`First`) | As stated. |
| The visits of type one | `idx_neg_two`, `idx_one`, `second_typ` (`First`) | For `r < N/2` the index `-2` and, when present, the index `1` occur in the first passage. |
| Estimate (6) | `first_passage`, `second_passage` (`First`) | As stated. |
| The bound with `160` | `FoldAt.lead_bound` (`First`) | As stated, for every numerator. |
| The characterization of the fold | `fold_characterization` (`First`) | As in the theorem. |
| The extreme numerators | `upperU_strictMono`, `FoldAt.seven_half`, `second_tail_ge`, `extreme_numerators` (`First`) | The comparison of the text. |

## Section 8. Uniform limit

| Step | Lean | What Lean proves |
|---|---|---|
| Uniform convergence | `unif`, `tendsto_unif`, `Along` (`Asymp`) | **Replaced** in form: a uniform limit is a limit along a filter on the labels. |
| The limits of `ρ`, `h`, `w`, `h - 2 log η` | `Along.rho`, `Along.h_top`, `Along.band_zero`, `Along.sub_log`, `Along.log_div` (`Asymp`) | As stated. |
| Conclusion for `E(a, N)` | `uniform_asymptotics` (`Asymp`) | Both limits. |
| The gap from the extreme numerators | `upperU_sub`, `second_tail_eq`, `Along.eps_log`, `extreme_gap_limit` (`Asymp`) | The limit `e^(-4)`. |

## Section 9. Comparing two labels at a common step size

| Step | Lean | What Lean proves |
|---|---|---|
| Existence and uniqueness of `p/M`, and `M ≥ 3` | `simplest_fraction` (`Fractions`) | As stated. |
| The arithmetic of `J`, `K`, `L`, `κ` | `IsPair.facts` (`Pairs`), `IsPair.kappa_cases` (`Order`) | `κ > 0`, or `κ = -1` with `K = 0` and `L = -1`. The second case is `m(a') < min(M - 1, m(a))`. |
| The case `J = 1` below `N = 7` | `IsRep.eq_one`, `complete_ordering` (`Order`) | From the comparison with the numerator `1`. |
| The range (7) | `Big`, `FoldAt.big`, `Big.factors`, `Big.mul_eps` (`Offsets`) | **Replaced** in part by slightly smaller ranges: `h ≥ 8.7`, `ρ < 0.036`, `ε < 1/5900`, `N ε ≤ 0.0013`, `0.269 < A < 0.271`, `2 < B < 2.147`. |
| Estimate (8) | `FoldAt.offsets` (`Offsets`), `FoldAt.offset_other` (`Order`) | As stated. |
| Identity (9) | `Big.pass_transmit` (`Order`) | **Replaced**: the second passage transmits a difference up to the relative error `101 ε`. No factor `λ` is introduced. |
| Estimate (10) | `Big.displacement`, `Big.sign_bound` (`Order`) | **Replaced** in the constant: the error is at most `(365 + 185 (J + 1)) ε^(J+1)`. This is less than `A ε^J`. |

## Section 10. The cost of changing the visits

| Step | Lean | What Lean proves |
|---|---|---|
| Deletion of the types above `J`, insertion, adjacent exchange, display (12) | `swap_sum` (`Swaps`), `run_compare` (`Compare`), `Big.passage_compare` (`Offsets`) | **Replaced**: no list is changed step by step. The difference of the two accumulated errors is written as one double sum over the common visits. To leading order only the pairs contribute whose order differs, together with the visits of the type `J` that one passage has and the other does not have. |
| The size of one term | `term_den_near`, `sgn_term_sub` (`Swaps`), `Big.amplitudes` (`Offsets`) | One visit contributes `A ε^j` or `B ε^j` up to a small relative error. |

## Section 11. The arithmetic of the lists

| Step | Lean | What Lean proves |
|---|---|---|
| The order by fractional parts | `Ctx.idx_time`, `Ctx.mem_visits`, `Ctx.before_iff` (`Times`) | **Replaced** in form: the fractional parts are written with the integer parts `flr N r k` of `k r / N`. The passage of an index and the order of two indices are inequalities between integer parts. |
| Missing indices | `Ctx.count_top` (`Times`) | **Replaced**: no index is added. Over both passages the index `J` occurs once, or not at all if `J = m(a)`, and the index `-1 - J` occurs once. |
| Changes of passage | `flr_simplest`, `jump_of_simplest` (`Pairs`), `mem_visits_low` (`Times`) | The integer parts of the multiples up to `J` agree for both labels. Those of the multiple `J + 1` differ exactly when `J + 1 = M`. |
| Changes within a passage | `swap_low` (`Times`), `leadCount_sub` (`Pairs`) | The pairs with the type sum `J` that change their order, and their numbers in the two passages. The difference of these numbers comes from a telescoping sum and not from the list of the collision times. |
| The sum | `lead_algebra`, `displace_sum` (`Order`) | The leading term `A (2 B K + L)`. |

## Section 12. From displacement to threshold gaps

| Step | Lean | What Lean proves |
|---|---|---|
| The sign of the gap | `FoldAt.lt_of_ret_gt`, `IsPair.fold_sign`, `complete_ordering` (`Order`) | As stated. |
| Ties and the number of values | `exists_pair`, `equal_thresholds_iff`, `distinct_thresholds` (`Order`) | As stated. |
| The change of the return map with `h` | `pass_param_near`, `ret_param_near` (`Transfer`) | `2 W (h' - h)` up to `500 e |h' - h|`, where `e` bounds `e^(-h)` and `e^(-h')`. The mean value theorem is applied to each passage. |
| Display (13) | `IsPair.gap_bounds` (`Gap`) | The two inequalities, with explicit constants. |
| The expansion | `gap_numbers`, `IsPair.gap_core`, `IsPair.gap_expansion_seven`, `gap_expansion` (`Gap`) | The constant `1100` serves for every `N ≥ 7`. |
| The limit and the ratio | `tendsto_scaled_gap`, `gap_limit`, `tendsto_gap_ratio`, `gap_ratio` (`Gap`) | As stated. |
| The example `N = 6k + 1` | `large_kappa` (`Gap`) | `κ = 8k - 5` for `k ≥ 2`. The remark on the size of the error without `W` is not stated in Lean. |
| The two sides of `1/3` and the class of `2` | `kappa_sides`, `lower_pair`, `upper_pair`, `gap_two`, `lower_and_upper_side`, `numerator_two` (`Gap`) | As stated. |

The summary theorem `label_denominator_cycle_law` (`Main`) follows from `full_measure_cycle`, `uniform_asymptotics`,
`complete_ordering` and `equal_thresholds_iff`. Its statement that there are step sizes at or arbitrarily little
below `E(a, N)` where locking fails is `exists_failure_near`, which follows from the definition of the infimum.
