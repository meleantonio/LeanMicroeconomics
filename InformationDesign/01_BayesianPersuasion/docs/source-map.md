# Source map

Kamenica, E. & Gentzkow, M. (2011), "Bayesian Persuasion", *American Economic Review*
101(6): 2590–2615, DOI [`10.1257/aer.101.6.2590`](https://doi.org/10.1257/aer.101.6.2590)
(published AER Version of Record verified pp. 2595–2597).

The [published paper](https://web.stanford.edu/~gentzkow/research/BayesianPersuasion.pdf#page=6)
supplies the statement numbers and printed pages. The setup on pp. 2593–2594,
equation (1) on p. 2591 and the proof in Appendix A on p. 2610 supply supporting details.
Names below are relative to `BayesianPersuasion`. See [conventions](corrections.md)
for the finite scope and null events.

## Beliefs, signals and implementation

| Source | Result | Lean |
| --- | --- | --- |
| pp. 2593–2594 | Finite states, probabilities and interior prior | `Belief`, `Belief.nonempty`, `Belief.FullSupport` |
| p. 2594, footnote 2 | Receiver maximizes first, then Sender breaks ties | `expected`, `BestResponse`, `bestResponse_nonempty`, `Preferred`, `exists_preferred`, `choice_preferred` |
| pp. 2594–2595 | Indirect value is independent of any remaining tie | `indirect`, `Preferred.indirect_eq` |
| p. 2594 | Signal, realization probabilities, Bayes' rule and induced distribution | `Signal`, `Signal.mass`, `Signal.exists_realization`, `Signal.posterior_prob`, `Signal.mass_mul_posterior`, `Signal.induced` |
| pp. 2594–2595, footnote 4 | Finite posterior support, barycenter and expected value | `Distribution`, `Distribution.Plausible`, `Distribution.value`, `feasible` |
| p. 2595 | Expected payoff over positive-mass realizations | `Signal.value`, `Signal.value_eq_sum`, `Signal.induced_value` |
| Proposition 1(i) → (iii), p. 2595 | The induced distribution averages to the prior and preserves value | `Signal.induced_plausible`, `Signal.value_mem_feasible` |
| Proposition 1(iii) → (i), pp. 2595–2596 | The explicit split recovers joint probabilities, weights, supported posteriors and payoff | `Distribution.split`, `split_joint`, `split_mass`, `split_posterior`, `split_value` in `Distribution` |
| Proposition 1(i) → (ii), pp. 2595, 2610 | Group messages by selected action. A pooled Receiver tie implies a tie on each positive-weight constituent | `Preferred.of_pool`, `Signal.pool`, `Signal.pool_mass_mul_expected`, `Signal.pool_straightforward`, `Signal.pool_value` |
| Proposition 1, pp. 2595–2596 | **Proved** for every target value across all three formulations, with (ii) formalised as `Preferred`-obedience (each positive-mass recommendation is a Sender-preferred Receiver best response; Sender payoff equivalence holds, though under ties two recommendations can satisfy `Preferred`-obedience without a single belief-only selector following both—see `docs/corrections.md`) | `Achievable`, `DirectlyAchievable`, `achievable_iff_feasible`, `proposition_1` |
| Corollary 1, p. 2596 | **Proved** for strict improvements and the constrained maximum | `StrictlyBenefits`, `corollary_1`, `isGreatest_feasible` |

## Concavification and existence

| Source | Result | Lean |
| --- | --- | --- |
| p. 2596 | Feasible values are nonempty and bounded above. Their supremum defines the value | `indirect_mem_feasible`, `feasible_bddAbove`, `V` |
| p. 2596 | Exact graph hull slice and its supremum | `mem_feasible_iff`, `feasible_eq_convexHull_slice`, `V_eq_sSup_convexHull` |
| p. 2596 | Finite Jensen concavity is equivalent to binary concavity | `ConcaveOnBeliefs`, `concaveOnBeliefs_iff` |
| p. 2596 | Concave least majorant, pointwise infimum, equality for a concave indirect value | `V_concave`, `indirect_le_V`, `V_le_of_concave`, `V_eq_sInf`, `V_eq_of_concave` |
| p. 2596, after Corollary 1 | Compact simplex and upper semicontinuity | `Belief.compactSpace`, `isClosed_indirect_ge`, `upperSemicontinuous_indirect` |
| pp. 2596–2597 | **Attainment — Proved** for finite actions, including boundary priors | `exists_optimal_signal`, `exists_optimal_distribution`, `V_mem_convexHull` |
| Corollary 2, p. 2597 | **Proved**. The greatest signal payoff equals the concavification. Strict benefit is equivalent to a strict gap | `Signal.IsOptimal`, `Signal.isOptimal_iff`, `Signal.value_le_V`, `strictlyBenefits_iff_lt_V`, `corollary_2` |

The hull argument uses Mathlib's `mem_convexHull_iff_exists_fintype` and `Convex.sum_mem`.
The existence proof uses `isCompact_pi_infinite` and `IsCompact.exists_isMaxOn`.
It maximizes a continuous payoff on `obedientKernels`. Pooling represents every feasible
payoff in that problem. The true payoff at its maximizer is at least the objective by
`recommendedPayoff_le_value`, and at most `V` by `Signal.value_le_V`. Pooling once more
gives an optimal straightforward signal. Its induced distribution has at most one atom
per action. All mathematical imports come from the pinned Mathlib dependency.

## Prosecutor and judge

Within `BayesianPersuasion.Prosecutor`, state 1 is guilt and action 1 is conviction.

| Source | Result | Lean |
| --- | --- | --- |
| pp. 2591, 2597 | Payoff tables, prior, step payoff including conviction at equality and zero default payoff | `u`, `v`, `prior`, `prior_fullSupport`, `indirect_eq`, `indirect_prior` |
| p. 2597 | Guilt probabilities 0 and 1/2 with weights 2/5 and 3/5 | `τ`, `split_data`, `plausible`, `split_value` |
| p. 2591, equation (1), and p. 2597 | All four signal entries, posteriors, obedience and payoff | `signal`, `equation_1`, `signal_posterior`, `signal_straightforward`, `signal_value` |
| p. 2597 | **Proved**. The envelope is the lesser of 1 and twice the probability of guilt. The optimum at 3/10 is 3/5 | `g_concave`, `indirect_le_g`, `binarySplit_plausible`, `binarySplit_value`, `V_eq`, `V_prior`, `optimal_gain` |

No obligations remain within the stated finite scope. General compact action spaces,
arbitrary measures over posteriors, uniqueness of experiments and the paper's subsequent
results lie outside this project.
