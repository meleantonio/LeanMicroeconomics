# Bayesian persuasion in Lean

Kamenica, E. & Gentzkow, M. (2011), "Bayesian Persuasion", *American Economic Review*
101(6): 2590–2615, DOI [`10.1257/aer.101.6.2590`](https://doi.org/10.1257/aer.101.6.2590)
(published AER Version of Record verified pp. 2595–2597).

This standalone project in
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics)
formalizes persuasion with finite states, actions, signals and posterior support.
The main equivalence `proposition_1` characterizes each achievable Sender payoff by
both an obedient recommendation scheme and a finite Bayes-plausible posterior lottery.
`corollary_1` tests for strict benefit. `corollary_2` identifies the maximum with
the least concave majorant at the prior and characterizes strict benefit by a gap.

**Attainment — Proved.** A maximizer exists for every prior, including boundary points.
`exists_optimal_signal` gives a straightforward signal with at most one message per
action. `exists_optimal_distribution` gives a finite posterior lottery attaining the
same value. `Signal.isOptimal_iff` compares each signal with all finite experiments.
The proof optimizes over a compact set of obedient signal probabilities.

In the prosecutor–judge example the prior probability of guilt is 3/10. The optimal
signal induces posterior guilt probabilities 0 and 1/2 with weights 2/5 and 3/5.
The conviction probability rises from zero to 3/5. `Prosecutor.V_eq` computes the
value for every binary prior.

See the [source map](docs/source-map.md), [scope and conventions](docs/corrections.md)
and [library index](../../README.md). Use `import BayesianPersuasion` and the namespace
`BayesianPersuasion`. Lean and Mathlib are pinned to `v4.34.0`. Mathlib is the only
direct dependency. The copied Lake manifest retains the template's package-name field.
The package, library and root import are set by `lakefile.toml` and `BayesianPersuasion.lean`.

## Library map

The library has **88 theorems** and **139 audited declarations**.

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](BayesianPersuasion/Basic.lean) | 9 | Beliefs, choices, feasible values and bounds |
| [Signals](BayesianPersuasion/Signals.lean) | 17 | Bayes' rule, induced distributions and splitting |
| [Pooling](BayesianPersuasion/Pooling.lean) | 4 | Pooling by action and preservation of ties |
| [Persuasion](BayesianPersuasion/Persuasion.lean) | 5 | Proposition 1 and the strict-benefit tests |
| [Concavification](BayesianPersuasion/Concavification.lean) | 11 | Graph hull, concavity and least majorant |
| [Topology](BayesianPersuasion/Topology.lean) | 7 | Compact simplex and upper semicontinuity |
| [Attainment](BayesianPersuasion/Attainment.lean) | 14 | Optimal signals and distributions, Corollary 2 |
| [Prosecutor](BayesianPersuasion/Prosecutor.lean) | 21 | Binary value function and explicit investigation |

## Build and verify

From this project directory, the first command selects the same imports as CI.

```sh
lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' BayesianPersuasion/*.lean | sort -u)
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The [verification record](verification/verification.json) reports the build, fresh
source elaboration and declaration audits. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted. The verifier rejects warnings and proof placeholders.
