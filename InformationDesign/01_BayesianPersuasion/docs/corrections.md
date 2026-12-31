# Scope and conventions

Kamenica, E. & Gentzkow, M. (2011), "Bayesian Persuasion", *American Economic Review*
101(6): 2590–2615, DOI [`10.1257/aer.101.6.2590`](https://doi.org/10.1257/aer.101.6.2590)
(published AER Version of Record verified pp. 2595–2597).

No correction to Proposition 1 or either corollary is needed for the finite model.
The following choices make the formal statements precise.

* **Domains (pp. 2593–2595).** The paper allows compact action spaces. Here states
  and actions are finite and actions are nonempty. A belief of total mass one rules
  out an empty state space. The proofs also cover a singleton action set and actions
  that are never best responses. Equality on finite types can be supplied locally
  when forming a filter. The implementation theorem takes a full-support prior.
* **Finite support (p. 2595, footnote 4).** A finite index type labels atoms. Equal
  posteriors may have different labels, and zero-weight labels are allowed. Only
  positive-weight labels need to reproduce their posterior after splitting. The
  prior assigned at null signals contributes nothing to the value or mean.
* **Obedience (pp. 2594–2595, 2610).** The message type for a straightforward signal
  is the entire action type. Unused labels have zero probability. A recommendation
  must maximize Sender's expected payoff among Receiver's best responses. If both
  players remain indifferent, the recommendation itself is an admissible selection
  under footnote 2. `Preferred.indirect_eq` proves that all such selections give
  the same Sender value.
* **Attainment — Proved (pp. 2596–2597).** `upperSemicontinuous_indirect` verifies
  the regularity claim. For existence, the finite-action proof maximizes a linear
  objective over compact rows of signal probabilities subject to closed obedience
  inequalities. It requires no continuity of the action selector. The graph of the
  indirect value can have jumps. The proof never assumes that graph is closed.
  `Distribution.exists_signal_of_plausible` extends implementation to boundary
  priors by using the lottery weights as the row in every zero-probability state.
* **Example (pp. 2591, 2597).** Numerical constants are exact fractions in ℝ.
  A posterior of exactly one half leads to conviction, since the judge is indifferent
  and the prosecutor strictly prefers it. Optimality is proved without a uniqueness
  claim about labels or equivalent experiments.
