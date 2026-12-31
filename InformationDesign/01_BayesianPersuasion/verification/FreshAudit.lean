import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/

/-!
# Beliefs, best responses and posterior lotteries

Kamenica and Gentzkow (2011), pp. 2594–2596. The action set is finite. A belief is
a point of the entire simplex, including its boundary. Finite lotteries may have repeated
posteriors and zero weights. In particular the same index type can label signal realizations.
-/

namespace BayesianPersuasion

/-- A probability vector on the finite state space (p. 2594). -/
structure Belief (Ω : Type) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_one : ∑ ω, prob ω = 1

variable {Ω A K : Type} [Fintype Ω]

/-- Probability vectors determine beliefs. -/
@[ext] theorem Belief.ext {μ ν : Belief Ω} (h : μ.prob = ν.prob) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- A belief of total mass one already witnesses that the state space is nonempty. -/
theorem Belief.nonempty (μ : Belief Ω) : Nonempty Ω := by
  have h : 0 < ∑ ω, μ.prob ω := by rw [μ.sum_one]; exact zero_lt_one
  obtain ⟨ω, _, _⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => μ.nonneg i)).mp h
  exact ⟨ω⟩

/-- The prior assigns positive probability to every state. -/
def Belief.FullSupport (μ : Belief Ω) : Prop := ∀ ω, 0 < μ.prob ω

/-- Expected utility at a fixed action (p. 2594). -/
noncomputable def expected (u : A → Ω → ℝ) (μ : Belief Ω) (a : A) : ℝ :=
  ∑ ω, μ.prob ω * u a ω

/-- Membership in Receiver's set of best responses at a belief (p. 2594). -/
def BestResponse (u : A → Ω → ℝ) (μ : Belief Ω) (a : A) : Prop :=
  ∀ b, expected u μ b ≤ expected u μ a

/-- Sender's favorite among Receiver's best responses, allowing residual ties (p. 2594). -/
def Preferred (u v : A → Ω → ℝ) (μ : Belief Ω) (a : A) : Prop :=
  BestResponse u μ a ∧ ∀ b, BestResponse u μ b → expected v μ b ≤ expected v μ a

/-- A finite posterior lottery with weights summing to one (pp. 2594–2595, footnote 4). -/
structure Distribution (Ω K : Type) [Fintype Ω] [Fintype K] where
  weight : K → ℝ
  nonneg : ∀ k, 0 ≤ weight k
  sum_one : ∑ k, weight k = 1
  posterior : K → Belief Ω

/-- Bayes plausibility is the coordinatewise barycenter restriction (p. 2594). -/
def Distribution.Plausible [Fintype K] (τ : Distribution Ω K) (μ : Belief Ω) : Prop :=
  ∀ ω, ∑ k, τ.weight k * (τ.posterior k).prob ω = μ.prob ω

variable [Nonempty A]

/-- Receiver's best-response set is nonempty. -/
theorem bestResponse_nonempty [Finite A] (u : A → Ω → ℝ) (μ : Belief Ω) :
    {a | BestResponse u μ a}.Nonempty := by
  let := Fintype.ofFinite A
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (expected u μ) Finset.univ_nonempty
  exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩

/-- The two finite maximizations produce a Sender-preferred best response. -/
theorem exists_preferred [Finite A] (u v : A → Ω → ℝ) (μ : Belief Ω) :
    ∃ a, Preferred u v μ a := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨a, ha⟩ := bestResponse_nonempty u μ
  let B := Finset.univ.filter (BestResponse u μ)
  have hB : B.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨b, hb, hmax⟩ := B.exists_max_image (expected v μ) hB
  exact ⟨b, (Finset.mem_filter.mp hb).2,
    fun c hc => hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩

variable [Fintype A]

/-- Select one such action, as in footnote 2 on p. 2594. -/
noncomputable def choice (u v : A → Ω → ℝ) (μ : Belief Ω) : A :=
  (exists_preferred u v μ).choose

/-- The selected action solves both maximizations. -/
theorem choice_preferred (u v : A → Ω → ℝ) (μ : Belief Ω) :
    Preferred u v μ (choice u v μ) :=
  (exists_preferred u v μ).choose_spec

/-- Sender's indirect value at a posterior (p. 2595). -/
noncomputable def indirect (u v : A → Ω → ℝ) (μ : Belief Ω) : ℝ :=
  expected v μ (choice u v μ)

/-- Further ties in the selected action leave Sender's indirect value unchanged. -/
theorem Preferred.indirect_eq {u v : A → Ω → ℝ} {μ : Belief Ω} {a : A}
    (h : Preferred u v μ a) : indirect u v μ = expected v μ a :=
  (h.2 _ (choice_preferred u v μ).1).antisymm ((choice_preferred u v μ).2 a h.1)

/-- Sender's expected indirect value under a posterior lottery (p. 2595). -/
noncomputable def Distribution.value [Fintype K] (τ : Distribution Ω K)
    (u v : A → Ω → ℝ) : ℝ :=
  ∑ k, τ.weight k * indirect u v (τ.posterior k)

/-- Values attainable by finite Bayes-plausible lotteries (Proposition 1(iii), p. 2595). -/
def feasible (u v : A → Ω → ℝ) (μ : Belief Ω) : Set ℝ :=
  {z | ∃ (K : Type) (_ : Fintype K) (τ : Distribution Ω K), τ.Plausible μ ∧ τ.value u v = z}

/-- The prior alone is Bayes plausible and gives the no-information payoff. -/
theorem indirect_mem_feasible (u v : A → Ω → ℝ) (μ : Belief Ω) :
    indirect u v μ ∈ feasible u v μ := by
  let τ : Distribution Ω Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun _ => μ⟩
  exact ⟨Unit, inferInstance, τ, fun ω => by simp [τ], by simp [Distribution.value, τ]⟩

/-- The finite table of state payoffs uniformly bounds the expected payoffs from above. -/
theorem feasible_bddAbove (u v : A → Ω → ℝ) (μ : Belief Ω) :
    BddAbove (feasible u v μ) := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun p : A × Ω => v p.1 p.2)).bddAbove
  have hu (ν : Belief Ω) : indirect u v ν ≤ M := by
    calc
      indirect u v ν ≤ ∑ ω, ν.prob ω * M := Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hM ⟨(choice u v ν, ω), rfl⟩) (ν.nonneg ω)
      _ = M := by rw [← Finset.sum_mul, ν.sum_one, one_mul]
  refine ⟨M, ?_⟩
  rintro _ ⟨K, _, τ, _, rfl⟩
  calc
    τ.value u v ≤ ∑ k, τ.weight k * M := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hu _) (τ.nonneg k)
    _ = M := by rw [← Finset.sum_mul, τ.sum_one, one_mul]

/-- The value of persuasion, defined initially as a supremum (pp. 2596–2597). -/
noncomputable def V (u v : A → Ω → ℝ) (μ : Belief Ω) : ℝ :=
  sSup (feasible u v μ)

/-- Every feasible posterior lottery has value at most the supremum. -/
theorem Distribution.value_le_V [Fintype K] (τ : Distribution Ω K)
    (u v : A → Ω → ℝ) (μ : Belief Ω) (hp : τ.Plausible μ) :
    τ.value u v ≤ V u v μ :=
  le_csSup (feasible_bddAbove u v μ) ⟨K, inferInstance, τ, hp, rfl⟩

end BayesianPersuasion

/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/

/-!
# Finite experiments and Bayes plausibility

Kamenica and Gentzkow (2011), pp. 2594–2596. Bayes' rule at a positive-mass message
gives a posterior. We use the prior at null messages, whose contributions vanish.
The splitting formula realizes each positive-weight atom of a plausible lottery.
-/

namespace BayesianPersuasion

/-- A finite signal specifies a probability vector on messages in each state (p. 2594). -/
structure Signal (Ω S : Type) [Fintype S] where
  π : Ω → S → ℝ
  nonneg : ∀ ω s, 0 ≤ π ω s
  sum_one : ∀ ω, ∑ s, π ω s = 1

variable {Ω S A K : Type} [Fintype Ω] [Fintype S] [Fintype K]

namespace Signal

variable (σ : Signal Ω S)

/-- Ex ante probability of a realization (p. 2594). -/
noncomputable def mass (μ : Belief Ω) (s : S) : ℝ :=
  ∑ ω, μ.prob ω * σ.π ω s

/-- Each message has nonnegative probability. -/
theorem mass_nonneg (μ : Belief Ω) (s : S) : 0 ≤ σ.mass μ s :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (σ.nonneg ω s)

/-- The unconditional message probabilities sum to one. -/
theorem sum_mass (μ : Belief Ω) : ∑ s, σ.mass μ s = 1 := by
  unfold mass
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, σ.sum_one, mul_one, μ.sum_one]

/-- Some realization has positive probability at every prior. -/
theorem exists_realization (μ : Belief Ω) : ∃ s, 0 < σ.mass μ s := by
  have h : 0 < ∑ s, σ.mass μ s := by rw [σ.sum_mass]; exact zero_lt_one
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => σ.mass_nonneg μ i)).mp h
  exact ⟨s, hs⟩

/-- Bayes posterior at a realization, extended by the prior on null events (p. 2594). -/
noncomputable def posterior (μ : Belief Ω) (s : S) : Belief Ω :=
  if h : 0 < σ.mass μ s then
    { prob := fun ω => μ.prob ω * σ.π ω s / σ.mass μ s
      nonneg := fun ω => div_nonneg (mul_nonneg (μ.nonneg ω) (σ.nonneg ω s)) h.le
      sum_one := by rw [← Finset.sum_div]; exact div_self h.ne' }
  else μ

/-- On the support this extension is the usual conditional probability. -/
theorem posterior_prob (μ : Belief Ω) (s : S) (hs : 0 < σ.mass μ s) (ω : Ω) :
    (σ.posterior μ s).prob ω = μ.prob ω * σ.π ω s / σ.mass μ s := by
  rw [posterior, dite_eq_left hs]

/-- Joint probabilities factor in both directions, including at zero mass. -/
theorem mass_mul_posterior (μ : Belief Ω) (s : S) (ω : Ω) :
    σ.mass μ s * (σ.posterior μ s).prob ω = μ.prob ω * σ.π ω s := by
  rcases (σ.mass_nonneg μ s).eq_or_lt with hz | hs
  · have h := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => μ.prob i * σ.π i s)
      (fun i _ => mul_nonneg (μ.nonneg i) (σ.nonneg i s))).mp hz.symm ω (Finset.mem_univ _)
    rw [← hz, zero_mul, h]
  rw [σ.posterior_prob μ s hs, mul_div_cancel₀ _ hs.ne']

/-- The distribution induced by a signal, keeping separate labels for repeated atoms. -/
noncomputable def induced (μ : Belief Ω) : Distribution Ω S :=
  ⟨σ.mass μ, σ.mass_nonneg μ, σ.sum_mass μ, σ.posterior μ⟩

/-- Proposition 1, necessity (pp. 2595–2596). The mean posterior is the prior. -/
theorem induced_plausible (μ : Belief Ω) : (σ.induced μ).Plausible μ := by
  intro ω
  simp only [induced, mass_mul_posterior, ← Finset.mul_sum, σ.sum_one, mul_one]

variable [Fintype A] [Nonempty A]

/-- Sender's value is a sum over realized messages (pp. 2594–2595). -/
noncomputable def value (u v : A → Ω → ℝ) (μ : Belief Ω) : ℝ :=
  ∑ s with 0 < σ.mass μ s, σ.mass μ s * indirect u v (σ.posterior μ s)

/-- Including null messages leaves the expected payoff unchanged. -/
theorem value_eq_sum (u v : A → Ω → ℝ) (μ : Belief Ω) :
    σ.value u v μ = ∑ s, σ.mass μ s * indirect u v (σ.posterior μ s) := by
  apply Finset.sum_filter_of_ne
  intro s _ hs
  exact lt_of_le_of_ne (σ.mass_nonneg μ s) fun h => hs (by rw [← h, zero_mul])

/-- Evaluating the induced posterior lottery gives exactly the signal value. -/
theorem induced_value (u v : A → Ω → ℝ) (μ : Belief Ω) :
    (σ.induced μ).value u v = σ.value u v μ :=
  (σ.value_eq_sum u v μ).symm

/-- Every signal attains a feasible posterior payoff. -/
theorem value_mem_feasible (u v : A → Ω → ℝ) (μ : Belief Ω) :
    σ.value u v μ ∈ feasible u v μ :=
  ⟨S, inferInstance, σ.induced μ, σ.induced_plausible μ, σ.induced_value u v μ⟩

/-- No finite signal exceeds the value of persuasion. -/
theorem value_le_V (u v : A → Ω → ℝ) (μ : Belief Ω) : σ.value u v μ ≤ V u v μ :=
  le_csSup (feasible_bddAbove u v μ) (σ.value_mem_feasible u v μ)

/-- A straightforward signal recommends a Sender-preferred best response whenever
the recommendation occurs (p. 2595). Unused actions are allowed as null labels. -/
def Straightforward (ρ : Signal Ω A) (u v : A → Ω → ℝ) (μ : Belief Ω) : Prop :=
  ∀ a, 0 < ρ.mass μ a → Preferred u v (ρ.posterior μ a) a

end Signal

namespace Distribution

variable (τ : Distribution Ω K)

/-- The prescribed joint probabilities determine the probability of each message. -/
theorem mass_of_joint (μ : Belief Ω) (σ : Signal Ω K)
    (hj : ∀ ω k, μ.prob ω * σ.π ω k = (τ.posterior k).prob ω * τ.weight k) (k : K) :
    σ.mass μ k = τ.weight k := by
  simp only [Signal.mass, hj, ← Finset.sum_mul, Belief.sum_one, one_mul]

/-- The prescribed joint probabilities identify every positive-weight posterior. -/
theorem posterior_of_joint (μ : Belief Ω) (σ : Signal Ω K)
    (hj : ∀ ω k, μ.prob ω * σ.π ω k = (τ.posterior k).prob ω * τ.weight k)
    (k : K) (hk : 0 < τ.weight k) : σ.posterior μ k = τ.posterior k := by
  apply Belief.ext
  funext ω
  apply mul_left_cancel₀ hk.ne'
  rw [← τ.mass_of_joint μ σ hj k, σ.mass_mul_posterior, hj, τ.mass_of_joint μ σ hj, mul_comm]

/-- The prescribed joint probabilities suffice to implement the lottery's payoff. -/
theorem value_of_joint [Fintype A] [Nonempty A] (u v : A → Ω → ℝ)
    (μ : Belief Ω) (σ : Signal Ω K)
    (hj : ∀ ω k, μ.prob ω * σ.π ω k = (τ.posterior k).prob ω * τ.weight k) :
    σ.value u v μ = τ.value u v := by
  rw [Signal.value_eq_sum, value]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [τ.mass_of_joint μ σ hj]
  rcases (τ.nonneg k).eq_or_lt with hz | hk
  · rw [← hz, zero_mul, zero_mul]
  rw [τ.posterior_of_joint μ σ hj k hk]

/-- Proposition 1, splitting formula (p. 2596). Each realizable atom is a message. -/
noncomputable def split (μ : Belief Ω) (h : μ.FullSupport) (hp : τ.Plausible μ) :
    Signal Ω K where
  π ω k := (τ.posterior k).prob ω * τ.weight k / μ.prob ω
  nonneg ω k := div_nonneg (mul_nonneg ((τ.posterior k).nonneg ω) (τ.nonneg k)) (h ω).le
  sum_one ω := by
    rw [← Finset.sum_div]
    simp_rw [mul_comm _ (τ.weight _)]
    rw [hp, div_self (h ω).ne']

/-- The splitting formula gives the target joint distribution. -/
theorem split_joint (μ : Belief Ω) (h : μ.FullSupport) (hp : τ.Plausible μ) (ω : Ω) (k : K) :
    μ.prob ω * (τ.split μ h hp).π ω k = (τ.posterior k).prob ω * τ.weight k :=
  mul_div_cancel₀ _ (h ω).ne'

/-- The splitting signal realizes the target weights, including zeros. -/
theorem split_mass (μ : Belief Ω) (h : μ.FullSupport) (hp : τ.Plausible μ) (k : K) :
    (τ.split μ h hp).mass μ k = τ.weight k :=
  τ.mass_of_joint μ _ (τ.split_joint μ h hp) k

/-- The splitting signal induces the specified posterior at each positive-weight message. -/
theorem split_posterior (μ : Belief Ω) (h : μ.FullSupport) (hp : τ.Plausible μ)
    (k : K) (hk : 0 < τ.weight k) : (τ.split μ h hp).posterior μ k = τ.posterior k :=
  τ.posterior_of_joint μ _ (τ.split_joint μ h hp) k hk

/-- Proposition 1 (iii) to (i), pp. 2595–2596. The splitting signal has the target value. -/
theorem split_value [Fintype A] [Nonempty A] (u v : A → Ω → ℝ)
    (μ : Belief Ω) (h : μ.FullSupport) (hp : τ.Plausible μ) :
    (τ.split μ h hp).value u v μ = τ.value u v :=
  τ.value_of_joint u v μ _ (τ.split_joint μ h hp)

end Distribution

end BayesianPersuasion

/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/

/-!
# Pooling signal realizations by action

Kamenica and Gentzkow (2011), Proposition 1, pp. 2595–2596 and Appendix A, p. 2610.
A Receiver tie after pooling must hold at every constituent with positive weight.
This lets us pool the Sender's comparisons among best responses too.
-/

namespace BayesianPersuasion

variable {Ω A S : Type} [Fintype Ω]

/-- A common Sender-preferred best response survives a finite mixture of posteriors.
The expectation identity allows unnormalized weights, including zero weights. -/
theorem Preferred.of_pool {u v : A → Ω → ℝ} {μ : Belief Ω} {a : A}
    (T : Finset S) (ν : S → Belief Ω) (w : S → ℝ) {p : ℝ}
    (hp : 0 < p) (hw : ∀ s ∈ T, 0 ≤ w s)
    (hpool : ∀ (f : A → Ω → ℝ) (b : A),
      p * expected f μ b = ∑ s ∈ T, w s * expected f (ν s) b)
    (ha : ∀ s ∈ T, Preferred u v (ν s) a) : Preferred u v μ a := by
  have hle (b : A) : ∀ s ∈ T, w s * expected u (ν s) b ≤ w s * expected u (ν s) a :=
    fun s hs => mul_le_mul_of_nonneg_left ((ha s hs).1 b) (hw s hs)
  have hbest : BestResponse u μ a := by
    intro b
    apply le_of_mul_le_mul_left _ hp
    rw [hpool, hpool]
    exact Finset.sum_le_sum (hle b)
  refine ⟨hbest, fun b hb => ?_⟩
  have htie := congrArg (p * ·) ((hbest b).antisymm (hb a))
  rw [hpool, hpool] at htie
  have heq := (Finset.sum_eq_sum_iff_of_le (hle b)).mp htie
  apply le_of_mul_le_mul_left _ hp
  rw [hpool, hpool]
  refine Finset.sum_le_sum fun s hs => ?_
  rcases (hw s hs).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul, zero_mul]
  have hbr : BestResponse u (ν s) b := fun c =>
    ((ha s hs).1 c).trans_eq (mul_left_cancel₀ hpos.ne' (heq s hs)).symm
  exact mul_le_mul_of_nonneg_left ((ha s hs).2 b hbr) hpos.le

namespace Signal

variable [Fintype A] [Nonempty A] [DecidableEq A] [Fintype S]
variable (σ : Signal Ω S) (u v : A → Ω → ℝ) (μ : Belief Ω)

/-- The recommendation signal in Appendix A, p. 2610, groups realizations by action. -/
noncomputable def pool : Signal Ω A where
  π ω a := ∑ s with choice u v (σ.posterior μ s) = a, σ.π ω s
  nonneg ω _ := Finset.sum_nonneg fun s _ => σ.nonneg ω s
  sum_one ω := (Finset.sum_fiberwise Finset.univ
    (fun s => choice u v (σ.posterior μ s)) (σ.π ω)).trans (σ.sum_one ω)

/-- For any payoff and action, the pooled expectation times the probability of the
recommendation is the sum of weighted expectations over its constituent realizations. -/
theorem pool_mass_mul_expected (a : A) (f : A → Ω → ℝ) (b : A) :
    (σ.pool u v μ).mass μ a * expected f ((σ.pool u v μ).posterior μ a) b =
      ∑ s with choice u v (σ.posterior μ s) = a, σ.mass μ s * expected f (σ.posterior μ s) b := by
  unfold expected
  simp_rw [Finset.mul_sum, ← mul_assoc, mass_mul_posterior]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => by simp only [pool, Finset.mul_sum, Finset.sum_mul]

/-- Proposition 1 (i) to (ii), p. 2595. Every realized recommendation is optimal for
Receiver and maximizes Sender's payoff among Receiver's best responses. -/
theorem pool_straightforward : (σ.pool u v μ).Straightforward u v μ := by
  intro a ha
  refine Preferred.of_pool {s | choice u v (σ.posterior μ s) = a} (σ.posterior μ)
    (σ.mass μ) ha (fun s _ => σ.mass_nonneg μ s) (σ.pool_mass_mul_expected u v μ a) ?_
  intro s hs
  rw [← (Finset.mem_filter.mp hs).2]
  exact choice_preferred u v _

/-- Proposition 1 (i) to (ii), p. 2595. The pooled signal has the original value. -/
theorem pool_value : (σ.pool u v μ).value u v μ = σ.value u v μ := by
  rw [value_eq_sum, value_eq_sum]
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ (fun s => choice u v (σ.posterior μ s))
    (fun s => σ.mass μ s * indirect u v (σ.posterior μ s)))
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (σ.pool u v μ).mass μ a * indirect u v ((σ.pool u v μ).posterior μ a) =
      (σ.pool u v μ).mass μ a * expected v ((σ.pool u v μ).posterior μ a) a := by
    rcases ((σ.pool u v μ).mass_nonneg μ a).eq_or_lt with hz | hpos
    · rw [← hz, zero_mul, zero_mul]
    rw [(σ.pool_straightforward u v μ a hpos).indirect_eq]
  rw [h, pool_mass_mul_expected]
  refine Finset.sum_congr rfl fun s hs => ?_
  exact congrArg (fun b => σ.mass μ s * expected v (σ.posterior μ s) b)
    (Finset.mem_filter.mp hs).2.symm

end Signal

end BayesianPersuasion

/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/

/-!
# Implementable values and strict gains

Kamenica and Gentzkow (2011), Proposition 1 and Corollary 1, pp. 2595–2596.
Signal types and support sizes can vary with the value being implemented.
-/

namespace BayesianPersuasion

variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty A]
variable (u v : A → Ω → ℝ) (μ : Belief Ω)

/-- Proposition 1(i). Some finite signal realizes the specified payoff. -/
def Achievable (z : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (σ : Signal Ω S), σ.value u v μ = z

/-- Proposition 1(ii). Some straightforward recommendation realizes the specified payoff. -/
def DirectlyAchievable (z : ℝ) : Prop :=
  ∃ σ : Signal Ω A, σ.Straightforward u v μ ∧ σ.value u v μ = z

/-- Proposition 1(i,iii). Bayes plausibility is both necessary and sufficient (pp. 2595–2596). -/
theorem achievable_iff_feasible (h : μ.FullSupport) (z : ℝ) :
    Achievable u v μ z ↔ z ∈ feasible u v μ := by
  classical
  constructor
  · rintro ⟨S, _, _, σ, rfl⟩
    exact σ.value_mem_feasible u v μ
  · rintro ⟨K, _, τ, hp, rfl⟩
    exact ⟨K, inferInstance, inferInstance, τ.split μ h hp, τ.split_value u v μ h hp⟩

/-- Proposition 1(i,ii). Pooling preserves value, with at most one message per action. -/
theorem achievable_iff_directlyAchievable (z : ℝ) :
    Achievable u v μ z ↔ DirectlyAchievable u v μ z := by
  classical
  constructor
  · rintro ⟨S, _, _, σ, rfl⟩
    exact ⟨σ.pool u v μ, σ.pool_straightforward u v μ, σ.pool_value u v μ⟩
  · rintro ⟨σ, _, rfl⟩
    exact ⟨A, inferInstance, inferInstance, σ, rfl⟩

/-- **Proposition 1** (Kamenica and Gentzkow, pp. 2595–2596). The same values can be
implemented by finite signals, straightforward signals and Bayes-plausible finite lotteries. -/
theorem proposition_1 (h : μ.FullSupport) (z : ℝ) :
    (Achievable u v μ z ↔ DirectlyAchievable u v μ z) ∧
    (DirectlyAchievable u v μ z ↔ z ∈ feasible u v μ) := by
  have hd := achievable_iff_directlyAchievable u v μ z
  exact ⟨hd, hd.symm.trans (achievable_iff_feasible u v μ h z)⟩

/-- Strict benefit means a signal improves on the no-information payoff (p. 2594). -/
def StrictlyBenefits : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (σ : Signal Ω S),
    indirect u v μ < σ.value u v μ

/-- **Corollary 1** (Kamenica and Gentzkow, p. 2596). A strictly profitable signal
exists exactly when a finite Bayes-plausible posterior lottery improves on the prior. -/
theorem corollary_1 (h : μ.FullSupport) :
    StrictlyBenefits u v μ ↔ ∃ (K : Type) (_ : Fintype K) (τ : Distribution Ω K),
      τ.Plausible μ ∧ indirect u v μ < τ.value u v := by
  classical
  constructor
  · rintro ⟨S, _, _, σ, hs⟩
    exact ⟨S, inferInstance, σ.induced μ, σ.induced_plausible μ,
      hs.trans_eq (σ.induced_value u v μ).symm⟩
  · rintro ⟨K, _, τ, hp, ht⟩
    exact ⟨K, inferInstance, inferInstance, τ.split μ h hp,
      ht.trans_eq (τ.split_value u v μ h hp).symm⟩

/-- **Corollary 2**, strict gains (Kamenica and Gentzkow, p. 2597).
The strict inequality already follows from the supremum characterization. -/
theorem strictlyBenefits_iff_lt_V (h : μ.FullSupport) :
    StrictlyBenefits u v μ ↔ indirect u v μ < V u v μ := by
  rw [corollary_1 u v μ h]
  constructor
  · rintro ⟨K, _, τ, hp, ht⟩
    exact ht.trans_le (τ.value_le_V u v μ hp)
  · intro hlt
    obtain ⟨z, ⟨K, _, τ, hp, rfl⟩, hz⟩ :=
      exists_lt_of_lt_csSup (s := feasible u v μ) ⟨_, indirect_mem_feasible u v μ⟩ hlt
    exact ⟨K, inferInstance, τ, hp, hz⟩

end BayesianPersuasion

/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/

/-!
# Concavification on the belief simplex

Kamenica and Gentzkow (2011), pp. 2596–2597. The two coordinates of a point in the convex
hull of the graph give the mean posterior and the expected indirect value. Mixing such
points gives concavity of the supremum even before establishing attainment.
-/

namespace BayesianPersuasion

variable {Ω : Type} [Fintype Ω]

/-- A convex combination of belief and payoff pairs separates into two finite averages. -/
theorem sum_weighted_pairs_iff {K : Type} [Fintype K] (w : K → ℝ) (ν : K → Belief Ω)
    (z : K → ℝ) (μ : Belief Ω) (x : ℝ) :
    (∑ k, w k • ((ν k).prob, z k)) = (μ.prob, x) ↔
      (∀ ω, ∑ k, w k * (ν k).prob ω = μ.prob ω) ∧ ∑ k, w k * z k = x := by
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Concavity on the simplex in finite Jensen form, including mixtures of boundary beliefs. -/
def ConcaveOnBeliefs (g : Belief Ω → ℝ) : Prop :=
  ∀ {K : Type} [Fintype K] (τ : Distribution Ω K) (μ : Belief Ω), τ.Plausible μ →
    ∑ k, τ.weight k * g (τ.posterior k) ≤ g μ

/-- The finite Jensen condition is equivalent to ordinary two-point concavity. The reverse
implication uses convexity of the hypograph inside the ambient product space. -/
theorem concaveOnBeliefs_iff (g : Belief Ω → ℝ) :
    ConcaveOnBeliefs g ↔
      ∀ (μ ν ρ : Belief Ω) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (∀ ω, a * μ.prob ω + b * ν.prob ω = ρ.prob ω) → a * g μ + b * g ν ≤ g ρ := by
  constructor
  · intro h μ ν ρ a b ha hb hab hρ
    let τ : Distribution Ω Bool :=
      { weight := fun i => cond i a b
        nonneg := by rintro (_ | _) <;> assumption
        sum_one := by rw [Fintype.sum_bool]; exact hab
        posterior := fun i => cond i μ ν }
    have hp : τ.Plausible ρ := by
      intro ω
      rw [Fintype.sum_bool]
      exact hρ ω
    have hj := h τ ρ hp
    rw [Fintype.sum_bool] at hj
    exact hj
  · intro h K _ τ μ hp
    let H : Set ((Ω → ℝ) × ℝ) := {p | ∃ ν : Belief Ω, ν.prob = p.1 ∧ p.2 ≤ g ν}
    have hc : Convex ℝ H := by
      rintro ⟨x, s⟩ ⟨ν, hx, hs⟩ ⟨y, t⟩ ⟨ρ, hy, ht⟩ a b ha hb hab
      change ν.prob = x at hx
      change ρ.prob = y at hy
      subst x y
      let θ : Belief Ω :=
        { prob := fun ω => a * ν.prob ω + b * ρ.prob ω
          nonneg := fun ω =>
            add_nonneg (mul_nonneg ha (ν.nonneg ω)) (mul_nonneg hb (ρ.nonneg ω))
          sum_one := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ν.sum_one, ρ.sum_one, mul_one, mul_one, hab] }
      refine ⟨θ, rfl, ?_⟩
      exact (add_le_add (mul_le_mul_of_nonneg_left hs ha)
        (mul_le_mul_of_nonneg_left ht hb)).trans (h ν ρ θ a b ha hb hab fun _ => rfl)
    have hm : (μ.prob, ∑ k, τ.weight k * g (τ.posterior k)) ∈ H := by
      rw [← (sum_weighted_pairs_iff τ.weight τ.posterior
        (fun k => g (τ.posterior k)) μ _).2 ⟨hp, rfl⟩]
      exact hc.sum_mem (fun k _ => τ.nonneg k) τ.sum_one fun k _ => ⟨τ.posterior k, rfl, le_rfl⟩
    obtain ⟨ν, he, hle⟩ := hm
    have heq : ν = μ := Belief.ext he
    exact heq ▸ hle

variable {A : Type} [Fintype A] [Nonempty A] (u v : A → Ω → ℝ)

/-- Kamenica and Gentzkow, pp. 2596–2597. Membership in the graph hull is equivalent to an
exact finite split with the specified mean and expected value. -/
theorem mem_feasible_iff (μ : Belief Ω) (z : ℝ) :
    z ∈ feasible u v μ ↔
      (μ.prob, z) ∈ convexHull ℝ (Set.range fun ν : Belief Ω => (ν.prob, indirect u v ν)) := by
  constructor
  · rintro ⟨K, _, τ, hp, hv⟩
    refine mem_convexHull_of_exists_fintype τ.weight
      (fun k => ((τ.posterior k).prob, indirect u v (τ.posterior k))) τ.nonneg τ.sum_one
      (fun k => ⟨τ.posterior k, rfl⟩) ?_
    exact (sum_weighted_pairs_iff τ.weight τ.posterior (indirect u v ∘ τ.posterior) μ z).2
      ⟨hp, hv⟩
  · intro h
    obtain ⟨K, _, w, p, hw, hw₁, hp, he⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose ν hν using hp
    have heq : (fun k => ((ν k).prob, indirect u v (ν k))) = p := funext hν
    rw [← heq] at he
    refine ⟨K, inferInstance, ⟨w, hw, hw₁, ν⟩, ?_⟩
    exact (sum_weighted_pairs_iff w ν (indirect u v ∘ ν) μ z).1 he

/-- The vertical slice of the graph hull consists exactly of feasible expected payoffs. -/
theorem feasible_eq_convexHull_slice (μ : Belief Ω) :
    feasible u v μ = {z : ℝ | (μ.prob, z) ∈
      convexHull ℝ (Set.range fun ν : Belief Ω => (ν.prob, indirect u v ν))} :=
  Set.ext (mem_feasible_iff u v μ)

/-- Kamenica and Gentzkow, p. 2596. The supremum over finite splits is the upper boundary
of the convex hull of the graph, computed at the prior. -/
theorem V_eq_sSup_convexHull (μ : Belief Ω) :
    V u v μ = sSup {z : ℝ | (μ.prob, z) ∈
      convexHull ℝ (Set.range fun ν : Belief Ω => (ν.prob, indirect u v ν))} := by
  rw [V, feasible_eq_convexHull_slice]

/-- A degenerate split shows that concavification dominates the original value. -/
theorem indirect_le_V (μ : Belief Ω) : indirect u v μ ≤ V u v μ :=
  le_csSup (feasible_bddAbove u v μ) (indirect_mem_feasible u v μ)

/-- Feasible continuation payoffs can be averaged using any plausible first-stage split. -/
theorem weighted_sum_mem_feasible {K : Type} [Fintype K] (τ : Distribution Ω K)
    (μ : Belief Ω) (hp : τ.Plausible μ) (z : K → ℝ)
    (hz : ∀ k, z k ∈ feasible u v (τ.posterior k)) :
    ∑ k, τ.weight k * z k ∈ feasible u v μ := by
  rw [mem_feasible_iff, ← (sum_weighted_pairs_iff τ.weight τ.posterior z μ _).2 ⟨hp, rfl⟩]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => τ.nonneg k) τ.sum_one fun k _ =>
    (mem_feasible_iff u v _ _).1 (hz k)

/-- Kamenica and Gentzkow, p. 2596. Mix ε-optimal continuation values to prove concavity
on the entire belief simplex. -/
theorem V_concave : ConcaveOnBeliefs (V u v) := by
  intro K _ τ μ hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have approx (k : K) : ∃ z ∈ feasible u v (τ.posterior k), V u v (τ.posterior k) - ε < z :=
    exists_lt_of_lt_csSup ⟨_, indirect_mem_feasible u v _⟩ (sub_lt_self _ hε)
  choose z hz hεz using approx
  have hle : ∑ k, τ.weight k * z k ≤ V u v μ :=
    le_csSup (feasible_bddAbove u v μ) (weighted_sum_mem_feasible u v τ μ hp z hz)
  calc
    _ ≤ ∑ k, τ.weight k * (z k + ε) := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add.mp (hεz k)).le (τ.nonneg k)
    _ = ∑ k, τ.weight k * z k + ε := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, τ.sum_one, one_mul]
    _ ≤ _ := add_le_add_left hle ε

/-- Kamenica and Gentzkow, p. 2596. Every concave majorant bounds the value of every split,
and hence bounds the concavification. -/
theorem V_le_of_concave {g : Belief Ω → ℝ} (hg : ConcaveOnBeliefs g)
    (h : ∀ μ, indirect u v μ ≤ g μ) (μ : Belief Ω) : V u v μ ≤ g μ := by
  refine csSup_le ⟨_, indirect_mem_feasible u v μ⟩ ?_
  rintro _ ⟨K, _, τ, hp, rfl⟩
  exact (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (h (τ.posterior k)) (τ.nonneg k)).trans (hg τ μ hp)

/-- The value is the pointwise infimum over concave majorants, with the infimum attained
by the same function at every prior. -/
theorem V_eq_sInf (μ : Belief Ω) :
    V u v μ = sInf {x : ℝ | ∃ g : Belief Ω → ℝ, ConcaveOnBeliefs g ∧
      (∀ ν, indirect u v ν ≤ g ν) ∧ g μ = x} := by
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨V u v, V_concave u v, indirect_le_V u v, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, h, rfl⟩
  exact V_le_of_concave u v hg h μ

/-- A concave indirect value already equals its concavification at every prior. -/
theorem V_eq_of_concave (h : ConcaveOnBeliefs (indirect u v)) (μ : Belief Ω) :
    V u v μ = indirect u v μ :=
  le_antisymm (V_le_of_concave u v h (fun _ => le_rfl) μ) (indirect_le_V u v μ)

end BayesianPersuasion

/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/

/-!
# Compact beliefs and the Sender's upper semicontinuous payoff

Kamenica and Gentzkow (2011), p. 2596. At any threshold, a belief gives at least
that much to Sender precisely when some Receiver best response gives at least that
much. The corresponding region for each action is closed, and the union is finite.
-/

namespace BayesianPersuasion

variable {Ω A : Type} [Fintype Ω]

/-- The simplex of probability vectors in its ambient space. -/
def simplex (Ω : Type) [Fintype Ω] : Set (Ω → ℝ) :=
  {x | (∀ ω, 0 ≤ x ω) ∧ ∑ ω, x ω = 1}

/-- Compactness of the simplex as a closed subset of the unit cube. -/
theorem isCompact_simplex (Ω : Type) [Fintype Ω] : IsCompact (simplex Ω) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Ω → ℝ)) (b := 1))
  · change IsClosed ({x : Ω → ℝ | ∀ ω, 0 ≤ x ω} ∩ {x | ∑ ω, x ω = 1})
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun ω => isClosed_le continuous_const (continuous_apply ω)).inter
      (isClosed_eq (continuous_finsetSum _ fun ω _ => continuous_apply ω) continuous_const)
  · rintro x ⟨hn, hs⟩
    refine ⟨hn, fun ω => ?_⟩
    exact (Finset.single_le_sum (f := x) (fun i _ => hn i) (Finset.mem_univ ω)).trans_eq hs

/-- The relative topology induced by probability vectors. -/
noncomputable abbrev Belief.topology (Ω : Type) [Fintype Ω] : TopologicalSpace (Belief Ω) :=
  TopologicalSpace.induced Belief.prob inferInstance

attribute [local instance] Belief.topology

/-- Every point of the compact simplex represents a belief. -/
theorem Belief.range_prob (Ω : Type) [Fintype Ω] :
    Set.range (Belief.prob (Ω := Ω)) = simplex Ω := by
  ext x
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨μ.nonneg, μ.sum_one⟩
  · rintro ⟨hn, hs⟩
    exact ⟨⟨x, hn, hs⟩, rfl⟩

/-- The belief space is compact, with no full-support restriction. -/
theorem Belief.compactSpace (Ω : Type) [Fintype Ω] : CompactSpace (Belief Ω) := by
  have hi : Topology.IsInducing (Belief.prob (Ω := Ω)) := ⟨rfl⟩
  rw [← isCompact_univ_iff, hi.isCompact_iff, Set.image_univ, Belief.range_prob]
  exact isCompact_simplex Ω

/-- At a fixed action, expected utility is continuous in beliefs. -/
theorem continuous_expected (u : A → Ω → ℝ) (a : A) :
    Continuous (fun μ : Belief Ω => expected u μ a) := by
  have hp : Continuous (Belief.prob (Ω := Ω)) := continuous_induced_dom
  exact continuous_finsetSum Finset.univ fun ω _ =>
    ((continuous_apply ω).comp hp).mul continuous_const

/-- The region of beliefs where an action is optimal is closed. -/
theorem isClosed_bestResponse (u : A → Ω → ℝ) (a : A) :
    IsClosed {μ : Belief Ω | BestResponse u μ a} := by
  unfold BestResponse
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun b => isClosed_le (continuous_expected u b) (continuous_expected u a)

variable [Fintype A] [Nonempty A]

/-- Upper contour sets of the indirect value are finite unions of closed regions (p. 2596). -/
theorem isClosed_indirect_ge (u v : A → Ω → ℝ) (t : ℝ) :
    IsClosed {μ : Belief Ω | t ≤ indirect u v μ} := by
  have he : {μ | t ≤ indirect u v μ} =
      ⋃ a, {μ | BestResponse u μ a} ∩ {μ | t ≤ expected v μ a} := by
    ext μ
    rw [Set.mem_iUnion]
    constructor
    · exact fun h => ⟨choice u v μ, (choice_preferred u v μ).1, h⟩
    · rintro ⟨a, ha, ht⟩
      exact le_trans ht ((choice_preferred u v μ).2 a ha)
  rw [he]
  exact isClosed_iUnion_of_finite fun a =>
    (isClosed_bestResponse u a).inter (isClosed_le continuous_const (continuous_expected v a))

/-- Kamenica and Gentzkow, p. 2596. Sender-preferred tie breaking gives upper
semicontinuity even at beliefs where the maximizing action changes. -/
theorem upperSemicontinuous_indirect (u v : A → Ω → ℝ) :
    UpperSemicontinuous (indirect u v) := by
  intro μ t ht
  have ho : IsOpen {ν | indirect u v ν < t} := by
    have he : {ν | indirect u v ν < t} = {ν | t ≤ indirect u v ν}ᶜ := by
      ext ν
      change indirect u v ν < t ↔ ¬t ≤ indirect u v ν
      exact lt_iff_not_ge
    rw [he]
    exact (isClosed_indirect_ge u v t).isOpen_compl
  exact ho.eventually_mem ht

end BayesianPersuasion

/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/

/-!
# Attainment by an optimal straightforward signal

Kamenica and Gentzkow (2011), Corollaries 1 and 2, pp. 2596–2597. For finite actions
we can optimize on a closed set of recommendation probabilities. Impose only Receiver's
weak obedience inequalities. The linear objective credits the recommended action even
when another best response would be better for Sender. This gives a lower bound for the
true value, exact for straightforward signals. Proposition 1 supplies such a signal for
every feasible value, so the maximum of this compact problem attains the supremum.
-/

namespace BayesianPersuasion

variable {Ω A K : Type} [Fintype Ω]

/-- At a boundary prior, the splitting formula can use any probability vector in a
null state's row. Using the weights there gives the required joint probabilities. -/
theorem Distribution.exists_signal_of_plausible [Fintype K] (τ : Distribution Ω K)
    (μ : Belief Ω) (hp : τ.Plausible μ) :
    ∃ σ : Signal Ω K, ∀ ω k, μ.prob ω * σ.π ω k = (τ.posterior k).prob ω * τ.weight k := by
  let σ : Signal Ω K :=
    { π := fun ω k => if μ.prob ω = 0 then τ.weight k
        else (τ.posterior k).prob ω * τ.weight k / μ.prob ω
      nonneg := by
        intro ω k
        split
        · exact τ.nonneg k
        · exact div_nonneg (mul_nonneg ((τ.posterior k).nonneg ω) (τ.nonneg k)) (μ.nonneg ω)
      sum_one := by
        intro ω
        by_cases h : μ.prob ω = 0
        · simpa only [ite_eq_left h] using τ.sum_one
        · simp only [ite_eq_right h, ← Finset.sum_div]
          simp_rw [mul_comm _ (τ.weight _)]
          rw [hp, div_self h] }
  refine ⟨σ, fun ω k => ?_⟩
  by_cases h : μ.prob ω = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => τ.weight i * (τ.posterior i).prob ω)
      (fun i _ => mul_nonneg (τ.nonneg i) ((τ.posterior i).nonneg ω))).mp
      ((hp ω).trans h) k (Finset.mem_univ _)
    rw [h, zero_mul, mul_comm, hz]
  · simp only [σ, ite_eq_right h, mul_div_cancel₀ _ h]

variable (u v : A → Ω → ℝ) (μ : Belief Ω)

/-- The contribution of message `a` when action `b` is taken, before dividing by its mass. -/
noncomputable def contribution (a b : A) (π : Ω → A → ℝ) : ℝ :=
  ∑ ω, μ.prob ω * π ω a * u b ω

/-- Each contribution is continuous in the kernel, even on null messages. -/
theorem continuous_contribution (a b : A) : Continuous (contribution u μ a b) := by
  unfold contribution
  fun_prop

variable [Fintype A]

/-- The objective from following all recommendations, including a zero term for null ones. -/
noncomputable def recommendedPayoff (π : Ω → A → ℝ) : ℝ :=
  ∑ a, contribution v μ a a π

/-- Stochastic kernels satisfying Receiver's linear obedience inequalities. -/
def obedientKernels : Set (Ω → A → ℝ) :=
  {π | ∀ ω, π ω ∈ simplex A} ∩
  {π | ∀ a b, contribution u μ a b π ≤ contribution u μ a a π}

/-- The obedience constraints cut out a closed subset of a product of compact simplices. -/
theorem isCompact_obedientKernels : IsCompact (obedientKernels u μ) := by
  refine IsCompact.inter_right (isCompact_pi_infinite fun _ => isCompact_simplex A) ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_le (continuous_contribution u μ a b) (continuous_contribution u μ a a)

/-- The objective is a finite sum of continuous contributions. -/
theorem continuous_recommendedPayoff : Continuous (recommendedPayoff v μ) :=
  continuous_finsetSum Finset.univ fun a _ => continuous_contribution v μ a a

/-- Posterior expected utility times the message probability is its contribution. -/
theorem contribution_eq (σ : Signal Ω A) (a b : A) :
    contribution u μ a b σ.π = σ.mass μ a * expected u (σ.posterior μ a) b := by
  unfold contribution expected
  simp only [Finset.mul_sum, ← mul_assoc, Signal.mass_mul_posterior]

variable [Nonempty A]

/-- A straightforward signal satisfies the weak obedience constraints and obtains exactly
the objective, even if the selected best response is a different tied action. -/
theorem Signal.Straightforward.exact_payoff {u v : A → Ω → ℝ} {μ : Belief Ω}
    {σ : Signal Ω A} (h : σ.Straightforward u v μ) :
    σ.π ∈ obedientKernels u μ ∧ recommendedPayoff v μ σ.π = σ.value u v μ := by
  refine ⟨⟨fun ω => ⟨σ.nonneg ω, σ.sum_one ω⟩, ?_⟩, ?_⟩
  · intro a b
    rw [contribution_eq, contribution_eq]
    rcases (σ.mass_nonneg μ a).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left ((h a hp).1 b) hp.le
  · rw [Signal.value_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [contribution_eq]
    rcases (σ.mass_nonneg μ a).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    rw [(h a hp).indirect_eq]

/-- At a weakly obedient kernel, the Sender-preferred response can only raise the payoff. -/
theorem recommendedPayoff_le_value (σ : Signal Ω A) (h : σ.π ∈ obedientKernels u μ) :
    recommendedPayoff v μ σ.π ≤ σ.value u v μ := by
  rw [Signal.value_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [contribution_eq]
  rcases (σ.mass_nonneg μ a).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  have hb : BestResponse u (σ.posterior μ a) a := by
    intro b
    have hba := h.2 a b
    rw [contribution_eq, contribution_eq] at hba
    exact le_of_mul_le_mul_left hba hp
  exact mul_le_mul_of_nonneg_left ((choice_preferred u v _).2 a hb) hp.le

/-- Every feasible posterior payoff is the objective of an obedient recommendation kernel,
including when the prior lies on the boundary. -/
theorem exists_kernel_of_feasible {z : ℝ} (hz : z ∈ feasible u v μ) :
    ∃ π ∈ obedientKernels u μ, recommendedPayoff v μ π = z := by
  classical
  obtain ⟨K, _, τ, hp, rfl⟩ := hz
  obtain ⟨σ, hj⟩ := τ.exists_signal_of_plausible μ hp
  obtain ⟨hk, he⟩ := (σ.pool_straightforward u v μ).exact_payoff
  exact ⟨_, hk, he.trans ((σ.pool_value u v μ).trans (τ.value_of_joint u v μ σ hj))⟩

/-- **Attainment** (p. 2596). A straightforward optimal signal exists for every prior.
In particular the message space need be no larger than the action space. -/
theorem exists_optimal_signal : DirectlyAchievable u v μ (V u v μ) := by
  classical
  have hne : (feasible u v μ).Nonempty := ⟨_, indirect_mem_feasible u v μ⟩
  obtain ⟨π₀, h₀, _⟩ := exists_kernel_of_feasible u v μ (indirect_mem_feasible u v μ)
  obtain ⟨π, hπ, hmax⟩ := (isCompact_obedientKernels u μ).exists_isMaxOn
    ⟨π₀, h₀⟩ (continuous_recommendedPayoff v μ).continuousOn
  let σ : Signal Ω A := ⟨π, fun ω => (hπ.1 ω).1, fun ω => (hπ.1 ω).2⟩
  refine ⟨σ.pool u v μ, σ.pool_straightforward u v μ, ?_⟩
  rw [σ.pool_value]
  refine le_antisymm (σ.value_le_V u v μ) (csSup_le hne ?_)
  intro z hz
  obtain ⟨ρ, hρ, rfl⟩ := exists_kernel_of_feasible u v μ hz
  exact (isMaxOn_iff.mp hmax ρ hρ).trans (recommendedPayoff_le_value u v μ σ hπ)

/-- Optimality compares with every finite experiment, regardless of its message space
(Kamenica and Gentzkow, p. 2594). -/
def Signal.IsOptimal {S : Type} [Fintype S] (σ : Signal Ω S) (u v : A → Ω → ℝ)
    (μ : Belief Ω) : Prop :=
  ∀ (T : Type) [Fintype T] (ρ : Signal Ω T), ρ.value u v μ ≤ σ.value u v μ

/-- A signal is optimal exactly when its value equals the concavification (p. 2597). -/
theorem Signal.isOptimal_iff {S : Type} [Fintype S] (σ : Signal Ω S)
    (u v : A → Ω → ℝ) (μ : Belief Ω) :
    σ.IsOptimal u v μ ↔ σ.value u v μ = V u v μ := by
  constructor
  · intro h
    obtain ⟨ρ, _, hr⟩ := exists_optimal_signal u v μ
    exact (σ.value_le_V u v μ).antisymm (hr.symm.trans_le (h A ρ))
  · intro he T _ ρ
    exact (ρ.value_le_V u v μ).trans_eq he.symm

/-- **Corollary 1**, maximum (p. 2596). An optimal finite posterior lottery attains `V`. -/
theorem exists_optimal_distribution :
    ∃ τ : Distribution Ω A, τ.Plausible μ ∧ τ.value u v = V u v μ := by
  obtain ⟨σ, _, hσ⟩ := exists_optimal_signal u v μ
  exact ⟨σ.induced μ, σ.induced_plausible μ, (σ.induced_value u v μ).trans hσ⟩

/-- The optimal posterior payoff is the greatest element of the feasible set. -/
theorem isGreatest_feasible : IsGreatest (feasible u v μ) (V u v μ) := by
  obtain ⟨τ, hp, he⟩ := exists_optimal_distribution u v μ
  exact ⟨⟨A, inferInstance, τ, hp, he⟩, fun _ hz => le_csSup (feasible_bddAbove u v μ) hz⟩

/-- The upper boundary actually belongs to the graph hull (pp. 2596–2597). -/
theorem V_mem_convexHull : (μ.prob, V u v μ) ∈
    convexHull ℝ (Set.range fun ν : Belief Ω => (ν.prob, indirect u v ν)) :=
  (mem_feasible_iff u v μ _).mp (isGreatest_feasible u v μ).1

/-- **Corollary 2** (Kamenica and Gentzkow, p. 2597). The optimal signal value is the
concavification at the prior, with strict benefit exactly at a strict gap. -/
theorem corollary_2 (h : μ.FullSupport) :
    IsGreatest {z | Achievable u v μ z} (V u v μ) ∧
      (StrictlyBenefits u v μ ↔ indirect u v μ < V u v μ) := by
  have he : {z | Achievable u v μ z} = feasible u v μ :=
    Set.ext (achievable_iff_feasible u v μ h)
  rw [he]
  exact ⟨isGreatest_feasible u v μ, strictlyBenefits_iff_lt_V u v μ h⟩

end BayesianPersuasion

/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/

/-!
# The prosecutor and the judge

Kamenica and Gentzkow (2011), AER, pp. 2591 and 2597. The state, action and recommendation
types are all `Fin 2`. Index zero denotes innocence, acquittal and message `i`. Index one
denotes guilt, conviction and message `g`. We prove the value formula on the entire binary
simplex and derive the signal in equation (1) at the paper's prior.
-/

namespace BayesianPersuasion.Prosecutor

/-- The judge earns one for a correct verdict (AER, p. 2591). -/
def u (a ω : Fin 2) : ℝ := if a = ω then 1 else 0

/-- The prosecutor earns one for a conviction in either state (AER, p. 2591). -/
def v (a _ω : Fin 2) : ℝ := if a = 1 then 1 else 0

/-- The judge's expected payoff is the probability that the verdict is correct. -/
theorem expected_u (μ : Belief (Fin 2)) (a : Fin 2) : expected u μ a = μ.prob a := by
  fin_cases a <;> norm_num [expected, u, Fin.sum_univ_two]

/-- Only the verdict matters to the prosecutor. -/
theorem expected_v (μ : Belief (Fin 2)) (a : Fin 2) :
    expected v μ a = if a = 1 then 1 else 0 := by
  by_cases h : a = 1 <;> simp [expected, v, h, μ.sum_one]

/-- At or above one half the prosecutor's preferred response is conviction (AER, p. 2597). -/
theorem preferred_convict (μ : Belief (Fin 2)) (h : 1 / 2 ≤ μ.prob 1) :
    Preferred u v μ 1 := by
  have hs := μ.sum_one
  rw [Fin.sum_univ_two] at hs
  constructor
  · simp only [BestResponse, Fin.forall_fin_two, expected_u]
    exact ⟨by linarith, le_rfl⟩
  · simp [expected_v]

/-- Below one half the judge must acquit (AER, p. 2597). -/
theorem preferred_acquit (μ : Belief (Fin 2)) (h : μ.prob 1 < 1 / 2) :
    Preferred u v μ 0 := by
  have hs := μ.sum_one
  rw [Fin.sum_univ_two] at hs
  constructor
  · simp only [BestResponse, Fin.forall_fin_two, expected_u]
    exact ⟨le_rfl, by linarith⟩
  · refine Fin.forall_fin_two.2 ⟨fun _ ↦ le_rfl, fun hb ↦ ?_⟩
    have ht := hb 0
    rw [expected_u, expected_u] at ht
    linarith

/-- The step in the prosecutor's indirect value includes its upper endpoint (AER, p. 2597). -/
theorem indirect_eq (μ : Belief (Fin 2)) :
    indirect u v μ = if (1 / 2 : ℝ) ≤ μ.prob 1 then 1 else 0 := by
  split <;> rename_i h
  · simp [(preferred_convict μ h).indirect_eq, expected_v]
  · simp [(preferred_acquit μ (lt_of_not_ge h)).indirect_eq, expected_v]

/-- The two posterior beliefs put probability zero and one half on guilt (AER, p. 2597). -/
noncomputable def posterior (s : Fin 2) : Belief (Fin 2) where
  prob := if s = 0 then ![1, 0] else ![1 / 2, 1 / 2]
  nonneg ω := by fin_cases s <;> fin_cases ω <;> norm_num
  sum_one := by fin_cases s <;> norm_num [Fin.sum_univ_two]

/-- For any prior up to the conviction threshold, mix the two posteriors of p. 2597. -/
noncomputable def binarySplit (μ : Belief (Fin 2)) (h : μ.prob 1 ≤ 1 / 2) :
    Distribution (Fin 2) (Fin 2) where
  weight := ![1 - 2 * μ.prob 1, 2 * μ.prob 1]
  nonneg := Fin.forall_fin_two.2 ⟨by change 0 ≤ 1 - 2 * μ.prob 1; linarith,
    mul_nonneg zero_le_two (μ.nonneg 1)⟩
  sum_one := by simp [Fin.sum_univ_two]
  posterior := posterior

/-- The two posteriors average to the given prior, including both boundary cases. -/
theorem binarySplit_plausible (μ : Belief (Fin 2)) (h : μ.prob 1 ≤ 1 / 2) :
    (binarySplit μ h).Plausible μ := by
  have hs := μ.sum_one
  rw [Fin.sum_univ_two] at hs
  unfold Distribution.Plausible
  simp only [Fin.forall_fin_two]
  constructor <;> norm_num [Fin.sum_univ_two, binarySplit, posterior] <;> linarith

/-- The prosecutor receives the entire weight on the threshold posterior. -/
theorem binarySplit_value (μ : Belief (Fin 2)) (h : μ.prob 1 ≤ 1 / 2) :
    (binarySplit μ h).value u v = 2 * μ.prob 1 := by
  norm_num [Distribution.value, Fin.sum_univ_two, indirect_eq, binarySplit, posterior]

/-- The concave upper bound in the motivating example (AER, p. 2597). -/
noncomputable def g (μ : Belief (Fin 2)) : ℝ := min 1 (2 * μ.prob 1)

/-- Both affine upper bounds survive averaging over a Bayes-plausible distribution. -/
theorem g_concave : ConcaveOnBeliefs g := by
  intro K _ τ μ hp
  unfold g
  apply le_min
  · calc
      _ ≤ ∑ k, τ.weight k * 1 := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (min_le_left _ _) (τ.nonneg k)
      _ = 1 := by simp [τ.sum_one]
  · calc
      _ ≤ ∑ k, τ.weight k * (2 * (τ.posterior k).prob 1) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (min_le_right _ _) (τ.nonneg k)
      _ = 2 * μ.prob 1 := by
        rw [← hp 1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- The step payoff lies below the concave upper bound at every belief. -/
theorem indirect_le_g (μ : Belief (Fin 2)) : indirect u v μ ≤ g μ := by
  rw [indirect_eq, g]
  split
  · exact le_min le_rfl (by linarith)
  · exact le_min zero_le_one (mul_nonneg zero_le_two (μ.nonneg 1))

/-- The exact concave closure on the entire binary simplex (AER, p. 2597). -/
theorem V_eq (μ : Belief (Fin 2)) : V u v μ = g μ := by
  apply le_antisymm (V_le_of_concave u v g_concave indirect_le_g μ)
  by_cases h : 1 / 2 ≤ μ.prob 1
  · calc
      g μ ≤ 1 := min_le_left _ _
      _ = indirect u v μ := by rw [indirect_eq, ite_eq_left h]
      _ ≤ V u v μ := indirect_le_V u v μ
  · have h' := le_of_not_ge h
    calc
      g μ ≤ 2 * μ.prob 1 := min_le_right _ _
      _ = (binarySplit μ h').value u v := (binarySplit_value μ h').symm
      _ ≤ V u v μ := (binarySplit μ h').value_le_V u v μ (binarySplit_plausible μ h')

/-- The benchmark prior assigns probability three tenths to guilt (AER, p. 2591). -/
noncomputable def prior : Belief (Fin 2) where
  prob := ![7 / 10, 3 / 10]
  nonneg ω := by fin_cases ω <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

/-- Both states have positive prior probability. -/
theorem prior_fullSupport : prior.FullSupport := by
  intro ω
  fin_cases ω <;> norm_num [prior]

/-- At the prior the judge acquits, giving the prosecutor zero (AER, pp. 2591, 2597). -/
theorem indirect_prior : indirect u v prior = 0 := by
  norm_num [indirect_eq, prior]

/-- The posterior distribution in the example (AER, p. 2597). -/
noncomputable def τ : Distribution (Fin 2) (Fin 2) :=
  binarySplit prior (by norm_num [prior])

/-- The posterior guilt probabilities zero and one half have weights two and three fifths. -/
theorem split_data :
    τ.weight 0 = 2 / 5 ∧ (τ.posterior 0).prob 1 = 0 ∧
    τ.weight 1 = 3 / 5 ∧ (τ.posterior 1).prob 1 = 1 / 2 := by
  norm_num [τ, binarySplit, prior, posterior]

/-- The prosecutor's split is Bayes plausible (AER, p. 2597). -/
theorem plausible : τ.Plausible prior := binarySplit_plausible prior (by norm_num [prior])

/-- The split yields conviction with probability three fifths (AER, p. 2597). -/
theorem split_value : τ.value u v = 3 / 5 := by
  rw [τ, binarySplit_value]
  norm_num [prior]

/-- Construct the investigation from the split by the formula on p. 2597. -/
noncomputable def signal : Signal (Fin 2) (Fin 2) := τ.split prior prior_fullSupport plausible

/-- **Equation (1)** (AER, p. 2591). Message `g` occurs surely given guilt and with
probability three sevenths given innocence. -/
theorem equation_1 :
    signal.π 0 0 = 4 / 7 ∧ signal.π 1 0 = 0 ∧ signal.π 0 1 = 3 / 7 ∧ signal.π 1 1 = 1 := by
  norm_num [signal, Distribution.split, τ, binarySplit, posterior, prior]

/-- The induced posterior at each realization is the corresponding atom in the split. -/
theorem signal_posterior (s : Fin 2) : signal.posterior prior s = posterior s := by
  have hs : 0 < τ.weight s := by fin_cases s <;> norm_num [τ, binarySplit, prior]
  exact τ.split_posterior prior prior_fullSupport plausible s hs

/-- Both messages are obedient recommendations, including conviction at indifference. -/
theorem signal_straightforward : signal.Straightforward u v prior := by
  intro a _
  rw [signal_posterior]
  fin_cases a
  · exact preferred_acquit _ (by norm_num [posterior])
  · exact preferred_convict _ (by norm_num [posterior])

/-- Equation (1) realizes the payoff of the split (AER, p. 2597). -/
theorem signal_value : signal.value u v prior = 3 / 5 :=
  (τ.split_value u v prior prior_fullSupport plausible).trans split_value

/-- The optimal payoff at the stated prior is three fifths (AER, p. 2597). -/
theorem V_prior : V u v prior = 3 / 5 := by
  rw [V_eq]
  norm_num [g, prior, min_def]

/-- The investigation attains the optimum and improves strictly on no disclosure. -/
theorem optimal_gain : signal.value u v prior = V u v prior ∧ 0 < V u v prior := by
  rw [signal_value, V_prior]
  norm_num

end BayesianPersuasion.Prosecutor

set_option linter.style.longLine false
#print axioms BayesianPersuasion.Belief
#print axioms BayesianPersuasion.Belief.mk
#print axioms BayesianPersuasion.Belief.prob
#print axioms BayesianPersuasion.Belief.nonneg
#print axioms BayesianPersuasion.Belief.sum_one
#print axioms BayesianPersuasion.Belief.ext
#print axioms BayesianPersuasion.Belief.nonempty
#print axioms BayesianPersuasion.Belief.FullSupport
#print axioms BayesianPersuasion.expected
#print axioms BayesianPersuasion.BestResponse
#print axioms BayesianPersuasion.Preferred
#print axioms BayesianPersuasion.Distribution
#print axioms BayesianPersuasion.Distribution.mk
#print axioms BayesianPersuasion.Distribution.weight
#print axioms BayesianPersuasion.Distribution.nonneg
#print axioms BayesianPersuasion.Distribution.sum_one
#print axioms BayesianPersuasion.Distribution.posterior
#print axioms BayesianPersuasion.Distribution.Plausible
#print axioms BayesianPersuasion.bestResponse_nonempty
#print axioms BayesianPersuasion.exists_preferred
#print axioms BayesianPersuasion.choice
#print axioms BayesianPersuasion.choice_preferred
#print axioms BayesianPersuasion.indirect
#print axioms BayesianPersuasion.Preferred.indirect_eq
#print axioms BayesianPersuasion.Distribution.value
#print axioms BayesianPersuasion.feasible
#print axioms BayesianPersuasion.indirect_mem_feasible
#print axioms BayesianPersuasion.feasible_bddAbove
#print axioms BayesianPersuasion.V
#print axioms BayesianPersuasion.Distribution.value_le_V
#print axioms BayesianPersuasion.Signal
#print axioms BayesianPersuasion.Signal.mk
#print axioms BayesianPersuasion.Signal.π
#print axioms BayesianPersuasion.Signal.nonneg
#print axioms BayesianPersuasion.Signal.sum_one
#print axioms BayesianPersuasion.Signal.mass
#print axioms BayesianPersuasion.Signal.mass_nonneg
#print axioms BayesianPersuasion.Signal.sum_mass
#print axioms BayesianPersuasion.Signal.exists_realization
#print axioms BayesianPersuasion.Signal.posterior
#print axioms BayesianPersuasion.Signal.posterior_prob
#print axioms BayesianPersuasion.Signal.mass_mul_posterior
#print axioms BayesianPersuasion.Signal.induced
#print axioms BayesianPersuasion.Signal.induced_plausible
#print axioms BayesianPersuasion.Signal.value
#print axioms BayesianPersuasion.Signal.value_eq_sum
#print axioms BayesianPersuasion.Signal.induced_value
#print axioms BayesianPersuasion.Signal.value_mem_feasible
#print axioms BayesianPersuasion.Signal.value_le_V
#print axioms BayesianPersuasion.Signal.Straightforward
#print axioms BayesianPersuasion.Distribution.mass_of_joint
#print axioms BayesianPersuasion.Distribution.posterior_of_joint
#print axioms BayesianPersuasion.Distribution.value_of_joint
#print axioms BayesianPersuasion.Distribution.split
#print axioms BayesianPersuasion.Distribution.split_joint
#print axioms BayesianPersuasion.Distribution.split_mass
#print axioms BayesianPersuasion.Distribution.split_posterior
#print axioms BayesianPersuasion.Distribution.split_value
#print axioms BayesianPersuasion.Preferred.of_pool
#print axioms BayesianPersuasion.Signal.pool
#print axioms BayesianPersuasion.Signal.pool_mass_mul_expected
#print axioms BayesianPersuasion.Signal.pool_straightforward
#print axioms BayesianPersuasion.Signal.pool_value
#print axioms BayesianPersuasion.Achievable
#print axioms BayesianPersuasion.DirectlyAchievable
#print axioms BayesianPersuasion.achievable_iff_feasible
#print axioms BayesianPersuasion.achievable_iff_directlyAchievable
#print axioms BayesianPersuasion.proposition_1
#print axioms BayesianPersuasion.StrictlyBenefits
#print axioms BayesianPersuasion.corollary_1
#print axioms BayesianPersuasion.strictlyBenefits_iff_lt_V
#print axioms BayesianPersuasion.sum_weighted_pairs_iff
#print axioms BayesianPersuasion.ConcaveOnBeliefs
#print axioms BayesianPersuasion.concaveOnBeliefs_iff
#print axioms BayesianPersuasion.mem_feasible_iff
#print axioms BayesianPersuasion.feasible_eq_convexHull_slice
#print axioms BayesianPersuasion.V_eq_sSup_convexHull
#print axioms BayesianPersuasion.indirect_le_V
#print axioms BayesianPersuasion.weighted_sum_mem_feasible
#print axioms BayesianPersuasion.V_concave
#print axioms BayesianPersuasion.V_le_of_concave
#print axioms BayesianPersuasion.V_eq_sInf
#print axioms BayesianPersuasion.V_eq_of_concave
#print axioms BayesianPersuasion.simplex
#print axioms BayesianPersuasion.isCompact_simplex
#print axioms BayesianPersuasion.Belief.topology
#print axioms BayesianPersuasion.Belief.range_prob
#print axioms BayesianPersuasion.Belief.compactSpace
#print axioms BayesianPersuasion.continuous_expected
#print axioms BayesianPersuasion.isClosed_bestResponse
#print axioms BayesianPersuasion.isClosed_indirect_ge
#print axioms BayesianPersuasion.upperSemicontinuous_indirect
#print axioms BayesianPersuasion.Distribution.exists_signal_of_plausible
#print axioms BayesianPersuasion.contribution
#print axioms BayesianPersuasion.continuous_contribution
#print axioms BayesianPersuasion.recommendedPayoff
#print axioms BayesianPersuasion.obedientKernels
#print axioms BayesianPersuasion.isCompact_obedientKernels
#print axioms BayesianPersuasion.continuous_recommendedPayoff
#print axioms BayesianPersuasion.contribution_eq
#print axioms BayesianPersuasion.Signal.Straightforward.exact_payoff
#print axioms BayesianPersuasion.recommendedPayoff_le_value
#print axioms BayesianPersuasion.exists_kernel_of_feasible
#print axioms BayesianPersuasion.exists_optimal_signal
#print axioms BayesianPersuasion.Signal.IsOptimal
#print axioms BayesianPersuasion.Signal.isOptimal_iff
#print axioms BayesianPersuasion.exists_optimal_distribution
#print axioms BayesianPersuasion.isGreatest_feasible
#print axioms BayesianPersuasion.V_mem_convexHull
#print axioms BayesianPersuasion.corollary_2
#print axioms BayesianPersuasion.Prosecutor.u
#print axioms BayesianPersuasion.Prosecutor.v
#print axioms BayesianPersuasion.Prosecutor.expected_u
#print axioms BayesianPersuasion.Prosecutor.expected_v
#print axioms BayesianPersuasion.Prosecutor.preferred_convict
#print axioms BayesianPersuasion.Prosecutor.preferred_acquit
#print axioms BayesianPersuasion.Prosecutor.indirect_eq
#print axioms BayesianPersuasion.Prosecutor.posterior
#print axioms BayesianPersuasion.Prosecutor.binarySplit
#print axioms BayesianPersuasion.Prosecutor.binarySplit_plausible
#print axioms BayesianPersuasion.Prosecutor.binarySplit_value
#print axioms BayesianPersuasion.Prosecutor.g
#print axioms BayesianPersuasion.Prosecutor.g_concave
#print axioms BayesianPersuasion.Prosecutor.indirect_le_g
#print axioms BayesianPersuasion.Prosecutor.V_eq
#print axioms BayesianPersuasion.Prosecutor.prior
#print axioms BayesianPersuasion.Prosecutor.prior_fullSupport
#print axioms BayesianPersuasion.Prosecutor.indirect_prior
#print axioms BayesianPersuasion.Prosecutor.τ
#print axioms BayesianPersuasion.Prosecutor.split_data
#print axioms BayesianPersuasion.Prosecutor.plausible
#print axioms BayesianPersuasion.Prosecutor.split_value
#print axioms BayesianPersuasion.Prosecutor.signal
#print axioms BayesianPersuasion.Prosecutor.equation_1
#print axioms BayesianPersuasion.Prosecutor.signal_posterior
#print axioms BayesianPersuasion.Prosecutor.signal_straightforward
#print axioms BayesianPersuasion.Prosecutor.signal_value
#print axioms BayesianPersuasion.Prosecutor.V_prior
#print axioms BayesianPersuasion.Prosecutor.optimal_gain
