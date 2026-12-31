/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/
import BayesianPersuasion.Basic
import Mathlib.Algebra.BigOperators.Field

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
