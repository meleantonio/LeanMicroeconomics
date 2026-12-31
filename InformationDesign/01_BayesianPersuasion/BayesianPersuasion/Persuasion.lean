/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/
import BayesianPersuasion.Pooling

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
