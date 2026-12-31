/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice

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
