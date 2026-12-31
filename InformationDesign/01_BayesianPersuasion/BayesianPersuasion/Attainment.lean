/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/
import BayesianPersuasion.Persuasion
import BayesianPersuasion.Topology
import BayesianPersuasion.Concavification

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
