/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/
import BayesianPersuasion.Signals
import BayesianPersuasion.Concavification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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
