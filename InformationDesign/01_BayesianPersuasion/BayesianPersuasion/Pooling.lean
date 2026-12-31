/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/
import BayesianPersuasion.Signals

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
