/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/
import BayesianPersuasion.Basic
import Mathlib.Analysis.Convex.Combination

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
