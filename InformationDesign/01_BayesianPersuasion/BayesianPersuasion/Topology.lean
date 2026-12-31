/-
Copyright (c) 2026 LeanMicroeconomics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMicroeconomics contributors
-/
import BayesianPersuasion.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Defs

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
