import OMAStatements.S_arxiv_2304_09747
import Mathlib

-- Problem: arXiv 2304.09747, Theorem 3.7 (1)-(3): strongly complemented subquandles.
-- Upstream: formal-conjectures statements/arxiv-2304.09747.lean:0 (declaration OMA.S_arxiv_2304_09747.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! All three conditions are equivalent to `Inv S`: every `σ ∈ Inn(Q)` satisfies
`σ y ∈ S ↔ y ∈ S`. For a generator `y ↦ x ◃ y` this follows from `S` and `Sᶜ` being closed
under `◃` and `◃⁻¹`, and the property is closed under products and inverses, so it holds on the
whole closure. -/

namespace OMA.Subquandle

open OMA.S_arxiv_2304_09747

universe u

variable {Q : Type u} [Quandle Q]

def Inv (S : Set Q) : Prop := ∀ σ ∈ Inn Q, ∀ y, σ y ∈ S ↔ y ∈ S

theorem inv_of_gen (S : Set Q) (h : ∀ x y : Q, Shelf.act x y ∈ S ↔ y ∈ S) : Inv S := by
  intro σ hσ
  induction hσ using Subgroup.closure_induction with
  | mem τ hτ =>
    obtain ⟨x, rfl⟩ := hτ
    intro y
    rw [Rack.act'_apply]
    exact h x y
  | one => intro y; rfl
  | mul σ τ _ _ hσ hτ =>
    intro y
    rw [Equiv.Perm.mul_apply, hσ, hτ]
  | inv σ _ hσ =>
    intro y
    rw [← hσ (σ⁻¹ y), Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

theorem a_part (S : Set Q) (hS : IsSubquandle S) (hSc : IsSubquandle Sᶜ) : Inv S := by
  apply inv_of_gen
  intro x y
  constructor
  · intro hxy
    by_cases hx : x ∈ S
    · have := (hS x hx _ hxy).2
      rwa [Rack.invAct_act_eq] at this
    · by_contra hy
      exact (hSc x hx y hy).1 hxy
  · intro hy
    by_cases hx : x ∈ S
    · exact (hS x hx y hy).1
    · by_contra hxy
      have := (hSc x hx _ hxy).2
      rw [Rack.invAct_act_eq] at this
      exact this hy

theorem b_part (S : Set Q) (h : Inv S) : IsSubquandle Sᶜ := by
  intro x hx y hy
  have g1 : Rack.act' x ∈ Inn Q := Subgroup.subset_closure ⟨x, rfl⟩
  have g2 : (Rack.act' x)⁻¹ ∈ Inn Q := inv_mem g1
  constructor
  · intro hxy
    apply hy
    have := (h _ g1 y).1
    rw [Rack.act'_apply] at this
    exact this hxy
  · intro hxy
    apply hy
    have := (h _ g2 y).1
    rw [Rack.invAct_apply] at this
    exact this hxy

theorem c_part (S : Set Q) (h : Inv S) : S = {x | ∃ q ∈ S, ∃ σ ∈ Inn Q, σ q = x} := by
  ext x
  constructor
  · intro hx
    exact ⟨x, hx, 1, one_mem _, rfl⟩
  · rintro ⟨q, hq, σ, hσ, rfl⟩
    exact (h σ hσ q).2 hq

theorem d_part (S : Set Q) (h : S = {x | ∃ q ∈ S, ∃ σ ∈ Inn Q, σ q = x}) : Inv S := by
  intro σ hσ y
  constructor
  · intro hy
    rw [h]
    exact ⟨σ y, hy, σ⁻¹, inv_mem hσ, σ.symm_apply_apply y⟩
  · intro hy
    rw [h]
    exact ⟨y, hy, σ, hσ, rfl⟩

theorem e_part (S : Set Q) : Inv S ↔ ∀ σ ∈ Inn Q, σ '' S = S := by
  constructor
  · intro h σ hσ
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h σ hσ y).2 hy
    · intro hx
      refine ⟨σ⁻¹ x, ?_, σ.apply_symm_apply x⟩
      exact (h σ⁻¹ (inv_mem hσ) x).2 hx
  · intro h σ hσ y
    constructor
    · intro hy
      rw [← h σ hσ] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      rw [σ.injective hzy] at hz
      exact hz
    · intro hy
      rw [← h σ hσ]
      exact ⟨y, hy, rfl⟩

theorem solve :
    ∀ (Q : Type u) [Quandle Q] (S : Set Q), IsSubquandle S →
      (IsSubquandle Sᶜ ↔ S = {x | ∃ q ∈ S, ∃ σ ∈ Inn Q, σ q = x}) ∧
      (S = {x | ∃ q ∈ S, ∃ σ ∈ Inn Q, σ q = x} ↔ ∀ σ ∈ Inn Q, σ '' S = S) := by
  intro Q _ S hS
  refine ⟨⟨fun h => c_part S (a_part S hS h), fun h => b_part S (d_part S h)⟩,
    ⟨fun h => (e_part S).1 (d_part S h), fun h => c_part S ((e_part S).2 h)⟩⟩

end OMA.Subquandle

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_09747.main := OMA.Subquandle.solve
