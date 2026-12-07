import OMAStatements.S_mo_270315

-- Reduction mo-270315.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_270315_R1

open OMA.S_mo_270315

def H1 : Prop := ∀ {N W I : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup W] [Module ℝ W]
    (C : Set N) (push : I → N →ₗ[ℝ] W) (r : I → N) (d : N →ₗ[ℝ] ℝ), (∀ i, r i ≠ 0) →
    (∀ i x, (x ∈ C ∧ push i x = 0) ↔ ∃ t : ℝ, 0 ≤ t ∧ x = t • r i) →
    ∀ flipped : I, RelPos C (push flipped) d →
    ¬ RelPos C (push flipped) (-d)

def H2 : Prop := ∀ {N W I : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup W] [Module ℝ W]
    (C : Set N) (push : I → N →ₗ[ℝ] W) (r : I → N) (d : N →ₗ[ℝ] ℝ), ∀ i, d (r i) < 0 ↔ RelPos C (push i) (-d)

def H3 : Prop := ∀ {N W I : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup W] [Module ℝ W]
    (C : Set N) (push : I → N →ₗ[ℝ] W) (r : I → N) (d : N →ₗ[ℝ] ℝ), i ≠ flipped

def H4 : Prop := ∀ {N W I : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup W] [Module ℝ W]
    (C : Set N) (push : I → N →ₗ[ℝ] W) (r : I → N) (d : N →ₗ[ℝ] ℝ), ∀ x ∈ C, push i x = 0 → push flipped x = 0 → x = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_270315.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_270315_R1
