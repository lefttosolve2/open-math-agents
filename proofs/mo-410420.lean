import OMAStatements.S_mo_410420
import Mathlib

/-!
A term in the context extended by `x : A` and `y : B` is the same thing as its curried form, and
both directions are inverse to each other by the eta rule for pairs. The eliminator applies the
branch to the two components of the scrutinee. It is the only one that computes on pairs as
required, because every scrutinee term is the pair of its two components.
-/

theorem OMA.solution : type_of% @OMA.S_mo_410420.main := by
  intro Γ A B C
  refine ⟨⟨fun d γ x y => d ⟨⟨γ, x⟩, y⟩, fun e p => e p.1.1 p.1.2 p.2, fun d => rfl,
    fun e => rfl⟩, fun d γ x y => rfl, fun d => ?_⟩
  refine ⟨fun Δ σ c δ => d ⟨⟨σ δ, (c δ).1⟩, (c δ).2⟩, fun Δ σ a b δ => rfl, fun elim' h => ?_⟩
  funext Δ σ c δ
  exact h Δ σ (fun i => (c i).1) (fun i => (c i).2) δ
