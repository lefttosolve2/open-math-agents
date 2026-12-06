import OMAStatements.S_mo_429281
import Mathlib

/-!
# Proof of mo-429281: Zero-dimensional immersions onto a regular-value fiber

We verify smoothness and surjectivity of `mfderiv` for `f = id : ℝ → ℝ`, check
`finrank ℝ (Fin 0 → ℝ) = 0 < 1 = finrank ℝ ℝ`, equip `Fin (n + 1)` with the smooth
zero-dimensional manifold structure via `Subsingleton.elim`, witness each `Fin (n + 1)`
with the constant `0` map, and rule out diffeomorphisms for `m ≠ n` via `Fintype.card_congr`.
-/

namespace OMA.P_mo_429281

open OMA.S_mo_429281
open scoped Manifold ContDiff

theorem main_proof :
    let f : ℝ → ℝ := id
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ x, f x = 0 → Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x)) ∧
    Module.finrank ℝ Z < Module.finrank ℝ ℝ ∧
    (∀ n : ℕ, IsManifold 𝓘(ℝ, Z) ∞ (Fin (n+1)) ∧ ∃ Φ : Fin (n+1) → ℝ,
      ContMDiff 𝓘(ℝ, Z) 𝓘(ℝ, ℝ) ∞ Φ ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, Z) 𝓘(ℝ, ℝ) Φ x)) ∧
      Set.range Φ = f ⁻¹' {0}) ∧
    (∀ m n : ℕ, m ≠ n → ¬ Nonempty (Diffeomorph 𝓘(ℝ, Z) 𝓘(ℝ, Z) (Fin (m+1)) (Fin (n+1)) ∞)) := by
  dsimp only
  refine ⟨contMDiff_id, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [mfderiv_id]
    exact Function.surjective_id
  · simp
  · intro n
    have hgrp : HasGroupoid (Fin (n + 1)) (contDiffGroupoid ∞ 𝓘(ℝ, Z)) :=
      { compatible := by
          intro e₁ e₂ _ _
          refine ⟨?_, ?_⟩ <;>
            exact (contDiffOn_const (c := (0 : Z))).congr fun u _ => Subsingleton.elim _ 0 }
    haveI := hgrp
    have hman : IsManifold 𝓘(ℝ, Z) ∞ (Fin (n + 1)) := ⟨⟩
    refine ⟨hman, fun _ => (0 : ℝ), contMDiff_const, ?_, ?_⟩
    · intro x a b _
      dsimp [TangentSpace] at a b
      funext i
      exact Fin.elim0 i
    · ext y
      simp
  · intro m n hmn ⟨e⟩
    have hcard : Fintype.card (Fin (m + 1)) = Fintype.card (Fin (n + 1)) :=
      Fintype.card_congr e.toEquiv
    simp at hcard
    exact hmn hcard

end OMA.P_mo_429281

theorem OMA.solution : type_of% @OMA.S_mo_429281.main := OMA.P_mo_429281.main_proof
