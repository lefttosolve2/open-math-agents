import OMAStatements.S_mse_1558028
import Mathlib

/-!
Parts 1 and 2 unfold the face and degeneracy maps and use that a monoid hom
preserves products and the unit. Parts 3 and 4 are finite checks over Bool:
the cocycles `0` and `a ∧ b` are not cohomologous, and `a ∧ b ∧ c` is a
3-cocycle that is not a coboundary.
-/

theorem OMA.solution : type_of% @OMA.S_mse_1558028.main := by
  have h1 : ∀ (H G : Type _) [Group H] [Group G] (f : H →* G) (n : ℕ)
      (k : Fin (n + 2)) (x : OMA.S_mse_1558028.BarSimplex H (n + 1)),
      OMA.S_mse_1558028.barMap f (OMA.S_mse_1558028.barFace k x) =
        OMA.S_mse_1558028.barFace k (OMA.S_mse_1558028.barMap f x) := by
    intro H G _ _ f n k x
    funext i
    simp only [OMA.S_mse_1558028.barMap, OMA.S_mse_1558028.barFace]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H G _ _ f n
    refine ⟨h1 H G f n, ?_⟩
    intro k x
    funext i
    simp only [OMA.S_mse_1558028.barMap, OMA.S_mse_1558028.barDegen]
    split_ifs <;> simp
  · intro H G _ _ f hf
    exact ⟨MonoidHom.mk' f hf, fun _ => rfl, fun n k x => h1 H G _ n k x⟩
  · refine ⟨fun _ _ => false, fun a b => a && b, ?_, ?_, ?_⟩
    · unfold OMA.S_mse_1558028.IsZ2Cocycle2 OMA.S_mse_1558028.z2Add
      decide
    · unfold OMA.S_mse_1558028.IsZ2Cocycle2 OMA.S_mse_1558028.z2Add
      decide
    · unfold OMA.S_mse_1558028.Cohomologous2 OMA.S_mse_1558028.z2Add
      decide
  · refine ⟨fun a b c => a && b && c, ?_, ?_⟩
    · unfold OMA.S_mse_1558028.IsZ2Cocycle3 OMA.S_mse_1558028.z2Add
      decide
    · unfold OMA.S_mse_1558028.IsZ2Coboundary3 OMA.S_mse_1558028.z2Add
      decide
