import OMAStatements.S_mo_158363
import Mathlib.LinearAlgebra.Projection

theorem OMA.solution : type_of% @OMA.S_mo_158363.main := by
  intro R M _ _ _ dualZero P Q hP projective compl
  obtain ⟨embed, leftInverse⟩ := projective.out
  apply hP
  apply le_antisymm _ bot_le
  intro x hx
  have imageZero : embed (⟨x, hx⟩ : P) = 0 := by
    ext i
    let f : M →ₗ[R] R := (Finsupp.lapply i).comp (embed.comp (P.projectionOnto Q compl))
    have evalZero := DFunLike.congr_fun (dualZero f) x
    simpa [f, Submodule.projectionOnto_apply_of_mem_left compl hx] using evalZero
  have xZero : (⟨x, hx⟩ : P) = 0 :=
    leftInverse.injective (imageZero.trans embed.map_zero.symm)
  exact (Submodule.mem_bot R).mpr (congrArg Subtype.val xZero)
