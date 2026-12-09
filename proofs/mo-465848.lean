import OMAStatements.S_mo_465848
import Mathlib

open OMA.S_mo_465848

/-! The statement fails for `n = 2`, the empty word and a negative last letter. For `n = 2` there are
no relators, so a homomorphism to the integers sends the generator to `1` and its inverse is not the
identity: the one-letter word of the inverse is minimal. Adding a positive crossing gives a word of
length two whose value is the identity, which the empty word also represents. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_465848.main) := by
  intro h
  have hrel : ∀ r ∈ rels 2,
      FreeGroup.lift (fun _ : Fin (2 - 1) => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
    intro r hr
    rcases hr with ⟨i, j, hij, -⟩ | ⟨i, j, hij, -⟩
    · exact absurd hij (by have := i.isLt; have := j.isLt; omega)
    · exact absurd hij (by have := i.isLt; have := j.isLt; omega)
  obtain ⟨i0⟩ : Nonempty (Fin (2 - 1)) := ⟨⟨0, by norm_num⟩⟩
  have hmin : Minimal (n := 2) ([] ++ [(i0, false)]) := by
    intro v hv
    rcases v with _ | ⟨a, t⟩
    · exfalso
      have hv' : (1 : Braid 2) = (gen 2 i0)⁻¹ := by
        simpa [value] using hv
      have h2 := congrArg (PresentedGroup.toGroup hrel) hv'
      rw [map_one, map_inv] at h2
      have h3 : PresentedGroup.toGroup hrel (gen 2 i0)
          = Multiplicative.ofAdd (1 : ℤ) := PresentedGroup.toGroup.of hrel
      rw [h3] at h2
      exact absurd (congrArg Multiplicative.toAdd h2) (by simp)
    · simp
  have h4 := h 2 le_rfl [] i0 false hmin [] (by simp [value])
  simp at h4
