import OMAStatements.S_mo_297639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r P S hsg
  have h0 : S 0 = P := by
    simp only [S, P, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have hPP : ∀ x : E, P (P x) = P x := by
    intro x
    have := hsg 0 0 le_rfl le_rfl
    rw [add_zero, h0] at this
    exact (congrArg (fun f : E →L[ℂ] E => f x) this).symm
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro t ht x
    have := hsg 0 t le_rfl ht
    rw [zero_add, h0] at this
    refine ⟨S t x, ?_⟩
    exact (congrArg (fun f : E →L[ℂ] E => f x) this).symm
  · rintro x ⟨y, rfl⟩
    rw [h0]
    exact hPP y
  · rw [h0]
    constructor
    · intro h
      rw [h]
      exact Function.surjective_id
    · intro hs
      ext x
      obtain ⟨y, rfl⟩ := hs x
      simp only [ContinuousLinearMap.id_apply]
      exact hPP y
