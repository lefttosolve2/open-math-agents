import OMAStatements.S_mo_178711
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  intro h
  have hval : ∀ y : Fin 2 → ℝ, OMA.S_mo_178711.value 2 1 y = 2 := by
    intro y
    simp [OMA.S_mo_178711.value, Finset.powersetCard_one, Finset.filter_singleton]
  have hadm : OMA.S_mo_178711.admissible 2 ![0, 1] := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | (simp; done) | exact absurd hij (by decide)
    · intro i
      fin_cases i <;> simp
  have hcard := h 2 1 (le_refl 1) (by norm_num) ![0, 1] hadm
    (fun y _ => le_of_eq (by rw [hval, hval]))
  have hinj : Function.Injective (![0, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp at hij
  rw [Finset.card_image_of_injective _ hinj] at hcard
  simp at hcard
