import OMAStatements.S_mo_178711
import Mathlib

/-!
# MO 178711: the statement fails for `K = 1`

For `K = 1` every `S` in `powersetCard 1` is a singleton `{i}`, whose inner product is empty, so
`value N 1 y = N` for every `y`. Hence every admissible `x` is a maximizer. With `N = 2` and
`x = ![0, 1]` (monotone, values in `[0, 1]`), `x` takes `2 > 1 = K` distinct values.
-/

open OMA.S_mo_178711 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  intro h
  have hv : ∀ y : Fin 2 → ℝ, value 2 1 y = 2 := by
    intro y
    simp [value, Finset.powersetCard_one, Finset.filter_singleton]
  have hx : admissible 2 ![0, 1] := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> norm_num
  have key := h 2 1 le_rfl (by norm_num) ![0, 1] hx (fun y _ => by rw [hv, hv])
  have hinj : Function.Injective (![0, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at key
  omega
