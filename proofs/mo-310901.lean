import OMAStatements.S_mo_310901
import Mathlib

/-!
Doubling is injective on ℤ, so the image has the cardinality of Icc (-k) k, which is 2k+1.
The second part is |2z| ≤ 2k ↔ -k ≤ z ≤ k, settled by omega after abs_le.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  refine ⟨?_, fun z => ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b (h : 2 * a = 2 * b) => by omega),
      Int.card_Icc]
    omega
  · rw [abs_le, Finset.mem_Icc]
    constructor <;> intro h <;> omega
