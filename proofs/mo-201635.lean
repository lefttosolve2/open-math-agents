import OMAStatements.S_mo_201635
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201635.main := by
  intro n
  refine ⟨(Finset.range n).image (fun i => 2 * i + 1),
    by rw [Finset.card_image_of_injective _ (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)]; simp, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    omega
  · intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hab
    omega
