import OMAStatements.S_mo_366466
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366466.main) := by
  intro h
  let c : Fin 2 → Fin 2 → Fin 2 → ℂ := fun i j k => if j = 0 ∧ k = i then 1 else 0
  have hassoc : ∀ i j k p : Fin 2, ∑ l, c i j l * c l k p = ∑ l, c j k l * c i l p := by
    intro i j k p
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;> simp [c, Fin.sum_univ_two]
  have hspec : ∀ k p : Fin 2,
      ∑ i, ∑ j, starRingEnd ℂ (c i j k) * c i j p = if k = p then 1 else 0 := by
    intro k p
    fin_cases k <;> fin_cases p <;> simp [c, Fin.sum_univ_two]
  have hfrob : ∀ a b i q : Fin 2,
      ∑ j, starRingEnd ℂ (c i j a) * c j b q = ∑ p, c a b p * starRingEnd ℂ (c i q p) := by
    intro a b i q
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases q <;> simp [c, Fin.sum_univ_two]
  obtain ⟨u, hu⟩ := h 2 c hassoc hspec hfrob
  have h11 := (hu 1 1).1
  simp [c, Fin.sum_univ_two] at h11
