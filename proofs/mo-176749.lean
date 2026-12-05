import OMAStatements.S_mo_176749
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176749.main) := by
  intro h
  obtain ⟨F, O, G, hFOG, _, hd⟩ := h ℝ (Fin 2) ![Set.Iio 1, Set.Ioi 0]
    (by intro i; fin_cases i <;> simp [isOpen_Iio, isOpen_Ioi])
    (by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x < 1
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simp; linarith [not_lt.mp hx]⟩)
    2 (by norm_num) (by simp)
  have hcard := hd (-1)
  have hsub : {i : Fin 2 | (-1 : ℝ) ∈ F i} ⊆ {0} := by
    intro i hi
    fin_cases i
    · simp
    · exfalso
      obtain ⟨_, _, _, hFO, hOG, hGU⟩ := hFOG 1
      have := hGU (hOG (hFO hi))
      simp at this
      linarith
  have hle : Set.ncard {i : Fin 2 | (-1 : ℝ) ∈ F i} ≤ 1 := by
    calc _ ≤ Set.ncard ({0} : Set (Fin 2)) := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
  omega
