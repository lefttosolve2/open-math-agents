import OMAStatements.S_oeis_a097391
import Mathlib

open OMA.S_oeis_a097391

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a097391.main) := by
  intro h
  obtain ⟨e⟩ := h 4 le_rfl
  have hs : solidCount 4 / 3 = 1 := by decide
  have h1 : admissible 4 ({(1, 3)} : Multiset (ℕ × ℕ)) :=
    ⟨by simp, ⟨(1, 3), by simp, by norm_num⟩, by simp⟩
  have h2 : admissible 4 ({(3, 1)} : Multiset (ℕ × ℕ)) :=
    ⟨by simp, ⟨(3, 1), by simp, by norm_num⟩, by simp⟩
  have hsub : Subsingleton (Fin (solidCount 4 / 3)) := by rw [hs]; infer_instance
  have heq : (⟨{(1, 3)}, h1⟩ : {h : Multiset (ℕ × ℕ) // admissible 4 h}) = ⟨{(3, 1)}, h2⟩ :=
    e.symm.injective (Subsingleton.elim _ _)
  simp at heq
