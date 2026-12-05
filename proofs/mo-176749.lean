import OMAStatements.S_mo_176749
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176749.main) := by
  intro h
  obtain ⟨F, O, G, h1, h2, h3⟩ := h Bool Bool (fun i => {i}) (fun i => isOpen_discrete _)
    (by ext x; simp) 2 (by norm_num) (by simp)
  have hall : ∀ x i, x ∈ F i := by
    intro x i
    have h4 := h3 x
    have hs : {i | x ∈ F i} = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      · rw [Set.ncard_univ]; simpa using h4
    have : i ∈ {i | x ∈ F i} := by rw [hs]; trivial
    exact this
  obtain ⟨_, _, _, a1, a2, a3⟩ := h1 true
  have a := a3 (a2 (a1 (hall false true)))
  simp at a
