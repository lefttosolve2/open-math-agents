import OMAStatements.S_arxiv_2312_17054
open OMA.S_arxiv_2312_17054

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_17054.main) := by
  intro h
  let parts : Fin 3 → List ℕ := fun _ => List.replicate 17 1
  have H := h 3 4 17 parts (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, ht, hu, _⟩ := H
  have hl : -(0 : ℤ) ≤ t := by exact ht
  have hr : t ≤ (16 : ℤ) - 17 := by exact hu
  omega
