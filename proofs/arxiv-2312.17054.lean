import OMAStatements.S_arxiv_2312_17054
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_17054.main) := by
  intro h
  have key := h 3 4 17 (fun _ => List.replicate 17 1) (by norm_num) ⟨1, rfl⟩ ⟨2, rfl⟩
    (by norm_num) (by
      intro i
      refine ⟨by simp, ?_, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr (le_refl 1))
      · intro r hr
        rw [List.eq_of_mem_replicate hr]
        norm_num)
  simp only [List.length_replicate, Finset.sup_const Finset.univ_nonempty,
    Finset.inf'_const, List.count_replicate] at key
  obtain ⟨t, h1, h2, -, -⟩ := key
  norm_num at h1 h2
  omega
