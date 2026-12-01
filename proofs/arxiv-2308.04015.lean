import OMAStatements.S_arxiv_2308_04015
import Mathlib
open OMA.S_arxiv_2308_04015 Polynomial
 theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_04015.main) := by
  classical
  intro h
  let μ : Fin 1 → ℕ := fun _ => 1
  have hd : edgeCount μ = 1 := by simp [edgeCount, μ]
  let σ : Equiv.Perm (Fin (edgeCount μ)) := 1
  have hs : allCycleLengths σ = faceLengths μ := by simp [allCycleLengths, σ, hd, faceLengths, μ, Finset.univ_unique]
  have hr := (h 3 1 μ (by decide) (by simp [μ]) σ hs).2.1
  have hz : dessin 3 μ σ = 0 := by
    unfold dessin
    simp only
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro b hb
    have he := (Finset.mem_filter.mp hb).2.2
    omega
  rw [hz] at hr
  have hi := hr Complex.I (by simp)
  simpa using hi
