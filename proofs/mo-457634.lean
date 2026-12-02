import OMAStatements.S_mo_457634
import Mathlib

open OMA.S_mo_457634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  have hmem : (fun i : Fin 8 => if i = 0 then (-1 : ℝ) else if i = 1 then 1 else 0) ∈ E8 := by
    refine ⟨Or.inl fun i => ⟨if i = 0 then -1 else if i = 1 then 1 else 0, ?_⟩, ⟨0, ?_⟩⟩
    · by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [h0, h1]
    · simp [Fin.sum_univ_eight]
  have hnorm : ∑ i : Fin 8, (fun i : Fin 8 => if i = 0 then (-1 : ℝ) else if i = 1 then 1 else 0) i ^ 2
      ≤ 10 := by
    simp [Fin.sum_univ_eight]
    norm_num
  have hev := h _ hmem hnorm
  have hfilter : (Finset.univ.filter (fun i : Fin 8 =>
      (fun i : Fin 8 => if i = 0 then (-1 : ℝ) else if i = 1 then 1 else 0) i < 0)) = {0} := by
    ext i
    fin_cases i <;> simp
  rw [hfilter] at hev
  simp at hev
