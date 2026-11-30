import OMAStatements.S_mo_225648
import Mathlib

open OMA.S_mo_225648
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  let k (x : Fin 2) (j : Fin 3) : ℝ := if x = 0 then if j = 2 then 1 else 0 else 1/3
  let ν (j : Fin 3) : ℝ := if j = 0 then 1/6 else if j = 1 then 1/4 else 7/12
  have hk (x : Fin 2) : ProbabilityMass (k x) := by
    constructor
    · intro j
      dsimp [k]
      split <;> positivity
    · fin_cases x <;> norm_num [k, Fin.sum_univ_three]
  have hν : ProbabilityMass ν := by
    constructor
    · intro j
      fin_cases j <;> norm_num [ν]
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      norm_num [ν, Fin.sum_univ_three, h20, h21]
  have hb (E : Finset (Fin 3)) (hE : 2 ∉ E) :
      (∑ j ∈ E, k 0 j) ≤ (∑ j ∈ E, ν j) ∧
      (∑ j ∈ E, ν j) ≤ (∑ j ∈ E, k 1 j) := by
    constructor <;> apply Finset.sum_le_sum <;> intro j hj
    · have hj' : j ≠ 2 := fun h => hE (h ▸ hj)
      simpa [k, hj'] using hν.1 j
    · have hj' : j ≠ 2 := fun h => hE (h ▸ hj)
      fin_cases j
      · norm_num [k, ν]
      · norm_num [k, ν]
      · exact (hj' (by decide)).elim
  refine ⟨k, ν, hk, hν, ?_, ?_⟩
  · intro E
    by_cases hE : 2 ∈ E
    · obtain ⟨hlo, hhi⟩ := hb Eᶜ (by simpa using hE)
      have ht (p : Fin 3 → ℝ) (hp : ProbabilityMass p) :
          (∑ j ∈ Eᶜ, p j) + (∑ j ∈ E, p j) = 1 := by
        rw [Finset.sum_compl_add_sum, hp.2]
      exact ⟨⟨1, by linarith [ht (k 1) (hk 1), ht ν hν]⟩,
        ⟨0, by linarith [ht (k 0) (hk 0), ht ν hν]⟩⟩
    · exact ⟨⟨0, (hb E hE).1⟩, ⟨1, (hb E hE).2⟩⟩
  · rintro ⟨μ, _, hm⟩
    have hsame (x : Fin 2) : k x 0 = k x 1 := by
      simp [k]
    have he : ν 0 = ν 1 := by
      rw [hm 0, hm 1]
      simp only [hsame]
    norm_num [ν] at he
