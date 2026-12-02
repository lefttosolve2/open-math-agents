import OMAStatements.S_mo_416529
import Mathlib
open OMA.S_mo_416529

lemma s1 : samples (Fin 2) 1 = {{0},{1}} := by
  ext S
  simp only [samples, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  revert S; decide

lemma s2 : samples (Fin 2) (2*1) = {Finset.univ} := by
  ext S
  simp only [samples, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  revert S; decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416529.main) := by
  intro h
  refine absurd (h (Fin 2) 1 (99/100) (fun u => if u = 0 then 1 else 0)
    (fun S u => if u ∈ S then 1 else 0) (fun S u => if u = 0 then 9/10 else 1/10)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  all_goals clear h
  · norm_num
  · simp
  · norm_num
  · norm_num
  · intro u; by_cases h0 : u = 0 <;> simp [h0]
  · intro S hS
    rw [s1] at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> simp [Fin.sum_univ_two] <;> norm_num [Fin.forall_fin_two]
  · intro S hS
    refine ⟨fun u => ?_, ?_⟩
    · by_cases h0 : u = 0 <;> simp [h0] <;> norm_num
    · simp [Fin.sum_univ_two] <;> norm_num
  · unfold successMass
    rw [s1]
    simp [goodBest, Finset.sum_pair, Fin.sum_univ_two]
    norm_num
  · unfold successMass
    rw [s2]
    simp [goodHalf, Fin.sum_univ_two]
    have e : (Finset.filter (fun v : Fin 2 => ¬v = 0 ∧ (if v = 0 then (1:ℝ) else 0) ≤ 1) Finset.univ) = {1} := by
      ext v; fin_cases v <;> simp
    norm_num [e]
    split_ifs <;> norm_num
  · intro this
    rw [meanOutput, meanOutput, s1, s2] at this
    have c1 : (({{0},{1}} : Finset (Finset (Fin 2)))).card = 2 := by decide
    rw [c1, Finset.card_singleton] at this
    rw [Finset.sum_pair (by decide), Finset.sum_singleton] at this
    simp [Fin.sum_univ_two] at this
    norm_num at this
