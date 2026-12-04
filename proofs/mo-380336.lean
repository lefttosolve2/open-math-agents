import OMAStatements.S_mo_380336
import Mathlib

open OMA.S_mo_380336 in
-- K_{3,3} with lists {1,2},{1,3},{2,3} on both sides is the standard non-2-choosable example.
theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun _ => 0) (fun _ => 1) v) ?_⟩
    intro u v h
    rcases u with u | u <;> rcases v with v | v <;> simp_all
  · intro v
    rcases v with v | v <;> fin_cases v <;> decide
  · rintro ⟨c, hc, hadj⟩
    have a0 := hc (Sum.inl 0)
    have a1 := hc (Sum.inl 1)
    have a2 := hc (Sum.inl 2)
    have b0 := hc (Sum.inr 0)
    have b1 := hc (Sum.inr 1)
    have b2 := hc (Sum.inr 2)
    simp [L] at a0 a1 a2 b0 b1 b2
    have n00 := hadj (Sum.inl 0) (Sum.inr 0) (by simp)
    have n01 := hadj (Sum.inl 0) (Sum.inr 1) (by simp)
    have n02 := hadj (Sum.inl 0) (Sum.inr 2) (by simp)
    have n10 := hadj (Sum.inl 1) (Sum.inr 0) (by simp)
    have n11 := hadj (Sum.inl 1) (Sum.inr 1) (by simp)
    have n12 := hadj (Sum.inl 1) (Sum.inr 2) (by simp)
    have n20 := hadj (Sum.inl 2) (Sum.inr 0) (by simp)
    have n21 := hadj (Sum.inl 2) (Sum.inr 1) (by simp)
    have n22 := hadj (Sum.inl 2) (Sum.inr 2) (by simp)
    omega
