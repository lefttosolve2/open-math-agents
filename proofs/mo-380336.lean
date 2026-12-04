import OMAStatements.S_mo_380336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))) ?_⟩
    rintro (u | u) (v | v) h <;> simp_all
  · rintro (v | v) <;> fin_cases v <;> decide
  · rintro ⟨c, hL, hadj⟩
    have a0 := hL (Sum.inl 0)
    have a1 := hL (Sum.inl 1)
    have a2 := hL (Sum.inl 2)
    have b0 := hL (Sum.inr 0)
    have b1 := hL (Sum.inr 1)
    have b2 := hL (Sum.inr 2)
    simp [OMA.S_mo_380336.L] at a0 a1 a2 b0 b1 b2
    have h00 := hadj (Sum.inl 0) (Sum.inr 0) (by simp)
    have h01 := hadj (Sum.inl 0) (Sum.inr 1) (by simp)
    have h02 := hadj (Sum.inl 0) (Sum.inr 2) (by simp)
    have h10 := hadj (Sum.inl 1) (Sum.inr 0) (by simp)
    have h11 := hadj (Sum.inl 1) (Sum.inr 1) (by simp)
    have h12 := hadj (Sum.inl 1) (Sum.inr 2) (by simp)
    have h20 := hadj (Sum.inl 2) (Sum.inr 0) (by simp)
    have h21 := hadj (Sum.inl 2) (Sum.inr 1) (by simp)
    have h22 := hadj (Sum.inl 2) (Sum.inr 2) (by simp)
    omega
