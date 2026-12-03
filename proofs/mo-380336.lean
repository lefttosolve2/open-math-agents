import OMAStatements.S_mo_380336
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_380336

open OMA.S_mo_380336

theorem solution :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 2 ∧ (∀ v, (L v).card = 2) ∧
      ¬ ∃ c : Fin 3 ⊕ Fin 3 → ℕ, (∀ v, c v ∈ L v) ∧
        ∀ u v, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → c u ≠ c v := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))) ?_⟩
    intro u v huv
    rcases u with i | i <;> rcases v with j | j <;> simp [completeBipartiteGraph] at huv ⊢
  · intro v
    rcases v with i | i <;> fin_cases i <;> decide
  · rintro ⟨c, hcL, hcadj⟩
    have hL0 : c (Sum.inl 0) = 1 ∨ c (Sum.inl 0) = 2 := by
      have := hcL (Sum.inl 0); simp [L] at this; exact this
    have hL1 : c (Sum.inl 1) = 1 ∨ c (Sum.inl 1) = 3 := by
      have := hcL (Sum.inl 1); simp [L] at this; exact this
    have hL2 : c (Sum.inl 2) = 2 ∨ c (Sum.inl 2) = 3 := by
      have := hcL (Sum.inl 2); simp [L] at this; exact this
    have hR0 : c (Sum.inr 0) = 1 ∨ c (Sum.inr 0) = 2 := by
      have := hcL (Sum.inr 0); simp [L] at this; exact this
    have hR1 : c (Sum.inr 1) = 1 ∨ c (Sum.inr 1) = 3 := by
      have := hcL (Sum.inr 1); simp [L] at this; exact this
    have hR2 : c (Sum.inr 2) = 2 ∨ c (Sum.inr 2) = 3 := by
      have := hcL (Sum.inr 2); simp [L] at this; exact this
    have hadj : ∀ i j : Fin 3, c (Sum.inl i) ≠ c (Sum.inr j) := fun i j =>
      hcadj (Sum.inl i) (Sum.inr j) (by simp [completeBipartiteGraph])
    have h00 := hadj 0 0; have h01 := hadj 0 1; have h02 := hadj 0 2
    have h10 := hadj 1 0; have h11 := hadj 1 1; have h12 := hadj 1 2
    have h20 := hadj 2 0; have h21 := hadj 2 1; have h22 := hadj 2 2
    omega

end OMA.P_mo_380336

theorem OMA.solution : type_of% @OMA.S_mo_380336.main :=
  OMA.P_mo_380336.solution
