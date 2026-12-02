import OMAStatements.S_mo_380336
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_380336

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk
      (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))) ?_⟩
    rintro (_ | _) (_ | _) h
    · simp [completeBipartiteGraph] at h
    · change (0 : Fin 2) ≠ 1; decide
    · change (1 : Fin 2) ≠ 0; decide
    · simp [completeBipartiteGraph] at h
  · intro v
    rcases v with i | i <;> fin_cases i <;> decide
  · rintro ⟨c, hcL, hcadj⟩
    have hmem : ∀ {v : Fin 3 ⊕ Fin 3} {a b : ℕ}, L v = {a, b} → c v = a ∨ c v = b := by
      intro v a b hL
      have hv : c v ∈ ({a, b} : Finset ℕ) := hL ▸ hcL v
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
    have h0 := hmem (v := Sum.inl 0) (a := 1) (b := 2) (by decide)
    have h1 := hmem (v := Sum.inl 1) (a := 1) (b := 3) (by decide)
    have h2 := hmem (v := Sum.inl 2) (a := 2) (b := 3) (by decide)
    have h3 := hmem (v := Sum.inr 0) (a := 1) (b := 2) (by decide)
    have h4 := hmem (v := Sum.inr 1) (a := 1) (b := 3) (by decide)
    have h5 := hmem (v := Sum.inr 2) (a := 2) (b := 3) (by decide)
    have hadj : ∀ i j : Fin 3, c (Sum.inl i) ≠ c (Sum.inr j) := fun i j =>
      hcadj (Sum.inl i) (Sum.inr j) (Or.inl ⟨rfl, rfl⟩)
    rcases h0 with h0 | h0
    · rcases h2 with h2 | h2
      · rcases h3 with h3 | h3
        · exact hadj 0 0 (h0.trans h3.symm)
        · exact hadj 2 0 (h2.trans h3.symm)
      · rcases h4 with h4 | h4
        · exact hadj 0 1 (h0.trans h4.symm)
        · exact hadj 2 1 (h2.trans h4.symm)
    · rcases h1 with h1 | h1
      · rcases h3 with h3 | h3
        · exact hadj 1 0 (h1.trans h3.symm)
        · exact hadj 0 0 (h0.trans h3.symm)
      · rcases h5 with h5 | h5
        · exact hadj 0 2 (h0.trans h5.symm)
        · exact hadj 1 2 (h1.trans h5.symm)
