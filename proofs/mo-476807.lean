import OMAStatements.S_mo_476807
import Mathlib

open OMA.S_mo_476807 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476807.main) := by
  intro h
  let gm : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, -1, 0; 1, 0, 0]
  have hdet : gm.det = 1 := by simp [gm, Matrix.det_fin_three]
  let g : Matrix.SpecialLinearGroup (Fin 3) ℂ := ⟨gm, hdet⟩
  obtain ⟨A, hA, C, hC, hg⟩ := h ℂ 3 {0} {1} (by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · left; rfl
    · right; rfl) g
  have hgm : gm = (A : Matrix (Fin 3) (Fin 3) ℂ) * (C : Matrix (Fin 3) (Fin 3) ℂ) := by
    have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) ℂ => (M : Matrix (Fin 3) (Fin 3) ℂ)) hg
    simpa using this
  have hC10 : (C : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = 0 :=
    hC 1 0 (by decide) ⟨0, le_refl _, by decide, by simp⟩
  have hC20 : (C : Matrix (Fin 3) (Fin 3) ℂ) 2 0 = 0 :=
    hC 2 0 (by decide) ⟨0, le_refl _, by decide, by simp⟩
  have hA02 : (A : Matrix (Fin 3) (Fin 3) ℂ) 0 2 = 0 :=
    hA 0 2 (by decide) ⟨1, by decide, by decide, by simp⟩
  have hA12 : (A : Matrix (Fin 3) (Fin 3) ℂ) 1 2 = 0 :=
    hA 1 2 (by decide) ⟨1, by decide, by decide, by simp⟩
  have hcol : ∀ i, gm i 0 = (A : Matrix (Fin 3) (Fin 3) ℂ) i 0 * (C : Matrix (Fin 3) (Fin 3) ℂ) 0 0 := by
    intro i
    rw [hgm, mul_apply, Fin.sum_univ_three, hC10, hC20]
    ring
  have e0 := hcol 0
  have e1 := hcol 1
  have e2 := hcol 2
  simp only [gm, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, head_cons, Matrix.cons_val] at e0 e1 e2
  have hC00 : (C : Matrix (Fin 3) (Fin 3) ℂ) 0 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e2; exact one_ne_zero e2
  have hA00 : (A : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 0 := by
    rcases mul_eq_zero.mp e0.symm with h | h
    · exact h
    · exact absurd h hC00
  have hA10 : (A : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = 0 := by
    rcases mul_eq_zero.mp e1.symm with h | h
    · exact h
    · exact absurd h hC00
  have hdetA := A.prop
  rw [Matrix.det_fin_three, hA00, hA10, hA02, hA12] at hdetA
  simp at hdetA
