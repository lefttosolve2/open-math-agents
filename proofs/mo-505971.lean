import OMAStatements.S_mo_505971
import Mathlib

open OMA.S_mo_505971 Matrix

theorem OMA.m505971_det (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
  have h := B.prop
  rw [Matrix.det_fin_two] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_505971.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro B hB
    simp only [calB, Set.mem_setOf_eq, Matrix.trace_fin_two] at hB ⊢
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    linarith
  · intro B hB
    simp only [calB, Set.mem_setOf_eq] at hB ⊢
    rw [Matrix.SpecialLinearGroup.coe_transpose, Matrix.trace_transpose]
    exact hB
  · intro A B hB
    simp only [calB, Set.mem_setOf_eq] at hB ⊢
    have hI : ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hI, Matrix.one_mul]
    exact hB
  · intro B hB
    simp only [calB, Set.mem_setOf_eq, Matrix.trace_fin_two] at hB
    have hdet := OMA.m505971_det B
    set a := (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with ha
    set b := (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hb
    set c := (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hc
    set d := (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hd
    by_cases hb0 : b = 0
    · refine ⟨1, B, Or.inr hb0, by group⟩
    · have hg : 0 < Int.gcd b (1 - a) := Int.gcd_pos_of_ne_zero_left _ hb0
      obtain ⟨g, x, y, hg0, hxy, hbx, hay⟩ := Int.exists_gcd_one' hg
      have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
      have hk1 : (a - 1) * x + b * y = 0 := by
        have h : (g : ℤ) * ((a - 1) * x + b * y) = 0 := by
          linear_combination -(a - 1) * hbx - b * hay
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hgz
        · exact h
      have hk2 : c * x + (d - 1) * y = 0 := by
        have h : (g : ℤ) * (c * x + (d - 1) * y) = 0 := by
          have e2 : c * b + (d - 1) * (1 - a) = 0 := by
            linear_combination -hdet + hB
          linear_combination e2 - c * hbx - (d - 1) * hay
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hgz
        · exact h
      have hbez := Int.gcd_eq_gcd_ab x y
      rw [hxy] at hbez
      set p := Int.gcdA x y
      set q := Int.gcdB x y
      let A : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
        ⟨!![x, -q; y, p], by rw [Matrix.det_fin_two_of]; linear_combination -hbez⟩
      refine ⟨A, A⁻¹ * B * A, Or.inl ?_, by group⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.head_cons]
      linear_combination (-y) * hk1 + x * hk2
