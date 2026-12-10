import OMAStatements.S_mo_123661

namespace OMA.P_mo_123661

open OMA.S_mo_123661

lemma diagAuto_inner_iff (F : Type*) [Field F] (c : Fˣ) :
    (∃ P : borelSL2 F, ∀ M : borelSL2 F, diagAuto F c M = P * M * P⁻¹) ↔
      ∃ u : Fˣ, u ^ 2 = c := by
  constructor
  · rintro ⟨P, hP⟩
    let E : borelSL2 F :=
      ⟨⟨!![(1 : F), 1; 0, 1], by simp [Matrix.det_fin_two]⟩, by
        change (!![(1 : F), 1; 0, 1] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
        simp⟩
    have hE := hP E
    have h01 : (diagAuto F c E).1.1 0 1 = (P * E * P⁻¹).1.1 0 1 := by
      rw [hE]
    have hP10 : P.1.1 1 0 = 0 := P.2
    have hdetP : P.1.1 0 0 * P.1.1 1 1 = 1 := by
      have hd := P.1.2
      rw [Matrix.det_fin_two] at hd
      simpa [hP10] using hd
    have hP00_ne : P.1.1 0 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdetP
      exact zero_ne_one hdetP
    have hLHS : (diagAuto F c E).1.1 0 1 = (c : F) := by
      simp [diagAuto, E]
    have hRHS : (P * E * P⁻¹).1.1 0 1 = P.1.1 0 0 * P.1.1 0 0 := by
      change ((P.1.1 * E.1.1) * (P.1⁻¹).1) 0 1 = P.1.1 0 0 * P.1.1 0 0
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hP10]
      ring
    rw [hLHS, hRHS] at h01
    refine ⟨Units.mk0 (P.1.1 0 0) hP00_ne, ?_⟩
    ext
    simp [sq, h01]
  · rintro ⟨u, hu⟩
    let P : borelSL2 F :=
      ⟨⟨!![(u : F), 0; 0, (u⁻¹ : Fˣ)], by simp [Matrix.det_fin_two]⟩, by
        change (!![(u : F), 0; 0, (u⁻¹ : Fˣ)] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
        simp⟩
    refine ⟨P, fun M => ?_⟩
    ext i j
    have hM10 : M.1.1 1 0 = 0 := M.2
    have huc : (u : F) * (u : F) = (c : F) := by
      have := congrArg Units.val hu
      simpa [sq] using this
    change (diagAuto F c M).1.1 i j = ((P.1.1 * M.1.1) * (P.1⁻¹).1) i j
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp [diagAuto, P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hM10]
    · have hu_ne : (u : F) ≠ 0 := u.ne_zero
      field_simp [hu_ne]
    · rw [← huc]; ring
    · have hu_ne : (u : F) ≠ 0 := u.ne_zero
      field_simp [hu_ne]

lemma neg_one_not_square_zmod3 : ¬ ∃ u : (ZMod 3)ˣ, u ^ 2 = (-1 : (ZMod 3)ˣ) := by
  rintro ⟨u, hu⟩
  have hval : (u : ZMod 3) ^ 2 = (-1 : ZMod 3) := by
    have := congrArg Units.val hu
    simpa using this
  have hcheck : ∀ x : ZMod 3, x ^ 2 ≠ (-1 : ZMod 3) := by decide
  exact hcheck (u : ZMod 3) hval

end OMA.P_mo_123661

theorem OMA.solution : type_of% @OMA.S_mo_123661.main :=
  ⟨OMA.P_mo_123661.diagAuto_inner_iff,
   fun h => OMA.P_mo_123661.neg_one_not_square_zmod3
     ((OMA.P_mo_123661.diagAuto_inner_iff (ZMod 3) (-1 : (ZMod 3)ˣ)).mp h)⟩
