import OMAStatements.S_mo_123661

open OMA.S_mo_123661

namespace OMA.P_mo_123661

def mkB {F : Type*} [Field F] (a b d : F) (h : a * d = 1) : borelSL2 F :=
  ⟨⟨!![a,b;0,d], by simpa [Matrix.det_fin_two] using h⟩, by
    change (!![a,b;0,d] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp⟩

theorem equiv {F : Type*} [Field F] (c : Fˣ) :
    (∃ P : borelSL2 F, ∀ M : borelSL2 F, diagAuto F c M = P * M * P⁻¹) ↔
        ∃ u : Fˣ, u ^ 2 = c := by
  constructor
  · rintro ⟨P,hP⟩
    let U : borelSL2 F := mkB 1 1 1 (by simp)
    have hp : diagAuto F c U * P = P * U := by
      rw [hP U]
      simp [mul_assoc]
    have ht := congrArg (fun M : borelSL2 F => M.1.1 0 1) hp
    change ((!![(1:F), (c:F) * 1;0,1] : Matrix (Fin 2) (Fin 2) F) * P.1.1) 0 1 =
        (P.1.1 * (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) F)) 0 1 at ht
    simp [Matrix.mul_apply, Fin.sum_univ_two] at ht
    have he : (c:F) * P.1.1 1 1 = P.1.1 0 0 := by linear_combination ht
    have hd := P.1.2
    have hz : P.1.1 1 0 = 0 := P.2
    rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at hd
    have ha : P.1.1 0 0 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hd
      exact zero_ne_one hd
    refine ⟨Units.mk0 _ ha, ?_⟩
    apply Units.ext
    change (P.1.1 0 0 : F) ^ 2 = (c:F)
    calc
      _ = P.1.1 0 0 * ((c:F) * P.1.1 1 1) := by rw [he, pow_two]
      _ = (c:F) * (P.1.1 0 0 * P.1.1 1 1) := by ring
      _ = _ := by rw [hd, mul_one]
  · rintro ⟨u, rfl⟩
    let P : borelSL2 F := mkB (u:F) 0 (↑(u⁻¹) : F) u.mul_inv
    refine ⟨P, fun M => ?_⟩
    have hmul : diagAuto F (u^2) M * P = P * M := by
      ext i j
      change ((!![M.1.1 0 0, ((u^2 : Fˣ):F) * M.1.1 0 1;0,M.1.1 1 1] :
        Matrix (Fin 2) (Fin 2) F) * !![(u:F),0;0,(↑(u⁻¹):F)]) i j =
        ((!![(u:F),0;0,(↑(u⁻¹):F)] : Matrix (Fin 2) (Fin 2) F) * M.1.1) i j
      have hz : M.1.1 1 0 = 0 := M.2
      have hu : (u:F) * (↑(u⁻¹):F) = 1 := u.mul_inv
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hz, pow_two] <;>
        try ring
      calc
        (u:F)^2 * M.1.1 0 1 * (u:F)⁻¹ =
          ((u:F) * (u:F)⁻¹) * ((u:F) * M.1.1 0 1) := by ring
        _ = _ := by rw [mul_inv_cancel₀ u.ne_zero, one_mul]
    calc
      _ = diagAuto F (u^2) M * P * P⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [hmul]

end OMA.P_mo_123661

theorem OMA.solution : type_of% @OMA.S_mo_123661.main := by
  constructor
  · intro F _ c
    exact OMA.P_mo_123661.equiv c
  · intro h
    obtain ⟨u, hu⟩ := (OMA.P_mo_123661.equiv (-1 : (ZMod 3)ˣ)).mp h
    have hu' := congrArg (fun v : (ZMod 3)ˣ => (v : ZMod 3)) hu
    have hn : ∀ x : ZMod 3, x ^ 2 ≠ -1 := by decide
    exact hn (u : ZMod 3) (by simpa using hu')
