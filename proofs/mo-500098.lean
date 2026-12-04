import OMAStatements.S_mo_500098

namespace OMA.X_mo_500098

def M : Matrix (Fin 2) (Fin 2) ℤ := !![4, 15; 45, 169]
def Mi : Matrix (Fin 2) (Fin 2) ℤ := !![169, -15; -45, 4]

lemma h1 : M * Mi = 1 := by decide
lemma h2 : Mi * M = 1 := by decide

def A : GL (Fin 2) ℤ := ⟨M, Mi, h1, h2⟩

def F : Matrix (Fin 2) (Fin 2) (ZMod 15) := !![4, 0; 0, 4]

lemma hM : M.map (Int.castRingHom (ZMod 15)) = F := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma hMi : Mi.map (Int.castRingHom (ZMod 15)) = F := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma hF : F = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

end OMA.X_mo_500098

open OMA.X_mo_500098 in
theorem OMA.solution : type_of% @OMA.S_mo_500098.main := by
  refine ⟨A, fun X => ?_, fun B hB => ⟨?_, ?_⟩⟩
  · have hinv : ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = Mi := rfl
    rw [hinv]
    show (M * X * Mi).map (Int.castRingHom (ZMod 15)) = X.map (Int.castRingHom (ZMod 15))
    rw [Matrix.map_mul, Matrix.map_mul, hM, hMi, hF, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, show (4 : ZMod 15) * 4 = 1 by decide, one_smul]
  · rintro rfl
    have : (M.map (Int.castRingHom (ZMod 15))) 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) 0 0 :=
      congrFun (congrFun hB 0) 0
    rw [hM] at this
    revert this; decide
  · rintro rfl
    have : ((-M).map (Int.castRingHom (ZMod 15))) 0 0 =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) 0 0 := congrFun (congrFun hB 0) 0
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply_eq] at this
    have h00 : M 0 0 = 4 := rfl
    rw [h00] at this
    revert this; decide
