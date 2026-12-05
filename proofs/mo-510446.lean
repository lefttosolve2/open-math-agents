import OMAStatements.S_mo_510446
import Mathlib.Tactic.Ring

open Matrix OMA.S_mo_510446

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have hunit : U * U.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let a (i : Fin 2) := U i.castSucc (Fin.last 2)
  have hentry (i j : Fin 2) :
      (trunc U * (trunc U).conjTranspose) i j =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j - a i * star (a j) := by
    have hij := congrFun (congrFun hunit i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hij
    have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ) i.castSucc j.castSucc =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
      simp [Matrix.one_apply]
    rw [hone] at hij
    apply eq_sub_of_add_eq
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, trunc, a] using hij
  obtain ⟨v, hv, horth⟩ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      star (a 0) * v 0 + star (a 1) * v 1 = 0 := by
    by_cases h : a 0 = 0 ∧ a 1 = 0
    · refine ⟨![1, 0], ?_, ?_⟩
      · intro hz
        have hz0 := congrFun hz 0
        simp at hz0
      · simp [h.1, h.2]
    · refine ⟨![-star (a 1), star (a 0)], ?_, ?_⟩
      · intro hz
        have hz0 : -star (a 1) = 0 := congrFun hz 0
        have hz1 : star (a 0) = 0 := congrFun hz 1
        exact h ⟨by simpa using hz1, by simpa using hz0⟩
      · change star (a 0) * (-star (a 1)) + star (a 1) * star (a 0) = 0
        ring
  refine ⟨v, hv, ?_⟩
  funext i
  have hid := congrFun (Matrix.one_mulVec v) i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hid
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hentry]
  calc
    _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) i 0 * v 0 +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i 1 * v 1) -
        a i * (star (a 0) * v 0 + star (a 1) * v 1) := by ring
    _ = v i := by rw [horth, mul_zero, sub_zero, hid]
