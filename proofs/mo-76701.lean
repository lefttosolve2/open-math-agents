import OMAStatements.S_mo_76701
import Mathlib

open Matrix OMA.S_mo_76701

theorem OMA.solution : type_of% @OMA.S_mo_76701.main := by
  classical
  intro m A B hAB hBA
  ext a
  constructor
  · rintro ⟨v, hv, heig⟩
    let w := B *ᵥ v
    have hw : w ≠ 0 := by
      intro hz
      apply hv
      calc
        v = A *ᵥ w := by rw [show w = B *ᵥ v from rfl, mulVec_mulVec, hAB, one_mulVec]
        _ = 0 := by rw [hz, mulVec_zero]
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    refine ⟨j, funext fun i => ?_⟩
    have h (y : Fin m → ℝ) :
        diagonal (A.transpose *ᵥ y) *ᵥ w = (a ⬝ᵥ y) • w := by
      have e := congrArg (fun u => B *ᵥ u) (heig y)
      simp only [← mulVec_mulVec, mulVec_smul] at e
      rw [mulVec_mulVec, mulVec_mulVec, hBA, one_mul] at e
      simpa only [w, ← mulVec_mulVec] using e
    have e := congrFun (h (Pi.single i 1)) j
    rw [mulVec_diagonal, mulVec_single_one, dotProduct_single_one] at e
    change A i j * w j = a i * w j at e
    exact (mul_right_cancel₀ hj e)
  · rintro ⟨j, rfl⟩
    let e : Fin m → ℝ := Pi.single j 1
    refine ⟨A *ᵥ e, ?_, ?_⟩
    · intro hz
      have hh : B *ᵥ (A *ᵥ e) = e := by rw [mulVec_mulVec, hBA, one_mulVec]
      rw [hz, mulVec_zero] at hh
      have := congrFun hh j
      simp [e] at this
    · intro y
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec e B A, hBA, one_mulVec]
      rw [← mulVec_smul]
      congr 1
      ext i
      by_cases h : i = j
      · subst i
        rw [mulVec_diagonal]
        simp only [e, Pi.single_eq_same, mul_one, Pi.smul_apply, smul_eq_mul]
        rfl
      · simp [mulVec_diagonal, e, h]
