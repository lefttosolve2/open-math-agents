import OMAStatements.S_mo_295243
import Mathlib

/-! A sends the all-ones vector 𝟙 to k·𝟙, so det A · 𝟙 = adj(A) A 𝟙 = k · adj(A) 𝟙; read off one coordinate. -/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have hdiv : (k : ℤ) ∣ A.det := by
    have hv : A *ᵥ (fun _ => (1 : ℤ)) = fun _ => (k : ℤ) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact hrow i
    have key : A.det • (fun _ : Fin n => (1 : ℤ)) = A.adjugate *ᵥ (fun _ => (k : ℤ)) := by
      rw [← hv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hk : (fun _ : Fin n => (k : ℤ)) = (k : ℤ) • (fun _ : Fin n => (1 : ℤ)) := by
      funext i
      simp
    rw [hk, Matrix.mulVec_smul] at key
    have h0 := congrFun key ⟨0, hn⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h0
    exact ⟨_, h0⟩
  refine ⟨hdiv, fun hne => ?_⟩
  exact Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdiv)
