import OMAStatements.S_mo_453712

-- Counterexample: v₀ = (1,0,0), v₁ = (1,2,0), v₂ = (1,0,2). All are primitive and the cone is
-- simplicial (det = 4), but every difference vⱼ - vᵢ is divisible by 2, while B vⱼ - B vᵢ = e₂ - e₁
-- has first entry -1, which is odd.

namespace OMA.P_mo_453712

open OMA.S_mo_453712

def v : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![1, 2, 0], ![1, 0, 2]]

theorem prim (i : Fin 3) : Primitive (v i) := by
  intro k u h
  have h0 := congrFun h 0
  have : k * u 0 = 1 := by
    fin_cases i <;> simp [v] at h0 <;> linarith
  exact Int.eq_one_or_neg_one_of_mul_eq_one this

theorem det_ne : (Matrix.of fun r c => v c r).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [v]

theorem even_diff (i j : Fin 3) (r : Fin 3) : (2 : ℤ) ∣ v j r - v i r := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> decide

end OMA.P_mo_453712

open OMA.P_mo_453712 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453712.main) := by
  intro h
  obtain ⟨B, -, i, j, -, hi, hj⟩ := h v det_ne prim
  have e : B.mulVec (v j - v i) = Pi.single 1 1 - Pi.single 0 1 := by
    rw [Matrix.mulVec_sub, hi, hj]
  have h0 := congrFun e 0
  have hdvd : (2 : ℤ) ∣ B.mulVec (v j - v i) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun r _ => Dvd.dvd.mul_left (by simpa using even_diff i j r) _
  rw [h0] at hdvd
  simp at hdvd
