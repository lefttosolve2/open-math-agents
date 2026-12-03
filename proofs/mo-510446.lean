import OMAStatements.S_mo_510446
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have hUU : U * U.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let u : Fin 2 → ℂ := fun i => U (Fin.castSucc i) 2
  -- Show (trunc U * (trunc U)ᴴ) i j = (if i = j then 1 else 0) - u i * star (u j)
  have hSS : ∀ i j : Fin 2,
      (OMA.S_mo_510446.trunc U * (OMA.S_mo_510446.trunc U).conjTranspose) i j + u i * star (u j) =
        if i = j then 1 else 0 := by
    intro i j
    have h1 := congrFun (congrFun hUU (Fin.castSucc i)) (Fin.castSucc j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, OMA.S_mo_510446.trunc, u] at h1 ⊢
    have hcast : (Fin.castSucc i = Fin.castSucc j) ↔ (i = j) := Fin.castSucc_inj
    simp only [hcast] at h1
    simpa [Fin.castSucc_zero, Fin.castSucc_one, add_assoc] using h1
  -- Pick nonzero v : Fin 2 → ℂ orthogonal to u (i.e. star (u 0) * v 0 + star (u 1) * v 1 = 0)
  by_cases hu0 : u 0 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0; have := congrFun h0 0; simp at this
    · ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      have h := hSS i 0
      rw [hu0, star_zero, mul_zero, add_zero] at h
      rw [h]
      fin_cases i <;> simp
  · let v : Fin 2 → ℂ := ![-(star (u 1)), star (u 0)]
    refine ⟨v, ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 1
      simp [v] at h1
      exact hu0 h1
    · ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h0 := hSS i 0
      have h1 := hSS i 1
      have hm0 : (OMA.S_mo_510446.trunc U * (OMA.S_mo_510446.trunc U).conjTranspose) i 0 =
          (if i = 0 then 1 else 0) - u i * star (u 0) := eq_sub_of_add_eq h0
      have hm1 : (OMA.S_mo_510446.trunc U * (OMA.S_mo_510446.trunc U).conjTranspose) i 1 =
          (if i = 1 then 1 else 0) - u i * star (u 1) := eq_sub_of_add_eq h1
      rw [hm0, hm1]
      fin_cases i <;> simp [v] <;> ring
