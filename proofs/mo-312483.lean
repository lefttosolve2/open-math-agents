import OMAStatements.S_mo_312483

open OMA.S_mo_312483 Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by
  classical
  intro d A B hAB hBA
  have hcast (y : Fin d → ℤ) (i : Fin d) :
      (((y ᵥ* A) i : ℤ) : ℝ) = ((fun j => (y j : ℝ)) ᵥ* realMatrix A) i :=
    RingHom.map_vecMul (Int.castRingHom ℝ) A y i
  have hdual (y : Fin d → ℤ) : dualLattice A y ↔ ∀ j, 0 ≤ (y ᵥ* A) j := by
    constructor
    · intro h j
      let w : Fin d → ℝ := Pi.single j 1
      have hw (i : Fin d) : 0 ≤ w i := by by_cases e : i = j <;> simp [w,e]
      have hh := h w hw
      rw [dotProduct_mulVec] at hh
      have hk : 0 ≤ ((fun j => (y j : ℝ)) ᵥ* realMatrix A) j := by
        simpa [w,dotProduct_comm _ w] using hh
      rw [← hcast] at hk
      exact_mod_cast hk
    · intro h w hw
      rw [dotProduct_mulVec]
      exact sum_nonneg fun i _ => mul_nonneg (by rw [← hcast]; exact_mod_cast h i) (hw i)
  have hrow (j : Fin d) : (B j) ᵥ* A = (1 : Matrix (Fin d) (Fin d) ℤ) j := by
    funext i
    exact congrFun (congrFun hBA j) i
  refine ⟨B,A *ᵥ (fun _ => 1),?_,?_⟩
  · intro j
    constructor
    · rw [hdual,hrow]
      intro i
      rw [Matrix.one_apply]
      split <;> norm_num
    · rw [dotProduct_comm,dotProduct_mulVec,hrow]
      simp [dotProduct,Matrix.one_apply]
  · intro y
    rw [hdual]
    constructor
    · intro h
      let c (j : Fin d) := ((y ᵥ* A) j).toNat
      have hc (j : Fin d) : (c j : ℤ) = (y ᵥ* A) j := Int.toNat_of_nonneg (h j)
      refine ⟨c,?_⟩
      have e : (y ᵥ* A) ᵥ* B = y := by rw [vecMul_vecMul,hAB,vecMul_one]
      funext i
      rw [← congrFun e i]
      simp [vecMul,dotProduct,Finset.sum_apply,hc,Pi.smul_apply]
    · rintro ⟨c,rfl⟩ i
      have e : (∑ j, (c j : ℤ) • B j) = (fun j => (c j : ℤ)) ᵥ* B := by
        funext j
        simp [vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply]
      rw [e,vecMul_vecMul,hBA,vecMul_one]
      exact Int.natCast_nonneg _
