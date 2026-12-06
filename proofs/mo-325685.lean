import OMAStatements.S_mo_325685

open OMA.S_mo_325685

theorem OMA.solution : type_of% @OMA.S_mo_325685.main := by
  constructor
  · intro n hn
    refine ⟨1, 1, 1, isUnit_one, isUnit_one, ?_⟩
    rintro ⟨x, hx⟩
    let i : Fin n := ⟨0, hn⟩
    have h := by
      simpa [quadraticResidual] using congrFun hx i
    nlinarith [sq_nonneg (x i + 1/2)]
  · intro n A b d hA
    have hfactor (x : Fin n → ℝ) :
        quadraticResidual A (A * Matrix.diagonal b) (A.mulVec d) x =
          A.mulVec (fun i => x i ^ 2 + b i * x i + d i) := by
      simp only [quadraticResidual, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
      congr 1
      funext i
      simp [Matrix.mulVec_diagonal]
    constructor
    · rintro ⟨x, hx⟩ i
      rw [hfactor, ← Matrix.mulVec_zero A] at hx
      have h : x i ^ 2 + b i * x i + d i = 0 := congrFun (Matrix.mulVec_injective_of_isUnit hA hx) i
      nlinarith [sq_nonneg (2 * x i + b i)]
    · intro hd
      let x (i : Fin n) := (-b i + Real.sqrt (b i ^ 2 - 4 * d i)) / 2
      refine ⟨x, ?_⟩
      rw [hfactor, ← Matrix.mulVec_zero A]
      congr 1
      ext i
      change x i ^ 2 + b i * x i + d i = 0
      dsimp [x]
      nlinarith [Real.sq_sqrt (hd i)]

