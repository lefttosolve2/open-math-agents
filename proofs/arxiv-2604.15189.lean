import OMAStatements.S_arxiv_2604_15189

open Finset MvPolynomial OMA.S_arxiv_2604_15189

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189.main := by
  classical
  intro n Q δ τ hQ hδ hτ hdeg hcoeff
  let D := Q.totalDegree
  let tag (m : ↥Q.support) (i : Fin n) : Fin (D+1) :=
    ⟨m.val i,Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i m.property).trans
      (MvPolynomial.degreeOf_le_totalDegree Q i))⟩
  have htag : Function.Injective tag := by
    intro m m' hh
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hh i)
  have hcard : Q.support.card ≤ (D+1)^n := by
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
      Fintype.card_le_of_injective tag htag
  have hδsq : (D:ℝ)+1 ≤ δ^2 := by
    change (D:ℝ) ≤ δ at hdeg
    nlinarith [sq_nonneg (δ-2)]
  have hc : (Q.support.card : ℝ) ≤ (δ^2)^n := by
    calc
      _ ≤ ((D:ℝ)+1)^n := by exact_mod_cast hcard
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hδsq _
  let κ (m : Fin n →₀ ℕ) := Nat.multinomial univ
    (Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i))
  have hterm (m : Fin n →₀ ℕ) (hm : m ∈ Q.support) :
      ((Q.coeff m : ℤ) : ℝ)^2 / (κ m:ℝ) ≤ (Real.exp τ)^2 := by
    have hs := (sq_le_sq₀ (abs_nonneg _) (Real.exp_nonneg τ)).mpr (hcoeff m hm)
    rw [sq_abs] at hs
    by_cases hm0 : κ m = 0
    · simp only [hm0,Nat.cast_zero,div_zero]
      positivity
    · refine (div_le_self (sq_nonneg _) ?_).trans hs
      exact_mod_cast Nat.pos_of_ne_zero hm0
  have hnorm : projectiveNormSq Q ≤ (Real.exp (τ+(n:ℝ)*Real.log δ))^2 := by
    calc
      _ ≤ ∑ _ ∈ Q.support, (Real.exp τ)^2 := sum_le_sum hterm
      _ = (Q.support.card:ℝ)*(Real.exp τ)^2 := by simp [sum_const,nsmul_eq_mul]
      _ ≤ (δ^2)^n * (Real.exp τ)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by
        rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by linarith : 0 < δ),mul_pow]
        have he : (δ^2)^n = (δ^n)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 n]
        rw [he,mul_comm]
  have hsqrt : Real.sqrt (projectiveNormSq Q) ≤ Real.exp (τ+(n:ℝ)*Real.log δ) :=
    Real.sqrt_le_iff.mpr ⟨Real.exp_nonneg _,hnorm⟩
  by_cases h : 0 < Real.sqrt (projectiveNormSq Q)
  · exact (Real.log_le_iff_le_exp h).mpr hsqrt
  · have hzero := le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
    rw [hzero,Real.log_zero]
    exact add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)))
