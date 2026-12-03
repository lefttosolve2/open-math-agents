import OMAStatements.S_mo_471538

open OMA.S_mo_471538 Matrix Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_471538.main := by
  classical
  intro n σ x y W η hσ z i
  let a (r : Fin n) (k : Fin 2) := ∑ l, W k l*x r l
  have hg (j : Fin 2) : lossGradient σ x y W i j =
      ∑ r, 2*(network σ W (x r) i-y r i)*deriv σ (a r i)*x r j := by
    unfold lossGradient
    have hterm (r : Fin n) (k : Fin 2) :
      HasDerivAt (fun t : ℝ => (network σ (W+t • Matrix.single i j 1) (x r) k-y r k)^2)
        (2*(network σ W (x r) k-y r k)*deriv σ (a r k)*
          (if k=i then x r j else 0)) 0 := by
      let d := if k=i then x r j else 0
      have he (t : ℝ) : ∑ l, (W+t • Matrix.single i j (1:ℝ) : Matrix (Fin 2) (Fin 2) ℝ) k l*x r l = a r k+t*d := by
        simp only [Matrix.add_apply,Matrix.smul_apply,add_mul,sum_add_distrib,a,smul_eq_mul]
        congr 1
        simp_rw [mul_assoc]
        rw [← mul_sum]
        by_cases h : k=i
        · subst k
          simp [d,Matrix.single_apply,ite_mul,Finset.sum_ite_eq,eq_comm]
        · simp [d,h,Matrix.single_apply,Ne.symm h]
      have ha : HasDerivAt (fun t : ℝ => a r k+t*d) d 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const d).const_add (a r k)
      have hσ' : HasDerivAt σ (deriv σ (a r k)) (a r k+0*d) := by simpa [a] using (hσ r k).hasDerivAt
      have hs := hσ'.comp (0:ℝ) ha
      try simp only [zero_mul,add_zero] at hs
      have hh := (hs.sub_const (y r k)).pow 2
      have hfun : (fun t : ℝ => (network σ (W+t • Matrix.single i j 1) (x r) k-y r k)^2) =
          ((fun t : ℝ => (σ ∘ fun s => a r k+s*d) t-y r k)^2) := by
        funext t
        change (σ (∑ l, (W+t • Matrix.single i j (1:ℝ) : Matrix (Fin 2) (Fin 2) ℝ) k l*x r l)-y r k)^2 =
          (σ (a r k+t*d)-y r k)^2
        rw [he]
      rw [hfun]
      simpa [network,a,d,Function.comp_def,mul_assoc] using hh
    have hh := HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun r _ =>
      HasDerivAt.fun_sum (u := (univ : Finset (Fin 2))) fun k _ => hterm r k
    change deriv (fun t : ℝ => ∑ r, ∑ k, (network σ (W+t • Matrix.single i j 1) (x r) k-y r k)^2) 0 = _
    rw [hh.deriv]
    apply sum_congr rfl
    intro r _
    simp [mul_ite,Finset.sum_ite_eq']
  unfold network
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hg]
  rfl
