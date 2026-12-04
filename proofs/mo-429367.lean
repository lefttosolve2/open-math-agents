import OMAStatements.S_mo_429367
import Mathlib

theorem OMA.det_hasDerivAt (n : ℕ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (s0 : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (D i j) s0) :
    HasDerivAt (fun s => (M s).det)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M s0 (σ j) j) • D (σ i) i) s0 := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), HasDerivAt (fun s => ∏ i, M s (σ i) i)
      (∑ i, (∏ j ∈ Finset.univ.erase i, M s0 (σ j) j) • D (σ i) i) s0 := by
    intro σ
    exact HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s => M s (σ i) i)
      (f' := fun i => D (σ i) i) (fun i _ => h (σ i) i)
  have h2 : HasDerivAt (fun s => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M s (σ i) i)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M s0 (σ j) j) • D (σ i) i) s0 :=
    HasDerivAt.fun_sum (fun σ _ => (h1 σ).const_mul _)
  have h3 : (fun s => (M s).det) = fun s => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M s (σ i) i := by
    funext s
    rw [Matrix.det_apply']
  rw [h3]
  exact h2

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t h
  have heval : ∀ u : ℝ, (((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C
      + (A t).map Polynomial.C).det).eval u = (A t + u • B).det := by
    intro u
    have h1 := RingHom.map_det (Polynomial.evalRingHom u)
      ((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C + (A t).map Polynomial.C)
    rw [Polynomial.coe_evalRingHom] at h1
    rw [h1]
    congr 1
    ext i j
    simp [add_comm]
    ring
  refine ⟨((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C
      + (A t).map Polynomial.C).det, heval, ?_, ?_, ?_⟩
  · exact Polynomial.coeff_det_X_add_C_zero B (A t)
  · have hP := Polynomial.hasDerivAt (((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C
      + (A t).map Polynomial.C).det) (0 : ℝ)
    have hc : ∀ Q : Polynomial ℝ, Q.derivative.eval 0 = Q.coeff 1 := by
      intro Q
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    have hA := OMA.det_hasDerivAt n A B t h
    have hL := OMA.det_hasDerivAt n (fun u => A t + u • B) B 0 (by
      intro i j
      have := ((hasDerivAt_id (0:ℝ)).mul_const (B i j)).const_add (A t i j)
      simpa using this)
    rw [funext heval, hc] at hP
    have h5 := hP.unique hL
    rw [hA.deriv, h5]
    simp
  · have h6 := Polynomial.coeff_det_X_add_C_card B (A t)
    rw [Fintype.card_fin] at h6
    exact h6
