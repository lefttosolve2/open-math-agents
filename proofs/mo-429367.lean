import OMAStatements.S_mo_429367

open Polynomial Matrix

namespace OMA_mo_429367

private lemma hasDerivAt_det {n : ℕ} {F : ℝ → OMA.S_mo_429367.Mat n} {G : OMA.S_mo_429367.Mat n}
    {s₀ : ℝ} (hF : ∀ i j, HasDerivAt (fun s => F s i j) (G i j) s₀) :
    HasDerivAt (fun s => (F s).det)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, F s₀ (σ j) j) * G (σ i) i) s₀ := by
  have hdet_eq : (fun s => (F s).det) =
      fun s => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, F s (σ i) i := by
    ext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have hp := (HasDerivAt.finset_prod (u := Finset.univ) (f := fun i s => F s (σ i) i)
    fun i _ => hF (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  simpa [Finset.prod_apply, smul_eq_mul] using hp

private lemma coeff_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) :
    (∏ i ∈ s, (C (a i) + X * C (b i))).coeff s.card = ∏ i ∈ s, b i ∧
    ∀ k > s.card, (∏ i ∈ s, (C (a i) + X * C (b i))).coeff k = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, coeff_one_zero, true_and]
    intro k hk
    rw [coeff_one, if_neg (by omega)]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    set Q := ∏ i ∈ s, (C (a i) + X * C (b i))
    have hmul : ∀ m : ℕ, ((C (a x) + X * C (b x)) * Q).coeff m =
        a x * Q.coeff m + (if m = 0 then 0 else b x * Q.coeff (m - 1)) := by
      intro m
      have heq : (C (a x) + X * C (b x)) * Q = C (a x) * Q + C (b x) * (Q * X) := by ring
      rw [heq, coeff_add, coeff_C_mul, coeff_C_mul]
      cases m with
      | zero => simp
      | succ m => simp [coeff_mul_X]
    constructor
    · rw [hmul (s.card + 1)]
      have h0 : Q.coeff (s.card + 1) = 0 := ih.2 (s.card + 1) (by omega)
      simp [h0, ih.1]
    · intro k hk
      rw [hmul k]
      have h1 : Q.coeff k = 0 := ih.2 k (by omega)
      have h2 : Q.coeff (k - 1) = 0 := ih.2 (k - 1) (by omega)
      simp [h1, h2]

end OMA_mo_429367

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hA
  let M : Matrix (Fin n) (Fin n) ℝ[X] :=
    Matrix.of fun i j => C (A t i j) + X * C (B i j)
  let P : ℝ[X] := M.det
  have heval : ∀ u : ℝ, P.eval u = (A t + u • B).det := by
    intro u
    have hmap := RingHom.map_det (Polynomial.evalRingHom u) M
    change (Polynomial.evalRingHom u) M.det = (A t + u • B).det
    rw [hmap]
    congr 1
    ext i j
    simp [M]
    ring
  have hcoeff0 : P.coeff 0 = (A t).det := by
    rw [Polynomial.coeff_zero_eq_eval_zero, heval 0, zero_smul, add_zero]
  have hcoeff1 : P.coeff 1 = deriv (fun s => (A s).det) t := by
    have hdA := OMA_mo_429367.hasDerivAt_det hA
    have hline : ∀ i j, HasDerivAt (fun u : ℝ => (A t + u • B) i j) (B i j) 0 := by
      intro i j
      have hfn : (fun u : ℝ => (A t + u • B) i j) = fun u : ℝ => A t i j + u * B i j := by
        ext u; simp
      rw [hfn]
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A t i j)
      simpa [one_mul] using h
    have hdL := OMA_mo_429367.hasDerivAt_det hline
    have h0 : ∀ i j, (A t + (0 : ℝ) • B) i j = A t i j := fun i j => by simp
    simp_rw [h0] at hdL
    have hdP : HasDerivAt (fun u : ℝ => (A t + u • B).det) (P.derivative.eval 0) 0 := by
      have h := P.hasDerivAt 0
      simpa [heval] using h
    have heq : P.derivative.eval 0 = _ := hdP.unique hdL
    rw [hdA.deriv, ← heq, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  have hcoeffn : P.coeff n = B.det := by
    dsimp [P]
    rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    have hcoe : (((Equiv.Perm.sign σ : ℤ) : ℝ[X])) = C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [map_intCast]
    rw [hcoe, Polynomial.coeff_C_mul]
    congr 1
    have h := (OMA_mo_429367.coeff_prod_linear (Finset.univ : Finset (Fin n))
      (fun i => A t (σ i) i) (fun i => B (σ i) i)).1
    simpa [M] using h
  exact ⟨P, heval, hcoeff0, hcoeff1, hcoeffn⟩
