import OMAStatements.S_mo_429367

-- Credit: @Oceanswave

/-!
# Polynomial Jacobi formula along the affine tangent matrix curve (MO 429367)

Given `A : ℝ → Mat n` differentiable at `t` with entrywise derivative `B`, the polynomial
`P(X) = det(C(A t) + X * C(B))` satisfies:
- `P.eval u = (A t + u • B).det` by functoriality of `det` under `Polynomial.evalRingHom u`,
- `P.coeff 0 = (A t).det` by evaluation at `u = 0`,
- `P.coeff 1 = deriv (fun s => (A s).det) t` by differentiating the Leibniz expansion of both
  `(A s).det` at `t` and `(A t + u • B).det` at `0`,
- `P.coeff n = B.det` by extracting the degree-`n` coefficient of each Leibniz product term.
-/

namespace OMA.P_mo_429367

noncomputable def detPoly {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) : Polynomial ℝ :=
  (Matrix.of fun i j => Polynomial.C (M i j) + Polynomial.X * Polynomial.C (B i j)).det

lemma eval_detPoly {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    (detPoly M B).eval u = (M + u • B).det := by
  unfold detPoly
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

lemma coeff_zero_detPoly {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) :
    (detPoly M B).coeff 0 = M.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_detPoly, zero_smul, add_zero]

lemma prod_linear_coeff {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) :
    (∀ k, s.card < k →
      (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff k = 0) ∧
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff s.card =
      ∏ i ∈ s, b i := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun k hk => ?_, ?_⟩
    · simp only [Finset.prod_empty, Finset.card_empty] at hk ⊢
      rw [Polynomial.coeff_one, if_neg hk.ne']
    · simp
  | @insert i s hi ih =>
    set Q : Polynomial ℝ := ∏ j ∈ s, (Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j))
    have hmul : ∏ j ∈ insert i s, (Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j)) =
        Polynomial.C (a i) * Q + Polynomial.X * (Polynomial.C (b i) * Q) := by
      rw [Finset.prod_insert hi]
      ring
    have hcard : (insert i s).card = s.card + 1 := Finset.card_insert_of_notMem hi
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hcard] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, ih.1 (m + 1) (by omega), ih.1 m (by omega)]
      ring
    · rw [hcard, hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, ih.1 (s.card + 1) (Nat.lt_succ_self _), ih.2,
        Finset.prod_insert hi]
      ring

lemma coeff_top_detPoly {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) :
    (detPoly M B).coeff n = B.det := by
  unfold detPoly
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Polynomial.coeff_smul]
  congr 1
  have h := (prod_linear_coeff (Finset.univ : Finset (Fin n)) (fun i => M (σ i) i)
    (fun i => B (σ i) i)).2
  rw [Finset.card_univ, Fintype.card_fin] at h
  simpa only [Matrix.of_apply] using h

lemma hasDerivAt_det {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) :
    HasDerivAt (fun s => (A s).det)
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * B (σ i) i) t := by
  have hdet : (fun s => (A s).det) = fun s =>
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A s (σ i) i := by
    funext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hA (σ i) i)
  simpa only [smul_eq_mul] using HasDerivAt.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ) hprod

end OMA.P_mo_429367

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hA
  refine ⟨OMA.P_mo_429367.detPoly (A t) B,
    OMA.P_mo_429367.eval_detPoly (A t) B,
    OMA.P_mo_429367.coeff_zero_detPoly (A t) B,
    ?_,
    OMA.P_mo_429367.coeff_top_detPoly (A t) B⟩
  have hderiv_A := OMA.P_mo_429367.hasDerivAt_det A B t hA
  have hlin : ∀ i j, HasDerivAt (fun u : ℝ => (A t + u • B) i j) (B i j) 0 := fun i j => by
    have h1 : HasDerivAt (fun u : ℝ => A t i j + u * B i j) (1 * B i j) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const (B i j)).const_add (A t i j)
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using h1
  have hderiv_line : HasDerivAt (fun u : ℝ => (A t + u • B).det)
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * B (σ i) i) 0 := by
    simpa only [zero_smul, add_zero] using
      OMA.P_mo_429367.hasDerivAt_det (fun u : ℝ => A t + u • B) B 0 hlin
  have hfun_eq : (fun u : ℝ => (OMA.P_mo_429367.detPoly (A t) B).eval u) =
      fun u : ℝ => (A t + u • B).det :=
    funext (OMA.P_mo_429367.eval_detPoly (A t) B)
  have hderiv_P : HasDerivAt (fun u : ℝ => (A t + u • B).det)
      ((OMA.P_mo_429367.detPoly (A t) B).derivative.eval 0) 0 := by
    rw [← hfun_eq]
    exact (OMA.P_mo_429367.detPoly (A t) B).hasDerivAt 0
  have hcoeff1 : (OMA.P_mo_429367.detPoly (A t) B).coeff 1 =
      (OMA.P_mo_429367.detPoly (A t) B).derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hcoeff1, hderiv_P.unique hderiv_line, hderiv_A.deriv]
