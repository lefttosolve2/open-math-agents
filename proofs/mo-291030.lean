import OMAStatements.S_mo_291030

-- Credit: @Oceanswave

/-!
For even `p`, `MvPolynomial.eval v (normForm p M) = ∑ i, |M v i| ^ p` for every linear map `M`
and vector `v`. Since `ℝ` is infinite, two multivariate polynomials coincide iff they agree on
all evaluations (`MvPolynomial.funext`). Conjugating between `A.range` and `B.range` via
`LinearEquiv.ofInjective` yields the equivalence between linear `ℓ^p`-isometries and invertible
coordinate changes preserving `normForm p`.
-/

private lemma eval_normForm {d n p : ℕ} (hp : Even p)
    (M : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin d → ℝ) :
    MvPolynomial.eval v (OMA.S_mo_291030.normForm p M) = ∑ i : Fin n, |M v i| ^ p := by
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hjk
      rw [Pi.smul_apply, Pi.single_eq_of_ne' hjk, smul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hMv : ∀ i : Fin n, M v i = ∑ j : Fin d, M (Pi.single j 1) i * v j := by
    intro i
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [OMA.S_mo_291030.normForm, map_sum, map_pow, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hMv i, hp.pow_abs]

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp A B hA hB
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] A.range := LinearEquiv.ofInjective A hA
  let eB : (Fin d → ℝ) ≃ₗ[ℝ] B.range := LinearEquiv.ofInjective B hB
  have heA : ∀ w : Fin d → ℝ, (eA w : Fin n → ℝ) = A w :=
    LinearEquiv.ofInjective_apply (h := hA)
  have heB : ∀ w : Fin d → ℝ, (eB w : Fin n → ℝ) = B w :=
    LinearEquiv.ofInjective_apply (h := hB)
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(eA.trans e).trans eB.symm, MvPolynomial.funext fun v => ?_⟩
    rw [eval_normForm hp A v, eval_normForm hp (B.comp ((eA.trans e).trans eB.symm).toLinearMap) v]
    have hcomp : (B.comp ((eA.trans e).trans eB.symm).toLinearMap) v =
        ((e (eA v) : B.range) : Fin n → ℝ) := by
      change B (eB.symm (e (eA v))) = ((e (eA v) : B.range) : Fin n → ℝ)
      rw [← heB, eB.apply_symm_apply]
    rw [hcomp, he (eA v), heA]
  · rintro ⟨T, hT⟩
    refine ⟨(eA.symm.trans T).trans eB, fun x => ?_⟩
    have hEq := congrArg (MvPolynomial.eval (eA.symm x)) hT
    rw [eval_normForm hp A (eA.symm x), eval_normForm hp (B.comp T.toLinearMap) (eA.symm x)] at hEq
    have hxA : A (eA.symm x) = (x : Fin n → ℝ) := by
      rw [← heA, eA.apply_symm_apply]
    have hxB : (B.comp T.toLinearMap) (eA.symm x) =
        ((((eA.symm.trans T).trans eB) x : B.range) : Fin n → ℝ) := by
      change B (T (eA.symm x)) = (eB (T (eA.symm x)) : Fin n → ℝ)
      rw [heB]
    rw [hxA, hxB] at hEq
    exact hEq.symm
