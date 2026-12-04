import OMAStatements.S_mo_291030

open scoped BigOperators

private theorem eval_normForm {d n p : ℕ} (hp : Even p)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) :
    MvPolynomial.eval x (OMA.S_mo_291030.normForm p A) =
      ∑ i : Fin n, |A x i| ^ p := by
  classical
  have hx : (∑ j : Fin d, x j • Pi.single j (1 : ℝ)) = x := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hA (i : Fin n) : (∑ j : Fin d, A (Pi.single j 1) i * x j) = A x i := by
    have h := congrArg (fun y : Fin d → ℝ => A y i) hx
    simpa [map_sum, Finset.sum_apply, mul_comm] using h
  have hpow (i : Fin n) : |A x i| ^ p = (A x i) ^ p := by
    rw [← abs_pow, abs_of_nonneg (hp.pow_nonneg (A x i))]
  simp [OMA.S_mo_291030.normForm, hA, hpow]

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp A B hA hB
  let a := LinearEquiv.ofInjective A hA
  let b := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    let T := (a.trans e).trans b.symm
    refine ⟨T, MvPolynomial.funext ?_⟩
    intro x
    rw [eval_normForm hp, eval_normForm hp]
    have h := he (a x)
    have hTx : b (T x) = e (a x) := b.apply_symm_apply _
    have hBx : B (T x) = (e (a x) : Fin n → ℝ) :=
      congrArg Subtype.val hTx
    change (∑ i : Fin n, |A x i| ^ p) = ∑ i : Fin n, |B (T x) i| ^ p
    rw [hBx]
    exact h.symm
  · rintro ⟨T, hT⟩
    let e := (a.symm.trans T).trans b
    refine ⟨e, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := a.surjective y
    have h := congrArg (MvPolynomial.eval x) hT
    rw [eval_normForm hp, eval_normForm hp] at h
    change (∑ i : Fin n, |B (T (a.symm (a x))) i| ^ p) =
      ∑ i : Fin n, |A x i| ^ p
    rw [a.symm_apply_apply]
    exact h.symm
