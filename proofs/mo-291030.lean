import OMAStatements.S_mo_291030

open MvPolynomial OMA.S_mo_291030

private theorem eval_normForm {d n : ℕ} {p : ℕ} (hp : Even p)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) :
    eval x (normForm p A) = ∑ i : Fin n, |A x i| ^ p := by
  have hx : (∑ j : Fin d, x j • Pi.single j (1 : ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hAx : ∀ i, (∑ j : Fin d, A (Pi.single j 1) i * x j) = A x i := by
    intro i
    have h := congrArg (fun y : Fin d → ℝ => A y i) hx
    simpa [map_sum, Finset.sum_apply, mul_comm] using h
  simp [normForm, hAx, ← abs_pow, fun z : ℝ => abs_of_nonneg (hp.pow_nonneg z)]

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
    have hTx : B (T x) = (e (a x) : Fin n → ℝ) := by
      change (b (b.symm (e (a x))) : Fin n → ℝ) = _
      simp
    change _ = ∑ i : Fin n, |B (T x) i| ^ p
    rw [hTx]
    exact (he (a x)).symm
  · rintro ⟨T, hT⟩
    let e := (a.symm.trans T).trans b
    refine ⟨e, ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := a.surjective x
    have h := congrArg (eval y) hT
    rw [eval_normForm hp, eval_normForm hp] at h
    have he : (e (a y) : Fin n → ℝ) = B (T y) := by
      change B (T (a.symm (a y))) = _
      simp
    rw [he]
    exact h.symm
