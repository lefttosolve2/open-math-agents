import OMAStatements.S_mo_291030
import Mathlib

/-!
Since `p` is even, `|t| ^ p = t ^ p`, and evaluating `normForm p M` at `y` gives
`∑ i, (M y i) ^ p`. If `e` is an isometry of the ranges, `T = A⁻¹ ∘ e ∘ A` read through `B`
(`T = ofInjective A ≫ e ≫ (ofInjective B)⁻¹`) makes both polynomials agree everywhere, hence
equal (`MvPolynomial.funext`). Conversely, from `T`, take `e = (ofInjective A)⁻¹ ≫ T ≫
ofInjective B` and evaluate the polynomial identity at `A⁻¹ x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hpe A B hA hB
  have habs : ∀ t : ℝ, |t| ^ p = t ^ p := fun t => hpe.pow_abs t
  have hs : ∀ j : Fin d, (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
    intro j
    funext k
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have hcoord : ∀ (M : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (y : Fin d → ℝ) (i : Fin n),
      M y i = ∑ j, M (Pi.single j 1) i * y j := by
    intro M y i
    rw [LinearMap.pi_apply_eq_sum_univ M y, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, hs j]
  have hev : ∀ (M : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (y : Fin d → ℝ),
      MvPolynomial.eval y (OMA.S_mo_291030.normForm p M) = ∑ i, (M y i) ^ p := by
    intro M y
    simp only [OMA.S_mo_291030.normForm, map_sum, map_pow, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, hcoord M y]
  let eA := LinearEquiv.ofInjective A hA
  let eB := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    refine ⟨eA.trans (e.trans eB.symm), ?_⟩
    apply MvPolynomial.funext
    intro y
    rw [hev, hev]
    have key : ∀ i, (B.comp (eA.trans (e.trans eB.symm)).toLinearMap) y i
        = (e (eA y) : Fin n → ℝ) i :=
      fun i => congrFun (congrArg Subtype.val (eB.apply_symm_apply (e (eA y)))) i
    have h1 := he (eA y)
    simp only [habs] at h1
    exact h1.symm.trans (Finset.sum_congr rfl fun i _ => by rw [key i])
  · rintro ⟨T, hT⟩
    refine ⟨eA.symm.trans (T.trans eB), ?_⟩
    intro x
    have hx : (x : Fin n → ℝ) = A (eA.symm x) :=
      (congrArg Subtype.val (eA.apply_symm_apply x)).symm
    have h1 := congrArg (MvPolynomial.eval (eA.symm x)) hT
    rw [hev, hev] at h1
    simp only [habs]
    rw [hx]
    exact h1.symm
