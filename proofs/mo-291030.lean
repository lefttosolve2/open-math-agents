import OMAStatements.S_mo_291030

/-!
# Proof for MathOverflow 291030

Proves `OMA.S_mo_291030.main`: for injective linear maps `A, B : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)`
and a positive even integer `p`, the ranges `A.range` and `B.range` are linearly isometric with
respect to the `ℓᵖ` norm if and only if there exists `T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)` such that
`normForm p A = normForm p (B.comp T.toLinearMap)`.

Since `p` is even, `|r|^p = r^p`, so evaluating `normForm p A` at `x` yields `∑ i, |A x i|^p`.
Via the induced isomorphisms `LinearEquiv.ofInjective A hA` and `LinearEquiv.ofInjective B hB`,
linear isometries `A.range ≃ₗ[ℝ] B.range` correspond bijectively to automorphisms `T` preserving
the polynomial evaluation everywhere on `Fin d → ℝ`, which equals polynomial equality by
`MvPolynomial.funext`.
-/

namespace OMA.P_mo_291030

open MvPolynomial
open OMA.S_mo_291030

private lemma abs_pow_of_even {p : ℕ} (hp : Even p) (r : ℝ) : |r| ^ p = r ^ p := by
  rcases hp with ⟨k, rfl⟩
  rw [← two_mul, pow_mul, sq_abs, ← pow_mul]

private lemma linear_eval_basis {d n : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x : Fin d → ℝ) (i : Fin n) :
    A x i = ∑ j : Fin d, A (Pi.single j 1) i * x j := by
  have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, Finset.sum_apply, mul_comm]

private lemma eval_normForm {d n p : ℕ} (hp : Even p)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) :
    MvPolynomial.eval x (normForm p A) = ∑ i : Fin n, |A x i| ^ p := by
  simp only [normForm, map_sum, map_pow, eval_C, eval_X, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← linear_eval_basis A x i, abs_pow_of_even hp]

end OMA.P_mo_291030

/-- Proves `OMA.S_mo_291030.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp A B hA hB
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range A := LinearEquiv.ofInjective A hA
  let eB : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range B := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := eA.trans (e.trans eB.symm)
    refine ⟨T, MvPolynomial.funext fun x => ?_⟩
    rw [OMA.P_mo_291030.eval_normForm hp A x,
      OMA.P_mo_291030.eval_normForm hp (B.comp T.toLinearMap) x]
    have hBT : B (T x) = (e (eA x) : Fin n → ℝ) := by
      have h1 : (eB (T x) : Fin n → ℝ) = B (T x) := rfl
      rw [← h1]
      dsimp [T]
      rw [eB.apply_symm_apply]
    have heq := he (eA x)
    have heA_val : (eA x : Fin n → ℝ) = A x := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hBT, heq, heA_val]
  · rintro ⟨T, hT⟩
    let e : LinearMap.range A ≃ₗ[ℝ] LinearMap.range B := eA.symm.trans (T.trans eB)
    refine ⟨e, fun y => ?_⟩
    let u := eA.symm y
    have hy : (y : Fin n → ℝ) = A u := by
      have h1 : (eA u : Fin n → ℝ) = A u := rfl
      rw [← h1]
      dsimp [u]
      rw [eA.apply_symm_apply]
    have hey : (e y : Fin n → ℝ) = B (T u) := rfl
    have heval := congrArg (MvPolynomial.eval u) hT
    rw [OMA.P_mo_291030.eval_normForm hp A u,
      OMA.P_mo_291030.eval_normForm hp (B.comp T.toLinearMap) u] at heval
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hy, hey] using heval.symm
