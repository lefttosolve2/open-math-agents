import OMAStatements.S_mo_291030
import Mathlib

namespace OMA.X_mo_291030

open OMA.S_mo_291030 MvPolynomial

lemma form_evaluation {d n p : ℕ} (hp : Even p)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) :
    eval x (normForm p A) = ∑ i : Fin n, |A x i| ^ p := by
  classical
  simp only [normForm, map_sum, map_pow, map_mul, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  have h : ∑ j : Fin d, A (Pi.single j 1) i * x j = A x i := by
    calc
      _ = ∑ j : Fin d, A (Pi.single j (x j)) i := by
        apply Finset.sum_congr rfl
        intro j _
        have he : Pi.single j (x j) = x j • Pi.single j (1 : ℝ) := by
          ext k
          by_cases hkj : k = j
          · subst k; simp
          · simp [Pi.single_eq_of_ne hkj]
        rw [he, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      _ = A (∑ j : Fin d, Pi.single j (x j)) i := by rw [map_sum, Finset.sum_apply]
      _ = A x i := by rw [Finset.univ_sum_single]
  rw [h, ← abs_pow, abs_of_nonneg (hp.pow_nonneg _)]

end OMA.X_mo_291030

open OMA.X_mo_291030 OMA.S_mo_291030 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp A B hA hB
  let eA := LinearEquiv.ofInjective A hA
  let eB := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    let T := eA.trans (e.trans eB.symm)
    refine ⟨T, MvPolynomial.funext fun x => ?_⟩
    rw [form_evaluation hp, form_evaluation hp]
    have h₁ : ((e (eA x) : B.range) : Fin n → ℝ) = (B.comp T.toLinearMap) x := by
      change (↑(e (eA x)) : Fin n → ℝ) = ↑(eB (eB.symm (e (eA x))))
      rw [eB.apply_symm_apply]
    have h₂ : (eA x : Fin n → ℝ) = A x := rfl
    simpa only [h₁, h₂] using (he (eA x)).symm
  · rintro ⟨T, hT⟩
    let e := eA.symm.trans (T.trans eB)
    refine ⟨e, fun x => ?_⟩
    have h := congrArg (eval (eA.symm x)) hT
    rw [form_evaluation hp, form_evaluation hp] at h
    have h₁ : A (eA.symm x) = (x : Fin n → ℝ) := congrArg Subtype.val (eA.apply_symm_apply x)
    have h₂ : (B.comp T.toLinearMap) (eA.symm x) = (e x : Fin n → ℝ) := rfl
    simpa only [h₁, h₂] using h.symm
