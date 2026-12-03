import OMAStatements.S_mo_291030

open MvPolynomial

namespace OMA.P_mo_291030

open OMA.S_mo_291030

private lemma eval_normForm {d n p : ℕ} (hp_even : Even p)
    (C : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin d → ℝ) :
    MvPolynomial.eval v (normForm p C) = ∑ i : Fin n, |C v i| ^ p := by
  unfold normForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_sum]
  have hv : C v i = ∑ j : Fin d, C (Pi.single j 1) i * v j := by
    have hdecomp : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hsum : (∑ j : Fin d, MvPolynomial.eval v (MvPolynomial.C (C (Pi.single j 1) i) * X j)) =
      C v i := by
    simp only [map_mul, eval_C, eval_X, hv]
  rw [hsum]
  exact (hp_even.pow_abs (C v i)).symm

theorem solution :
    ∀ (d n p : ℕ), 0 < p → Even p →
      ∀ (A B : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
        Function.Injective A → Function.Injective B →
        ((∃ e : A.range ≃ₗ[ℝ] B.range, ∀ x : A.range,
          ∑ i : Fin n, |(e x : Fin n → ℝ) i| ^ p =
            ∑ i : Fin n, |(x : Fin n → ℝ) i| ^ p) ↔
        ∃ T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ),
          normForm p A = normForm p (B.comp T.toLinearMap)) := by
  intro d n p _hp_pos hp_even A B hA_inj hB_inj
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] A.range := LinearEquiv.ofInjective A hA_inj
  let eB : (Fin d → ℝ) ≃ₗ[ℝ] B.range := LinearEquiv.ofInjective B hB_inj
  constructor
  · rintro ⟨e, he⟩
    let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (eA.trans e).trans eB.symm
    refine ⟨T, ?_⟩
    apply MvPolynomial.funext
    intro v
    rw [eval_normForm hp_even A v, eval_normForm hp_even (B.comp T.toLinearMap) v]
    have hBT : (B.comp T.toLinearMap) v = (e (eA v) : Fin n → ℝ) := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, T, LinearEquiv.trans_apply]
      have h1 : B (eB.symm (e (eA v))) = (eB (eB.symm (e (eA v))) : Fin n → ℝ) := rfl
      rw [h1, eB.apply_symm_apply]
    have hA_eq : A v = (eA v : Fin n → ℝ) := rfl
    rw [hBT, hA_eq]
    exact (he (eA v)).symm
  · rintro ⟨T, hT⟩
    let e : A.range ≃ₗ[ℝ] B.range := (eA.symm.trans T).trans eB
    refine ⟨e, ?_⟩
    intro x
    let v : Fin d → ℝ := eA.symm x
    have hx : (x : Fin n → ℝ) = A v := by
      have h1 : eA v = x := eA.apply_symm_apply x
      rw [← h1]; rfl
    have hex : (e x : Fin n → ℝ) = B (T v) := by
      simp only [e, LinearEquiv.trans_apply, v]
      rfl
    rw [hx, hex]
    have heval := congrArg (MvPolynomial.eval v) hT
    rw [eval_normForm hp_even A v, eval_normForm hp_even (B.comp T.toLinearMap) v] at heval
    exact heval.symm

end OMA.P_mo_291030

theorem OMA.solution : type_of% @OMA.S_mo_291030.main :=
  OMA.P_mo_291030.solution
