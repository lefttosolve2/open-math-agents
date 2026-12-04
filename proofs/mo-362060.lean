import OMAStatements.S_mo_362060

namespace OMA.X_mo_362060
open Polynomial OMA.S_mo_362060

theorem factors_monic (m : ℕ) (v : Fin m → ℂ) : (factors m v).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem factors_natDegree (m : ℕ) (v : Fin m → ℂ) : (factors m v).natDegree = m := by
  rw [factors, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem crit_coeff (n m : ℕ) (v : Fin m → ℂ) (hm : 0 < m) (hmn : m < n) :
    (criticalPart n m v).coeff m = n := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h1 : (factors (j+1) v).coeff (j+1) = 1 := by
    have := (factors_monic (j+1) v).leadingCoeff
    rwa [leadingCoeff, factors_natDegree] at this
  rw [criticalPart, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative, h1]
  push_cast [Nat.cast_sub hmn.le]
  ring

theorem crit_natDegree (n m : ℕ) (v : Fin m → ℂ) (hm : 0 < m) (hmn : m < n) :
    (criticalPart n m v).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [criticalPart]
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans (factors_natDegree m v).le
    · refine (natDegree_mul_le).trans ?_
      have := natDegree_derivative_le (factors m v)
      rw [factors_natDegree] at this
      have h2 : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
      omega
  · rw [crit_coeff n m v hm hmn]
    exact_mod_cast (by omega : n ≠ 0)

theorem crit_ne_zero (n m : ℕ) (v : Fin m → ℂ) (hm : 0 < m) (hmn : m < n) :
    criticalPart n m v ≠ 0 := by
  intro h
  have := crit_coeff n m v hm hmn
  rw [h, coeff_zero] at this
  exact (by exact_mod_cast (by omega : n ≠ 0) : (n : ℂ) ≠ 0) this.symm

theorem deriv_eval (n m : ℕ) (v : Fin m → ℂ) (z w : ℂ) (k : ℕ) (hk : n - m = k + 1) :
    (shiftedPoly n m v z).derivative.eval w = w ^ k * (criticalPart n m v).eval w := by
  simp only [shiftedPoly, basePoly, criticalPart, derivative_sub, derivative_C, sub_zero,
    derivative_mul, derivative_X_pow, eval_add, eval_mul, eval_C, eval_X, eval_pow, hk]
  rw [Nat.add_sub_cancel]
  ring

end OMA.X_mo_362060

open Polynomial OMA.S_mo_362060 OMA.X_mo_362060 in
theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  intro n m v hm hmn
  obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
  have hroots : (criticalPart n m v).roots.card = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, crit_natDegree n m v hm hmn]
  have hcv : criticalValues n m v =
      (((criticalPart n m v).roots.map fun w => (basePoly n m v).eval w).map
        fun a => X - C a).prod := by
    rw [criticalValues, Multiset.map_map]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hcv]; exact monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  · rw [hcv, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hroots]
  · intro z hz
    rw [criticalValues, eval_multiset_prod, Multiset.map_map, Ne, Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map, Function.comp_apply, eval_sub, eval_X, eval_C, not_exists, not_and]
    constructor
    · intro h w hw heq
      rw [mem_roots (crit_ne_zero n m v hm hmn), IsRoot.def] at hw
      apply h w
      · simp only [IsRoot.def, shiftedPoly, eval_sub, eval_C]
        rw [sub_eq_zero] at heq ⊢; exact heq.symm
      · rw [IsRoot.def, deriv_eval n m v z w k hk, hw, mul_zero]
    · intro h w hw hd
      simp only [IsRoot.def, shiftedPoly, eval_sub, eval_C, sub_eq_zero] at hw
      rw [IsRoot.def, deriv_eval n m v z w k hk, mul_eq_zero] at hd
      rcases hd with hd | hd
      · have hw0 : w = 0 := pow_eq_zero_iff'.mp hd |>.1
        have hk0 : k ≠ 0 := (pow_eq_zero_iff'.mp hd).2
        have : (basePoly n m v).eval w = 0 := by
          rw [basePoly, eval_mul, eval_pow, eval_X, hw0, hk, zero_pow (by omega), zero_mul]
        rw [this] at hw
        exact pow_ne_zero n hz hw.symm
      · exact h w ((mem_roots (crit_ne_zero n m v hm hmn)).2 hd) (by rw [hw, sub_self])
