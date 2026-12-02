import OMAStatements.S_mo_211574
import Mathlib

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211574.main) := by
  intro h
  let p : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0 ^ 2, X 0 * X 1]
  let q : ℕ → Fin 2 → MvPolynomial (Fin 2) ℂ :=
    fun k => ![X 0 ^ 2, X 0 * X 1 + C (1 / ((k : ℂ) + 1)) * X 1 ^ 2]
  have hp : ∀ i, (p i).IsHomogeneous 2 := by
    intro i; fin_cases i
    · exact (isHomogeneous_X ℂ 0).pow 2
    · exact (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)
  have hq : ∀ k i, (q k i).IsHomogeneous 2 := by
    intro k i; fin_cases i
    · exact (isHomogeneous_X ℂ 0).pow 2
    · have h2 := (isHomogeneous_C (Fin 2) (1 / ((k : ℂ) + 1))).mul ((isHomogeneous_X ℂ 1).pow 2)
      simp only [zero_add] at h2
      exact ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).add h2
  have hli : LinearIndependent ℂ p := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 2) 1 :=
      X_pow_eq_monomial
    have e2 : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      simp [X, monomial_mul]
    have hne : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ Finsupp.single 0 2 := by
      intro e; have := DFunLike.congr_fun e 1; simp at this
    rw [e1, e2] at hst
    have h1 := congrArg (coeff (Finsupp.single 0 2)) hst
    have h2 := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hst
    simp only [coeff_add, coeff_smul, coeff_monomial, coeff_zero, hne, hne.symm,
      if_false, if_true, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  have hconv : ∀ i m, Filter.Tendsto (fun k => (q k i).coeff m) Filter.atTop
      (nhds ((p i).coeff m)) := by
    intro i m; fin_cases i
    · exact tendsto_const_nhds
    · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).mul_const
        ((X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).coeff m)
      have := (tendsto_const_nhds (x := (X 0 * X 1 : MvPolynomial (Fin 2) ℂ).coeff m)).add ht
      simpa [q, p, coeff_C_mul] using this
  obtain ⟨K, hK⟩ := h 1 2 2 p q hp hq hli hconv 1 one_pos
  have hv : (![0, 1] : Fin 2 → ℂ) ≠ 0 := by
    intro e; have := congrFun e 1; simp at this
  obtain ⟨Q, hQ, -⟩ := (hK (K + 1) (by omega)).1 (Projectivization.mk ℂ _ hv) (by
    intro i
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ hv
    rw [← ha]; fin_cases i <;> simp [p])
  have h0 := hQ 0
  have h1 := hQ 1
  have hne := Q.rep_nonzero
  simp [q] at h0 h1
  apply hne
  funext j; fin_cases j
  · simpa using h0
  · simp [h0] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (by exact_mod_cast Nat.succ_ne_zero (K + 1))
    · simpa using h1
