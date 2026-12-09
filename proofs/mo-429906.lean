import OMAStatements.S_mo_429906

open OMA.S_mo_429906 PowerSeries

noncomputable def wS : ℚ⟦X⟧ := PowerSeries.mk fun m : ℕ => (-1 : ℚ) ^ m / ((m + 1).factorial : ℚ)

lemma wS_const : constantCoeff wS = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [wS]

lemma wS_mul_todd : wS * toddSeries = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [wS_const]; exact one_ne_zero)

lemma todd_const : constantCoeff toddSeries = 1 := by
  have : toddSeries = wS⁻¹ := rfl
  rw [this, PowerSeries.constantCoeff_inv, wS_const]
  simp

lemma X_mul_wS : X * wS = 1 - rescale (-1 : ℚ) (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    simp only [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_exp, coeff_one]
    simp
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [wS, coeff_mk, map_sub, coeff_rescale, coeff_exp, coeff_one, Nat.succ_ne_zero,
      if_false, pow_succ]
    simp
    try ring

lemma X_deriv_wS : X * d⁄dX ℚ wS + wS + X * wS = 1 := by
  ext n
  cases n with
  | zero =>
    simp [wS]
  | succ m =>
    simp only [map_add, coeff_succ_X_mul, coeff_derivative, coeff_one, Nat.succ_ne_zero, if_false]
    simp only [wS, coeff_mk]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma X_deriv_todd : X * d⁄dX ℚ toddSeries = toddSeries - toddSeries ^ 2 + X * toddSeries := by
  have h := X_deriv_wS
  have hw := wS_mul_todd
  have e : d⁄dX ℚ toddSeries = -toddSeries ^ 2 * d⁄dX ℚ wS := derivative_inv' wS
  rw [e]
  linear_combination (-toddSeries ^ 2) * h + (toddSeries + X * toddSeries) * hw

lemma todd_coeff : ∀ k : ℕ, coeff k (toddSeries ^ (k + 1)) = 1 := by
  intro k
  induction k with
  | zero =>
    simp [coeff_zero_eq_constantCoeff_apply, todd_const]
  | succ m ih =>
    have h1 : X * d⁄dX ℚ (toddSeries ^ (m + 1)) =
        C ((m + 1 : ℕ) : ℚ) * (toddSeries ^ (m + 1) - toddSeries ^ (m + 2) +
          X * toddSeries ^ (m + 1)) := by
      rw [derivative_pow]
      have := X_deriv_todd
      simp only [Nat.add_sub_cancel]
      have e2 : ((m + 1 : ℕ) : ℚ⟦X⟧) = C ((m + 1 : ℕ) : ℚ) := by simp
      rw [e2]
      linear_combination (C ((m + 1 : ℕ) : ℚ) * toddSeries ^ m) * this
    have h2 := congrArg (coeff (m + 1)) h1
    rw [coeff_succ_X_mul, coeff_derivative, coeff_C_mul] at h2
    simp only [map_add, map_sub, coeff_succ_X_mul] at h2
    rw [ih] at h2
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have : coeff (m + 1) (toddSeries ^ (m + 2)) = 1 := by
      apply mul_left_cancel₀ hne
      push_cast at h2 ⊢
      linarith
    exact this

lemma const_E (a : ℚ) : constantCoeff (rescale a (exp ℚ)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

lemma E_zero : rescale ((0 : ℕ) : ℚ) (exp ℚ) = 1 := by
  simp

lemma E_succ_sub (n : ℕ) : rescale (((n + 1 : ℕ)) : ℚ) (exp ℚ) - rescale (n : ℚ) (exp ℚ) =
    X * wS * rescale (((n + 1 : ℕ)) : ℚ) (exp ℚ) := by
  rw [X_mul_wS, sub_mul, one_mul, exp_mul_exp_eq_exp_add]
  have : (-1 : ℚ) + (((n + 1 : ℕ)) : ℚ) = n := by push_cast; ring
  rw [this]

lemma a_rec (k n : ℕ) :
    coeff (k + 1) (toddSeries ^ (k + 2) * rescale (((n + 1 : ℕ)) : ℚ) (exp ℚ)) =
    coeff (k + 1) (toddSeries ^ (k + 2) * rescale (n : ℚ) (exp ℚ)) +
    coeff k (toddSeries ^ (k + 1) * rescale (((n + 1 : ℕ)) : ℚ) (exp ℚ)) := by
  have h := E_succ_sub n
  have hw := wS_mul_todd
  have e : toddSeries ^ (k + 2) * rescale (((n + 1 : ℕ)) : ℚ) (exp ℚ) =
      toddSeries ^ (k + 2) * rescale (n : ℚ) (exp ℚ) +
        X * (toddSeries ^ (k + 1) * rescale (((n + 1 : ℕ)) : ℚ) (exp ℚ)) := by
    linear_combination (toddSeries ^ (k + 2)) * h +
      (X * toddSeries ^ (k + 1) * rescale (((n + 1 : ℕ)) : ℚ) (exp ℚ)) * hw
  rw [e, map_add, coeff_succ_X_mul]

lemma a_val : ∀ n k : ℕ,
    coeff k (toddSeries ^ (k + 1) * rescale (n : ℚ) (exp ℚ)) = (Nat.choose (n + k) k : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [E_zero]
    simp [todd_coeff]
  | succ n ih =>
    intro k
    induction k with
    | zero =>
      simp [coeff_zero_eq_constantCoeff_apply, todd_const, const_E]
    | succ k ihk =>
      rw [a_rec, ih (k + 1), ihk]
      have e0 : n + 1 + (k + 1) = (n + k + 1) + 1 := by omega
      have e1 : n + (k + 1) = n + k + 1 := by omega
      have e2 : n + 1 + k = n + k + 1 := by omega
      rw [e0, e1, e2, Nat.choose_succ_succ (n + k + 1) k]
      push_cast
      ring

theorem finrank_hom (k n : ℕ) :
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℚ n) = Nat.choose (n + k) k := by
  classical
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  have e := AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) (S := ℚ) (M := Fin (k + 1) →₀ ℕ)
    {d | d.degree = n}
  have hfin : Fintype {d : Fin (k + 1) →₀ ℕ | d.degree = n} := by
    refine Fintype.ofFinset ((Finset.univ : Finset (Fin (k + 1))).finsuppAntidiag n) ?_
    intro d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have h1 := LinearEquiv.finrank_eq e
  rw [h1, Module.finrank_finsupp_self]
  have h2 : Fintype.card {d : Fin (k + 1) →₀ ℕ | d.degree = n} =
      ((Finset.univ : Finset (Fin (k + 1))).finsuppAntidiag n).card := by
    apply Fintype.card_of_subtype
    intro d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [h2, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  have h3 : k + 1 + n - 1 = n + k := by omega
  rw [h3, Nat.choose_symm_add]


theorem OMA.solution : type_of% @OMA.S_mo_429906.main := by
  intro k n
  exact ⟨a_val n k, finrank_hom k n⟩
