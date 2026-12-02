import OMAStatements.S_mo_385215

open scoped BigOperators

namespace OMA.X_mo_385215

open OMA.S_mo_385215

private theorem param_ne_zero (i : Fin 2) : parameter i ≠ 0 := by
  intro h
  have hx : (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) Parameters) (by simpa only [parameter, map_zero] using h)
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))) hx
  simp at he

private theorem param_pow_ne_one (i : Fin 2) (n : ℕ) (hn : n ≠ 0) :
    parameter i ^ n ≠ 1 := by
  intro h
  have hx : (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ^ n = 1 :=
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) Parameters)
      (by simpa only [parameter, map_pow, map_one] using h)
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) hx
  simp [zero_pow hn] at he

private theorem q_power (i : ℕ) : 1 - q ^ (i + 1) ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (param_pow_ne_one 0 _ (Nat.succ_ne_zero i)))

private theorem t_power (i : ℕ) : 1 - t ^ (i + 1) ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (param_pow_ne_one 1 _ (Nat.succ_ne_zero i)))

private noncomputable def changeOfVariable : Parameters := -t⁻¹

private theorem change_power (i : ℕ) :
    changeOfVariable ^ (i + 1) = (-1 : Parameters) ^ i * (-(t ^ (i + 1))⁻¹) := by
  rw [changeOfVariable, neg_eq_neg_one_mul, mul_pow, pow_succ (-1 : Parameters), inv_pow]
  ring

private theorem exponential_mode (i : ℕ) :
    powerFactor q t i * exponentialParameter t i =
      changeOfVariable ^ (i + 1) * exponentialParameter q⁻¹ i := by
  have ht : t ^ (i + 1) ≠ 0 := pow_ne_zero _ (param_ne_zero 1)
  have hi : ((i + 1 : ℕ) : Parameters) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  rw [powerFactor, exponentialParameter, exponentialParameter, inv_inv, inv_pow, change_power]
  field_simp [ht, t_power i, hi]
  ring

private theorem shift_mode (i : ℕ) :
    changeOfVariable ^ (i + 1) * shiftParameter q i = powerFactor q t i * shiftParameter t⁻¹ i := by
  have ht : t ^ (i + 1) ≠ 0 := pow_ne_zero _ (param_ne_zero 1)
  rw [shiftParameter, shiftParameter, powerFactor, inv_pow, change_power]
  field_simp [ht, t_power i]
  ring

private theorem monomial_add {N : ℕ} (s : ℕ → Parameters) (a b : Exponents N) :
    monomialFactor s (fun i => a i + b i) = monomialFactor s a * monomialFactor s b := by
  simp only [monomialFactor, pow_add, Finset.prod_mul_distrib]

private theorem variable_degree {N : ℕ} (z : Parameters) (b : Exponents N) :
    (∏ i : Fin N, (z ^ (i.val + 1)) ^ b i) = z ^ degree b := by
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, degree]

private theorem exponential_product {N : ℕ} (c : Exponents N) :
    monomialFactor (powerFactor q t) c * exponentialCoefficient t c =
      changeOfVariable ^ degree c * exponentialCoefficient q⁻¹ c := by
  rw [← variable_degree]
  simp only [monomialFactor, exponentialCoefficient, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_div_assoc, ← mul_pow, exponential_mode, mul_pow, mul_div_assoc]

private theorem shift_product {N : ℕ} (a b : Exponents N) :
    changeOfVariable ^ degree b * shiftCoefficient q a b =
      monomialFactor (powerFactor q t) b * shiftCoefficient t⁻¹ a b := by
  rw [← variable_degree]
  simp only [monomialFactor, shiftCoefficient, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = (Nat.choose (a i) (b i) : Parameters) *
          ((changeOfVariable ^ (i.val + 1) * shiftParameter q i) ^ b i) := by rw [mul_pow]; ring
    _ = _ := by rw [shift_mode, mul_pow]; ring

private theorem E_single {N : ℕ} (q t : Parameters) (a : Exponents N) (c : Parameters) :
    E q t (Finsupp.single a c) = c • basisAction q t a := by
  simp [E, Finsupp.lsum_single]

private theorem omega_single {N : ℕ} (q t : Parameters) (a : Exponents N) (c : Parameters) :
    omega q t (Finsupp.single a c) = Finsupp.single a (c * monomialFactor (powerFactor q t) a) := by
  simp [omega, Finsupp.lsum_single, Finsupp.smul_single, smul_eq_mul]

private theorem transfer_term {N : ℕ} (a b c : Exponents N) :
    omega q t (basisTerm q t a b c) =
      monomialFactor (powerFactor q t) a • basisTerm t⁻¹ q⁻¹ a b c := by
  classical
  by_cases h : (∀ i, b i ≤ a i) ∧ degree b = degree c
  · simp only [basisTerm, if_pos h, omega_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have ha : (fun i : Fin N => a i - b i + b i) = a := by
      funext i
      exact Nat.sub_add_cancel (h.1 i)
    have hA : monomialFactor (powerFactor q t) a =
        monomialFactor (powerFactor q t) (fun i => a i - b i) *
          monomialFactor (powerFactor q t) b := by
      rw [← monomial_add, ha]
    rw [monomial_add (a := fun i => a i - b i), hA]
    calc
      _ = monomialFactor (powerFactor q t) (fun i => a i - b i) * shiftCoefficient q a b *
          (monomialFactor (powerFactor q t) c * exponentialCoefficient t c) := by ring
      _ = monomialFactor (powerFactor q t) (fun i => a i - b i) *
          (changeOfVariable ^ degree b * shiftCoefficient q a b) *
          exponentialCoefficient q⁻¹ c := by rw [exponential_product, ← h.2]; ring
      _ = _ := by rw [shift_product]; ring
  · simp [basisTerm, h]

private theorem transfer_basis {N : ℕ} (a : Exponents N) :
    omega q t (basisAction q t a) =
      monomialFactor (powerFactor q t) a • basisAction t⁻¹ q⁻¹ a := by
  simp only [basisAction, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  exact transfer_term _ _ _

private theorem intertwining (N : ℕ) :
    (omega q t : SymmetricForms N →ₗ[Parameters] SymmetricForms N).comp (E q t) =
      (E t⁻¹ q⁻¹).comp (omega q t) := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [LinearMap.comp_apply, E_single, omega_single, map_smul, transfer_basis, smul_smul]

private theorem inverse_mode (i : ℕ) : powerFactor t q i * powerFactor q t i = 1 := by
  have hs : (-1 : Parameters) ^ i * (-1 : Parameters) ^ i = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  let A := 1 - q ^ (i + 1)
  let B := 1 - t ^ (i + 1)
  have hA : A ≠ 0 := q_power i
  have hB : B ≠ 0 := t_power i
  change (((-1 : Parameters) ^ i * B) / A) * (((-1 : Parameters) ^ i * A) / B) = 1
  calc
    _ = ((-1 : Parameters) ^ i * (-1 : Parameters) ^ i) * ((B * A) / (A * B)) := by
      field_simp [hA, hB] <;> ring
    _ = _ := by rw [hs, one_mul, mul_comm B A, div_self (mul_ne_zero hA hB)]

private theorem inverse_monomial {N : ℕ} (a : Exponents N) :
    monomialFactor (powerFactor t q) a * monomialFactor (powerFactor q t) a = 1 := by
  simp only [monomialFactor, ← Finset.prod_mul_distrib, ← mul_pow, inverse_mode, one_pow, Finset.prod_const_one]

private theorem inverse_omega (N : ℕ) :
    (omega q t : SymmetricForms N →ₗ[Parameters] SymmetricForms N).comp (omega t q) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [LinearMap.comp_apply, omega_single, LinearMap.id_apply, mul_assoc, inverse_monomial, mul_one]

end OMA.X_mo_385215

open OMA.S_mo_385215 OMA.X_mo_385215 in
theorem OMA.solution : type_of% @OMA.S_mo_385215.main := by
  intro N f _
  have hi := LinearMap.congr_fun (intertwining N) (omega t q f)
  have hInv : omega q t (omega t q f) = f := LinearMap.congr_fun (inverse_omega N) f
  simp only [LinearMap.comp_apply] at hi
  rwa [hInv] at hi
