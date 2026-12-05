import OMAStatements.S_mo_401426

open Polynomial in
lemma OMA.part1 (n : ℕ) (x : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    (OMA.S_mo_401426.deletedProductSum x).coeff i =
      (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * OMA.S_mo_401426.elementarySum x (n - (i + 1)) := by
  classical
  have hd : OMA.S_mo_401426.deletedProductSum x = derivative (∏ j : Fin n, (X - C (x j))) := by
    rw [derivative_prod_finset]
    unfold OMA.S_mo_401426.deletedProductSum
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have hp : (∏ j : Fin n, (X - C (x j))) =
      ((Finset.univ.val.map x).map fun t => X - C t).prod := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  have hc : Multiset.card (Finset.univ.val.map x) = n := by simp
  rw [hd, coeff_derivative, hp, Multiset.prod_X_sub_C_coeff _ (by omega), hc]
  unfold OMA.S_mo_401426.elementarySum
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x hn
  refine ⟨fun i hi => OMA.part1 n x i hi, ?_, ?_⟩
  · intro k hk
    have := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at this
    unfold OMA.S_mo_401426.elementarySum OMA.S_mo_401426.powerSum
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [MvPolynomial.psum]
  · intro i hi
    simp only
    rw [OMA.part1 n x i (by omega), OMA.part1 n x (i+1) (by omega), OMA.part1 n x (i+2) (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, n = k + i + 3 := ⟨n - (i+3), by omega⟩
    subst hk
    have h1 : k + i + 3 - (i + 1) = k + 2 := by omega
    have h2 : k + i + 3 - (i + 1 + 1) = k + 1 := by omega
    have h3 : k + i + 3 - (i + 2 + 1) = k := by omega
    have h4 : k + i + 3 - (i + 3) = k := by omega
    simp only [h1, h2, h3, h4]
    have e2 : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hA : ((-1:ℝ)^(k+1)) = -(-1)^k := by rw [pow_succ]; ring
    have hB : ((-1:ℝ)^(k+2)) = (-1)^k := by rw [pow_succ, pow_succ]; ring
    rw [hA, hB]
    push_cast
    have key : ∀ a b c d s : ℝ, s^2 = 1 → ((a+1+1) * -s * b)^2 - 4*((a+1)*s*c)*((a+2+1)*s*d)
        = (a+2)^2*b^2 - 4*(a+1)*(a+3)*c*d := by
      intro a b c d s hs
      linear_combination ((a+2)^2*b^2 - 4*(a+1)*(a+3)*c*d) * hs
    rw [key _ _ _ _ _ e2]
    constructor <;> intro hh <;> linarith
