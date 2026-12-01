import OMAStatements.S_mo_489033
open Polynomial
namespace OMA
private theorem iterate_linear_pow (c : ℝ) (m j : ℕ) :
    derivative^[j] ((X - C c) ^ m) = m.descFactorial j • (X - C c) ^ (m-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul, derivative_pow,
      derivative_X_sub_C, mul_one, Nat.descFactorial_succ]
    have h : C (↑(m-j) : ℝ) = (m-j) • (1 : Polynomial ℝ) := by
      rw [nsmul_eq_mul, mul_one]
      simp
    rw [h, smul_mul_assoc, one_mul, smul_smul, mul_comm (m.descFactorial j), Nat.sub_sub]
private theorem deriv_expansion (m r : ℕ) :
    derivative^[r] (S_mo_489033.seed m) =
      ∑ k ∈ Finset.range (r+1),
        (r.choose k * (m.descFactorial (r-k) * m.descFactorial k)) •
          (((X - C (1 : ℝ)) ^ (m-(r-k))) * ((X - C (-1)) ^ (m-k))) := by
  rw [S_mo_489033.seed, iterate_derivative_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [iterate_linear_pow, iterate_linear_pow, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_assoc]
private theorem coeff_identity (m r k : ℕ) (hk : k ≤ r) :
    r.choose k * (m.descFactorial (r-k) * m.descFactorial k) =
      r.factorial * (m.choose (r-k) * m.choose k) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.choose_mul_factorial_mul_factorial hk]
  ac_rfl
end OMA
open OMA

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_489033.main := by
  constructor
  · intro n a
    rw [deriv_expansion, S_mo_489033.jacobiScaled, Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa using hk
    rw [coeff_identity _ _ _ hkn, mul_smul_comm, smul_smul,
      mul_comm ((n+a).choose (n-k)), mul_pow]
    have h₁ : n+a-(n-k) = a+k := by omega
    have h₂ : n+a-k = a+(n-k) := by omega
    rw [h₁, h₂, pow_add, pow_add]
    apply congrArg (fun p : ℝ[X] => (n.factorial * ((n+a).choose k * (n+a).choose (n-k))) • p)
    exact mul_mul_mul_comm _ _ _ _
  · intro n a
    have he : derivative^[n+2*a] (S_mo_489033.seed (n+a)) =
        (n+2*a).factorial • S_mo_489033.jacobiScaled n a := by
      let r := n+2*a
      let m := n+a
      let f (k : ℕ) : Polynomial ℝ :=
        (r.choose k * (m.descFactorial (r-k) * m.descFactorial k)) •
          (((X - C (1 : ℝ)) ^ (m-(r-k))) * ((X - C (-1)) ^ (m-k)))
      rw [deriv_expansion]
      change ∑ k ∈ Finset.range (r+1), f k = r.factorial • S_mo_489033.jacobiScaled n a
      have hr : r+1 = a + (n+1+a) := by dsimp [r]; omega
      have hzero₁ : ∑ k ∈ Finset.range a, f k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have h : m < r-k := by dsimp [m, r]; have := Finset.mem_range.mp hk; omega
        simp [f, Nat.descFactorial_eq_zero_iff_lt.mpr h]
      have hzero₂ : ∑ k ∈ Finset.range a, f (a+(n+1+k)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have h : m < a+(n+1+k) := by dsimp [m]; omega
        simp [f, Nat.descFactorial_eq_zero_iff_lt.mpr h]
      rw [hr, Finset.sum_range_add, hzero₁, zero_add, Finset.sum_range_add, hzero₂, add_zero,
        S_mo_489033.jacobiScaled, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa using hk
      have hkr : a+k ≤ r := by dsimp [r]; omega
      have h₁ : m-(r-(a+k)) = k := by dsimp [m, r]; omega
      have h₂ : m-(a+k) = n-k := by dsimp [m]; omega
      have hs₁ : m.choose (r-(a+k)) = m.choose k := Nat.choose_symm_of_eq_add (by dsimp [m, r]; omega)
      have hs₂ : m.choose (a+k) = m.choose (n-k) := Nat.choose_symm_of_eq_add (by dsimp [m]; omega)
      simp only [f, coeff_identity _ _ _ hkr, hs₁, hs₂, h₁, h₂, smul_smul]
      rfl
    refine ⟨he, ?_⟩
    intro x
    rw [he, IsRoot.def, IsRoot.def, eval_smul, nsmul_eq_mul, mul_eq_zero]
    have h : ((n+2*a).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp [h]
