import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1.H3 := by
  intro A d T pos bal
  let s := ∑ p ∈ T, (p+1).factorization 2
  refine ⟨s, ?_⟩
  have restore : (∏ p ∈ T, (p+1)) = 2 ^ s * ∏ p ∈ T, ordCompl[2] (p+1) := by
    unfold s
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun p _ => (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm
  have clear : A * (∏ p ∈ T, (p+1)) = d * 2^s * ∏ p ∈ T, p := by
    rw [restore, mul_left_comm, bal]
    ring
  have nz : (∏ p ∈ T, (p : ℚ)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p hp
    exact_mod_cast (pos p hp).ne'
  apply mul_right_cancel₀ nz
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have term : ∀ p ∈ T, (1 + 1 / (p : ℚ)) * p = (p : ℚ) + 1 := by
    intro p hp
    have ne : (p : ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    rw [add_mul, one_mul, div_mul_cancel₀ _ ne]
  rw [Finset.prod_congr rfl term]
  simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) clear
