import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R1

-- Step Erdos686.erdos_686.variants.twenty_five.R1.H1: hypothesis H1 of reduction Erdos686.erdos_686.variants.twenty_five.R1
-- Credit: @peshakG

theorem prod_Icc_add_eq (n k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (n + i) = Nat.factorial k * (n + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
    ring

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_twenty_five_R1.H1 := by
  rintro ⟨k, hk, a, b, hka, hab, h⟩
  refine ⟨k, by omega, a - k, b - k, by omega, ?_⟩
  rw [prod_Icc_add_eq, prod_Icc_add_eq, Nat.sub_add_cancel (by omega : k ≤ b),
    Nat.sub_add_cancel hka, h]
  have hc : ((a.choose k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hka).ne'
  have hf : ((Nat.factorial k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  push_cast
  field_simp
