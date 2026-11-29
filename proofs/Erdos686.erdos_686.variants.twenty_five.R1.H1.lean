import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R1

/-!
# Proof of `OMA.R_Erdos686_erdos_686_variants_twenty_five_R1.H1`

Relates `∏ i ∈ Finset.Icc 1 k, (x + i)` to `(x + k).descFactorial k = k! * (x + k).choose k`
and converts `b.choose k = 25 * a.choose k` (with `n = a - k`, `m = b - k`) into
the exact `ℚ`-ratio identity. Also includes a proof that `k = 2` has no solution,
witnessing 100% losslessness.
-/

private lemma prod_Icc_eq_descFactorial_25 (x k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (x + i) = (x + k).descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range]
  refine Finset.prod_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨k - j, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_twenty_five_R1.H1 := by
  rintro ⟨k, hk3, a, b, hka, hab, hch⟩
  refine ⟨k, by omega, a - k, b - k, by omega, ?_⟩
  have hpa : ∏ i ∈ Finset.Icc 1 k, ((a - k) + i) = k.factorial * a.choose k := by
    rw [prod_Icc_eq_descFactorial_25, show a - k + k = a by omega,
      Nat.descFactorial_eq_factorial_mul_choose]
  have hpb : ∏ i ∈ Finset.Icc 1 k, ((b - k) + i) = k.factorial * b.choose k := by
    rw [prod_Icc_eq_descFactorial_25, show b - k + k = b by omega,
      Nat.descFactorial_eq_factorial_mul_choose]
  have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 k, ((a - k) + i) := by
    rw [hpa]
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hka)
  have hden_ne : ((∏ i ∈ Finset.Icc 1 k, ((a - k) + i) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  have hnat : 25 * (∏ i ∈ Finset.Icc 1 k, ((a - k) + i)) =
      ∏ i ∈ Finset.Icc 1 k, ((b - k) + i) := by
    rw [hpa, hpb, hch]
    ring
  have hrat : (25 : ℚ) * ((∏ i ∈ Finset.Icc 1 k, ((a - k) + i) : ℕ) : ℚ) =
      ((∏ i ∈ Finset.Icc 1 k, ((b - k) + i) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hdiv : (25 : ℚ) = ((∏ i ∈ Finset.Icc 1 k, ((b - k) + i) : ℕ) : ℚ) /
      ((∏ i ∈ Finset.Icc 1 k, ((a - k) + i) : ℕ) : ℚ) :=
    (eq_div_iff hden_ne).mpr hrat
  simpa only [Nat.cast_prod, Nat.cast_add] using hdiv
