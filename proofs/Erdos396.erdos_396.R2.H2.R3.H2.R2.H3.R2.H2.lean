import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R2.H2
-- Credit: @heftystepon123-bit

open scoped BigOperators in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2.H2 := by
  intro n p r hp hmod
  let j := r + 1
  have hj : 1 ≤ j := Nat.succ_pos r
  have hlt : 2 * (n / p ^ j) < (2 * n) / p ^ j := by
    have hdiv : n / p ^ j = (n / p ^ r) / p := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have h1 := Nat.div_add_mod (n / p ^ r) p
    have h2 := Nat.div_add_mod n (p ^ r)
    have hle : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by
      have ha : (2 * ((n / p ^ r) / p) + 1) * p ≤ 2 * (n / p ^ r) := by nlinarith [h1, hmod]
      calc (2 * (n / p ^ j) + 1) * p ^ j
          = (2 * ((n / p ^ r) / p) + 1) * p * p ^ r := by rw [hdiv, pow_succ]; ring
        _ ≤ 2 * (n / p ^ r) * p ^ r := Nat.mul_le_mul_right (p ^ r) ha
        _ = 2 * (p ^ r * (n / p ^ r)) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mul_div_le n (p ^ r))
    exact (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr hle
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < n := by
    by_contra h; push Not at h; simp [Nat.eq_zero_of_le_zero h] at hlt
  have hne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hcb : (2 * n).factorial = n.centralBinom * (n.factorial * n.factorial) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hc
    rw [Nat.centralBinom_eq_two_mul_choose, ← mul_assoc]
    exact hc.symm
  have hv : padicValNat p (2 * n).factorial = padicValNat p n.centralBinom + 2 * padicValNat p n.factorial := by
    rw [hcb, padicValNat.mul hne (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n), two_mul]
  let b := max (Nat.log p (2 * n) + 1) (j + 1)
  have h1 := padicValNat_factorial (p := p) (n := 2 * n) (b := b) (by omega)
  have h2 := padicValNat_factorial (p := p) (n := n) (b := b) (by
    have := Nat.log_mono_right (b := p) (show n ≤ 2 * n by omega); omega)
  have hle : ∀ i ∈ Finset.Ico 1 b, 2 * (n / p ^ i) ≤ (2 * n) / p ^ i := fun i _ => by
    have := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ i))
    exact (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).mpr (by linarith)
  have hsum : 2 * padicValNat p n.factorial < padicValNat p (2 * n).factorial := by
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_lt_sum hle ⟨j, Finset.mem_Ico.mpr ⟨hj, by omega⟩, hlt⟩
  have hvp : 1 ≤ padicValNat p n.centralBinom := by omega
  have : p ^ 1 ∣ n.centralBinom := (pow_dvd_pow p hvp).trans pow_padicValNat_dvd
  simpa using this
