import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R1
-- Credit: @sn31122

private lemma two_mul_div_le (n d : ℕ) : 2 * (n / d) ≤ (2 * n) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd]
    have h := Nat.div_mul_le_self n d
    linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1.H1 := by
  intro p n hp
  haveI : Fact p.Prime := ⟨hp⟩
  set b := Nat.log p (2 * n) + 1
  have hlog2n : Nat.log p (2 * n) < b := Nat.lt_succ_self _
  have hlogn : Nat.log p n < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
  have hfac2n : padicValNat p (2 * n).factorial = ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j :=
    padicValNat_factorial hlog2n
  have hfacn : padicValNat p n.factorial = ∑ j ∈ Finset.Ico 1 b, n / p ^ j :=
    padicValNat_factorial hlogn
  have hcb_eq : Nat.centralBinom n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    simpa [Nat.centralBinom, mul_assoc] using h
  have hpadic_cb : padicValNat p (Nat.centralBinom n) + 2 * padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1 := padicValNat.mul (p := p) (a := Nat.centralBinom n) (b := n.factorial * n.factorial)
      (Nat.centralBinom_pos n).ne' (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n))
    have h2 := padicValNat.mul (p := p) (a := n.factorial) (b := n.factorial)
      (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)
    rw [hcb_eq] at h1
    omega
  have hcb_sum : padicValNat p (Nat.centralBinom n) =
      ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    have hsum_add : ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) +
        2 * ∑ j ∈ Finset.Ico 1 b, n / p ^ j = ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Nat.sub_add_cancel (two_mul_div_le n (p ^ j))
    omega
  rw [Nat.factorization_def _ hp, hcb_sum]
  have hset : Finset.Ico 1 b = Finset.Icc 1 (Nat.log p (2 * n)) := rfl
  rw [hset]
