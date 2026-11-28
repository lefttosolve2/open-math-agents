import OMAReductions.R_Erdos396_erdos_396_R3

-- Kummer carry calculation shared by lts-carbon.
private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

private lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3.H1 := by
  intro k n hkn hcarry
  have hle : k + 1 ≤ n := by omega
  rw [← Nat.factorization_le_iff_dvd (descFactorial_ne_zero_of_le hle)
    (Nat.centralBinom_pos n).ne']
  intro p
  by_cases hp : p.Prime
  · rw [factorization_descFactorial_eq_sum hle p]
    have hlhs : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p =
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) :=
      Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
    have hlog : Nat.log p (n + n) < 2 * n + 1 := by
      rw [← two_mul]
      exact (Nat.log_le_self p (2 * n)).trans_lt (Nat.lt_succ_self _)
    have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
      (b := 2 * n + 1) hp hlog
    rw [hlhs, Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
    have hset : (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
        (Finset.Ico 1 (2 * n + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      ext j
      simp only [Finset.mem_filter, two_mul]
    rw [← hset]
    exact hcarry p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
