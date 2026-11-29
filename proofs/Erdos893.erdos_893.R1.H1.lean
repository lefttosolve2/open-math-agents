import OMAReductions.R_Erdos893_erdos_893_R1

/-! Proof of H1 for Erdos893.erdos_893.R1. -/

open Filter

private lemma sigma0_mersenne_eq {k : ℕ} (hk : 1 ≤ k) :
    ArithmeticFunction.sigma 0 (2 ^ k - 1) =
      ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1) := by
  have hpos : 1 ≤ 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
    omega
  have h1 : ArithmeticFunction.sigma 0 (2 ^ k - 1) = (2 ^ k - 1).divisors.card := by
    simp [ArithmeticFunction.sigma_apply]
  rw [h1, Nat.card_divisors (by omega)]

private lemma f_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Erdos893.f n := by
  unfold Erdos893.f
  have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hterm : 1 ≤ ArithmeticFunction.sigma 0 (2 ^ 1 - 1) := by
    simp [ArithmeticFunction.sigma_apply]
  exact lt_of_lt_of_le (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1mem)

private lemma f_two_mul_eq (n : ℕ) :
    Erdos893.f (2 * n) = Erdos893.f n +
      ∑ k ∈ Finset.Icc (n + 1) (2 * n), ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1) := by
  unfold Erdos893.f
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) = Finset.Icc 1 (2 * n) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact sigma0_mersenne_eq (by have := (Finset.mem_Icc.mp hk).1; omega)

theorem OMA.solution : OMA.R_Erdos893_erdos_893_R1.H1 := by
  intro h2
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_ge (max B 0)
  obtain ⟨N₀, hN₀⟩ := h2 M
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hfn_eq : Erdos893.f n =
      ∑ k ∈ Finset.Icc 1 n, ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1) := by
    unfold Erdos893.f
    apply Finset.sum_congr rfl
    intro k hk
    exact sigma0_mersenne_eq (Finset.mem_Icc.mp hk).1
  have hhi := hN₀ n hnN₀
  rw [← hfn_eq] at hhi
  have hnat : M * Erdos893.f n ≤ Erdos893.f (2 * n) := by
    rw [f_two_mul_eq n]
    omega
  have hfn_pos : (0 : ℝ) < (Erdos893.f n : ℝ) := by exact_mod_cast f_pos hn1
  have hM_le : (M : ℝ) ≤ (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ) := by
    rw [le_div_iff₀ hfn_pos]
    exact_mod_cast hnat
  exact le_trans (le_trans (le_max_left B 0) hM) hM_le
