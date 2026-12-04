import OMAReductions.R_Erdos396_erdos_396_R48

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R48.H1 := by
  have hpart1 : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = n.centralBinom ∧
      4 ^ n ≤ (n + 1) * n.centralBinom ∧
      (1 ≤ n → n.centralBinom < 4 ^ n) := by
    intro n
    have hvand : ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = n.centralBinom := by
      simpa [sq, Nat.centralBinom_eq_two_mul_choose] using Nat.sum_range_choose_sq n
    have hcs : 4 ^ n ≤ (n + 1) * n.centralBinom := by
      have hsum : ∑ i ∈ Finset.range (n + 1), n.choose i = 2 ^ n := Nat.sum_range_choose n
      have hsq_le : (∑ i ∈ Finset.range (n + 1), n.choose i) ^ 2 ≤
          (Finset.range (n + 1)).card * ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1)) (f := fun i => (n.choose i : ℤ))
        exact_mod_cast h
      rw [hsum, Finset.card_range, hvand] at hsq_le
      have h4 : (2 ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rwa [h4] at hsq_le
    have hlt : 1 ≤ n → n.centralBinom < 4 ^ n := by
      intro hn1
      have hsum2 : ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i = 2 ^ (2 * n) :=
        Nat.sum_range_choose (2 * n)
      have h4 : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
      have hmem0 : 0 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
      have hmemn : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
      have hne0n : 0 ≠ n := by omega
      have hpair : ({0, n} : Finset ℕ) ⊆ Finset.range (2 * n + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (2 * n).choose i) hpair (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hne0n, Nat.choose_zero_right, ← Nat.centralBinom_eq_two_mul_choose, hsum2, h4] at hle
      omega
    exact ⟨hvand, hcs, hlt⟩
  refine ⟨hpart1, ?_⟩
  intro k n hkn
  have hlow : (n - k) ^ (k + 1) ≤ n.descFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (n - k) ^ (k + 1) = ∏ _i ∈ Finset.range (k + 1), (n - k) := by simp
      _ ≤ ∏ i ∈ Finset.range (k + 1), (n - i) := by
          refine Finset.prod_le_prod' fun i hi => ?_
          have := Finset.mem_range.mp hi
          omega
  have hup : n.descFactorial (k + 1) ≤ n ^ (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc ∏ i ∈ Finset.range (k + 1), (n - i)
        ≤ ∏ _i ∈ Finset.range (k + 1), n := Finset.prod_le_prod' fun i _ => Nat.sub_le n i
      _ = n ^ (k + 1) := by simp
  refine ⟨hlow, hup, ?_⟩
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, hq, ?_⟩
    have h4 := (hpart1 n).2.1
    rw [hq] at h4
    calc 4 ^ n ≤ (n + 1) * (n.descFactorial (k + 1) * q) := h4
      _ = (n + 1) * n.descFactorial (k + 1) * q := by ring
      _ ≤ (n + 1) * n ^ (k + 1) * q := by
          exact Nat.mul_le_mul_right q (Nat.mul_le_mul_left (n + 1) hup)
  · rintro ⟨q, hq, _⟩
    exact ⟨q, hq⟩
