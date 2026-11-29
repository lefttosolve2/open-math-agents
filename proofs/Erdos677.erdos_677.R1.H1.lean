import OMAReductions.R_Erdos677_erdos_677_R1

-- Step Erdos677.erdos_677.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R1
-- Credit: @Value-DD
-- H1 := ∀ m n k : ℕ, 0 < k → k ≤ 2 → m ≥ n + k → Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1.H1 := by
  have one : ∀ n : ℕ, Finset.lcmInterval n 1 = n + 1 := by
    intro n
    have h : Finset.Ioc n (n + 1) = {n + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    simp [Finset.lcmInterval, h]
  have two : ∀ n : ℕ, Finset.lcmInterval n 2 = (n + 1) * (n + 2) := by
    intro n
    have h : Finset.Ioc n (n + 2) = {n + 1, n + 2} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hc : Nat.Coprime (n + 1) (n + 2) := by
      have := Nat.coprime_self_add_right (m := n + 1) (n := 1)
      simpa [Nat.coprime_one_right_iff, add_assoc] using this
    simp only [Finset.lcmInterval, h, Finset.lcm_insert, Finset.lcm_singleton, id]
    rw [normalize_eq, lcm_eq_nat_lcm, hc.lcm_eq_mul]
  intro m n k hk hk2 hm
  interval_cases k
  · rw [one, one]; omega
  · rw [two, two]
    intro h
    have : (n + 1) * (n + 2) < (m + 1) * (m + 2) := Nat.mul_lt_mul'' (by omega) (by omega)
    omega
