import OMAStatements.S_mo_484571

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  have hper : ∀ n ∈ Finset.Icc 1 24, n ^ 422 % 4900 = n ^ 2 % 4900 := by decide +kernel
  have step : ∀ e, 2 ≤ e → ∀ k, (∑ n ∈ Finset.Icc 1 24, n ^ (e + 420 * k)) % 4900 =
      (∑ n ∈ Finset.Icc 1 24, n ^ e) % 4900 := by
    intro e he k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : ∀ n ∈ Finset.Icc 1 24, n ^ (e + 420 * (k + 1)) % 4900 = n ^ (e + 420 * k) % 4900 := by
        intro n hn
        obtain ⟨m, hm⟩ : ∃ m, e + 420 * k = m + 2 := ⟨e + 420 * k - 2, by omega⟩
        rw [show e + 420 * (k + 1) = m + 422 by omega, hm, pow_add, pow_add, Nat.mul_mod,
          hper n hn, ← Nat.mul_mod]
      rw [← ih, Finset.sum_nat_mod, Finset.sum_congr rfl hk, ← Finset.sum_nat_mod]
  have hfin : ∀ r < 210, r % 2 = 1 → r % 3 ≠ 0 →
      (∑ n ∈ Finset.Icc 1 24, n ^ (2 * r)) % 4900 = 0 := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro p hp hp3
  have h2 : p % 2 = 1 := by
    rcases Nat.even_or_odd p with h | h
    · exact absurd ((Nat.Prime.even_iff hp).mp h) (by omega)
    · exact Nat.odd_iff.mp h
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr1 : p % 210 % 2 = 1 := by omega
  have hr2 : p % 210 % 3 ≠ 0 := by omega
  have hr3 : 1 ≤ p % 210 := by omega
  have he : 2 * p = 2 * (p % 210) + 420 * (p / 210) := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [show (70 : ℕ) ^ 2 = 4900 by norm_num, he, step _ (by omega)]
  exact hfin _ (Nat.mod_lt _ (by norm_num)) hr1 hr2
