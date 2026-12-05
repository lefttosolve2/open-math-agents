import OMAReductions.R_oeis_a290203_R2

theorem OMA.solution : OMA.R_oeis_a290203_R2.H1 := by
  intro Q m k j hQ hkm hnd
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Nat.mod_one]
  by_contra hc
  rw [not_le] at hc
  have hP : 0 < Q ^ j := pow_pos hQ.pos j
  have hcarry : Q ^ j ≤ k % Q ^ j + (m - k) % Q ^ j := by
    by_contra h
    rw [not_le] at h
    have e : m % Q ^ j = k % Q ^ j + (m - k) % Q ^ j := by
      have h2 : (k + (m - k)) % Q ^ j = k % Q ^ j + (m - k) % Q ^ j := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h]
      rwa [Nat.add_sub_cancel' hkm] at h2
    have h3 : k % Q ^ j ≤ m % Q ^ j := le_of_le_of_eq (Nat.le_add_right _ _) e.symm
    exact absurd h3 (not_le.2 hc)
  have hjm : Q ^ j ≤ m := by
    have h1 := Nat.mod_le k (Q ^ j)
    have h2 := Nat.mod_le (m - k) (Q ^ j)
    omega
  have hm0 : m ≠ 0 := by omega
  have hlog : j ≤ Nat.log Q m := Nat.le_log_of_pow_le hQ.one_lt hjm
  have hf := Nat.factorization_choose hQ hkm (Nat.lt_succ_self (Nat.log Q m))
  have hmem : j ∈ (Finset.Ico 1 (Nat.log Q m).succ).filter fun i => Q ^ i ≤ k % Q ^ i + (m - k) % Q ^ i := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj, by omega⟩, hcarry⟩
  have hpos : 0 < (m.choose k).factorization Q := by
    rw [hf]
    exact Finset.card_pos.2 ⟨j, hmem⟩
  exact hnd (Nat.dvd_of_factorization_pos (by omega))
