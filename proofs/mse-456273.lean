import OMAStatements.S_mse_456273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_456273.main := by
  intro n hn
  set S := (Finset.range n).filter (Nat.Coprime n) with hS
  have hmem : ∀ k ∈ S, 0 < k ∧ k < n := by
    intro k hk
    rw [hS, Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨?_, hk.1⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.coprime_zero_right] at hk
      omega
    · exact h0
  have hin : ∀ k ∈ S, n - k ∈ S := by
    intro k hk
    obtain ⟨h0, hlt⟩ := hmem k hk
    rw [hS, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, (Nat.coprime_self_sub_right hlt.le).mpr hk.2⟩
  have hrefl : ∑ k ∈ S, k = ∑ k ∈ S, (n - k) := by
    apply Finset.sum_nbij' (fun k => n - k) (fun k => n - k) hin hin
    · intro k hk
      have := (hmem k hk).2
      try simp only
      omega
    · intro k hk
      have := (hmem k hk).2
      try simp only
      omega
    · intro k hk
      have := (hmem k hk).2
      try simp only
      omega
  have h2 : 2 * ∑ k ∈ S, k = ∑ k ∈ S, n := by
    rw [two_mul]
    nth_rewrite 2 [hrefl]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have := (hmem k hk).2
    omega
  rw [h2, Finset.sum_const, smul_eq_mul, Nat.totient_eq_card_coprime, mul_comm]
