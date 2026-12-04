import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1
import Mathlib

-- Step Grimm.grimm_conjecture_weak.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H2.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1.H1 := by
  intro h n k hk hc
  have h0 := hc ⟨0, by omega⟩
  simp only [Nat.add_zero] at h0
  have hn2 : 2 < n := by
    rcases h0 with ⟨h1, h2⟩
    by_contra hle
    have : n = 2 := by omega
    exact h2 (this ▸ Nat.prime_two)
  have hpos : 0 < Nat.count Nat.Prime n := by
    have := Nat.count_strict_mono (p := Nat.Prime) Nat.prime_two hn2
    omega
  obtain ⟨m, hm⟩ : ∃ m, Nat.count Nat.Prime n = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hp_lt : Nat.nth Nat.Prime m < n := Nat.nth_lt_of_lt_count (by omega)
  have hq_ge : n ≤ Nat.nth Nat.Prime (m + 1) := by
    rw [← hm]
    exact Nat.le_nth_count' (by
      obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes n
      exact ⟨q, hq2, hq1⟩)
  have hq_ge' : n + k ≤ Nat.nth Nat.Prime (m + 1) := by
    by_contra hlt
    have hi := hc ⟨Nat.nth Nat.Prime (m + 1) - n, by omega⟩
    simp only at hi
    rw [Nat.add_sub_cancel' hq_ge] at hi
    exact hi.2 (Nat.prime_nth_prime _)
  have hgap : 9 ≤ Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m := by omega
  have hb := h m hgap
  have hk1 : k ≤ Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m - 1 := by omega
  have hlog : Nat.log 2 (Nat.nth Nat.Prime m + 1) ≤ Nat.log 2 n :=
    Nat.log_mono_right (by omega)
  calc k ^ 2 ≤ (Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m - 1) ^ 2 :=
        Nat.pow_le_pow_left hk1 2
    _ ≤ (Nat.log 2 (Nat.nth Nat.Prime m + 1)) ^ 5 := hb
    _ ≤ (Nat.log 2 n) ^ 5 := Nat.pow_le_pow_left hlog 5
