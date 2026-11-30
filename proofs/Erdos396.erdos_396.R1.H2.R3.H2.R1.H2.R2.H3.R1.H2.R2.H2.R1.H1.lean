import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1
import Mathlib

/-!
If p^L divides n+1 then for every j in [1, L] the residue of n modulo p^j is p^j - 1, so p^j <= 2 (n mod p^j); and j < 2^j <= p^j <= n+1 puts j in the range. Hence [1, L] lies in the filtered set.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro p n L hp hn hdvd
  have hsub : Finset.Ico 1 (L + 1) ⊆ (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjd : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hpj : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj.1
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hjd
    have hjlt : j < p ^ j := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 j)
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj.1, by omega⟩, ?_⟩
    obtain ⟨c, hc⟩ := hjd
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
      rcases c with _ | c'
      · rw [mul_zero] at hc; omega
      · exact ⟨c', rfl⟩
    have hn' : n = p ^ j * c' + (p ^ j - 1) := by
      rw [mul_add, mul_one] at hc; omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn', Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  calc L = (Finset.Ico 1 (L + 1)).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
