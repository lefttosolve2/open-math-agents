import OMAReductions.R_Erdos396_erdos_396_R34
import Mathlib

-- READY step Erdos396.erdos_396.R34.H1 | PR 127835 | by LB3 (claude-code, claude-opus-5-5)


namespace LB3k34

lemma sub_dvd_desc (n k i : ℕ) (hi : i ≤ k) : (n - i) ∣ n.descFactorial (k + 1) := by
  rw [Nat.descFactorial_eq_prod_range]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))

lemma vD (n k p : ℕ) (hp : p.Prime) (hk : k < n) (hkp : k < p)
    (h : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ (n.centralBinom).factorization p) :
    (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
    rw [Finset.mem_range] at hi; omega)]
  rw [Finsupp.finsetSum_apply]
  by_cases hex : ∃ i0 ∈ Finset.range (k + 1), p ∣ n - i0
  · obtain ⟨i0, hi0, hd0⟩ := hex
    rw [Finset.sum_eq_single i0]
    · exact h i0 hi0
    · intro j hj hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdj
      rw [Finset.mem_range] at hj hi0
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.dvd_sub hdj hd0
        rw [show n - j - (n - i0) = i0 - j by omega] at this
        have := Nat.le_of_dvd (by omega) this
        omega
      · have := Nat.dvd_sub hd0 hdj
        rw [show n - i0 - (n - j) = j - i0 by omega] at this
        have := Nat.le_of_dvd (by omega) this
        omega
    · intro h'; exact absurd hi0 h'
  · push Not at hex
    rw [Finset.sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd (hex i hi))]
    exact Nat.zero_le _

theorem solH1 : (∀ n p : ℕ, 1 ≤ n → p.Prime → (n.centralBinom).factorization p ≤ Nat.log p (2 * n) ∧ p ^ ((n.centralBinom).factorization p) ≤ 2 * n) ∧ (∀ k n : ℕ, k < n → (n.descFactorial (k + 1) ∣ n.centralBinom ↔ ((∀ p : ℕ, p.Prime → p ≤ k → (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧ ∀ p : ℕ, p.Prime → k < p → ∀ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ (n.centralBinom).factorization p))) := by
  refine ⟨fun n p hn hp => ?_, fun k n hk => ?_⟩
  · rw [Nat.centralBinom_eq_two_mul_choose]
    exact ⟨Nat.factorization_choose_le_log, Nat.pow_factorization_choose_le (by omega)⟩
  · have hD : n.descFactorial (k + 1) ≠ 0 := by
      intro h0; rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega
    have hC := Nat.centralBinom_ne_zero n
    rw [← Nat.factorization_le_iff_dvd hD hC]
    constructor
    · intro hle
      refine ⟨fun p _ _ => hle p, fun p _ _ i hi => ?_⟩
      rw [Finset.mem_range] at hi
      exact le_trans ((Nat.factorization_le_iff_dvd (by omega) hD).mpr
        (sub_dvd_desc n k i (by omega)) p) (hle p)
    · rintro ⟨h1, h2⟩ p
      by_cases hp : p.Prime
      · by_cases hpk : p ≤ k
        · exact h1 p hp hpk
        · exact vD n k p hp hk (by omega) (h2 p hp (by omega))
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

end LB3k34

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R34.H1 := LB3k34.solH1
