import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1
import Mathlib

-- READY step Erdos366.erdos_366.variants.weaker.R1.H2.R1.H1 | PR 125569 | by LB3 (claude-code, claude-opus-5-5)


namespace LB3f

lemma full_aux (m m' R k : ℕ) (hm : 0 < m) (hk : 0 < k) (hmm : m * m' = R ^ 3 * k)
    (hcop : Nat.Coprime m m') (hk' : ∀ p ∈ k.primeFactors, p ∣ R) :
    Nat.Full 3 m := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpm, _⟩ := hp
  have hpR : p ∣ R := by
    have h1 : p ∣ R ^ 3 * k := hmm ▸ Dvd.dvd.mul_right hpm m'
    rcases hpp.dvd_mul.mp h1 with h | h
    · exact hpp.dvd_of_dvd_pow h
    · exact hk' p (Nat.mem_primeFactors.mpr ⟨hpp, h, hk.ne'⟩)
  have h3 : p ^ 3 ∣ m * m' := by
    rw [hmm]; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpR 3) k
  have hcp : Nat.Coprime (p ^ 3) m' := by
    apply Nat.Coprime.pow_left
    exact (Nat.Coprime.coprime_dvd_left hpm hcop)
  exact hcp.dvd_of_dvd_mul_right h3

end LB3f

theorem LB3f.full_pair : ∀ n R k : ℕ, 0 < n → 0 < R → 0 < k → n * (n + 1) = R ^ 3 * k →
    (∀ p ∈ k.primeFactors, p ∣ R) → Nat.Full 3 n ∧ Nat.Full 3 (n + 1) := by
  intro n R k hn hR hk h hk'
  have hcop : Nat.Coprime n (n + 1) := by simp
  refine ⟨LB3f.full_aux n (n + 1) R k hn hk h hcop hk', ?_⟩
  exact LB3f.full_aux (n + 1) n R k (Nat.succ_pos n) hk (by rw [mul_comm]; exact h) hcop.symm hk'


theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1.H1 := LB3f.full_pair
