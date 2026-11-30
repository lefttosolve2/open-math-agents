import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R5
import Mathlib

-- Step Erdos366.erdos_366.variants.weaker.R5.H1
-- Credit: @faddat

namespace OMA.E366R5Step

theorem key (m k D z : ℕ) (hmk : m * k = D * z ^ 6) (hcop : Nat.Coprime m k) (hD : 0 < D)
    (hDz : ∀ p ∈ D.primeFactors, ¬ p ^ 3 ∣ D → p ∣ z) : Nat.Full 3 m := by
  unfold Nat.Full
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  have hpk : Nat.Coprime p k := Nat.Coprime.coprime_dvd_left hpm hcop
  have hck : Nat.Coprime (p ^ 3) k := Nat.Coprime.pow_left 3 hpk
  suffices h : p ^ 3 ∣ m * k from hck.dvd_of_dvd_mul_right h
  rw [hmk]
  by_cases hz : p ∣ z
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by norm_num : 3 ≤ 6)).trans (pow_dvd_pow_of_dvd hz 6)) D
  · have hpD : p ∣ D := by
      have : p ∣ D * z ^ 6 := hmk ▸ dvd_mul_of_dvd_left hpm k
      rcases (Nat.Prime.dvd_mul hpp).1 this with h | h
      · exact h
      · exact absurd (hpp.dvd_of_dvd_pow h) hz
    have h3 : p ^ 3 ∣ D := by
      by_contra h
      exact hz (hDz p (Nat.mem_primeFactors.2 ⟨hpp, hpD, hD.ne'⟩) h)
    exact dvd_mul_of_dvd_left h3 _

end OMA.E366R5Step

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R5.H1 := by
  unfold OMA.R_Erdos366_erdos_366_variants_weaker_R5.H1
  intro D z n hD hz hn heq hDz
  have hc : Nat.Coprime n (n + 1) := by simp
  exact ⟨OMA.E366R5Step.key n (n + 1) D z heq hc hD hDz,
    OMA.E366R5Step.key (n + 1) n D z (by rw [mul_comm]; exact heq) hc.symm hD hDz⟩
