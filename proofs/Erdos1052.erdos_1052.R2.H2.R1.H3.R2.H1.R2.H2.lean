import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R2.H2
-- Credit: @dogaozden

theorem OpusE_oc_le {t : ℕ} (ht : 3 ≤ t) (hto : Odd t) :
    2 * ordCompl[2] (1 + t) ≤ 1 + t := by
  have h2 : 2 ∣ 1 + t := by obtain ⟨k, hk⟩ := hto; exact ⟨k + 1, by omega⟩
  have hn0 : 1 + t ≠ 0 := by omega
  have hv : 1 ≤ (1 + t).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 h2
  have hpos := Nat.ordCompl_pos 2 hn0
  have heq := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
  have hp : 2 ≤ 2 ^ (1 + t).factorization 2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (1 + t).factorization 2 := Nat.pow_le_pow_right (by norm_num) hv
  nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R2.H2 := by
  intro c0 hc a S
  dsimp only
  intro ha hSu hS heq
  have h2b : 2 ∣ 2 ^ a * c0 := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c0
  have hS3 : ∀ s ∈ S, 3 ≤ s := fun s hs => (Finset.mem_Icc.mp (hSu hs)).1
  have hSo : ∀ s ∈ S, Odd s := fun s hs =>
    (hS s hs).1.odd_of_ne_two (by have := hS3 s hs; omega)
  refine ⟨?_, ?_⟩
  · set L := ∏ t ∈ S, ordCompl[2] (1 + t) with hL
    have h1 : L ∣ ∏ q ∈ S, (1 + q) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun t _ => Nat.ordCompl_dvd (1 + t) 2)
    have h2 : L ∣ 2 ^ (a + 1) * (c0 * ∏ q ∈ S, q) := by
      have : 2 ^ (a + 1) * (c0 * ∏ q ∈ S, q) = 2 * (2 ^ a * c0) * ∏ q ∈ S, q := by ring
      rw [this, ← heq]
      exact h1.trans (dvd_mul_left _ _)
    have hcop : Nat.Coprime L (2 ^ (a + 1)) := by
      apply Nat.Coprime.symm
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro t ht
      exact Nat.coprime_ordCompl Nat.prime_two (by have := hS3 t ht; omega)
    exact hcop.dvd_of_dvd_mul_left h2
  · intro t ht
    have := OpusE_oc_le (hS3 t ht) (hSo t ht)
    have := hS3 t ht
    exact ⟨by omega, by omega⟩
