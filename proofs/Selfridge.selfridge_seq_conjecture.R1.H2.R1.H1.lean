import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1
import Mathlib

namespace OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1

theorem seven_factor_count : H1 := by
  rintro ⟨n, hn, ps, es, hps, hprod⟩
  refine ⟨n, by omega, ?_⟩
  unfold Selfridge.fermatFactors
  rw [Nat.fermatNumber]
  have hsub : (2 ^ (2 ^ n) + 1).primeFactors ⊆ Finset.univ.image ps := by
    intro q hq
    obtain ⟨hqprime, hqdiv, _⟩ := Nat.mem_primeFactors.mp hq
    rw [hprod] at hqdiv
    obtain ⟨i, _, hqdivpow⟩ := (hqprime.prime.dvd_finsetProd_iff (fun i : Fin 7 => (ps i) ^ (es i))).mp hqdiv
    have hqdivps : q ∣ ps i := hqprime.dvd_of_dvd_pow hqdivpow
    have hqeq : q = ps i := (Nat.prime_dvd_prime_iff_eq hqprime (hps i).1).mp hqdivps
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hqeq.symm⟩
  calc
    (2 ^ (2 ^ n) + 1).primeFactors.card ≤ (Finset.univ.image ps).card :=
      Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = 7 := by simp

end OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.H1 :=
  OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.seven_factor_count
