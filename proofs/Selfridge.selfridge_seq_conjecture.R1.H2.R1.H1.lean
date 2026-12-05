import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1
import Mathlib

/-!
Step Selfridge.selfridge_seq_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction
Selfridge.selfridge_seq_conjecture.R1.H2.R1.

If some Fermat number `2 ^ 2 ^ n + 1` with `n ≥ 13` is a product `∏ i : Fin 7, ps i ^ es i` of
seven prime powers, then some Fermat number with index above `12` has at most seven distinct prime
factors.

Proof. Take the same `n`. Every prime factor `q` of the product divides some `ps i ^ es i`, hence
divides the prime `ps i`, hence equals it. So the prime factors lie in the image of `ps` on
`Fin 7`, which has at most seven elements.
-/

theorem OMA.solution : OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.H1 := by
  rintro ⟨n, hn, ps, es, hps, hprod⟩
  refine ⟨n, by omega, ?_⟩
  unfold Selfridge.fermatFactors
  have hF : n.fermatNumber = ∏ i : Fin 7, ps i ^ es i := by
    unfold Nat.fermatNumber
    exact hprod
  rw [hF]
  calc (∏ i : Fin 7, ps i ^ es i).primeFactors.card
      ≤ (Finset.univ.image ps).card := by
        apply Finset.card_le_card
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        obtain ⟨i, -, hi⟩ := hqp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hq)
        have heq : q = ps i := (Nat.prime_dvd_prime_iff_eq hqp (hps i).1).1 (hqp.dvd_of_dvd_pow hi)
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, heq.symm⟩
    _ ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_image_le
    _ = 7 := by simp
