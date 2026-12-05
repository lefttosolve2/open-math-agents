import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1
import Mathlib

/-!
If `a, a + d, …, a + (k-1)d` are all prime with `d > 0`:
* `k ≤ a`: otherwise the term with index `a` is `a(1+d)`, composite.
* every prime `q < k` divides `d`: otherwise some index `i < q` has `q ∣ a + i d`
  (solve in `ZMod q`), forcing `a + i d = q < k ≤ a`. Hence `primorial (k-1) ∣ d`.
* `a` is coprime to every prime `q < k ≤ a`, since `a` is a prime different from `q`.
-/

namespace OMA.Erdos200H1

theorem exists_idx (q a d : ℕ) (hq : q.Prime) (hd : ¬ q ∣ d) :
    ∃ i < q, q ∣ a + i * d := by
  haveI := Fact.mk hq
  have hd0 : (d : ZMod q) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  refine ⟨((-(a : ZMod q)) * (d : ZMod q)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0]
  ring

end OMA.Erdos200H1

open OMA.Erdos200H1 in
theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R1.H1 := by
  intro a d k hk hd hp
  have ha : a.Prime := by simpa using hp 0 hk
  have hka : k ≤ a := by
    by_contra h
    have := hp a (by omega)
    rw [show a + a * d = a * (1 + d) by ring] at this
    exact Nat.not_prime_mul (by have := ha.two_le; omega) (by omega) this
  have hsmall : ∀ q ∈ Finset.filter Nat.Prime (Finset.range (k - 1 + 1)), q.Prime ∧ q < k := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    exact ⟨hq.2, by omega⟩
  refine ⟨hka, ?_, ?_⟩
  · unfold primorial
    apply Finset.prod_primes_dvd
    · intro q hq; exact (hsmall q hq).1.prime
    · intro q hq
      obtain ⟨hqp, hqk⟩ := hsmall q hq
      by_contra hqd
      obtain ⟨i, hi, hdvd⟩ := exists_idx q a d hqp hqd
      have hpr := hp i (by omega)
      have := (Nat.prime_dvd_prime_iff_eq hqp hpr).mp hdvd
      omega
  · unfold primorial
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hqp, hqk⟩ := hsmall q hq
    exact (Nat.coprime_primes ha hqp).mpr (by omega)
