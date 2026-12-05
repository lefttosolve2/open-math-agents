import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1
import Mathlib

/-!
Let `a, a + d, …, a + (k - 1) d` be primes with `d > 0`.

* `k ≤ a`: otherwise the term `a + a d = a (1 + d)` has index `a < k` and is composite.
* Every prime `q ≤ k - 1` divides `d`: otherwise `d` is invertible mod `q`, so some index `i < q`
  gives `q ∣ a + i d`; that term is a prime, hence equals `q`, but it is at least `a ≥ k > q`.
  So the primorial of `k - 1`, a product of distinct such primes, divides `d`.
* No prime `q ≤ k - 1` divides the prime `a ≥ k`, so `a` is coprime to that primorial.
-/

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R1.H1 := by
  intro a d k hk hd hP
  have ha : a.Prime := by simpa using hP 0 hk
  have hka : k ≤ a := by
    by_contra h
    rw [not_le] at h
    have hpa := hP a h
    have he : a + a * d = a * (1 + d) := by ring
    rw [he] at hpa
    exact Nat.not_prime_mul ha.one_lt.ne' (by omega) hpa
  have key : ∀ q, q.Prime → q ≤ k - 1 → q ∣ d := by
    intro q hq hqk
    by_contra hqd
    have := Fact.mk hq
    have hdu : (d : ZMod q) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    set i := ((-(a : ZMod q)) * (d : ZMod q)⁻¹).val with hi_def
    have hi : i < q := ZMod.val_lt _
    have hdiv : q ∣ a + i * d := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hi_def, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdu]
      ring
    have hprime := hP i (by omega)
    have hq_eq := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hdiv
    generalize i * d = t at hq_eq
    omega
  refine ⟨hka, ?_, ?_⟩
  · unfold primorial
    apply Finset.prod_primes_dvd
    · intro q hq
      exact (Finset.mem_filter.mp hq).2.prime
    · intro q hq
      obtain ⟨hr, hqp⟩ := Finset.mem_filter.mp hq
      rw [Finset.mem_range] at hr
      exact key q hqp (by omega)
  · unfold primorial
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hr, hqp⟩ := Finset.mem_filter.mp hq
    rw [Finset.mem_range] at hr
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp]
    intro hqa
    have := (Nat.prime_dvd_prime_iff_eq hqp ha).mp hqa
    omega
