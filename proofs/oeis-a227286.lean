import OMAStatements.S_oeis_a227286
import Mathlib

open OMA.S_oeis_a227286

/-!
Proof (true).
* Existence: `14933623 + 30030 i` is prime for `i = 0, ..., 12` (found by a sieve; each primality
  is checked by `norm_num`).
* Minimality: let `p + i d` (`i < 13`) be primes with `0 < d < 30030`.  If a prime `q ≤ 13` does
  not divide `d`, some `i < q` has `q ∣ p + i d`, so `p + i d = q`; if also `i + q < 13` then
  `p + (i + q) d = q (1 + d)` would be a composite term.  This forces `2, 3, 5 ∣ d`, then `7 ∣ d`
  (else `p + 6 d = 7`), then `11 ∣ d` (else `p + i d = 11` with `i ≥ 2`, `d ≥ 30`).  If `13 ∣ d`
  then `30030 ∣ d`.  Otherwise `p = 13` and `d = 2310 k` with `1 ≤ k ≤ 12`; each such progression
  has an explicit composite term.
-/

namespace HV12ap

theorem exists_dvd (q p d : ℕ) (hq : q.Prime) (hqd : ¬ q ∣ d) : ∃ i < q, q ∣ p + i * d := by
  haveI := Fact.mk hq
  have hd0 : (d : ZMod q) ≠ 0 := fun h => hqd ((ZMod.natCast_eq_zero_iff d q).mp h)
  set x : ZMod q := -(p : ZMod q) * (d : ZMod q)⁻¹
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  first
    | done
    | simp [x, hd0]

theorem key (p d : ℕ) (hp : ∀ i < 13, (p + i * d).Prime) (q : ℕ) (hq : q.Prime) (hq13 : q ≤ 13)
    (hqd : ¬ q ∣ d) : ∃ i < q, p + i * d = q ∧ 13 ≤ i + q := by
  obtain ⟨i, hi, hdv⟩ := exists_dvd q p d hq hqd
  have hTi : p + i * d = q := ((Nat.prime_dvd_prime_iff_eq hq (hp i (by omega))).mp hdv).symm
  refine ⟨i, hi, hTi, ?_⟩
  by_contra hlt
  push Not at hlt
  have h := hp (i + q) hlt
  have e : p + (i + q) * d = q * (1 + d) := by rw [add_mul, ← add_assoc, hTi]; ring
  rw [e] at h
  exact Nat.not_prime_mul (Nat.Prime.ne_one hq) (by
    intro h1
    have : d = 0 := by omega
    exact hqd (this ▸ dvd_zero q)) h

set_option maxHeartbeats 4000000 in
theorem ex_ap : ∀ i < 13, (14933623 + i * 30030).Prime := by
  intro i hi
  interval_cases i <;> norm_num

end HV12ap

open HV12ap in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227286.main := by
  constructor
  · exact ⟨by norm_num, 14933623, ex_ap⟩
  · rintro d ⟨hd, p, hp⟩
    by_contra hlt
    push Not at hlt
    have h2 : 2 ∣ d := by
      by_contra h
      obtain ⟨i, hi, -, hge⟩ := key p d hp 2 Nat.prime_two (by norm_num) h
      omega
    have h3 : 3 ∣ d := by
      by_contra h
      obtain ⟨i, hi, -, hge⟩ := key p d hp 3 Nat.prime_three (by norm_num) h
      omega
    have h5 : 5 ∣ d := by
      by_contra h
      obtain ⟨i, hi, -, hge⟩ := key p d hp 5 Nat.prime_five (by norm_num) h
      omega
    have hp2 : 2 ≤ p := by have := (hp 0 (by norm_num)).two_le; simpa using this
    have h6 : 2 * 3 ∣ d := Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 2 3 by norm_num) h2 h3
    have h30 : 2 * 3 * 5 ∣ d := Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 6 5 by norm_num) h6 h5
    have hd30 : 30 ≤ d := Nat.le_of_dvd hd h30
    have h7 : 7 ∣ d := by
      by_contra h
      obtain ⟨i, hi, hT, hge⟩ := key p d hp 7 (by norm_num) (by norm_num) h
      have hi6 : i = 6 := by omega
      subst hi6
      omega
    have h11 : 11 ∣ d := by
      by_contra h
      obtain ⟨i, hi, hT, hge⟩ := key p d hp 11 (by norm_num) (by norm_num) h
      have : 2 * d ≤ i * d := Nat.mul_le_mul_right d (by omega)
      have : 30 ≤ d := hd30
      omega
    have h210 : 2 * 3 * 5 * 7 ∣ d :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 30 7 by norm_num) h30 h7
    have h2310 : 2310 ∣ d :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 210 11 by norm_num) h210 h11
    have hd2310 : 2310 ≤ d := Nat.le_of_dvd hd h2310
    by_cases h13 : 13 ∣ d
    · have h30030 : 2310 * 13 ∣ d :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 2310 13 by norm_num) h2310 h13
      have := lt_of_le_of_lt (Nat.le_of_dvd hd h30030) hlt
      norm_num at this
    · obtain ⟨i, hi, hT, -⟩ := key p d hp 13 (by norm_num) le_rfl h13
      have hi0 : i = 0 := by
        by_contra hne
        have : d ≤ i * d := Nat.le_mul_of_pos_left d (by omega)
        omega
      subst hi0
      simp only [zero_mul, add_zero] at hT
      subst hT
      obtain ⟨k, rfl⟩ := h2310
      have hk : k < 13 := by omega
      have hk1 : 1 ≤ k := by omega
      interval_cases k
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 4 (by norm_num); norm_num at this
      · have := hp 6 (by norm_num); norm_num at this
      · have := hp 3 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 1 (by norm_num); norm_num at this
      · have := hp 5 (by norm_num); norm_num at this
      · have := hp 2 (by norm_num); norm_num at this
