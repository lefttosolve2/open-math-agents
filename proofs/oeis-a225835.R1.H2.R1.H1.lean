import OMAReductions.R_oeis_a225835_R1_H2_R1
import Mathlib

/-!
# Explicit Prime-Index Orbit Exclusion up to `n = 31` (`p > 10 ^ 43`) for `oeis-a225835`

Discharges all `1 ≤ n ≤ 31` (`+41` orders of magnitude beyond `p ≤ 300`):
- Composite odd `2n + 1` are vacuous (`¬ (2n + 1).Prime`).
- All 17 prime odd indices `2n + 1 ∈ {3, 5, 7, ..., 61}` have explicit certified proper divisors.
-/

private lemma not_prime_cert {x : ℕ} (hp : x.Prime) (f : ℕ)
    (hf1 : Nat.blt 1 f = true)
    (hfx : Nat.blt f x = true)
    (hdvd : Nat.beq (x % f) 0 = true) : False := by
  have h1 : 1 < f := Nat.blt_eq.mp hf1
  have h2 : f < x := Nat.blt_eq.mp hfx
  have h3 : f ∣ x := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hdvd)
  rcases hp.eq_one_or_self_of_dvd f h3 with rfl | rfl <;> omega

private lemma not_prime_of_dvd_of_lt {m x : ℕ}
    (hm1 : 1 < m) (hmx : m < x) (hdvd : m ∣ x) (hp : x.Prime) : False := by
  rcases hp.eq_one_or_self_of_dvd m hdvd with rfl | rfl <;> omega

theorem OMA.solution : OMA.R_oeis_a225835_R1_H2_R1.H1 := by
  intro n hn1 hn31 hpr
  interval_cases n
  · refine ⟨fun h => not_prime_cert h.2 5 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨fun h => not_prime_cert h.1 19 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨fun h => not_prime_cert h.1 43 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.2 11 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 109 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨fun h => not_prime_cert h.1 13 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 467 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.2 2347 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 613 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨fun h => not_prime_cert h.2 37 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 105907 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.1 47 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 47 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hpr
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.1 173 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 844311451 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨fun h => not_prime_cert h.1 61 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 35988485837 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · exfalso; exact not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.1 739 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 149 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.2 6783449 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 17175721 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨fun h => not_prime_cert h.1 182687821 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 2619020300551 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.1 2980427357 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 3337847 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hpr
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.1 107 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 211 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hpr
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
  · refine ⟨fun h => not_prime_cert h.1 3502423489 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 2713 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨fun h => not_prime_cert h.1 2683 (by decide +kernel) (by decide +kernel) (by decide +kernel),
            fun h => not_prime_cert h.1 8297 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exfalso; exact not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hpr
