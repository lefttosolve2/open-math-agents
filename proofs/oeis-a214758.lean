import OMAStatements.S_oeis_a214758
import Mathlib

/-!
Disproof of the conjecture in OEIS A214758, with the counterexample given in the entry
(Charles R Greathouse IV, Dec 08 2014): 46657 = (29341 + 63973)/2.

29341 = 13 * 37 * 61, 46657 = 13 * 37 * 97 and 63973 = 7 * 13 * 19 * 37 are squarefree and
satisfy Korselt's criterion (p - 1 divides n - 1 for each prime factor p), so they are
Carmichael numbers: Fermat's little theorem gives b^(n-1) = 1 modulo each prime factor,
and the Chinese remainder theorem combines these. But 29341 does not divide 46657.
-/

namespace OMA.A214758Disproof

open OMA.S_oeis_a214758

/-- Fermat step of Korselt's criterion: modulo a prime factor `p` with `p - 1 ∣ n - 1`. -/
theorem fermat_step {b n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hb : Nat.Coprime b n)
    (hd : p - 1 ∣ n - 1) : b ^ (n - 1) ≡ 1 [MOD p] := by
  have hbp : Nat.Coprime b p := Nat.Coprime.coprime_dvd_right hpn hb
  have h := Nat.ModEq.pow_totient hbp
  rw [Nat.totient_prime hp] at h
  obtain ⟨k, hk⟩ := hd
  rw [hk, pow_mul]
  simpa using h.pow k

theorem mod_one {b n : ℕ} (hn : 1 < n) (h : b ^ (n - 1) ≡ 1 [MOD n]) :
    b ^ (n - 1) % n = 1 := by
  rw [h]; exact Nat.mod_eq_of_lt hn

/-- Korselt for three distinct primes. -/
theorem korselt3 (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : Nat.Coprime p q) (hpqr : Nat.Coprime (p * q) r)
    (h1 : p - 1 ∣ p * q * r - 1) (h2 : q - 1 ∣ p * q * r - 1) (h3 : r - 1 ∣ p * q * r - 1)
    (hn : 1 < p * q * r) (b : ℕ) (hb : Nat.Coprime b (p * q * r)) :
    b ^ (p * q * r - 1) % (p * q * r) = 1 := by
  apply mod_one hn
  have e1 := fermat_step hp (Dvd.intro (q * r) (by ring)) hb h1
  have e2 := fermat_step hq (Dvd.intro (p * r) (by ring)) hb h2
  have e3 := fermat_step hr (Dvd.intro_left _ rfl) hb h3
  have e12 := (Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨e1, e2⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul hpqr).mp ⟨e12, e3⟩

/-- Korselt for four distinct primes. -/
theorem korselt4 (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : Nat.Coprime p q) (hpqr : Nat.Coprime (p * q) r) (hpqrs : Nat.Coprime (p * q * r) s)
    (h1 : p - 1 ∣ p * q * r * s - 1) (h2 : q - 1 ∣ p * q * r * s - 1)
    (h3 : r - 1 ∣ p * q * r * s - 1) (h4 : s - 1 ∣ p * q * r * s - 1)
    (hn : 1 < p * q * r * s) (b : ℕ) (hb : Nat.Coprime b (p * q * r * s)) :
    b ^ (p * q * r * s - 1) % (p * q * r * s) = 1 := by
  apply mod_one hn
  have e1 := fermat_step hp (Dvd.intro (q * r * s) (by ring)) hb h1
  have e2 := fermat_step hq (Dvd.intro (p * r * s) (by ring)) hb h2
  have e3 := fermat_step hr (Dvd.intro (p * q * s) (by ring)) hb h3
  have e4 := fermat_step hs (Dvd.intro_left _ rfl) hb h4
  have e12 := (Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨e1, e2⟩
  have e123 := (Nat.modEq_and_modEq_iff_modEq_mul hpqr).mp ⟨e12, e3⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul hpqrs).mp ⟨e123, e4⟩

theorem c29341 : IsCarmichael 29341 := by
  rw [show (29341 : ℕ) = 13 * 37 * 61 by norm_num]
  refine ⟨by norm_num, by norm_num, fun b hb => ?_⟩
  have := korselt3 13 37 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) b hb
  exact this

theorem c46657 : IsCarmichael 46657 := by
  rw [show (46657 : ℕ) = 13 * 37 * 97 by norm_num]
  refine ⟨by norm_num, by norm_num, fun b hb => ?_⟩
  have := korselt3 13 37 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) b hb
  exact this

theorem c63973 : IsCarmichael 63973 := by
  rw [show (63973 : ℕ) = 7 * 13 * 19 * 37 by norm_num]
  refine ⟨by norm_num, by norm_num, fun b hb => ?_⟩
  have := korselt4 7 13 19 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) b hb
  exact this

end OMA.A214758Disproof

open OMA.A214758Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214758.main) := by
  intro h
  have := (h 46657 29341 63973 c46657 c29341 c63973 (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this
