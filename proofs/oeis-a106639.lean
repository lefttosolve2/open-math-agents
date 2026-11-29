import OMAStatements.S_oeis_a106639
import Mathlib

/-!
Proof of the A106639 claim. For a prime p >= 14 write p = 12k + r with r in {1, 5, 7, 11}.
Then (p-1)*p*(p+1) is a product of seven factors, each at least 2:
* r = 1  (k >= 2): 2 * 2 * 3 * k * 2 * (6k+1) * p
* r = 5  (k >= 1): 2 * 2 * (3k+1) * 2 * 3 * (2k+1) * p
* r = 7  (k >= 1): 2 * 3 * (2k+1) * 2 * 2 * (3k+2) * p
* r = 11 (k >= 1): 2 * (6k+5) * 2 * 2 * 3 * (k+1) * p
so Omega of it is at least 7. The six primes up to 13 are checked directly.
-/

namespace OMA.A106639Proof

open ArithmeticFunction

theorem one_le (n : ℕ) (h : 2 ≤ n) : 1 ≤ cardFactors n := by
  rw [cardFactors_apply]
  apply List.length_pos_of_ne_nil
  rw [Ne, Nat.primeFactorsList_eq_nil]
  omega

theorem low (a b : ℕ) (ha : 2 ≤ a) (hb : 0 < b) : cardFactors b + 1 ≤ cardFactors (a * b) := by
  rw [cardFactors_mul (by omega) (by omega)]
  have := one_le a ha
  omega

theorem seven (a b c d e f g : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (he : 2 ≤ e) (hf : 2 ≤ f) (hg : 2 ≤ g) :
    7 ≤ cardFactors (a * (b * (c * (d * (e * (f * g)))))) := by
  have h1 := one_le g hg
  have h2 := low f g hf (by omega)
  have h3 := low e (f * g) he (by positivity)
  have h4 := low d (e * (f * g)) hd (by positivity)
  have h5 := low c (d * (e * (f * g))) hc (by positivity)
  have h6 := low b (c * (d * (e * (f * g)))) hb (by positivity)
  have h7 := low a (b * (c * (d * (e * (f * g))))) ha (by positivity)
  omega

theorem big (p : ℕ) (hp : p.Prime) (h14 : 14 ≤ p) : 7 ≤ cardFactors ((p - 1) * p * (p + 1)) := by
  have h2 : ¬ 2 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hr : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = p / 12 := ⟨_, rfl⟩
  rcases hr with hr | hr | hr | hr
  · have hp' : p = 12 * k + 1 := by omega
    have e : (p - 1) * p * (p + 1) = 2 * (2 * (3 * (k * (2 * ((6 * k + 1) * p))))) := by
      rw [show p - 1 = 12 * k by omega, show p + 1 = 12 * k + 2 by omega]
      ring
    rw [e]
    exact seven _ _ _ _ _ _ _ le_rfl le_rfl (by norm_num) (by omega) le_rfl (by omega) (by omega)
  · have hp' : p = 12 * k + 5 := by omega
    have e : (p - 1) * p * (p + 1) =
        2 * (2 * ((3 * k + 1) * (2 * (3 * ((2 * k + 1) * p))))) := by
      rw [show p - 1 = 12 * k + 4 by omega, show p + 1 = 12 * k + 6 by omega]
      ring
    rw [e]
    exact seven _ _ _ _ _ _ _ le_rfl le_rfl (by omega) le_rfl (by norm_num) (by omega) (by omega)
  · have hp' : p = 12 * k + 7 := by omega
    have e : (p - 1) * p * (p + 1) =
        2 * (3 * ((2 * k + 1) * (2 * (2 * ((3 * k + 2) * p))))) := by
      rw [show p - 1 = 12 * k + 6 by omega, show p + 1 = 12 * k + 8 by omega]
      ring
    rw [e]
    exact seven _ _ _ _ _ _ _ le_rfl (by norm_num) (by omega) le_rfl le_rfl (by omega) (by omega)
  · have hp' : p = 12 * k + 11 := by omega
    have e : (p - 1) * p * (p + 1) =
        2 * ((6 * k + 5) * (2 * (2 * (3 * ((k + 1) * p))))) := by
      rw [show p - 1 = 12 * k + 10 by omega, show p + 1 = 12 * k + 12 by omega]
      ring
    rw [e]
    exact seven _ _ _ _ _ _ _ le_rfl (by omega) le_rfl le_rfl (by norm_num) (by omega) (by omega)

end OMA.A106639Proof

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a106639.main := by
  intro p
  constructor
  · rintro ⟨⟨hp, -⟩, hlt⟩
    by_cases h14 : 14 ≤ p
    · have := OMA.A106639Proof.big p hp h14
      omega
    · have h2 := hp.two_le
      interval_cases p <;> first | decide | norm_num at hp
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [OMA.S_oeis_a106639.distinguished, cardFactors_apply, Nat.primeFactorsList_ofNat] <;>
      norm_num
