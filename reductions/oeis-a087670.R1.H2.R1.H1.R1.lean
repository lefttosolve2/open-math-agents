import OMAReductions.R_oeis_a087670_R1_H2_R1
import Mathlib.Analysis.SpecificLimits.Basic

/-!
For any odd d > 1, nearly all exponents of original inputs d*2^a
eventually cancel a factor of d. For a prime-power denominator, such
a cancellation means that the prime divides the current numerator.
The same prime then divides the numerator at every later iterate
still written with that fixed denominator.
-/

namespace OMA.R_oeis_a087670_R1_H2_R1_H1_R1

open OMA.S_oeis_a087670 Filter Topology

/-- Use cancellation along a known trajectory and certify natural
density zero of the exceptional dyadic exponents for every odd denominator. -/
def H1 : Prop :=
  (∀ p e u : ℕ, p.Prime → ¬ p ∣ u →
    (∃ a k j v : ℕ, b (p^e*2^a) k = (u : ℚ)/(p^e : ℕ) ∧
      b (p^e*2^a) j = (v : ℚ)/(p^e : ℕ) ∧ p ∣ v) →
    ∃ t : ℕ, (((fun v : ℕ => v*(v/p^e))^[t] u)/p^e)%p = 0) ∧
  (∀ d : ℕ, 1 < d → Odd d →
    Tendsto (fun N => (Nat.card {a : Fin N //
      ∀ k u : ℕ, b (d*2^a.val) k = (u : ℚ)/d → Nat.Coprime d u} : ℝ)/N) atTop (𝓝 0))

/-- Remaining fractions with a prime-power denominator. None of their
dyadic origins is already known to cancel the relevant prime. -/
def H2 : Prop :=
  ∀ p e u : ℕ, p.Prime → Odd p → 2 ≤ e → Nat.Coprime u (p^e) →
    (∃ n k : ℕ, 0 < n ∧ b n k = (u : ℚ)/(p^e : ℕ)) →
    (¬ ∃ a k j v : ℕ, b (p^e*2^a) k = (u : ℚ)/(p^e : ℕ) ∧
      b (p^e*2^a) j = (v : ℚ)/(p^e : ℕ) ∧ p ∣ v) →
    ∃ t : ℕ, (((fun v : ℕ => v*(v/p^e))^[t] u)/p^e)%p = 0

theorem main : H1 → H2 → OMA.R_oeis_a087670_R1_H2_R1.H1 := by
  intro resolved remaining p e u hp ho he hcop hr
  by_cases hs : ∃ a k j v : ℕ, b (p^e*2^a) k = (u : ℚ)/(p^e : ℕ) ∧
    b (p^e*2^a) j = (v : ℚ)/(p^e : ℕ) ∧ p ∣ v
  · have hnot : ¬ p ∣ u := by
      intro hup
      have hpd : p ∣ p^e := dvd_pow_self p (by omega)
      have hg := Nat.dvd_gcd hup hpd
      change Nat.gcd u (p^e) = 1 at hcop
      rw [hcop] at hg
      exact hp.not_dvd_one hg
    exact resolved.1 p e u hp hnot hs
  · exact remaining p e u hp ho he hcop hr hs

end OMA.R_oeis_a087670_R1_H2_R1_H1_R1
