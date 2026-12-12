import OMAStatements.S_mo_347798

/-!
# Reduction mo-347798.R1: even and odd moduli

The progression `a + b n` (`b` squarefree, `gcd(a, b) = 1`) behaves differently according to the parity of `b`.

* If `b` is even, `a` is odd by coprimality, so every term is odd. `main` proves this, and the step
  `H1` only asks for a prime, non-pathological term.
* If `b` is odd, the terms alternate in parity, and oddness is a real constraint, kept in `H2`.

* `H1`: `b` even: some term `a + b n` is a non-pathological prime;
* `H2`: `b` odd: some term `a + b n` is an odd non-pathological prime.
-/

namespace OMA.R_mo_347798_R1

open OMA.S_mo_347798

/-- Even squarefree modulus: a non-pathological prime in the progression. -/
def H1 : Prop :=
  ∀ a b : ℕ, Squarefree b → Nat.Coprime a b → b % 2 = 0 →
    ∃ n : ℕ, (a + b * n).Prime ∧ ¬ IsPathological (a + b * n)

/-- Odd squarefree modulus: an odd non-pathological prime in the progression. -/
def H2 : Prop :=
  ∀ a b : ℕ, Squarefree b → Nat.Coprime a b → b % 2 = 1 →
    ∃ n : ℕ, (a + b * n).Prime ∧ Odd (a + b * n) ∧ ¬ IsPathological (a + b * n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_347798.main := by
  intro h1 h2 a b hsq hc
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · obtain ⟨n, hp, hnp⟩ := h1 a b hsq hc hb
    have ha : a % 2 = 1 := by
      by_contra h
      have h2a : 2 ∣ a := by omega
      have h2b : 2 ∣ b := by omega
      have := Nat.dvd_gcd h2a h2b
      rw [Nat.Coprime.gcd_eq_one hc] at this
      norm_num at this
    have hodd : Odd (a + b * n) :=
      (Nat.odd_iff.mpr ha).add_even ((Nat.even_iff.mpr hb).mul_right n)
    exact ⟨n, hp, hodd, hnp⟩
  · exact h2 a b hsq hc hb

end OMA.R_mo_347798_R1
