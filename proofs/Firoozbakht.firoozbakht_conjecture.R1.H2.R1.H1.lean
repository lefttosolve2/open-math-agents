import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1

/-!
# The `rpow` bridge for Firoozbakht's conjecture

Step `Firoozbakht.firoozbakht_conjecture.R1.H2.R1.H1` (proved here).

The reduction `reductions/Firoozbakht.firoozbakht_conjecture.R1.H2.R1.lean` eliminates `ℝ`,
`Real.rpow` and division from Firoozbakht's conjecture and reduces it to the pure natural-number
power inequality

```lean
def H1 : Prop :=
  (∀ n : ℕ, 50 ≤ n → ((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2)) →
  (∀ n : ℕ, 50 ≤ n → Firoozbakht.firoozbakhtSeq (n + 1) < Firoozbakht.firoozbakhtSeq n)

theorem main : H1 → H2 → OMA.R_Firoozbakht_firoozbakht_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2
```

with `firoozbakhtSeq n = (n.nth Prime) ^ (1 / (n + 1) : ℝ)`.  This file proves `H1`.

Content:
* `nth_natPrime_eq_nth_prime` : the two prime predicates on `ℕ` (`Nat.Prime` in the hypothesis,
  the monoid-prime `Prime` in `firoozbakhtSeq`) enumerate the same sequence, so
  `n.nth Nat.Prime = n.nth Prime`.  Proved by strong induction from `Nat.nth_eq_sInf` and
  `Nat.prime_iff`.
* `rpow_compare` : if `0 < A`, `0 < B` and `A^(n+1) < B^(n+2)`, then
  `A^(1/(n+2)) < B^(1/(n+1))`.  Raising both sides to the positive power `P = (n+2)(n+1)`
  (`Real.rpow_mul`) turns them into `A^(n+1)` and `B^(n+2)` (`Real.rpow_natCast`), and
  `Real.rpow_lt_rpow_iff` transports the comparison back.
* `OMA.solution` assembles the two, with positivity of `p_n`, `p_{n+1}` from
  `Nat.prime_nth_prime` and `Nat.prime_iff`.
-/

open Firoozbakht

namespace OMA.FiroozbakhtRpow

/-- The two prime predicates on `ℕ` give the same `Nat.nth` enumeration. -/
lemma nth_natPrime_eq_nth_prime (n : ℕ) : n.nth Nat.Prime = n.nth Prime := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.nth_eq_sInf, Nat.nth_eq_sInf]
    congr 1
    ext x
    constructor
    · rintro ⟨hpx, hlt⟩
      refine ⟨Nat.prime_iff.mp hpx, fun k hk => ?_⟩
      rw [← ih k hk]
      exact hlt k hk
    · rintro ⟨hqx, hlt⟩
      refine ⟨Nat.prime_iff.mpr hqx, fun k hk => ?_⟩
      rw [ih k hk]
      exact hlt k hk

/-- Core `rpow` comparison: if `0 < A`, `0 < B` and `A^(n+1) < B^(n+2)`, then
`A^(1/(n+2)) < B^(1/(n+1))`. -/
lemma rpow_compare {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (n : ℕ)
    (h : A ^ (n + 1) < B ^ (n + 2)) :
    A ^ (1 / ((((n + 1 : ℕ)) : ℝ) + 1)) < B ^ (1 / ((n : ℝ) + 1)) := by
  have hD2 : (0 : ℝ) < ((((n + 1 : ℕ)) : ℝ)) + 1 := by positivity
  have hD1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set P : ℝ := ((((n + 1 : ℕ)) : ℝ) + 1) * ((n : ℝ) + 1) with hP
  have hPpos : (0 : ℝ) < P := by
    rw [hP]
    exact mul_pos hD2 hD1
  have eA : (1 / ((((n + 1 : ℕ)) : ℝ) + 1)) * P = ((n : ℝ) + 1) := by
    rw [hP]
    field_simp
  have eB : (1 / ((n : ℝ) + 1)) * P = ((((n + 1 : ℕ)) : ℝ) + 1) := by
    rw [hP]
    field_simp
  have hcastA : A ^ ((n : ℝ) + 1) = A ^ (n + 1) := by
    rw [show ((n : ℝ) + 1) = (((n + 1 : ℕ)) : ℝ) from by
      first | (push_cast; ring) | push_cast | rfl]
    rw [Real.rpow_natCast]
  have hcastB : B ^ ((((n + 1 : ℕ)) : ℝ) + 1) = B ^ (n + 2) := by
    rw [show ((((n + 1 : ℕ)) : ℝ) + 1) = (((n + 2 : ℕ)) : ℝ) from by
      first | (push_cast; ring) | push_cast | rfl]
    rw [Real.rpow_natCast]
  have lhs : (A ^ (1 / ((((n + 1 : ℕ)) : ℝ) + 1))) ^ P = A ^ (n + 1) := by
    rw [← Real.rpow_mul (le_of_lt hA), eA, hcastA]
  have rhs : (B ^ (1 / ((n : ℝ) + 1))) ^ P = B ^ (n + 2) := by
    rw [← Real.rpow_mul (le_of_lt hB), eB, hcastB]
  have key : (A ^ (1 / ((((n + 1 : ℕ)) : ℝ) + 1))) ^ P <
      (B ^ (1 / ((n : ℝ) + 1))) ^ P := by
    rw [lhs, rhs]
    exact h
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (le_of_lt hA) _)
    (Real.rpow_nonneg (le_of_lt hB) _) hPpos).mp key

end OMA.FiroozbakhtRpow

theorem OMA.solution :
    OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hAp : (0 : ℝ) < ((n + 1).nth Nat.Prime : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime (n + 1)).pos
  have hBp : (0 : ℝ) < (n.nth Nat.Prime : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have hA : (0 : ℝ) < ((n + 1).nth Prime : ℝ) := by
    rwa [OMA.FiroozbakhtRpow.nth_natPrime_eq_nth_prime] at hAp
  have hB : (0 : ℝ) < (n.nth Prime : ℝ) := by
    rwa [OMA.FiroozbakhtRpow.nth_natPrime_eq_nth_prime] at hBp
  -- Transport the hypothesis to the enumeration used by `firoozbakhtSeq`.
  have hR : ((n + 1).nth Nat.Prime : ℝ) ^ (n + 1) <
      (n.nth Nat.Prime : ℝ) ^ (n + 2) := by
    exact_mod_cast h n hn
  have hR' : ((n + 1).nth Prime : ℝ) ^ (n + 1) < (n.nth Prime : ℝ) ^ (n + 2) := by
    simpa only [OMA.FiroozbakhtRpow.nth_natPrime_eq_nth_prime] using hR
  have hthis := OMA.FiroozbakhtRpow.rpow_compare hA hB n hR'
  simp only [Firoozbakht.firoozbakhtSeq]
  exact hthis
