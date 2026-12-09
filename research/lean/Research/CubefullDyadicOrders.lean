import Research.CubefullFactorization
import Mathlib.NumberTheory.Fermat

/-!
# Prime factors of cubefull dyadic shifts

Mathlib's multiplicative-order theorem `Nat.pow_pow_add_primeFactors_one_lt`
gives the residue class of every odd prime factor. For an even base all prime
factors are odd. Cubefullness then bounds their cubes by the value itself.
-/

namespace CubeCheck

/-- Every prime divisor of a dyadic shift of an even base is 1 modulo twice the exponent. -/
theorem dyadic_prime_mod {a t q : ℕ} (ha : Even a) (hq : q.Prime)
    (hd : q ∣ a ^ (2 ^ t) + 1) : q % (2 ^ (t + 1)) = 1 := by
  have hodd := (ha.pow_of_ne_zero (pow_ne_zero t two_ne_zero)).add_one
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq (hodd.ne_two_of_dvd_nat hd) hd
  have hm : 1 < (2 : ℕ) ^ (t + 1) := Nat.one_lt_pow (by omega) (by decide)
  rw [hk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm]

theorem dyadic_prime_gt {q t : ℕ} (hq : q.Prime) (hm : q % (2 ^ (t+1)) = 1) :
    2 ^ (t+1) < q := by
  by_contra! hle
  rcases hle.lt_or_eq with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hm
    exact hq.ne_one hm
  · simp [heq] at hm

/-- A positive cubefull dyadic shift has a prime in the prescribed class whose cube fits. -/
theorem cubefull_dyadic_prime_witness {a t : ℕ} (ha : Even a) (hpos : 0 < a)
    (hc : Cubefull (a ^ (2 ^ t) + 1)) :
    ∃ q : ℕ, q.Prime ∧ q % (2 ^ (t + 1)) = 1 ∧ q ^ 3 ∣ a ^ (2 ^ t) + 1 := by
  have hp : 0 < a ^ (2 ^ t) := pow_pos hpos _
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (n := a ^ (2 ^ t) + 1) (by omega)
  exact ⟨q, hq, dyadic_prime_mod ha hq hd, hc q (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩)⟩

/-- Cubefullness forces the cube of the least integer above 1 in the residue class to fit. -/
theorem cubefull_dyadic_size {a t : ℕ} (ha : Even a) (hpos : 0 < a)
    (hc : Cubefull (a ^ (2 ^ t) + 1)) : (2 ^ (t + 1) + 1) ^ 3 ≤ a ^ (2 ^ t) + 1 := by
  obtain ⟨q, hq, hm, hd⟩ := cubefull_dyadic_prime_witness ha hpos hc
  have hgt := dyadic_prime_gt hq hm
  exact (Nat.pow_le_pow_left hgt 3).trans (Nat.le_of_dvd (by positivity) hd)

private theorem size_fits_two_from_four (t : ℕ) (ht : 4 ≤ t) :
    (2 ^ (t + 1) + 1) ^ 3 ≤ (2 : ℕ) ^ (2 ^ t) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t _ ih =>
    calc
      (2 ^ (t + 1 + 1) + 1) ^ 3 ≤ ((2 ^ (t + 1) + 1) ^ 2) ^ 3 := by
        apply Nat.pow_le_pow_left
        rw [pow_succ 2 (t + 1)]
        nlinarith [Nat.zero_le (((2 : ℕ) ^ (t + 1)) ^ 2)]
      _ = ((2 ^ (t + 1) + 1) ^ 3) ^ 2 := by ring
      _ ≤ ((2 : ℕ) ^ (2 ^ t)) ^ 2 := Nat.pow_le_pow_left ih _
      _ = 2 ^ (2 ^ (t + 1)) := by rw [← pow_mul, pow_succ 2 t]

/-- Exact range excluded by the size inequality for positive even bases and positive levels. -/
theorem dyadic_size_obstruction_iff {a t : ℕ} (ha : Even a) (hpos : 0 < a) (ht : 0 < t) :
    a ^ (2 ^ t) + 1 < (2 ^ (t + 1) + 1) ^ 3 ↔
      (t = 1 ∧ a ≤ 10) ∨ (t = 2 ∧ a ≤ 4) ∨ (t = 3 ∧ a = 2) := by
  obtain ⟨k, hk⟩ := ha
  have ha2 : 2 ≤ a := by omega
  by_cases ht4 : 4 ≤ t
  · have bound := (size_fits_two_from_four t ht4).trans (Nat.pow_le_pow_left ha2 (2 ^ t))
    omega
  have ht3 : t ≤ 3 := by omega
  interval_cases t
  · norm_num
    constructor
    · intro h
      by_contra! hbad
      have hab : 12 ≤ a := by omega
      have := Nat.pow_le_pow_left hab 2
      norm_num at this
      omega
    · intro h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
  · norm_num
    constructor
    · intro h
      by_contra! hbad
      have hab : 6 ≤ a := by omega
      have := Nat.pow_le_pow_left hab 4
      norm_num at this
      omega
    · intro h
      have := Nat.pow_le_pow_left h 4
      norm_num at this
      omega
  · norm_num
    constructor
    · intro h
      by_contra! hbad
      have hab : 4 ≤ a := by omega
      have := Nat.pow_le_pow_left hab 8
      norm_num at this
      omega
    · rintro rfl
      decide

/-- Checking primality in the forced residue class strengthens the size test. -/
theorem dyadic_extra_non_cubefull {a t : ℕ} (ha : Even a) (hpos : 0 < a)
    (h : (t = 2 ∧ a ≤ 8) ∨ (t = 4 ∧ a = 2)) : ¬ Cubefull (a ^ (2 ^ t) + 1) := by
  intro hc
  obtain ⟨q, hq, hmod, hd⟩ := cubefull_dyadic_prime_witness ha hpos hc
  have hle := Nat.le_of_dvd (by positivity) hd
  rcases h with ⟨rfl, h8⟩ | ⟨rfl, rfl⟩
  · have h17 : 17 ≤ q := by
      by_contra! hlt
      have chk : ∀ j : Fin 17, j.val.Prime → j.val % 8 ≠ 1 := by decide +kernel
      exact chk ⟨q, hlt⟩ hq hmod
    have lower := Nat.pow_le_pow_left h17 3
    have upper := Nat.pow_le_pow_left h8 4
    norm_num at lower upper hle
    omega
  · have h97 : 97 ≤ q := by
      by_contra! hlt
      have chk : ∀ j : Fin 97, j.val.Prime → j.val % 32 ≠ 1 := by decide +kernel
      exact chk ⟨q, hlt⟩ hq hmod
    have lower := Nat.pow_le_pow_left h97 3
    norm_num at lower hle
    omega

end CubeCheck
