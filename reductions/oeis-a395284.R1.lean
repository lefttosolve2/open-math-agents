import OMAStatements.S_oeis_a395284

-- Reduction oeis-a395284.R1 of A395284: Smallest semiprime that produces a chain of exactly n semiprimes when repeatedly replacing m=p*q (with primes p<=q) by the decimal
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a395284_R1

open OMA.S_oeis_a395284 (IsSemiprime HasChainLength concatStep)

/-- Arbitrarily long strings of factor pairs with a common decimal width for their larger
factors. Once the smaller factors and width are fixed, the transition equations are linear
in the larger factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (d : ℕ) (p q : ℕ → ℕ),
    (∀ i < n, (p i).Prime ∧ (q i).Prime ∧ p i ≤ q i ∧
      (Nat.digits 10 (q i)).length = d) ∧
    (∀ i : ℕ, i + 1 < n → q i + 10 ^ d * p i = p (i + 1) * q (i + 1))

/-- No semiprime starts an orbit consisting entirely of semiprimes forever. -/
def H2 : Prop :=
  ∀ m : ℕ, IsSemiprime m → ∃ j : ℕ, ¬ IsSemiprime (concatStep^[j] m)

theorem concatStep_of_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    concatStep (p * q) = q + 10 ^ (Nat.digits 10 q).length * p := by
  have hfour : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  have hne : p * q ≠ 1 := by omega
  have hminPrime := Nat.minFac_prime hne
  have hmin : (p * q).minFac = p := by
    rcases hminPrime.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hd | hd
    · exact (Nat.prime_dvd_prime_iff_eq hminPrime hp).mp hd
    · have heq := (Nat.prime_dvd_prime_iff_eq hminPrime hq).mp hd
      have hle := Nat.minFac_le_of_dvd hp.two_le (show p ∣ p * q from ⟨q, rfl⟩)
      exact le_antisymm hle (heq.symm ▸ hpq)
  rw [concatStep, hmin, Nat.mul_div_cancel_left _ hp.pos, Nat.ofDigits_digits_append_digits]

theorem self_lt_concatStep {m : ℕ} (hm : IsSemiprime m) : m < concatStep m := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hm
  have growth {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
      a * b < concatStep (a * b) := by
    rw [concatStep_of_factors ha hb hab]
    have hwidth := Nat.lt_base_pow_length_digits (b := 10) (m := b) (by decide)
    calc
      a * b = b * a := Nat.mul_comm _ _
      _ < 10 ^ (Nat.digits 10 b).length * a := Nat.mul_lt_mul_of_pos_right hwidth ha.pos
      _ ≤ b + 10 ^ (Nat.digits 10 b).length * a := Nat.le_add_left _ _
  rcases le_total p q with h | h
  · exact growth hp hq h
  · simpa only [Nat.mul_comm p q] using growth hq hp h

private theorem iterate_eq_products {n d : ℕ} {p q : ℕ → ℕ}
    (hprime : ∀ i < n, (p i).Prime ∧ (q i).Prime ∧ p i ≤ q i ∧
      (Nat.digits 10 (q i)).length = d)
    (hstep : ∀ i : ℕ, i + 1 < n → q i + 10 ^ d * p i = p (i + 1) * q (i + 1)) :
    ∀ i < n, concatStep^[i] (p 0 * q 0) = p i * q i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      have hin : i < n := Nat.lt_of_succ_lt hi
      obtain ⟨hp, hq, hle, hd⟩ := hprime i hin
      rw [Function.iterate_succ_apply', ih hin, concatStep_of_factors hp hq hle, hd]
      exact hstep i hi

/-- A suffix starting `j - n` steps into a chain that first exits at `j` has exact length `n`. -/
private theorem suffix_has_length {m j n : ℕ}
    (hbefore : ∀ i < j, IsSemiprime (concatStep^[i] m))
    (hstop : ¬ IsSemiprime (concatStep^[j] m)) (hnj : n ≤ j) :
    HasChainLength (concatStep^[j - n] m) n := by
  constructor
  · intro i hi
    rw [← Function.iterate_add_apply]
    exact hbefore (i + (j - n)) (by omega)
  · rw [← Function.iterate_add_apply, show n + (j - n) = j by omega]
    exact hstop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395284.main := by
  classical
  intro hprefix hexit n hn
  obtain ⟨d, p, q, hprime, hstep⟩ := hprefix n hn
  have hbefore : ∀ i < n, IsSemiprime (concatStep^[i] (p 0 * q 0)) := by
    intro i hi
    rw [iterate_eq_products hprime hstep i hi]
    exact ⟨p i, q i, (hprime i hi).1, (hprime i hi).2.1, rfl⟩
  have hstart : IsSemiprime (p 0 * q 0) := hbefore 0 (by omega)
  have hex := hexit (p 0 * q 0) hstart
  let j := Nat.find hex
  have hstop : ¬ IsSemiprime (concatStep^[j] (p 0 * q 0)) := Nat.find_spec hex
  have hnj : n ≤ j := by
    by_contra! h
    exact hstop (hbefore j h)
  have hall : ∀ i < j, IsSemiprime (concatStep^[i] (p 0 * q 0)) := by
    intro i hi
    by_contra h
    exact Nat.find_min hex hi h
  have hlen := suffix_has_length hall hstop hnj
  exact ⟨_, hlen.1 0 (by omega), hlen⟩

end OMA.R_oeis_a395284_R1
