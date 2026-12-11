import OMAStatements.S_oeis_a252503

-- Reduction oeis-a252503.R1 of A252503: Smallest prime p such that Phi_n(p) is also prime, where Phi is the cyclotomic polynomial, or 0 if no such p exists.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a252503_R1

open Polynomial

/-- Prime values at prime arguments for odd indices greater than one. -/
def H1 : Prop := ∀ m : ℕ, 1 < m → Odd m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (cyclotomic m ℤ).eval (p : ℤ) = (q : ℤ)

/-- A prime quotient of the odd-index polynomial at two successive dyadic powers. -/
def H2 : Prop := ∀ m r : ℕ, 1 < m → Odd m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    (cyclotomic m ℤ).eval ((p : ℤ) ^ (2 ^ (r + 1))) =
      (q : ℤ) * (cyclotomic m ℤ).eval ((p : ℤ) ^ (2 ^ r))

open scoped Nat

private theorem fermat_primes (r : ℕ) (hr : r < 5) : (2 ^ (2 ^ r) + 1 : ℕ).Prime := by
  interval_cases r <;> norm_num

private theorem dyadic_values (r : ℕ) (hr : r ≤ 5) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (cyclotomic (2 ^ r) ℤ).eval (p : ℤ) = (q : ℤ) := by
  cases r with
  | zero =>
    exact ⟨3, 2, Nat.prime_three, Nat.prime_two, by norm_num [cyclotomic_one]⟩
  | succ r =>
    refine ⟨2, 2 ^ (2 ^ r) + 1, Nat.prime_two, fermat_primes r (by omega), ?_⟩
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]

private theorem eval_dyadic (m r : ℕ) (x : ℤ) :
    (cyclotomic (m * 2 ^ (r + 1)) ℤ).eval x = (cyclotomic (m * 2) ℤ).eval (x ^ (2 ^ r)) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have hd : 2 ∣ m * 2 ^ (r + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact dvd_mul_left _ _
    rw [show m * 2 ^ (r + 1 + 1) = (m * 2 ^ (r + 1)) * 2 by rw [pow_succ, mul_assoc],
      ← cyclotomic_expand_eq_cyclotomic Nat.prime_two hd ℤ, expand_eval, ih,
      ← pow_mul, ← pow_succ']

/-- The prime-value equation for the even index is a cross-multiplied equation
using only evaluations of its odd-part cyclotomic polynomial. -/
theorem eval_dyadic_mul {m : ℕ} (hm : Odd m) (r : ℕ) (x : ℤ) :
    (cyclotomic (m * 2 ^ (r + 1)) ℤ).eval x *
      (cyclotomic m ℤ).eval (x ^ (2 ^ r)) =
        (cyclotomic m ℤ).eval (x ^ (2 ^ (r + 1))) := by
  have hnd : ¬ 2 ∣ m := by simpa only [← even_iff_two_dvd, ← Nat.not_even_iff_odd] using hm
  have h := congrArg (fun P : ℤ[X] => P.eval (x ^ (2 ^ r)))
    (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hnd ℤ)
  rw [eval_dyadic, pow_succ, pow_mul]
  simpa only [expand_eval, eval_mul] using h.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252503.main := by
  intro h₁ h₂ n hn hallowed
  let r := n.factorization 2
  let m := n / 2 ^ r
  have hsplit : 2 ^ r * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hodd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  by_cases hone : m = 1
  · have heq : n = 2 ^ r := by simpa only [hone, mul_one] using hsplit.symm
    rw [heq]
    exact dyadic_values r (le_of_not_gt (fun h => hallowed r h heq))
  have hm : 1 < m := by
    have hpos := hodd.pos
    omega
  cases hr : r with
  | zero =>
    have heq : m = n := by simpa only [hr, pow_zero, one_mul] using hsplit
    rw [← heq]
    exact h₁ m hm hodd
  | succ s =>
    obtain ⟨p, q, hp, hq, hval⟩ := h₂ m s hm hodd
    have hbase : 1 < ((p : ℤ) ^ (2 ^ s)) :=
      one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by positivity : 2 ^ s ≠ 0)
    have hnonzero := (cyclotomic_pos' m hbase).ne'
    have heq : m * 2 ^ (s + 1) = n := by rw [mul_comm, ← hr]; exact hsplit
    have hmul := (eval_dyadic_mul hodd s (p : ℤ)).trans hval
    rw [heq] at hmul
    exact ⟨p, q, hp, hq, mul_right_cancel₀ hnonzero hmul⟩

private theorem allowed_of_odd_dvd {m n : ℕ} (hm : 1 < m) (hodd : Odd m) (hd : m ∣ n) :
    ∀ k : ℕ, 5 < k → n ≠ 2 ^ k := by
  intro k _ heq
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (heq ▸ hd)
  cases a with
  | zero => simp at ha; omega
  | succ a =>
    exact hodd.not_two_dvd_nat (by rw [ha, pow_succ]; exact dvd_mul_left _ _)

/-- The original conjecture also implies both odd-part prime-value conditions. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a252503.main) : H1 ∧ H2 := by
  constructor
  · intro m hm hodd
    exact h m (by omega) (allowed_of_odd_dvd hm hodd (dvd_refl m))
  · intro m r hm hodd
    obtain ⟨p, q, hp, hq, hval⟩ := h (m * 2 ^ (r + 1)) (by positivity)
      (allowed_of_odd_dvd hm hodd (dvd_mul_right _ _))
    exact ⟨p, q, hp, hq, by simpa only [hval] using (eval_dyadic_mul hodd r (p : ℤ)).symm⟩

end OMA.R_oeis_a252503_R1
