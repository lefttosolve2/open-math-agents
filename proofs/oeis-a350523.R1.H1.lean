import OMAReductions.R_oeis_a350523_R1

namespace OMA.A350523FiniteCheck

open OMA.S_oeis_a350523

/-- `loop k i f s`: with `f = i!` and `s = !i`, checks `!j % j ≠ 0` for `i ≤ j < i + k`. -/
def loop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, i, f, s =>
    cond (Nat.beq (s % i) 0) false (loop k (i + 1) (f * (i + 1)) (s + f))

lemma loop_spec : ∀ k i : ℕ, loop k i i.factorial (leftFactorial i) = true →
    ∀ n, i ≤ n → n < i + k → leftFactorial n % n ≠ 0 := by
  intro k
  induction k with
  | zero => intro i _ n h1 h2; omega
  | succ k ih =>
    intro i h n h1 h2
    rw [loop] at h
    cases hb : Nat.beq (leftFactorial i % i) 0 with
    | true => rw [hb] at h; simp at h
    | false =>
      rw [hb] at h
      simp only [cond_false] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · intro h0
        rw [h0] at hb
        simp at hb
      · have e1 : i.factorial * (i + 1) = (i + 1).factorial := by
          rw [Nat.factorial_succ, Nat.mul_comm]
        have e2 : leftFactorial i + i.factorial = leftFactorial (i + 1) := by
          unfold leftFactorial
          rw [Finset.sum_range_succ]
        rw [e1, e2] at h
        exact ih (i + 1) h n h3 (by omega)

lemma run : loop 49998 3 6 4 = true := by decide +kernel

end OMA.A350523FiniteCheck

theorem OMA.solution : OMA.R_oeis_a350523_R1.H1 := by
  intro p hp hp2 hp50 hdiv
  have h3 : 3 ≤ p := by
    have h2le : 2 ≤ p := hp.two_le
    omega
  have h : OMA.A350523FiniteCheck.loop 49998 3 (Nat.factorial 3)
      (OMA.S_oeis_a350523.leftFactorial 3) = true := by
    have e1 : Nat.factorial 3 = 6 := by decide
    have e2 : OMA.S_oeis_a350523.leftFactorial 3 = 4 := by decide
    rw [e1, e2]
    exact OMA.A350523FiniteCheck.run
  have hne : OMA.S_oeis_a350523.leftFactorial p % p ≠ 0 :=
    OMA.A350523FiniteCheck.loop_spec 49998 3 h p h3 (by omega)
  exact hne (Nat.mod_eq_zero_of_dvd hdiv)
