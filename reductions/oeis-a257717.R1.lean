import OMAStatements.S_oeis_a257717

-- Reduction oeis-a257717.R1 of A257717: a(n) is the smallest odd-indexed prime not included earlier such that a(n) + a(n-1) + a(n-2) is a prime, beginning with a(1) = 5 a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a257717: the odd primes up to 300, well-definedness, and the open rest

The target says the two greedy history lists `build 0 5 11` (A257717, odd-indexed primes) and `build 1 3 7`
(A257716, even-indexed primes) together contain exactly the odd primes. This is the same conjecture as
`oeis-a257716`, and the split follows `oeis-a257716.R1`.

* `H1` (finite, provable): every odd prime `p ≤ 300` occurs. The first `40` steps of each sequence already
  cover them; all terms involved are at most `509`, so the kernel can check every greedy step.
* `H2` (open): at every step both greedy candidate sets are nonempty, i.e. there is a prime of the right index
  parity, not used before, whose sum with the last two terms is prime. This is a prime-pair existence
  statement for each step.
* `H3` (open): every odd prime above `300` occurs (surjectivity of the greedy construction).

`main` proves from `H2`, by induction on the number of steps, that every element of both lists is an odd prime:
the new term lies in its candidate set (`Nat.sInf_mem`), and it is not `2` because `2 + x + y` is even and
larger than `2` when the last two terms `x, y` are odd primes. With `H1` and `H3` this gives the set equality.
-/

namespace OMA.R_oeis_a257717_R1

open OMA.S_oeis_a257717

/-- Every odd prime up to `300` occurs in one of the two history lists. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 300 → ∃ n, p ∈ build 0 5 11 n ∨ p ∈ build 1 3 7 n

/-- At every step both greedy candidate sets are nonempty. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∃ p : ℕ, p.Prime ∧ Nat.count Nat.Prime p % 2 = 0 ∧ p ∉ build 0 5 11 n ∧
      (p + (build 0 5 11 n).getD 0 0 + (build 0 5 11 n).getD 1 0).Prime) ∧
    (∃ p : ℕ, p.Prime ∧ Nat.count Nat.Prime p % 2 = 1 ∧ p ∉ build 1 3 7 n ∧
      (p + (build 1 3 7 n).getD 0 0 + (build 1 3 7 n).getD 1 0).Prime)

/-- Every odd prime above `300` occurs in one of the two history lists. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → 300 < p → ∃ n, p ∈ build 0 5 11 n ∨ p ∈ build 1 3 7 n

/-- The history list always has at least two entries. -/
private theorem build_cons2 (e s0 s1 : ℕ) :
    ∀ n, ∃ x y : ℕ, ∃ t : List ℕ, build e s0 s1 n = x :: y :: t := by
  intro n
  induction n with
  | zero => exact ⟨s1, s0, [], rfl⟩
  | succ n ih =>
    obtain ⟨x, y, t, h⟩ := ih
    rw [build, h]
    exact ⟨_, x, y :: t, rfl⟩

/-- If the candidate set is nonempty at every step and the start values are odd primes, every element of the
history list is an odd prime. -/
private theorem odd_prime_of_mem {e s0 s1 : ℕ} (h0 : s0.Prime ∧ s0 ≠ 2) (h1 : s1.Prime ∧ s1 ≠ 2)
    (hne : ∀ n, ∃ p : ℕ, p.Prime ∧ Nat.count Nat.Prime p % 2 = e ∧ p ∉ build e s0 s1 n ∧
      (p + (build e s0 s1 n).getD 0 0 + (build e s0 s1 n).getD 1 0).Prime) :
    ∀ n, ∀ q ∈ build e s0 s1 n, q.Prime ∧ q ≠ 2 := by
  intro n
  induction n with
  | zero =>
    intro q hq
    simp only [build, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h1
    · exact h0
  | succ n ih =>
    intro q hq
    rw [build] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨p, hp⟩ := hne n
      have hmem := Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ Nat.count Nat.Prime p % 2 = e ∧
        p ∉ build e s0 s1 n ∧
        (p + (build e s0 s1 n).getD 0 0 + (build e s0 s1 n).getD 1 0).Prime}) ⟨p, hp⟩
      refine ⟨hmem.1, fun h2 => ?_⟩
      have hsum := hmem.2.2.2
      rw [h2] at hsum
      obtain ⟨x, y, t, hb⟩ := build_cons2 e s0 s1 n
      rw [hb] at hsum ih
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hsum
      obtain ⟨hx, hx2⟩ := ih x (by simp)
      obtain ⟨hy, hy2⟩ := ih y (by simp)
      obtain ⟨a, rfl⟩ := hx.odd_of_ne_two hx2
      obtain ⟨b, rfl⟩ := hy.odd_of_ne_two hy2
      have heven : Even (2 + (2 * a + 1) + (2 * b + 1)) := ⟨a + b + 2, by ring⟩
      have := (Nat.Prime.even_iff hsum).mp heven
      omega
    · exact ih q hq

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a257717.main := by
  intro h1 h2 h3
  ext p
  constructor
  · rintro ⟨n, hp | hp⟩
    · exact odd_prime_of_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (fun n => (h2 n).1) n p hp
    · exact odd_prime_of_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (fun n => (h2 n).2) n p hp
  · rintro ⟨hp, hp2⟩
    by_cases hle : p ≤ 300
    · exact h1 p hp hp2 hle
    · exact h3 p hp hp2 (by omega)

end OMA.R_oeis_a257717_R1
