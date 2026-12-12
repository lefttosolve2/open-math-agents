import OMAStatements.S_oeis_a233515

/-!
The registered statement includes prime Fibonacci numbers because the
divisor test has no instances for them. This is the issue in desk notes
#629039 and #847020. The two finiteness hypotheses below separate this
prime branch from the restricted composite branch. Both are necessary.

For the related composite problem see Damir, Faye, Luca and Tall,
Fibonacci Numbers with Prime Sums of Complementary Divisors,
Integers 14 (2014), A5, Section 4.
-/

namespace OMA.R_oeis_a233515_R1

open OMA.S_oeis_a233515

/-- Arithmetic restrictions valid without assuming a Fibonacci input. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 < m → ¬ m.Prime →
    (∀ d : ℕ, d ∣ m → 1 < d → d < m → (m / d + d).Prime) →
    Squarefree m ∧ m % 4 = 2 ∧ m % 3 ≠ 2

/-- The prime branch at prime indices. Index four is handled separately. -/
def H2 : Prop :=
  Set.Finite {m : ℕ | m.Prime ∧ ∃ n : ℕ, 3 ≤ n ∧ n.Prime ∧ Nat.fib n = m}

/-- Composite candidates survive in just two of the 24 index classes. -/
def H3 : Prop :=
  Set.Finite {m : ℕ | ¬ m.Prime ∧ Squarefree m ∧
    ∃ n : ℕ, 3 ≤ n ∧ (n % 24 = 9 ∨ n % 24 = 15) ∧ IsA233514 n ∧ Nat.fib n = m}

lemma necessary
    (finite : Set.Finite {m : ℕ | ∃ n : ℕ, 3 ≤ n ∧ IsA233514 n ∧ Nat.fib n = m}) :
    H2 ∧ H3 := by
  constructor
  · apply finite.subset
    rintro m ⟨prime, n, hn, _, rfl⟩
    refine ⟨n, hn, ?_, rfl⟩
    intro d hd h1 hlt
    rcases (Nat.dvd_prime prime).mp hd with eq | eq <;> omega
  · apply finite.subset
    rintro m ⟨_, _, n, hn, _, tested, eq⟩
    exact ⟨n, hn, tested, eq⟩

private lemma period (n : ℕ) :
    Nat.fib (n + 24) % 12 = Nat.fib n % 12 ∧
    Nat.fib (n + 24 + 1) % 12 = Nat.fib (n + 1) % 12 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ + 24 = n + 24 + 1 by omega]
    refine ⟨ih.2, ?_⟩
    change Nat.fib (n + 24 + 2) % 12 = Nat.fib (n + 2) % 12
    rw [Nat.fib_add_two, Nat.fib_add_two (n := n), Nat.add_mod, ih.1, ih.2]
    exact (Nat.add_mod _ _ _).symm

private lemma reduce_index (n : ℕ) : Nat.fib n % 12 = Nat.fib (n % 24) % 12 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 24
    · rw [Nat.mod_eq_of_lt small]
    let k := n - 24
    have eq : n = k + 24 := by omega
    calc
      _ = Nat.fib k % 12 := by conv_lhs => rw [eq, (period k).1]
      _ = Nat.fib (k % 24) % 12 := ih k (by omega)
      _ = _ := by rw [show k % 24 = n % 24 by omega]

lemma fib_indices (n : ℕ) (h4 : Nat.fib n % 4 = 2) (h3 : Nat.fib n % 3 ≠ 2) :
    n % 24 = 9 ∨ n % 24 = 15 := by
  have check : ∀ i : Fin 24, Nat.fib i.val % 4 = 2 → Nat.fib i.val % 3 ≠ 2 →
      i.val = 9 ∨ i.val = 15 := by decide
  have h := reduce_index n
  exact check ⟨n % 24, Nat.mod_lt _ (by decide)⟩
    (show Nat.fib (n % 24) % 4 = 2 by omega) (show Nat.fib (n % 24) % 3 ≠ 2 by omega)

/-- A prime Fibonacci number has prime index, apart from the index four. -/
lemma prime_index_or_four {n : ℕ} (hn : 3 ≤ n) (hp : (Nat.fib n).Prime) :
    n.Prime ∨ n = 4 := by
  have small (d : ℕ) (hd : d ∣ n) (hlt : d < n) : d ≤ 2 := by
    by_contra h
    have d3 : 3 ≤ d := by omega
    have lower : 2 ≤ Nat.fib d :=
      (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono d3)
    have upper : Nat.fib d < Nat.fib n := (Nat.fib_lt_fib (by omega : 2 ≤ d)).2 hlt
    exact Nat.not_prime_of_dvd_of_lt (Nat.fib_dvd d n hd) lower upper hp
  by_cases prime : n.Prime
  · exact Or.inl prime
  obtain ⟨d, hd, d2, dn⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ n) prime
  have deq : d = 2 := le_antisymm (small d hd dn) d2
  subst d
  obtain ⟨c, hc⟩ := hd
  have divides : c ∣ n := ⟨2, hc.trans (Nat.mul_comm 2 c)⟩
  have c2 := small c divides (by omega)
  exact Or.inr (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a233515.main := by
  intro restrict primes composites
  unfold H2 at primes
  unfold H3 at composites
  apply ((primes.union composites).insert (Nat.fib 4)).subset
  rintro m ⟨n, hn, tested, rfl⟩
  by_cases prime : (Nat.fib n).Prime
  · rcases prime_index_or_four hn prime with indexPrime | four
    · exact Or.inr (Or.inl ⟨prime, n, hn, indexPrime, rfl⟩)
    · exact Or.inl (congrArg Nat.fib four)
  · have two : 2 ≤ Nat.fib n := (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono hn)
    have large : 2 < Nat.fib n := by
      by_contra! h
      exact prime (by rw [le_antisymm h two]; decide)
    obtain ⟨sf, h4, h3⟩ := restrict (Nat.fib n) large prime tested
    exact Or.inr (Or.inr ⟨prime, sf, n, hn, fib_indices n h4 h3, tested, rfl⟩)

end OMA.R_oeis_a233515_R1
