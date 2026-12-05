import OMAReductions.R_oeis_a095224_R1

theorem OMA.two (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    Squarefree (p * q) ∧ (p * q).primeFactors = {p, q} := by
  have c := (Nat.coprime_primes hp hq).2 h
  refine ⟨(Nat.squarefree_mul c).2 ⟨hp.squarefree, hq.squarefree⟩, ?_⟩
  rw [c.primeFactors_mul, hp.primeFactors, hq.primeFactors]
  rfl

theorem OMA.solution : OMA.R_oeis_a095224_R1.H1 := by
  intro n hn
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, ?_⟩
    rw [Nat.fib_one]
    exact ⟨le_rfl, squarefree_one, by simp⟩
  · refine ⟨3, ?_⟩
    rw [show Nat.fib 3 = 2 by decide]
    refine ⟨by norm_num, Nat.prime_two.squarefree, ?_⟩
    rw [Nat.prime_two.primeFactors, Finset.card_singleton]
  · refine ⟨8, ?_⟩
    rw [show Nat.fib 8 = 3 * 7 by decide]
    have h := OMA.two 3 7 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by norm_num, h.1, ?_⟩
    rw [h.2]
    decide
  · refine ⟨15, ?_⟩
    rw [show Nat.fib 15 = 2 * 5 * 61 by decide]
    have h := OMA.two 2 5 (by norm_num) (by norm_num) (by norm_num)
    have p : Nat.Prime 61 := by norm_num
    have c : Nat.Coprime (2 * 5) 61 := by norm_num
    refine ⟨by norm_num, (Nat.squarefree_mul c).2 ⟨h.1, p.squarefree⟩, ?_⟩
    rw [c.primeFactors_mul, h.2, p.primeFactors]
    decide
  · refine ⟨20, ?_⟩
    rw [show Nat.fib 20 = 3 * 5 * (11 * 41) by decide]
    have h := OMA.two 3 5 (by norm_num) (by norm_num) (by norm_num)
    have g := OMA.two 11 41 (by norm_num) (by norm_num) (by norm_num)
    have c : Nat.Coprime (3 * 5) (11 * 41) := by norm_num
    refine ⟨by norm_num, (Nat.squarefree_mul c).2 ⟨h.1, g.1⟩, ?_⟩
    rw [c.primeFactors_mul, h.2, g.2]
    decide
