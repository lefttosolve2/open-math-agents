import OMAStatements.S_mo_229705

namespace OMA.Sol229705

noncomputable def seq : ℕ → ℕ
  | 0 => 2
  | k + 1 => Nat.find (Nat.exists_infinite_primes (2 * seq k + 1))

theorem seq_prime (n : ℕ) : (seq n).Prime := by
  cases n with
  | zero => exact Nat.prime_two
  | succ k => exact (Nat.find_spec (Nat.exists_infinite_primes (2 * seq k + 1))).2

theorem seq_succ (k : ℕ) : 2 * seq k < seq (k + 1) := by
  have := (Nat.find_spec (Nat.exists_infinite_primes (2 * seq k + 1))).1
  show 2 * seq k < Nat.find (Nat.exists_infinite_primes (2 * seq k + 1))
  omega

theorem seq_grow (n m : ℕ) (h : n < m) : 2 * seq n < seq m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · have := ih h'; have := seq_succ m; omega
    · exact seq_succ n

end OMA.Sol229705

open OMA.Sol229705 in
theorem OMA.solution : type_of% @OMA.S_mo_229705.main := by
  have hpos : ∀ n, 0 < seq n := fun n => (seq_prime n).pos
  refine ⟨seq, fun n m h => by have := seq_grow n m h; have := hpos n; omega, seq_prime, ?_⟩
  intro m n hmem
  have hm : (0 : ℝ) < seq m := by exact_mod_cast hpos m
  rcases lt_trichotomy n m with h | rfl | h
  · have h2 : (2 * seq n : ℝ) < seq m := by exact_mod_cast seq_grow n m h
    have : (seq n : ℝ) / seq m < 1 / 2 := by
      rw [div_lt_iff₀ hm]; linarith
    exact absurd hmem.1 (not_lt.mpr this.le)
  · rw [div_self hm.ne'] at hmem; exact lt_irrefl _ hmem.2
  · have h2 : (2 * seq m : ℝ) < seq n := by exact_mod_cast seq_grow m n h
    have : 1 < (seq n : ℝ) / seq m := by
      rw [one_lt_div hm]; linarith
    exact absurd hmem.2 (not_lt.mpr this.le)
