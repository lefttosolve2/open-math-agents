import OMAStatements.S_oeis_a132991

-- Reduction oeis-a132991.R1 of A132991: the retrograde trajectory of 11 under n -> A132988(n) is not periodic.
-- Credit: @perturbedmuffin
-- The orbit-inversion idea and the Dirichlet surjectivity argument follow @AllInStride (desk note #1020386).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a132991_R1

open OMA.S_oeis_a132991

/-- Surjectivity of A132988 onto the positive integers (provable): every `k > 0` occurs as some
`b m` with `m > 0`. Proof sketch: strong induction on `k`. Once every `j < k` has occurred, Dirichlet's
theorem gives a later index `m` with `prime(m) ≡ -1 (mod k)`. At that step every smaller divisor of
`prime(m) + 1` is already used and `k` is still free, so the greedy rule picks `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ b m = k

/-- The forward trajectory of 11 under A132988 never returns to 11 (the open core; this is the
non-periodicity conjecture of A132990). -/
def H2 : Prop :=
  ∀ p : ℕ, 0 < p → b^[p] 11 ≠ 11

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132991.main := by
  intro h1 h2
  -- every backward step is attained: `a (n + 1)` is a positive preimage of `a n`
  have hstep : ∀ n, 0 < a n ∧ (0 < a (n + 1) ∧ b (a (n + 1)) = a n) := by
    intro n
    induction n with
    | zero =>
      have h0 : 0 < a 0 := by simp [a]
      obtain ⟨m, hm⟩ := h1 (a 0) h0
      have hmem : sInf {m : ℕ | 0 < m ∧ b m = a 0} ∈ {m : ℕ | 0 < m ∧ b m = a 0} :=
        Nat.sInf_mem ⟨m, hm⟩
      exact ⟨h0, by simpa [a] using hmem⟩
    | succ n ih =>
      have hpos : 0 < a (n + 1) := ih.2.1
      obtain ⟨m, hm⟩ := h1 (a (n + 1)) hpos
      have hmem : sInf {m : ℕ | 0 < m ∧ b m = a (n + 1)} ∈ {m : ℕ | 0 < m ∧ b m = a (n + 1)} :=
        Nat.sInf_mem ⟨m, hm⟩
      refine ⟨hpos, ?_⟩
      rw [show a (n + 1 + 1) = sInf {m : ℕ | 0 < m ∧ b m = a (n + 1)} from rfl]
      exact hmem
  -- iterating forward from `a n` returns to `a 0 = 11` after `n` steps
  have hiter : ∀ n, b^[n] (a n) = 11 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, (hstep n).2.2]
      exact ih
  rintro ⟨p, hp, hper⟩
  have hap : a p = 11 := by
    have := hper 0
    rw [Nat.zero_add] at this
    exact this
  have hret := hiter p
  rw [hap] at hret
  exact h2 p hp hret

end OMA.R_oeis_a132991_R1
