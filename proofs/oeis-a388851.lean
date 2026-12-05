import OMAStatements.S_oeis_a388851

open OMA.S_oeis_a388851

private theorem factorialStep {n : ℕ} (h : 0 < n) :
    n.factorial = n * (n - 1).factorial := by
  cases n with
  | zero => omega
  | succ n => simpa using Nat.factorial_succ n

theorem OMA.solution : type_of% @OMA.S_oeis_a388851.main := by
  constructor
  · intro a n ha hc
    let c := kernelFactor a * n ^ 2
    change a + 1 < c at hc
    change contains c
    have hnonempty : {m : ℕ | 0 < m ∧ ∃ z : ℕ, a.factorial * m = z ^ 2}.Nonempty :=
      ⟨a.factorial, Nat.factorial_pos a, a.factorial, (pow_two _).symm⟩
    obtain ⟨_, z, hz⟩ := (Nat.sInf_mem hnonempty :
      kernelFactor a ∈ {m : ℕ | 0 < m ∧ ∃ z : ℕ, a.factorial * m = z ^ 2})
    change a.factorial * kernelFactor a = z ^ 2 at hz
    refine ⟨a, c - 1, z * n * (c - 1).factorial, ha, by omega, by omega, ?_⟩
    rw [factorialStep (by omega : 0 < c)]
    calc
      _ = (a.factorial * kernelFactor a) * n ^ 2 * ((c - 1).factorial ^ 2) := by
        unfold c
        ring
      _ = _ := by rw [hz]; ring
  · intro a u v x y ha haf hp hy
    let b := v * y ^ 2 - 1
    have hb : b + 1 = v * y ^ 2 := by unfold b; omega
    have hc : b + 1 + 1 = v * y ^ 2 + 1 := by rw [hb]
    refine ⟨a, b, u * v * x * y * b.factorial, ha, by omega, by omega, ?_⟩
    rw [← hc, Nat.factorial_succ, Nat.factorial_succ, hb, haf, ← hp]
    ring
