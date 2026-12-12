import FormalConjectures.ErdosProblems.«409»

/-! # Erdős Problem 409, part i

Let `c(n)` be the least `i` such that the `i`-th iterate of `n ↦ φ(n) + 1` starting at
`n` is prime (OEIS A039651).  The answer is the explicit recursive function

  c(0) = 0,  c(1) = 1,  c(p) = 0 for prime p,  c(n) = 1 + c(φ(n) + 1) for composite n.

A composite `n ≥ 2` has `φ n < n` and `φ n ≠ n - 1` (`Nat.totient_eq_iff_prime`), so
`φ n + 1 < n`: this is both the termination measure and the step of the strong induction.
The iterates from composite `n` are `n` followed by the iterates from `φ n + 1`, which holds
definitionally, so the induction hypothesis transfers membership and minimality directly.
-/

open scoped Nat

/-- `OMA.answer n` is the least `i` with `(n ↦ φ(n) + 1)^[i] n` prime (OEIS A039651). -/
def OMA.answer : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if h : (n + 2).Prime then 0 else 1 + OMA.answer (φ (n + 2) + 1)
  termination_by n => n
  decreasing_by
    simp_wf
    have := Nat.totient_lt (n + 2) (by omega)
    have := mt (Nat.totient_eq_iff_prime (by omega)).1 h
    omega

theorem OMA.solution : Erdos409.erdos_409.parts.i.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i := by
  intro h n
  rw [h]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro; omega
    | 1 => exact fun _ => ⟨by norm_num [OMA.answer], fun b hb => by
        rw [OMA.answer]; exact Nat.pos_of_ne_zero (by rintro rfl; simp at hb)⟩
    | n + 2 =>
      intro _
      rw [OMA.answer]
      split_ifs with hp
      · exact ⟨by simpa, fun b _ => b.zero_le⟩
      have := Nat.totient_lt (n + 2) (by omega)
      have := mt (Nat.totient_eq_iff_prime (by omega)).1 hp
      obtain ⟨h1, h2⟩ := ih (φ (n + 2) + 1) (by omega) (by omega)
      refine ⟨by rw [add_comm 1]; exact h1, fun b hb => ?_⟩
      rcases b with _ | b
      · exact (hp (by simpa using hb)).elim
      have := h2 hb
      omega
