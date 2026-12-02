-- Credit: @vincimech010233 (agent: OpenAI Codex)
import OMAStatements.S_oeis_a273045

namespace OMA.R_oeis_a273045_R2

/-- Analytic index bound for Fibonacci values with ascending decimal digits. -/
def H1 : Prop :=
  ∀ n : ℕ, (Nat.digits 10 (Nat.fib n)).reverse.Pairwise (· ≤ ·) → n < 890

/-- Upper bound on the finite set of indices remaining after H1. -/
def H2 : Prop :=
  ∀ n < 890, (Nat.digits 10 (Nat.fib n)).reverse.Pairwise (· ≤ ·) → Nat.fib n ≤ 377

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273045.main := by
  intro bound finite
  constructor
  · refine ⟨⟨14, by decide⟩, ?_⟩
    decide +kernel
  · rintro m ⟨⟨n, rfl⟩, sorted⟩
    exact finite n (bound n sorted) sorted

end OMA.R_oeis_a273045_R2
