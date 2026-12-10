import OMAReductions.R_oeis_a337143_R1

-- François Marques's OEIS A337143 conjecture, formalized by @JeremyDevs, reduction by @OriRune (#128535). @faddat's #179594 separates the prime divisor counts from the base-digit test. LocalSymmetry uses one finite-case tactic for all 25 values, rewriting prime divisor sets before evaluation. OpenAI Codex, gpt-6.2-astra.

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_oeis_a337143_R1.H1 := by
  intro k hk
  fin_cases hk <;> constructor
  all_goals first
    | exact Nat.zero_lt_succ _
    | (rw [Nat.Prime.divisors (by norm_num)] <;> decide +kernel)
    | decide +kernel
