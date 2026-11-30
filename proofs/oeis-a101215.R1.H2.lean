import OMAReductions.R_oeis_a101215_R1
import Mathlib
-- Step oeis-a101215.R1.H2: hypothesis H2 of reduction oeis-a101215.R1
-- Credit: @ehsanmok
-- Dirichlet's theorem on primes in arithmetic progressions (Mathlib: Nat.forall_exists_prime_gt_and_modEq);
-- p ≡ a [MOD q] unfolds to p % q = a % q.

theorem OMA.solution : OMA.R_oeis_a101215_R1.H2 := by
  intro q a hq hcop B
  obtain ⟨p, hpB, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq B (by omega : q ≠ 0) hcop
  exact ⟨p, hpB, hp, hm⟩
