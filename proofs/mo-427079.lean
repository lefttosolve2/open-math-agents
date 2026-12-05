import OMAStatements.S_mo_427079
import Mathlib

/-!
This is Dirichlet's theorem on primes in arithmetic progressions, available in Mathlib as
Nat.forall_exists_prime_gt_and_eq_mod.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427079.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
