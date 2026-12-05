import OMAStatements.S_mo_234306
import Mathlib

/-!
The statement is false, for instance for `A = 0` and `B = 1`. The polynomial `(1 - C t * X) ^ 2`
has degree at most `2`, so `4` minus its degree is at least `2` and never equals `1`. So the set in
the statement is empty, and the empty set is not infinite.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234306.main) := by
  intro h
  have key : ∀ (R : Type) [CommRing R] (t : R),
      4 - (((1 : Polynomial R) - Polynomial.C t * Polynomial.X) ^ 2).natDegree ≠ 1 := by
    intro R _ t
    have h1 : ((1 : Polynomial R) - Polynomial.C t * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_one]
      exact max_le (Nat.zero_le _)
        ((Polynomial.natDegree_C_mul_le t Polynomial.X).trans Polynomial.natDegree_X_le)
    have h2 := Polynomial.natDegree_pow_le
      (p := (1 : Polynomial R) - Polynomial.C t * Polynomial.X) (n := 2)
    omega
  refine h 0 1 (by norm_num) (Set.finite_empty.subset ?_)
  rintro p ⟨_, hq⟩
  exact absurd hq (key (ZMod p) _)
