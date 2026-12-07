import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

/-!
The calculation uses the Gaussian product modulo three to exclude poles.
Adapted from the proof on main by @changeMa37 and its predecessors.
-/

open Arxiv.«2607.05739» Finset

private abbrev F := ZMod 3

theorem OMA.solution : type_of% @Arxiv.«2607.05739».x_succ := by
  rintro n -
  have s k : A (k + 1) = A k - (k + 1) * B k ∧ B (k + 1) = B k + (k + 1) * A k := by
    simp [A, B, gaussProd, prod_Icc_succ_top]
    grind
  have h : (A n : F) ≠ 0 ∧ (B n : F) = n * (2 - n) * A n := by
    induction n with
    | zero => simp [A, B, gaussProd]
    | succ n ih =>
      push_cast [s]
      generalize (A n : F) = a, (B n : F) = b, (n : F) = c at *
      decide +revert
  have : A n ≠ 0 := fun e => h.1 (by simp [e])
  simp [x, s]
  field_simp
