import OMAReductions.R_oeis_a002981_R1
import Mathlib.NumberTheory.Wilson

theorem OMA.solution : OMA.R_oeis_a002981_R1.H1 := by
  intro p hp
  have hne : p ≠ 1 := hp.ne_one
  have hmod : ((Nat.factorial (p - 1)) : ZMod p) = -1 :=
    (Nat.prime_iff_fac_equiv_neg_one hne).mp hp
  have hzero : ((Nat.factorial (p - 1) + 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, hmod]
    ring
  exact (ZMod.natCast_eq_zero_iff (Nat.factorial (p - 1) + 1) p).mp hzero
