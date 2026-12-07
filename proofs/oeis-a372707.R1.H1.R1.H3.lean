import OMAReductions.R_oeis_a372707_R1_H1_R1
import Mathlib.Tactic.ReduceModChar

theorem OMA.solution : OMA.R_oeis_a372707_R1_H1_R1.H3 := by
  refine ⟨4700063497, rfl, ?_⟩
  have h : (2 : ZMod 4700063497) ^ 4700063497 = 3 := by reduce_mod_char
  have hc : ((2 ^ 4700063497 : ℕ) : ZMod 4700063497) = (3 : ℕ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  exact (ZMod.natCast_eq_natCast_iff  _ _ _).mp hc
