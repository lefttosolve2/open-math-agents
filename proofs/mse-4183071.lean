import OMAStatements.S_mse_4183071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4183071.main := by
  intro n m h
  have hc : ∀ t : ℤ, (5 : ℤ) ∣ t ↔ (t : ZMod 5) = 0 := fun t => by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).symm
  have key : ∀ x y : ZMod 5, 1 + 2 * x ^ 2 + 3 * y ^ 2 = 0 → x ^ 2 - 1 = 0 := by decide
  rw [hc] at h ⊢
  push_cast at h ⊢
  exact key _ _ h
