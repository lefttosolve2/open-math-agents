import OMAStatements.S_mse_3029557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3029557.main := by
  intro a b c _ _ _ h
  have hev : Even (a + b - c) := by
    rw [even_iff_two_dvd]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    have h' := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at h'
    have key : ∀ x y z : ZMod 2, x ^ 2 + y ^ 2 = z ^ 2 → x + y - z = 0 := by decide
    exact key _ _ _ h'
  obtain ⟨k, hk⟩ := hev
  refine ⟨k, ?_⟩
  have hk2 : a + b - c = 2 * k := by rw [hk]; ring
  have h2 : 2 * ((c - a) * (c - b)) = 2 * (2 * k ^ 2) := by
    linear_combination (-1 : ℤ) * h + (a + b - c + 2 * k) * hk2
  linarith
