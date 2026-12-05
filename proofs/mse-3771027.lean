import OMAStatements.S_mse_3771027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3771027.main := by
  rintro m n ⟨x, hx⟩ ⟨y, hy⟩
  have k4 : ∀ a b c d : ZMod 4, a ^ 2 + b * a - d = 0 → c ^ 2 - b * c + d = 0 → 2 * d = 0 := by decide
  have k3 : ∀ a b c d : ZMod 3, a ^ 2 + b * a - d = 0 → c ^ 2 - b * c + d = 0 → d = 0 := by decide
  have h4 : (4 : ℤ) ∣ 2 * n := by
    have := k4 x m y n (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) hx) (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) hy)
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * n) 4).mp (by push_cast; exact this)
    exact_mod_cast h
  have h3 : (3 : ℤ) ∣ n := by
    have := k3 x m y n (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hx) (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hy)
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp this
    exact_mod_cast h
  omega
