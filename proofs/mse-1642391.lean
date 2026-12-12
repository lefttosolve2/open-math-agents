import OMAStatements.S_mse_1642391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1642391.main := by
  intro x y z h
  have step : ∀ (m : ℕ) [NeZero m],
      (∀ a b c : ZMod m, 8 * a - 10 * b + 27 * c = 0 → (2 * a - b) * (2 * b - c) * (3 * c + 2 * a) = 0) →
      (m : ℤ) ∣ (2 * x - y) * (2 * y - z) * (3 * z + 2 * x) := by
    intro m _ key
    have h' := congrArg (Int.cast : ℤ → ZMod m) h
    push_cast at h'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; exact key _ _ _ h')
  have h3 := step 3 (by decide)
  have h4 := step 4 (by decide)
  have h5 := step 5 (by decide)
  simp only [Nat.cast_ofNat] at h3 h4 h5
  rw [show (60 : ℤ) = 3 * 4 * 5 by norm_num]
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
    (IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) h3 h4) h5
