import OMAReductions.R_oeis_a309027_R1_H2_R1

/-! Every integral point of `Y^2 = X^3 - 72` has `Y` even.

If `Y` were odd then `X ≡ 1 (mod 8)` and `X > 2`, and `Y^2 + 8^2 = (X - 2)(X^2 + 2X + 4)`.
As `Y` and `8` are coprime, `-1` is a square modulo `Y^2 + 8^2`, hence modulo its divisor
`X - 2`, so `X - 2` is a sum of two squares. But `X - 2 ≡ 7 (mod 8)`, and no sum of two
squares is `7` modulo `8`. -/

namespace A309027Parity

/-- Modulo `8`, `X^3 - 72` can only be an odd square when `X = 1`. -/
theorem cube_mod_eight : ∀ x s : ZMod 8, (2 * s + 1) ^ 2 = x ^ 3 - 72 → x = 1 := by
  decide

/-- No sum of two squares is `7` modulo `8`. -/
theorem sum_sq_mod_eight : ∀ u v x : ZMod 8, x = 1 → u ^ 2 + v ^ 2 ≠ x - 2 := by
  decide

end A309027Parity

/-- Assume `Y = 2t + 1`; then `X - 2` is a sum of two squares congruent to `7` modulo `8`. -/
theorem OMA.solution : OMA.R_oeis_a309027_R1_H2_R1.H1 := by
  intro X Y h
  by_contra hY
  obtain ⟨t, rfl⟩ := Int.not_even_iff_odd.mp hY
  have h8 : (2 * (t : ZMod 8) + 1) ^ 2 = (X : ZMod 8) ^ 3 - 72 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) h
  have hX8 : (X : ZMod 8) = 1 := A309027Parity.cube_mod_eight _ _ h8
  have hX2 : 2 < X := by
    by_contra hle
    have h1 : 0 ≤ (2 - X) * ((X + 1) ^ 2 + 3) :=
      mul_nonneg (by linarith [not_lt.mp hle]) (by positivity)
    nlinarith [sq_nonneg (2 * t + 1)]
  have hdvd : X - 2 ∣ (2 * t + 1) ^ 2 + 64 := ⟨X ^ 2 + 2 * X + 4, by linear_combination h⟩
  have hc : IsCoprime (2 * t + 1) (8 : ℤ) := ⟨1 - 2 * t + 4 * t ^ 2, -t ^ 3, by ring⟩
  have hs : IsSquare (-1 : ZMod ((2 * t + 1) ^ 2 + 64).natAbs) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime (by norm_num) hc
  have hsN : IsSquare (-1 : ZMod (X - 2).natAbs) :=
    ZMod.isSquare_neg_one_of_dvd (Int.natAbs_dvd_natAbs.mpr hdvd) hs
  obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsN
  have e1 : ((X - 2).natAbs : ℤ) = X - 2 := Int.natAbs_of_nonneg (by linarith)
  have e2 : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = X - 2 := by
    rw [← hab]
    exact e1
  have e3 : (a : ZMod 8) ^ 2 + (b : ZMod 8) ^ 2 = (X : ZMod 8) - 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) e2
  exact A309027Parity.sum_sq_mod_eight _ _ _ hX8 e3
