import OMAStatements.S_oeis_a129507
import Mathlib

open PowerSeries

private lemma vanish (u q D : ℕ → ℚ⟦X⟧) (hu : ∀ k, IsUnit (u k))
    (h : ∀ k, u k * D k = X * (q k * D (k + 1))) : ∀ k, D k = 0 := by
  have key : ∀ m k, (X : ℚ⟦X⟧) ^ m ∣ D k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      apply (hu k).dvd_mul_left.1
      rw [h k, pow_succ']
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih (k + 1)) _)
  intro k
  ext n
  simpa using X_pow_dvd_iff.1 (key (n + 1) k) n (Nat.lt_succ_self n)

theorem OMA.solution : type_of% @OMA.S_oeis_a129507.main := by
  intro G invG0 h0' h hi
  have h0 : ∀ k, constantCoeff (G k) = 1 := by simpa using h0'
  have hq : ∀ k, ∃ q : ℚ⟦X⟧, 1 + X - G (k + 1) = X * q := fun k => X_dvd_iff.2 (by simp [h0 (k + 1)])
  choose q hq using hq
  have hu : ∀ k, IsUnit (G (k + 1) + X ^ 2) := fun k =>
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp [h0 (k + 1)])
  have hrel : ∀ k, (G (k + 1) + X ^ 2) * (G (k + 1) - G k) = X * (q k * (G (k + 2) - G (k + 1))) := fun k => by
    linear_combination (-1 : ℚ⟦X⟧) * h k + h (k + 1) + (G (k + 2) - G (k + 1)) * hq k
  have hz := vanish (fun k => G (k + 1) + X ^ 2) q (fun k => G (k + 1) - G k) hu hrel
  have hG := h 0
  rw [sub_eq_zero.mp (hz 0)] at hG
  have hC : (C (1 / 2 : ℚ) : ℚ⟦X⟧) * C 4 = 2 := by
    rw [← map_mul, show (1 / 2 : ℚ) * 4 = 2 by norm_num, map_ofNat]
  show (1 + X + X ^ 2 - C (1 / 2 : ℚ) * (C 4 * X ^ 2 * (1 - invG0))) ^ 2 = _
  simp only [← mul_assoc]
  rw [hC]
  simp only [map_ofNat]
  linear_combination (-4 * X ^ 2 * invG0 ^ 2) * hG + 4 * X ^ 2 * (G 0 * invG0 + 1 - (1 + X - X ^ 2) * invG0) * hi
