import OMAStatements.S_mo_387120
import Mathlib

/-!
# Coercivity implication for Villani's modified inner product (MathOverflow 387120)

Given a bounded symmetric operator `M : F →L[ℝ] F`, we bound `modifiedInner A C M a b c h h`
from above by `B * energy A C M h` for `B = κ⁻¹ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2 + 1 > 0`
using `κ * ‖h‖ ^ 2 ≤ energy A C M h`, `M.le_opNorm`, symmetry of `M`, Cauchy-Schwarz, and AM-GM.
Taking `rate = K / B > 0` yields `rate * modifiedInner A C M a b c h h ≤ K * energy A C M h`,
hence `≤ modifiedInner A C M a b c h (L h)` on `D`.
-/

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ hL hE
  let B : ℝ := κ⁻¹ + |a| * ‖M‖ ^ 2 + |b| + |c| * ‖M‖ ^ 2 + 1
  have hB : 0 < B := by positivity
  refine ⟨K / B, div_pos hK hB, fun h hh => ?_⟩
  let eng : ℝ := OMA.S_mo_387120.energy A C M h
  have heng_nonneg : 0 ≤ eng := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh_sq : ⟪h, h⟫_ℝ ≤ κ⁻¹ * eng := by
    rw [real_inner_self_eq_norm_sq]
    have h1 := hE h hh
    calc ‖h‖ ^ 2 = κ⁻¹ * (κ * ‖h‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
      _ ≤ κ⁻¹ * eng := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hκ.le)
  have hMA_sq : a * ⟪M (A h), M (A h)⟫_ℝ ≤ |a| * ‖M‖ ^ 2 * eng := by
    rw [real_inner_self_eq_norm_sq]
    have hMA : ‖M (A h)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖A h‖ ^ 2 := by
      calc ‖M (A h)‖ ^ 2 ≤ (‖M‖ * ‖A h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm _) 2
        _ = ‖M‖ ^ 2 * ‖A h‖ ^ 2 := mul_pow _ _ 2
    have hA_eng : ‖A h‖ ^ 2 ≤ eng := le_add_of_nonneg_right (sq_nonneg _)
    calc a * ‖M (A h)‖ ^ 2 ≤ |a| * ‖M (A h)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg _)
      _ ≤ |a| * (‖M‖ ^ 2 * ‖A h‖ ^ 2) := mul_le_mul_of_nonneg_left hMA (abs_nonneg a)
      _ ≤ |a| * (‖M‖ ^ 2 * eng) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_eng (sq_nonneg _)) (abs_nonneg a)
      _ = |a| * ‖M‖ ^ 2 * eng := by ring
  have hcross : -(b * (⟪M (M (A h)), C h⟫_ℝ + ⟪M (M (A h)), C h⟫_ℝ)) ≤ |b| * eng := by
    have hsym : ⟪M (M (A h)), C h⟫_ℝ = ⟪A h, M (M (C h))⟫_ℝ := by
      calc ⟪M (M (A h)), C h⟫_ℝ = ⟪M.toLinearMap (M (A h)), C h⟫_ℝ := rfl
        _ = ⟪M (A h), M.toLinearMap (C h)⟫_ℝ := hM (M (A h)) (C h)
        _ = ⟪M.toLinearMap (A h), M (C h)⟫_ℝ := rfl
        _ = ⟪A h, M.toLinearMap (M (C h))⟫_ℝ := hM (A h) (M (C h))
        _ = ⟪A h, M (M (C h))⟫_ℝ := rfl
    have ham : 2 * |⟪A h, M (M (C h))⟫_ℝ| ≤ eng := by
      calc 2 * |⟪A h, M (M (C h))⟫_ℝ|
          ≤ 2 * (‖A h‖ * ‖M (M (C h))‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ ‖A h‖ ^ 2 + ‖M (M (C h))‖ ^ 2 := by
            nlinarith [sq_nonneg (‖A h‖ - ‖M (M (C h))‖)]
    rw [hsym, ← two_mul]
    calc -(b * (2 * ⟪A h, M (M (C h))⟫_ℝ))
        ≤ |-(b * (2 * ⟪A h, M (M (C h))⟫_ℝ))| := le_abs_self _
      _ = |b| * (2 * |⟪A h, M (M (C h))⟫_ℝ|) := by
          rw [abs_neg, abs_mul, abs_mul, abs_two]
      _ ≤ |b| * eng := mul_le_mul_of_nonneg_left ham (abs_nonneg b)
  have hMC_sq : c * ⟪M (M (M (C h))), M (M (M (C h)))⟫_ℝ ≤ |c| * ‖M‖ ^ 2 * eng := by
    rw [real_inner_self_eq_norm_sq]
    have hMC : ‖M (M (M (C h)))‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖M (M (C h))‖ ^ 2 := by
      calc ‖M (M (M (C h)))‖ ^ 2 ≤ (‖M‖ * ‖M (M (C h))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm _) 2
        _ = ‖M‖ ^ 2 * ‖M (M (C h))‖ ^ 2 := mul_pow _ _ 2
    have hC_eng : ‖M (M (C h))‖ ^ 2 ≤ eng := le_add_of_nonneg_left (sq_nonneg _)
    calc c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * ‖M (M (M (C h)))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)
      _ ≤ |c| * (‖M‖ ^ 2 * ‖M (M (C h))‖ ^ 2) := mul_le_mul_of_nonneg_left hMC (abs_nonneg c)
      _ ≤ |c| * (‖M‖ ^ 2 * eng) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC_eng (sq_nonneg _)) (abs_nonneg c)
      _ = |c| * ‖M‖ ^ 2 * eng := by ring
  have hmod_le : OMA.S_mo_387120.modifiedInner A C M a b c h h ≤ B * eng := by
    dsimp [OMA.S_mo_387120.modifiedInner, B]
    linarith [heng_nonneg]
  have hrate : K / B * OMA.S_mo_387120.modifiedInner A C M a b c h h ≤ K * eng := by
    calc K / B * OMA.S_mo_387120.modifiedInner A C M a b c h h
        ≤ K / B * (B * eng) :=
          mul_le_mul_of_nonneg_left hmod_le (div_pos hK hB).le
      _ = K * eng := by field_simp [hB.ne']
  exact hrate.trans (hL h hh)
