import OMAStatements.S_mo_383083
import Mathlib

open OMA.S_mo_383083

namespace OMA.P_mo_383083

theorem E_c₄ (n : ℤ) : (E n).c₄ = 48 := by
  simp [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem E_Δ (n : ℤ) : (E n).Δ = 64 - 432 * (n : ℚ) ^ 2 := by
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem not_dvd_disc (n : ℤ) : ¬ (2 : ℤ) ^ 12 ∣ 64 - 432 * n ^ 2 := by
  intro h
  have h' : (2 : ℤ) ^ 12 ∣ 16 * (4 - 27 * n ^ 2) := by
    have : (64 : ℤ) - 432 * n ^ 2 = 16 * (4 - 27 * n ^ 2) := by ring
    rw [← this]
    exact h
  have h256 : (256 : ℤ) ∣ 4 - 27 * n ^ 2 := by
    have : (2 : ℤ) ^ 12 = 16 * 256 := by norm_num
    rw [this] at h'
    exact (mul_dvd_mul_iff_left (by norm_num)).1 h'
  have hz : ((4 - 27 * n ^ 2 : ℤ) : ZMod 256) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 256).2 h256
  push_cast at hz
  generalize (n : ZMod 256) = r at hz
  revert r
  decide +kernel

/-- The key step: a rational `w` with `48 w^4` and `w^12 (64 - 432 n^2)` integral has `|w| ≥ 1`. -/
theorem one_le_abs (n : ℤ) (w : ℚ) (hw : w ≠ 0) (k m : ℤ) (hk : w ^ 4 * 48 = k)
    (hm : w ^ 12 * (64 - 432 * (n : ℚ) ^ 2) = m) : 1 ≤ |w| := by
  have hden : (w.den : ℤ) ^ 4 ∣ 48 := by
    have e : (w.num : ℚ) ^ 4 * 48 = k * (w.den : ℚ) ^ 4 := by
      rw [← Rat.mul_den_eq_num, mul_pow, ← hk]
      ring
    have e' : w.num ^ 4 * 48 = k * (w.den : ℤ) ^ 4 := by exact_mod_cast e
    have hcop : IsCoprime ((w.den : ℤ) ^ 4) (w.num ^ 4) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := w.reduced
      rw [Int.gcd_comm]
      exact_mod_cast this
    exact hcop.dvd_of_dvd_mul_left ⟨k, by rw [e']; ring⟩
  have hden_le : w.den ≤ 2 := by
    have h1 := Int.le_of_dvd (by norm_num) hden
    by_contra hc
    rw [not_le] at hc
    have : (3 : ℤ) ≤ w.den := by exact_mod_cast hc
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 3) this 4]
  have hpos := w.den_pos
  interval_cases hd : w.den
  · have hw' : w = (w.num : ℚ) := by
      have := Rat.den_eq_one_iff w
      exact (this.1 hd).symm
    have hnum : w.num ≠ 0 := Rat.num_ne_zero.2 hw
    rw [hw', ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnum
  · exfalso
    have e : (w.num : ℚ) ^ 12 * (64 - 432 * (n : ℚ) ^ 2) = m * 2 ^ 12 := by
      rw [← Rat.mul_den_eq_num, hd, mul_pow, ← hm]
      push_cast
      ring
    have e' : w.num ^ 12 * (64 - 432 * n ^ 2) = m * 2 ^ 12 := by exact_mod_cast e
    have hodd : IsCoprime ((2 : ℤ) ^ 12) (w.num ^ 12) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := w.reduced
      rw [hd] at this
      rw [Int.gcd_comm]
      exact_mod_cast this
    exact not_dvd_disc n (hodd.dvd_of_dvd_mul_left ⟨m, by rw [e']; ring⟩)

end OMA.P_mo_383083

open OMA.P_mo_383083 in
theorem OMA.solution : type_of% @OMA.S_mo_383083.main := by
  intro n
  refine ⟨⟨⟨0, 0, 0, -1, -n⟩, ?_⟩, ?_⟩
  · simp [E, WeierstrassCurve.map]
  · rintro C ⟨W₀, hW₀⟩
    have hc := WeierstrassCurve.variableChange_c₄ (C := C) (W := E n)
    have hd := WeierstrassCurve.variableChange_Δ (C := C) (W := E n)
    rw [hW₀, WeierstrassCurve.map_c₄, E_c₄] at hc
    rw [hW₀, WeierstrassCurve.map_Δ, E_Δ] at hd
    have hw : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
    have h1 := one_le_abs n _ hw W₀.c₄ W₀.Δ (by rw [← hc]; simp) (by rw [← hd]; simp)
    rw [WeierstrassCurve.variableChange_Δ, E_Δ, abs_mul, abs_pow]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h1)

