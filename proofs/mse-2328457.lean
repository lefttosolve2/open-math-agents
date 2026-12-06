import OMAStatements.S_mse_2328457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2328457.main := by
  have hno : ∀ z : Zsqrtd 5, z.norm ≠ 2 ∧ z.norm ≠ -2 := by
    intro z
    rw [Zsqrtd.norm_def]
    constructor <;> intro hz <;> have h5 := congrArg (Int.cast : ℤ → ZMod 5) hz <;> push_cast at h5 <;>
      revert h5 <;> generalize (z.re : ZMod 5) = r <;> generalize (z.im : ZMod 5) = s <;> revert r s <;> decide
  have h4 : (⟨1, 1⟩ : Zsqrtd 5).norm = -4 := by
    rw [Zsqrtd.norm_def]
    norm_num
  rw [irreducible_iff]
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Zsqrtd.isUnit_iff_norm_isUnit, h4, Int.isUnit_iff]
    norm_num
  · have hn := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, h4] at hn
    have hp : a.norm ∣ -4 := ⟨b.norm, hn⟩
    have hb4 : a.norm.natAbs ≤ 4 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.mpr hp)
    rw [Zsqrtd.isUnit_iff_norm_isUnit, Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff, Int.isUnit_iff]
    obtain ⟨h2a, h2b⟩ := hno a
    obtain ⟨h2c, h2d⟩ := hno b
    generalize a.norm = p at *
    generalize b.norm = q at *
    have hlo : -4 ≤ p := by omega
    have hhi : p ≤ 4 := by omega
    interval_cases p <;> omega
