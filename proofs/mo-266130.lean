import OMAStatements.S_mo_266130
import Mathlib

/-!
Take f = multiplication by n on ℤ and g = the cast ℤ → ZMod n. Then f is injective, g is
surjective, and the kernel of g is nℤ, the range of f. ZMod n is not free over ℤ: free modules
are torsion free, but n • 1 = 0 in ZMod n while 1 ≠ 0 since n ≥ 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266130.main := by
  intro n hn
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have : Fact (1 < n) := ⟨by omega⟩
  refine ⟨(n : ℤ) • LinearMap.id, (Int.castAddHom (ZMod n)).toIntLinearMap, inferInstance,
    ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h : (n : ℤ) * x = (n : ℤ) * y := hxy
    exact mul_left_cancel₀ hn0 h
  · intro y
    change ((y : ZMod n) = 0) ↔ ∃ x, (n : ℤ) * x = y
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
  · exact ZMod.intCast_surjective
  · intro hF
    have h1 : (n : ℤ) • (1 : ZMod n) = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    exact one_ne_zero ((smul_eq_zero_iff_right hn0).1 h1)
