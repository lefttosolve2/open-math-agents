import OMAStatements.S_mo_313306
import Mathlib

/-!
# Proof of MathOverflow 313306 (Dimension comparisons for a subcomplex)

Proves `OMA.S_mo_313306.main` by taking `d (x, y) = (x + y, x + 2 * y)` on `Plane = ℚ × ℚ`.
Every entry of `d` in the standard basis is nonzero, `LinearMap.range d = ⊤`, and `axis`
is 1-dimensional, giving `finrank (range d ⊓ axis) = 1 > 0` and `finrank (Plane ⧸ range d) = 0 < 1`.
-/

namespace OMA.P_mo_313306

open OMA.S_mo_313306

private def dMap : Plane →ₗ[ℚ] Plane where
  toFun p := (p.1 + p.2, p.1 + 2 * p.2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

private def axisEquiv : axis ≃ₗ[ℚ] ℚ where
  toFun p := p.1.1
  invFun x := ⟨(x, 0), rfl⟩
  left_inv p := by
    ext1
    ext
    · rfl
    · exact (p.2 : p.1.2 = 0).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma main_proof :
    ∃ d : Plane →ₗ[ℚ] Plane,
      (d (1, 0)).1 ≠ 0 ∧ (d (1, 0)).2 ≠ 0 ∧
      (d (0, 1)).1 ≠ 0 ∧ (d (0, 1)).2 ≠ 0 ∧
      0 < Module.finrank ℚ (LinearMap.range d ⊓ axis : Submodule ℚ Plane) ∧
      Module.finrank ℚ (Plane ⧸ LinearMap.range d) < Module.finrank ℚ axis := by
  have hrange : LinearMap.range dMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro p
    refine ⟨(2 * p.1 - p.2, p.2 - p.1), ?_⟩
    ext <;> dsimp [dMap] <;> ring
  have haxis : Module.finrank ℚ axis = 1 := by
    rw [axisEquiv.finrank_eq, Module.finrank_self]
  have hquot : Module.finrank ℚ (Plane ⧸ LinearMap.range dMap) = 0 := by
    have : Subsingleton (Plane ⧸ LinearMap.range dMap) := by
      refine ⟨fun x y => ?_⟩
      rcases Submodule.Quotient.mk_surjective _ x with ⟨x, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ y with ⟨y, rfl⟩
      rw [Submodule.Quotient.eq, hrange]
      trivial
    exact Module.finrank_zero_of_subsingleton
  refine ⟨dMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [dMap]
  · norm_num [dMap]
  · norm_num [dMap]
  · norm_num [dMap]
  · rw [hrange, top_inf_eq, haxis]
    norm_num
  · rw [hquot, haxis]
    norm_num

end OMA.P_mo_313306

/-- Affirmative proof of `OMA.S_mo_313306.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_313306.main := OMA.P_mo_313306.main_proof
