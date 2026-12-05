import OMAStatements.S_mo_161226
import Mathlib

open OMA.S_mo_161226

theorem OMA.solution : type_of% @OMA.S_mo_161226.main := by
  intro B _ _ _ τ hτ htr hfaith F hF hnc
  let U := 1 - F - F
  have hFF : F * F = F := hF.isIdempotentElem
  have huu : U * U = 1 := by
    dsimp [U]
    noncomm_ring [hFF]
  have hstar : star U = U := by simp [U, hF.isSelfAdjoint.star_eq]
  let D := comm F
  have hodd {x : B} (hx : x ∈ D.range) : D x = U * x := by
    obtain ⟨y, rfl⟩ := hx
    change (y*F-F*y)*F-F*(y*F-F*y) = (1-F-F)*(y*F-F*y)
    noncomm_ring [hFF, ← mul_assoc F F y, mul_assoc y F F]
  have hsq {x : B} (hx : x ∈ D.range) : D (D x) = x := by
    rw [hodd (show D x ∈ D.range from ⟨x,rfl⟩), hodd hx, ← mul_assoc, huu, one_mul]
  constructor
  · apply isCompl_iff.mpr
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hk hr
      have hk' : D x = 0 := hk
      rw [← hsq hr, hk', map_zero]
    · apply codisjoint_iff.mpr
      apply top_unique
      intro x _
      apply Submodule.mem_sup.mpr
      refine ⟨x - D (D x), ?_, D (D x), ⟨D x,rfl⟩, sub_add_cancel _ _⟩
      change D (x - D (D x)) = 0
      rw [map_sub, hsq (show D x ∈ D.range from ⟨x,rfl⟩), sub_self]
  · intro p hp x hx
    change lpNorm τ p x ≤ lpNorm τ p (D x)
    rw [hodd hx]
    have habs : star (U*x) * (U*x) = star x * x := by
      rw [star_mul, hstar, mul_assoc, ← mul_assoc U U, huu, one_mul]
    simp only [lpNorm, habs, le_refl]
