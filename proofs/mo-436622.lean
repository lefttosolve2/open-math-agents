import OMAStatements.S_mo_436622
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Conj

open OMA.S_mo_436622

theorem OMA.solution : type_of% @OMA.S_mo_436622.main := by
  have hrel : y⁻¹ * x ^ 2 * y = x ^ 3 := by
    have h : PresentedGroup.mk _ ((FreeGroup.of (1 : Fin 2))⁻¹ *
        FreeGroup.of 0 ^ 2 * FreeGroup.of 1) =
        PresentedGroup.mk _ (FreeGroup.of (0 : Fin 2) ^ 3) :=
      PresentedGroup.mk_eq_mk_of_mul_inv_mem
        (rels := {(FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 ^ 2 *
          FreeGroup.of 1 * (FreeGroup.of 0 ^ 3)⁻¹}) (Set.mem_singleton _)
    simpa only [map_mul, map_inv, map_pow, x, y, PresentedGroup.of] using h
  have hp (n : ℕ) : y⁻¹ * x ^ (2 * n) * y = x ^ (3 * n) := by
    calc
      y⁻¹ * x ^ (2 * n) * y = (y⁻¹ * x ^ 2 * (y⁻¹)⁻¹) ^ n := by
        rw [conj_pow, inv_inv, pow_mul]
      _ = (x ^ 3) ^ n := by rw [inv_inv, hrel]
      _ = x ^ (3 * n) := by rw [pow_mul]
  let g : Fin 2 → BS23 := fun i => if i = 0 then x ^ 6 else y
  have hg : ∀ r ∈ ({(FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 ^ 2 *
      FreeGroup.of 1 * (FreeGroup.of 0 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift g r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst r
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, g]
    change y⁻¹ * (x ^ 6) ^ 2 * y * ((x ^ 6) ^ 3)⁻¹ = 1
    rw [← pow_mul, ← pow_mul]
    change y⁻¹ * x ^ 12 * y * (x ^ 18)⁻¹ = 1
    rw [show y⁻¹ * x ^ 12 * y = x ^ 18 from hp 6, mul_inv_cancel]
  let f : BS23 →* BS23 := PresentedGroup.toGroup hg
  have hx : f x = x ^ 6 := by
    change f (PresentedGroup.of 0) = x ^ 6
    rw [show f (PresentedGroup.of 0) = g 0 from PresentedGroup.toGroup.of hg]
    rfl
  have hy : f y = y := by
    change f (PresentedGroup.of 1) = y
    rw [show f (PresentedGroup.of 1) = g 1 from PresentedGroup.toGroup.of hg]
    rfl
  refine ⟨f, hx, hy, ?_⟩
  have h6 : x ^ 6 ∈ f.range := ⟨x, hx⟩
  have hY : y ∈ f.range := ⟨y, hy⟩
  have h9 : x ^ 9 ∈ f.range := by
    rw [← show y⁻¹ * x ^ 6 * y = x ^ 9 from hp 3]
    exact f.range.mul_mem (f.range.mul_mem (f.range.inv_mem hY) h6) hY
  have h3 : x ^ 3 ∈ f.range := by
    rw [← show x ^ 9 * (x ^ 6)⁻¹ = x ^ 3 by group]
    exact f.range.mul_mem h9 (f.range.inv_mem h6)
  have h2 : x ^ 2 ∈ f.range := by
    have h : y * x ^ 3 * y⁻¹ = x ^ 2 := by
      rw [← hrel]
      group
    rw [← h]
    exact f.range.mul_mem (f.range.mul_mem hY h3) (f.range.inv_mem hY)
  have hX : x ∈ f.range := by
    rw [← show x ^ 3 * (x ^ 2)⁻¹ = x by group]
    exact f.range.mul_mem h3 (f.range.inv_mem h2)
  intro z
  apply MonoidHom.mem_range.mp
  apply PresentedGroup.generated_by _ f.range
  intro i
  fin_cases i
  · exact hX
  · exact hY
