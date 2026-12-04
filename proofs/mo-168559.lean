import OMAStatements.S_mo_168559
import Mathlib

-- Problem: Is translation by the free group (in two generators) of squares a free action
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Send the two generators to two reflections of the infinite dihedral group. Squares of the
-- generators go to 1, so the whole image of the squaring map goes to 1, while (ab)^k goes to the
-- rotation by k. Hence the cosets of (ab)^k are pairwise different and the index is infinite.

open OMA.S_mo_168559 in
theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  let π : FreeGroup (Fin 2) →* DihedralGroup 0 :=
    FreeGroup.lift ![DihedralGroup.sr 0, DihedralGroup.sr 1]
  have hπα : ∀ x, π (α x) = 1 := by
    have h : π.comp α = 1 := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i <;> simp [α, π, sq]
    intro x
    exact DFunLike.congr_fun h x
  have hab : ∀ k : ℕ, π (ab ^ k) = DihedralGroup.r (k : ZMod 0) := by
    intro k
    have h1 : π ab = DihedralGroup.r 1 := by
      simp [ab, π]
    rw [map_pow, h1, DihedralGroup.r_one_pow]
  have h1 : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    intro j k hjk hmem
    obtain ⟨x, hx⟩ := hmem
    have h := hπα x
    rw [hx, map_mul, map_inv, hab, hab, inv_mul_eq_one] at h
    exact hjk (Nat.cast_injective (R := ZMod 0) (DihedralGroup.r.inj h))
  refine ⟨h1, ?_⟩
  rw [Subgroup.index_eq_zero_iff_infinite]
  exact Infinite.of_injective
    (fun k : ℕ => (QuotientGroup.mk (ab ^ k) : FreeGroup (Fin 2) ⧸ α.range))
    (fun j k h => by
      by_contra hjk
      exact h1 j k hjk (QuotientGroup.eq.mp h))
