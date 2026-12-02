import OMAStatements.S_mo_343158
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_343158.main := by
  rintro ⟨f, hf⟩
  have hsq : ∀ g : QuaternionGroup 2, g * g ∈ Subgroup.center (QuaternionGroup 2) := by
    intro g
    rw [Subgroup.mem_center_iff]
    revert g
    decide
  have hq : ∀ x : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2), x * x = 1 := by
    intro x
    refine QuotientGroup.induction_on x ?_
    intro g
    rw [← QuotientGroup.mk_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (hsq g)
  have hfx : ∀ x, f x * f x = 1 := by
    intro x
    rw [← map_mul, hq, map_one]
  have hQ : ∀ g : QuaternionGroup 2, g * g = 1 → g = 1 ∨ g = QuaternionGroup.a 2 := by
    decide
  have hx1 : (QuotientGroup.mk (QuaternionGroup.a 1) :
      QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) ≠ 1 := by
    intro h
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff] at h
    revert h
    decide
  have hy1 : (QuotientGroup.mk (QuaternionGroup.xa 0) :
      QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) ≠ 1 := by
    intro h
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff] at h
    revert h
    decide
  have hxy : (QuotientGroup.mk (QuaternionGroup.a 1) :
      QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) ≠
      QuotientGroup.mk (QuaternionGroup.xa 0) := by
    intro h
    rw [QuotientGroup.eq, Subgroup.mem_center_iff] at h
    revert h
    decide
  rcases hQ _ (hfx (QuotientGroup.mk (QuaternionGroup.a 1))) with h1 | h1 <;>
    rcases hQ _ (hfx (QuotientGroup.mk (QuaternionGroup.xa 0))) with h2 | h2
  · exact hxy (hf (h1.trans h2.symm))
  · exact hx1 (hf (h1.trans (map_one f).symm))
  · exact hy1 (hf (h2.trans (map_one f).symm))
  · exact hxy (hf (h1.trans h2.symm))
