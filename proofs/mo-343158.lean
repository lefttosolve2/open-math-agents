import OMAStatements.S_mo_343158
import Mathlib.Tactic

-- Problem: Q₈ / Z(Q₈) does not embed into Q₈ (MathOverflow 343158)
-- Credit: @yhay81
-- Every square in Q₈ is 1 or a 2, which is central, so every element of Q₈ / Z has square 1.
-- Q₈ has only two elements with square 1, but Q₈ / Z has three distinct elements 1, a 1, xa 0.

namespace OMA.P343158

open QuaternionGroup

theorem a2_center : (a 2 : QuaternionGroup 2) ∈ Subgroup.center (QuaternionGroup 2) := by
  rw [Subgroup.mem_center_iff]
  decide

theorem sq_cases : ∀ g : QuaternionGroup 2, g ^ 2 = 1 ∨ g ^ 2 = a 2 := by decide

theorem sq_one : ∀ g : QuaternionGroup 2, g ^ 2 = 1 → g = 1 ∨ g = a 2 := by decide

theorem not_center (g : QuaternionGroup 2) (h : ∃ k, k * g ≠ g * k) :
    g ∉ Subgroup.center (QuaternionGroup 2) := by
  rw [Subgroup.mem_center_iff]
  intro hc
  obtain ⟨k, hk⟩ := h
  exact hk (hc k)

end OMA.P343158

open OMA.P343158 QuaternionGroup in
theorem OMA.solution : type_of% @OMA.S_mo_343158.main := by
  rintro ⟨f, hf⟩
  have hsq : ∀ q : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2), q ^ 2 = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      rcases sq_cases g with h | h
      · rw [h]; exact Subgroup.one_mem _
      · rw [h]; exact a2_center
  have himg : ∀ q, f q = 1 ∨ f q = a 2 := fun q => sq_one _ (by rw [← map_pow, hsq, map_one])
  let q0 : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2) := QuotientGroup.mk 1
  let q1 : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2) := QuotientGroup.mk (a 1)
  let q2 : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2) := QuotientGroup.mk (xa 0)
  have d01 : q0 ≠ q1 := by
    intro h
    rw [QuotientGroup.eq] at h
    exact not_center _ ⟨xa 0, by decide⟩ h
  have d02 : q0 ≠ q2 := by
    intro h
    rw [QuotientGroup.eq] at h
    exact not_center _ ⟨a 1, by decide⟩ h
  have d12 : q1 ≠ q2 := by
    intro h
    rw [QuotientGroup.eq] at h
    exact not_center _ ⟨a 1, by decide⟩ h
  rcases himg q0 with h0 | h0 <;> rcases himg q1 with h1 | h1 <;> rcases himg q2 with h2 | h2
  all_goals first
    | exact d01 (hf (h0.trans h1.symm))
    | exact d02 (hf (h0.trans h2.symm))
    | exact d12 (hf (h1.trans h2.symm))
