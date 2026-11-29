import OMAStatements.S_mo_386995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386995.main := by
  refine ⟨fun G H _ _ f => ?_, fun S _ _ hl hr => ?_⟩
  · have h1 : f 1 = 1 := by
      have h : f 1 * f 1 = f 1 * 1 := by rw [← map_mul, mul_one, mul_one]
      exact mul_left_cancel h
    refine ⟨h1, fun x => ?_⟩
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, mul_inv_cancel, h1]
  · obtain ⟨a⟩ := ‹Nonempty S›
    obtain ⟨e, he⟩ := (hl a).2 a
    obtain ⟨e', he'⟩ := (hr a).2 a
    simp only at he he'
    have hright : ∀ x, x * e = x := by
      intro x
      obtain ⟨s, hs⟩ := (hr a).2 x
      simp only at hs
      rw [← hs, mul_assoc, he]
    have hleft : ∀ x, e' * x = x := by
      intro x
      obtain ⟨s, hs⟩ := (hl a).2 x
      simp only at hs
      rw [← hs, ← mul_assoc, he']
    have hee : e' = e := by
      have h1 := hright e'
      have h2 := hleft e
      rw [h2] at h1
      exact h1.symm
    subst hee
    refine ⟨e', fun x => ⟨hleft x, hright x⟩, fun x => ?_⟩
    obtain ⟨y, hy⟩ := (hl x).2 e'
    obtain ⟨z, hz⟩ := (hr x).2 e'
    simp only at hy hz
    have hzy : z = y := by
      calc z = z * e' := (hright z).symm
        _ = z * (x * y) := by rw [hy]
        _ = (z * x) * y := (mul_assoc _ _ _).symm
        _ = e' * y := by rw [hz]
        _ = y := hleft y
    exact ⟨y, hy, hzy ▸ hz⟩
