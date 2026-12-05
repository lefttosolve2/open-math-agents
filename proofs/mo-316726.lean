import OMAStatements.S_mo_316726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  constructor
  · intro l m
    constructor
    · intro hex
      obtain ⟨u, v, hu, hv, hvu, h⟩ := hex
      have huv : u * l = u * m := by
        calc
          u * l = v * l := by rw [hvu]
          _ = m * u := h
          _ = u * m := mul_comm _ _
      exact mul_left_cancel₀ hu huv
    · intro hlm
      subst m
      exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by simp⟩
  · intro l u v hv hcomm hu hv2
    subst v
    have hz : u * (u - 1) = 0 := by
      calc
        u * (u - 1) = u ^ 2 - u := by ring
        _ = 0 := sub_eq_zero.mpr hu
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact Or.inl ⟨h0, h0⟩
    · have hone : u = 1 := sub_eq_zero.mp h1
      exact Or.inr ⟨hone, hone⟩
