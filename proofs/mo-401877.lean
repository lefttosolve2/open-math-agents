import OMAStatements.S_mo_401877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401877.main := by
  intro X R a hpos scale
  constructor
  · intro ha
    constructor
    · rintro ⟨K, h⟩
      refine ⟨K * (1 - 2*a), fun x => ?_⟩
      have hh := h x 1 zero_le_one
      rw [one_mul, scale x 1 zero_le_one, mul_one] at hh
      exact (div_le_iff₀ (by linarith)).mp hh
    · rintro ⟨C, h⟩
      refine ⟨C / (-2*a), fun x t ht => ?_⟩
      have hp : 0 < -2*a := by linarith
      have hd : 0 < 1 - 2*a*t := by nlinarith [mul_nonneg hp.le ht]
      rw [scale x t ht, ← mul_div_assoc, div_le_iff₀ hd, div_mul_eq_mul_div, le_div_iff₀ hp]
      have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x) ht) hp.le
      nlinarith [hpos x, h x]
  · rintro rfl
    have stat : ∀ x t, 0 ≤ t → R x t = R x 0 := by
      intro x t ht
      simpa using scale x t ht
    constructor
    · intro h
      obtain ⟨x,t,ht,hlt⟩ := h 0
      refine ⟨x, ?_⟩
      rw [stat x t ht] at hlt
      exact pos_of_mul_pos_right hlt ht
    · rintro ⟨x,hx⟩ K
      let t := (|K| + 1) / R x 0
      have ht : 0 ≤ t := by dsimp [t]; positivity
      refine ⟨x,t,ht,?_⟩
      rw [stat x t ht]
      dsimp [t]
      rw [div_mul_cancel₀ _ hx.ne']
      linarith [le_abs_self K]
