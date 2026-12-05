import OMAStatements.S_mo_162901

open OMA.S_mo_162901

namespace OMA.P_mo_162901
end OMA.P_mo_162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β hd hd₀ hr
  obtain ⟨hd1, hd2, hd3⟩ := hd
  obtain ⟨h01, h02, h03⟩ := hd₀
  obtain ⟨hα, hαβ, hr⟩ := hr
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · have h := hr x y x
    have e1 : d x x = 0 := (hd1 x x).2 rfl
    have e2 : d₀ x x = 0 := (h01 x x).2 rfl
    have s1 := hd2 y x
    have s2 := h02 y x
    simp only [defect] at h
    rw [e1, e2, s1, s2] at h
    simp only [sub_zero, ← two_mul, mul_left_comm α 2, mul_left_comm β 2] at h
    exact ⟨le_of_mul_le_mul_left h.1 two_pos, le_of_mul_le_mul_left h.2 two_pos⟩
  · have h := hr x y z
    have t1 := hd3 x y z
    have t2 := h03 x y z
    simp only [defect] at h ⊢
    obtain ⟨ha, hb⟩ := h
    constructor
    · intro h0
      rw [h0] at ha
      have k1 : 0 ≤ α * (d₀ x y + d₀ y z - d₀ x z) := mul_nonneg hα.le (sub_nonneg.2 t2)
      have k2 : α * (d₀ x y + d₀ y z - d₀ x z) = 0 := le_antisymm ha k1
      rcases mul_eq_zero.1 k2 with h | h
      · exact absurd h hα.ne'
      · exact h
    · intro h0
      rw [h0, mul_zero] at hb
      exact le_antisymm hb (sub_nonneg.2 t1)
