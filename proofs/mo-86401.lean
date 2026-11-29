import OMAStatements.S_mo_86401
import Mathlib

namespace OMA.S_mo_86401.Aux

lemma part1 (k : ℕ) (hk : k = 2 ∨ k = 4 ∨ k = 8) :
    (2 * Real.cos (k * Real.pi / 9)) ^ 3 - 3 * (2 * Real.cos (k * Real.pi / 9)) + 1 = 0 := by
  have h3 : Real.cos (3 * (k * Real.pi / 9)) = -1 / 2 := by
    rcases hk with rfl | rfl | rfl
    · have : 3 * ((2:ℕ) * Real.pi / 9) = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    · have : 3 * ((4:ℕ) * Real.pi / 9) = Real.pi / 3 + Real.pi := by push_cast; ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
    · have : 3 * ((8:ℕ) * Real.pi / 9) = (Real.pi - Real.pi / 3) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rw [Real.cos_three_mul] at h3
  linear_combination 2 * h3

lemma part2 (k : ℕ) (hk : k = 2 ∨ k = 4 ∨ k = 8) :
    (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) ^ 3
        - 21 * (3 / (2 * Real.cos (k * Real.pi / 7)) + 2) + 7 = 0 := by
  set θ : ℝ := k * Real.pi / 7 with hθ
  have hk' : ∃ m : ℕ, k = 2 * m := by
    rcases hk with h | h | h
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨4, h⟩
  obtain ⟨m, hm⟩ := hk'
  have h43 : Real.cos (4 * θ) = Real.cos (3 * θ) := by
    have : 4 * θ = (m : ℝ) * (2 * Real.pi) - 3 * θ := by
      rw [hθ, hm]; push_cast; ring
    rw [this, Real.cos_nat_mul_two_pi_sub]
  have h4 : Real.cos (4 * θ) = 2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1 := by
    have : 4 * θ = 2 * (2 * θ) := by ring
    rw [this, Real.cos_two_mul, Real.cos_two_mul]
  rw [h4, Real.cos_three_mul] at h43
  set c := Real.cos θ with hc
  have hne : c ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).1 h1
    have hpi := Real.pi_pos
    have : (n : ℝ) * 14 = k := by
      have : (n : ℝ) * (2 * Real.pi) = k * Real.pi / 7 := hn
      field_simp at this
      nlinarith
    have : (n : ℤ) * 14 = k := by exact_mod_cast this
    rcases hk with rfl | rfl | rfl <;> omega
  have hP : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := by
    have : (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 := by linear_combination h43
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0] at hP; norm_num at hP
  field_simp
  linear_combination (-27) * hP

end OMA.S_mo_86401.Aux

theorem OMA.solution : type_of% @OMA.S_mo_86401.main :=
  ⟨OMA.S_mo_86401.Aux.part1, OMA.S_mo_86401.Aux.part2⟩
