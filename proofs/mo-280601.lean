import OMAStatements.S_mo_280601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs h3
  have hs0 : s ≠ 0 := ne_of_gt hs
  have h1 : 1/s * (1/s) = 1/3 := by
    rw [div_mul_div_comm, one_mul, ← sq, h3]
  have h2 : s⁻¹ * s⁻¹ = 1/3 := by
    rw [← h1]; simp
  have h4 : (s * s)⁻¹ = 1/3 := by
    rw [← h2, mul_inv]
  have h5 : (s ^ 2)⁻¹ = 1/3 := by
    rw [h3]; norm_num
  constructor
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [OMA.S_mo_280601.p, Fin.sum_univ_three] <;>
      first
        | linarith
        | nlinarith [h1, h2, h4, h5]
        | (field_simp; nlinarith [h3])
  · rintro ⟨a, b⟩ ⟨c, d⟩ hne
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [OMA.S_mo_280601.p, Fin.sum_univ_three] at hne ⊢ <;>
      first
        | linarith
        | nlinarith [h1, h2, h4, h5]
        | (field_simp; nlinarith [h3])
