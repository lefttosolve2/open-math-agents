import OMAStatements.S_mse_2981380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2981380.main := by
  intro R _ e he
  have he' : (1 - e) * (1 - e) = 1 - e := by linear_combination he
  have hm1 : ∀ x ∈ Ideal.span {e}, e * x = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_left_comm, he]
  have hm2 : ∀ x ∈ Ideal.span {1 - e}, (1 - e) * x = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_left_comm, he']
  refine ⟨?_, hm1, hm2⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  obtain ⟨h1, h2⟩ := Ideal.mem_inf.mp hx
  have a := hm1 x h1
  have b := hm2 x h2
  calc x = e * ((1 - e) * x) := by rw [b, a]
    _ = (e - e * e) * x := by ring
    _ = 0 := by rw [he, sub_self, zero_mul]
