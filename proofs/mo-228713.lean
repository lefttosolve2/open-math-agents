import OMAStatements.S_mo_228713

namespace OMA.P_mo_228713
open OMA.S_mo_228713

theorem solution : ∀ f : ZMod 5 → ZMod 5,
    (∀ x, f (2*x) = f x) → ∀ x, x ≠ 0 → f x = f 1 := by
  intro f hf x hx
  have h2 : f 2 = f 1 := by
    have h := hf 1
    rwa [mul_one] at h
  have h4 : f 4 = f 1 := by
    have h := hf 2
    have h22 : (2 * 2 : ZMod 5) = 4 := by decide
    rw [h22, h2] at h
    exact h
  have h3 : f 3 = f 1 := by
    have h := hf 4
    have h24 : (2 * 4 : ZMod 5) = 3 := by decide
    rw [h24, h4] at h
    exact h
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3
  · exact h4

end OMA.P_mo_228713

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := OMA.P_mo_228713.solution
