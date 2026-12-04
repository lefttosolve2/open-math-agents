import OMAStatements.S_mo_247882

namespace OMA.P_mo_247882

open OMA.S_mo_247882

theorem solution :
    (∀ x y u v : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → (x - u) ^ 2 + (y - v) ^ 2 ≤ 2) ∧
    ((1 : ℝ) - 0) ^ 2 + ((1 : ℝ) - 0) ^ 2 = 2 := by
  refine ⟨?_, by norm_num⟩
  intro x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
  have h1 : (x - u) ^ 2 ≤ 1 := by nlinarith
  have h2 : (y - v) ^ 2 ≤ 1 := by nlinarith
  linarith

end OMA.P_mo_247882

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := OMA.P_mo_247882.solution
