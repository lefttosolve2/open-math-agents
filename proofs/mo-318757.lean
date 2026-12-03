import OMAStatements.S_mo_318757

namespace OMA.P_mo_318757

open OMA.S_mo_318757

theorem solution : ∀ (E : Type*) [AddCommGroup E] [Module ℝ E]
    (J : E →ₗ[ℝ] E) (L : Submodule ℝ E) (q : E → ℝ),
    (∀ v, 0 ≤ q v) → (∀ v, q v = 0 ↔ v ∈ L) →
    (∀ v, v ∈ L → J v ∈ L → v = 0) →
    ∀ v, v ≠ 0 → 0 < q v + q (J v) := by
  intro E _ _ J L q hnn hzero hdisj v hv
  have h1 : 0 ≤ q v := hnn v
  have h2 : 0 ≤ q (J v) := hnn (J v)
  by_contra hle
  push_neg at hle
  have hq1 : q v = 0 := by linarith
  have hq2 : q (J v) = 0 := by linarith
  exact hv (hdisj v ((hzero v).mp hq1) ((hzero (J v)).mp hq2))

end OMA.P_mo_318757

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := OMA.P_mo_318757.solution
