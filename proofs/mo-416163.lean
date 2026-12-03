import OMAStatements.S_mo_416163

namespace OMA.P_mo_416163

open OMA.S_mo_416163

theorem solution : (∀ (g : Mat) (a : Tensor), Matrix.det g = 1 →
      hyper (act1 g a) = hyper a ∧ hyper (act2 g a) = hyper a ∧ hyper (act3 g a) = hyper a) ∧
    (∃ a b : Tensor, hyper a ≠ hyper b) := by
  refine ⟨?_, ?_⟩
  · intro g a hg
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hg
    have h1 : hyper (act1 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act1, Fin.sum_univ_two]
      ring
    have h2 : hyper (act2 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act2, Fin.sum_univ_two]
      ring
    have h3 : hyper (act3 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act3, Fin.sum_univ_two]
      ring
    rw [h1, h2, h3, hdet]
    simp
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    simp [hyper]

end OMA.P_mo_416163

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := OMA.P_mo_416163.solution
