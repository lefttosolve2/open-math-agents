import OMAStatements.S_mo_307750

namespace OMA.P_mo_307750

open OMA.S_mo_307750

theorem solution : ∀ y : ℝ,
    ((1 - y) + y - 1) ^ 2 = 0 ∧
    deriv (deriv (fun x : ℝ => (x + y - 1) ^ 2)) (1 - y) = 2 ∧
    deriv (deriv (fun _ : ℝ => (0 : ℝ))) (1 - y) = 0 := by
  intro y
  refine ⟨by ring, ?_, ?_⟩
  · have hd1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
      ext x
      have hlin : HasDerivAt (fun x : ℝ => x + y - 1) 1 x := by
        simpa using ((hasDerivAt_id x).add_const y).sub_const 1
      exact ((hlin.pow 2).congr_deriv (by simp)).deriv
    rw [hd1]
    have hlin : HasDerivAt (fun x : ℝ => 2 * (x + y - 1)) 2 (1 - y) := by
      have h1 : HasDerivAt (fun x : ℝ => x + y - 1) 1 (1 - y) := by
        simpa using ((hasDerivAt_id (1 - y)).add_const y).sub_const 1
      simpa using h1.const_mul 2
    exact hlin.deriv
  · simp

end OMA.P_mo_307750

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := OMA.P_mo_307750.solution
