import OMAStatements.S_mo_209900

namespace OMA.P_mo_209900
open OMA.S_mo_209900 Filter
open scoped Topology

theorem solution : ∀ (F D : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ n x, HasDerivAt (F n) (D n x) x) →
    (∀ x, Tendsto (fun n => F n x) atTop (𝓝 |x|)) →
    ¬ TendstoUniformlyOnFilter D g atTop (𝓝 (0 : ℝ)) := by
  intro F D g hF hlim hunif
  have hd : HasDerivAt (fun x : ℝ => |x|) (g 0) 0 :=
    hasDerivAt_of_tendstoUniformlyOnFilter hunif
      (Eventually.of_forall fun p => hF p.1 p.2)
      (Eventually.of_forall hlim)
  exact not_differentiableAt_abs_zero hd.differentiableAt

end OMA.P_mo_209900

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := OMA.P_mo_209900.solution
