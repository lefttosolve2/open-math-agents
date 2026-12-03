import OMAStatements.S_mo_232888

namespace OMA.P_mo_232888
open OMA.S_mo_232888

theorem solution : ∀ (u v : ℝ → ℝ) (x : ℝ), DifferentiableAt ℝ u x →
    DifferentiableAt ℝ v x →
    deriv (fun ε : ℝ => (u x + ε * v x) * deriv (fun y => u y + ε * v y) x) 0 =
       u x * deriv v x + v x * deriv u x := by
  intro u v x hu hv
  have hlin : ∀ ε : ℝ, deriv (fun y => u y + ε * v y) x = deriv u x + ε * deriv v x := by
    intro ε
    have hd : HasDerivAt (fun y => u y + ε * v y) (deriv u x + ε * deriv v x) x :=
      hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)
    exact hd.deriv
  simp_rw [hlin]
  have hd1 : HasDerivAt (fun ε : ℝ => u x + ε * v x) (0 + 1 * v x) 0 :=
    (hasDerivAt_const 0 (u x)).add ((hasDerivAt_id 0).mul_const (v x))
  have hd2 : HasDerivAt (fun ε : ℝ => deriv u x + ε * deriv v x) (0 + 1 * deriv v x) 0 :=
    (hasDerivAt_const 0 (deriv u x)).add ((hasDerivAt_id 0).mul_const (deriv v x))
  have hd : HasDerivAt (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x))
      (u x * deriv v x + v x * deriv u x) 0 := (hd1.mul hd2).congr_deriv (by ring)
  exact hd.deriv

end OMA.P_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := OMA.P_mo_232888.solution
