import OMAStatements.S_mo_232888
open OMA.S_mo_232888
namespace OMAAux_S_mo_232888

theorem main_aux : ∀ (u v : ℝ → ℝ) (x : ℝ), DifferentiableAt ℝ u x →
    DifferentiableAt ℝ v x →
    deriv (fun ε : ℝ => (u x + ε * v x) * deriv (fun y => u y + ε * v y) x) 0 =
       u x * deriv v x + v x * deriv u x  := by
  intro u v x hu hv
  have e : (fun ε : ℝ => (u x + ε * v x) * deriv (fun y => u y + ε * v y) x) =
      fun ε => (u x + ε * v x) * (deriv u x + ε * deriv v x) := by
    funext ε
    rw [(hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)).deriv.symm]
    rfl
  rw [e]
  have h : HasDerivAt (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x))
      (1 * v x * (deriv u x + 0 * deriv v x) + (u x + 0 * v x) * (1 * deriv v x)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x)).mul
      (((hasDerivAt_id (0 : ℝ)).mul_const (deriv v x)).const_add (deriv u x))
  rw [h.deriv]
  ring
end OMAAux_S_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by exact @OMAAux_S_mo_232888.main_aux
