import OMAStatements.S_mo_232888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have h1 : ∀ ε : ℝ, deriv (fun y => u y + ε * v y) x = deriv u x + ε * deriv v x := by
    intro ε
    have h := hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)
    exact h.deriv
  simp only [h1]
  have hA : HasDerivAt (fun ε : ℝ => u x + ε * v x) (v x) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x)
    simpa using h
  have hB : HasDerivAt (fun ε : ℝ => deriv u x + ε * deriv v x) (deriv v x) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (deriv v x)).const_add (deriv u x)
    simpa using h
  have h2 : HasDerivAt (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x))
      (v x * (deriv u x + 0 * deriv v x) + (u x + 0 * v x) * deriv v x) 0 := hA.mul hB
  rw [h2.deriv]
  ring
