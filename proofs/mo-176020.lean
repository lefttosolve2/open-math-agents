import OMAStatements.S_mo_176020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have e0 : (fun u : ℂ => OMA.S_mo_176020.F u t 0) = fun u => u := by
      funext u
      simp [OMA.S_mo_176020.F]
    have e1 : (fun u : ℂ => OMA.S_mo_176020.F u t 1) = fun u => u * t := by
      funext u
      simp [OMA.S_mo_176020.F]
    have e2 : (fun u : ℂ => OMA.S_mo_176020.F u t 2) = fun u => u * t ^ 2 := by
      funext u
      simp [OMA.S_mo_176020.F]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [OMA.S_mo_176020.F]
    · rw [e0]
      exact hasDerivAt_id (0 : ℂ)
    · rw [e1]
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const t
    · rw [e2]
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (t ^ 2)
  · intro u t
    simp [OMA.S_mo_176020.F]
    ring
  · intro x y z
    refine ⟨(z - y) / 2, x - z, (z + y) / 2, ?_, ?_, ?_⟩ <;> ring
