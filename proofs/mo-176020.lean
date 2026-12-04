import OMAStatements.S_mo_176020

namespace OMA.P_mo_176020

open OMA.S_mo_176020

theorem solution : (∀ t : ℂ, F 0 t = 0 ∧
    HasDerivAt (fun u => F u t 0) 1 0 ∧
    HasDerivAt (fun u => F u t 1) t 0 ∧
    HasDerivAt (fun u => F u t 2) (t^2) 0) ∧
  (∀ u t : ℂ, F u t 0 * F u t 2 = (F u t 1)^2) ∧
  (∀ x y z : ℂ, ∃ a b c : ℂ, x = a+b+c ∧ y = -a+c ∧ z = a+c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [F]
    · simpa [F] using hasDerivAt_id' (0 : ℂ)
    · simpa [F] using (hasDerivAt_id' (0 : ℂ)).mul_const t
    · simpa [F] using (hasDerivAt_id' (0 : ℂ)).mul_const (t ^ 2)
  · intro u t
    simp [F]
    ring
  · intro x y z
    refine ⟨(z - y) / 2, x - z, (z + y) / 2, ?_, ?_, ?_⟩ <;> ring

end OMA.P_mo_176020

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := OMA.P_mo_176020.solution
