import OMAStatements.S_mo_368289
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_368289.main := by
  intro n K hn hK
  have p1 : ∀ f : Fin n → ℝ, (∑ i, (f i)^2) = n → ∀ i, |f i| ≤ K := by
    intro f hf i
    have h : (f i)^2 ≤ n := by
      rw [← hf]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)
    calc |f i| = Real.sqrt ((f i)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h
      _ ≤ K := hK
  exact ⟨p1, fun A α h f hf => h f hf (p1 f hf)⟩
