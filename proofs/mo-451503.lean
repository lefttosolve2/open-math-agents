import OMAStatements.S_mo_451503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have key : (n:ℝ) * (c / Real.sqrt n) ^ 2 = c ^ 2 := by
    field_simp
    rw [hs]
    ring
  constructor
  · intro x hx
    have ht0 : 0 ≤ c / Real.sqrt n := by positivity
    calc c ^ 2 = (n:ℝ) * (c / Real.sqrt n) ^ 2 := key.symm
      _ = ∑ _i : Fin n, (c / Real.sqrt n) ^ 2 := by simp
      _ ≤ ∑ i, (x i) ^ 2 := Finset.sum_le_sum (fun i _ => by
          have := hx i
          nlinarith)
  · refine ⟨fun _ => c / Real.sqrt n, fun _ => rfl, ?_⟩
    simp [key]
