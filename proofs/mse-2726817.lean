import OMAStatements.S_mse_2726817
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2726817.main := by
  rintro ⟨e, he, he1, hid⟩
  have h1 : ∀ x : ℝ, x ≠ 1 → e x = 1 := by
    intro x hx
    have h' : e x * (x - 1) = x - 1 :=
      hid (fun x => x - 1) (continuous_id.sub continuous_const) (by norm_num) x
    have hx' : x - 1 ≠ 0 := sub_ne_zero.mpr hx
    exact mul_right_cancel₀ hx' (h'.trans (one_mul _).symm)
  have hc : IsClosed {x : ℝ | e x = 1} := isClosed_eq he continuous_const
  have hsub : Set.Ioi (1 : ℝ) ⊆ {x | e x = 1} := fun x hx => h1 x (ne_of_gt hx)
  have hcl := hc.closure_subset_iff.mpr hsub
  rw [closure_Ioi] at hcl
  have hmem : e 1 = 1 := hcl (Set.mem_Ici.mpr le_rfl)
  linarith
