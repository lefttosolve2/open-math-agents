import OMAStatements.S_mo_232628
import Mathlib

open OMA.S_mo_232628


theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hb s t θ h0 h1
  unfold dual
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  have e1 : sInf (Set.range fun x => f x + s * h x) ≤ f x + s * h x := csInf_le (hb s) ⟨x, rfl⟩
  have e2 : sInf (Set.range fun x => f x + t * h x) ≤ f x + t * h x := csInf_le (hb t) ⟨x, rfl⟩
  have e3 := mul_le_mul_of_nonneg_left e1 (by linarith : (0:ℝ) ≤ 1 - θ)
  have e4 := mul_le_mul_of_nonneg_left e2 h0
  simp only
  linarith
