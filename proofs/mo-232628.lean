import OMAStatements.S_mo_232628
import Mathlib

open OMA.S_mo_232628

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hbdd s t θ h0 h1
  unfold dual
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  have hs : sInf (Set.range (fun x => f x + s * h x)) ≤ f x + s * h x :=
    csInf_le (hbdd s) ⟨x, rfl⟩
  have ht : sInf (Set.range (fun x => f x + t * h x)) ≤ f x + t * h x :=
    csInf_le (hbdd t) ⟨x, rfl⟩
  have e : f x + ((1 - θ) * s + θ * t) * h x
      = (1 - θ) * (f x + s * h x) + θ * (f x + t * h x) := by ring
  simp only
  rw [e]
  have a1 := mul_le_mul_of_nonneg_left hs (by linarith : (0:ℝ) ≤ 1 - θ)
  have a2 := mul_le_mul_of_nonneg_left ht h0
  linarith
