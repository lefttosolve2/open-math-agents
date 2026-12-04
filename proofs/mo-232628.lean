import OMAStatements.S_mo_232628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hbdd s t θ h0 h1
  have key : ∀ x : X, (1-θ)*OMA.S_mo_232628.dual f h s + θ*OMA.S_mo_232628.dual f h t
      ≤ f x + ((1-θ)*s+θ*t) * h x := by
    intro x
    have hs : OMA.S_mo_232628.dual f h s ≤ f x + s * h x := by
      unfold OMA.S_mo_232628.dual
      exact csInf_le (hbdd s) (Set.mem_range_self x)
    have ht : OMA.S_mo_232628.dual f h t ≤ f x + t * h x := by
      unfold OMA.S_mo_232628.dual
      exact csInf_le (hbdd t) (Set.mem_range_self x)
    have h1' : 0 ≤ 1 - θ := by linarith
    have a := mul_le_mul_of_nonneg_left hs h1'
    have b := mul_le_mul_of_nonneg_left ht h0
    have e : f x + ((1-θ)*s+θ*t) * h x = (1-θ) * (f x + s * h x) + θ * (f x + t * h x) := by
      ring
    rw [e]
    exact add_le_add a b
  show (1-θ)*OMA.S_mo_232628.dual f h s + θ*OMA.S_mo_232628.dual f h t
      ≤ sInf (Set.range (fun x => f x + ((1-θ)*s+θ*t) * h x))
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact key x
