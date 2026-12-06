import OMAStatements.S_mo_227735
import Mathlib

/-!
# Proof for MathOverflow 227735

Proves `OMA.S_mo_227735.main`: for `L a b x y t = a * x + b * y + t * max a b`,
verifies the initial value at `t = 0` and all three `HasDerivAt` identities.
-/

namespace OMA.P_mo_227735

open OMA.S_mo_227735

private theorem proof_main : ∀ a b x y t : ℝ,
    L a b x y 0 = a * x + b * y ∧
    HasDerivAt (fun s => L a b x y s) (max a b) t ∧
    HasDerivAt (fun s => L a b s y t) a x ∧
    HasDerivAt (fun s => L a b x s t) b y := by
  intro a b x y t
  refine ⟨by simp [L], ?_, ?_, ?_⟩
  · simpa [L] using ((hasDerivAt_id t).mul_const (max a b)).const_add (a * x + b * y)
  · simpa [L] using (((hasDerivAt_id x).const_mul a).add_const (b * y)).add_const (t * max a b)
  · simpa [L] using (((hasDerivAt_id y).const_mul b).const_add (a * x)).add_const (t * max a b)

end OMA.P_mo_227735

/-- Proves `OMA.S_mo_227735.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_227735.main :=
  OMA.P_mo_227735.proof_main
