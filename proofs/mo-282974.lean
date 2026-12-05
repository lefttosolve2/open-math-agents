import OMAStatements.S_mo_282974
import Mathlib
open OMA.S_mo_282974
theorem OMA.solution : type_of% @OMA.S_mo_282974.main := by
  have h : Hilbert 0 := by
    refine ⟨0, ⊤, by simp, 0, ?_⟩
    intro n hn
    haveI : Subsingleton (R 0 ⧸ (⊤ : Ideal (R 0))) := by
      apply subsingleton_of_zero_eq_one
      symm
      exact (Ideal.Quotient.eq_zero_iff_mem (a := (1 : R 0))).2 (by simp)
    simp [Module.finrank_zero_of_subsingleton]
  let z : G := ⟨0, Subsemigroup.subset_closure h⟩
  have hz (x : G) : x*z = z := Subtype.ext (mul_zero (x : Polynomial ℚ))
  intro c hc
  refine ⟨fun x => c x z, fun x y => ?_⟩
  have H := hc x y z
  rw [hz] at H
  rw [eq_sub_iff_add_eq, add_comm (c x z)]
  exact H
