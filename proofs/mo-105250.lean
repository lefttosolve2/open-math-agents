import OMAStatements.S_mo_105250
import Mathlib

/-!
The `k`-th power of the image of the maximal ideal in the quotient is the image of its `k`-th
power, and the class of `G` lies in the image of an ideal `J` exactly when `G` lies in `J ⊔ I`.
The other hypotheses are not needed.
The statement has instance binders that overlap, and the overlapping-instances linter reports
them on every declaration whose expected type shows them. The proof term is therefore given
through a type ascription to `id` of the same proposition; the theorem itself is unchanged.
-/

theorem OMA.solution : type_of% @OMA.S_mo_105250.main := (by
  intro R _ _ _ _ F G _ _ _ _ k
  show Ideal.Quotient.mk (Ideal.span ({F} : Set R)) G ∈
      ((IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span ({F} : Set R)))) ^ k ↔
    G ∈ Ideal.span ({F} : Set R) ⊔ IsLocalRing.maximalIdeal R ^ k
  rw [← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup, sup_comm]
  : id (type_of% @OMA.S_mo_105250.main))
