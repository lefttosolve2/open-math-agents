import OMAStatements.S_mo_404063
import Mathlib

/-!
For a symmetric integer matrix X the three faces give boundary X = -2 * X 0 1, so every
boundary is even and the closure of the boundaries lies in the even integers. An additive
equivalence with Unit would force the class of 1 to vanish, i.e. 1 even, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_404063.main := by
  rintro ⟨e⟩
  have hb : ∀ X : OMA.S_mo_404063.Sym2, (2 : ℤ) ∣ OMA.S_mo_404063.boundary X := by
    intro X
    have hs : X.val 1 0 = X.val 0 1 := X.property.apply 0 1
    refine ⟨-(X.val 0 1), ?_⟩
    simp [OMA.S_mo_404063.boundary, OMA.S_mo_404063.face, Fin.sum_univ_two]
    linear_combination (-1 : ℤ) * hs
  have hle : AddSubgroup.closure (Set.range OMA.S_mo_404063.boundary) ≤
      AddSubgroup.zmultiples (2 : ℤ) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    exact Int.mem_zmultiples_iff.mpr (hb X)
  have h1 : ((1 : ℤ) : OMA.S_mo_404063.H1) = 0 := e.injective (Subsingleton.elim _ _)
  rw [QuotientAddGroup.eq_zero_iff] at h1
  have h2 := Int.mem_zmultiples_iff.mp (hle h1)
  omega
