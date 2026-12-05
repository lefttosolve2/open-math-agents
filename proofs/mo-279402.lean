import OMAStatements.S_mo_279402

/-!
The fine moduli space for the one-vertex, one-loop quiver with relation `x^2 = 0` in dimension
one is `Spec k[X]/(X^2)`. We verify the three claims:

* `root^2 = mk (X^2) = mk p = 0` (`AdjoinRoot.mk_self`).
* Universal property: for `a` with `a^2 = 0`, `AdjoinRoot.liftAlgHom p (Algebra.ofId k A) a`
  sends the root to `a` (since `eval₂ _ a (X^2) = a^2 = 0`); uniqueness is
  `AdjoinRoot.algHom_ext`.
* Not reduced: the root is nilpotent but nonzero, since `X^2` does not divide `X`
  (compare natural degrees).
-/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_279402.main := by
  intro k _
  have ht : (AdjoinRoot.root (X ^ 2 : k[X])) ^ 2 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_self
  refine ⟨ht, ?_, ?_⟩
  · intro A _ _ a ha
    refine ⟨AdjoinRoot.liftAlgHom (X ^ 2 : k[X]) (Algebra.ofId k A) a (by simp [ha]),
      AdjoinRoot.liftAlgHom_root _ _ _ _, ?_⟩
    intro g hg
    apply AdjoinRoot.algHom_ext
    rw [hg, AdjoinRoot.liftAlgHom_root]
  · intro hred
    have h0 : AdjoinRoot.root (X ^ 2 : k[X]) = 0 := hred.eq_zero _ ⟨2, ht⟩
    rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero] at h0
    have := Polynomial.natDegree_le_of_dvd h0 X_ne_zero
    simp at this
