import OMAStatements.S_arxiv_1805_12261

open scoped BigOperators
open OMA.S_arxiv_1805_12261

-- The abstract ring identity underlying Lemma 8.11 of Toledano-Laredo and Yang.
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E equalZero firstZero
    firstOne secondOne secondTwo p q hpq
  let d : A →+ A :=
    { toFun := adjoint E
      map_zero' := by simp [adjoint]
      map_add' := by
        intro a b
        unfold adjoint
        noncomm_ring }
  have productRule (a b : A) :
      d (symmetricProduct a b) =
        symmetricProduct (d a) b + symmetricProduct a (d b) := by
    change adjoint E (symmetricProduct a b) =
      symmetricProduct (adjoint E a) b + symmetricProduct a (adjoint E b)
    unfold adjoint symmetricProduct
    noncomm_ring
  have secondProductRule (a b : A) :
      d (d (symmetricProduct a b)) =
        symmetricProduct (d (d a)) b +
          (2 : ℕ) • symmetricProduct (d a) (d b) +
          symmetricProduct a (d (d b)) := by
    rw [productRule a b, map_add, productRule (d a) b, productRule a (d b)]
    simp only [two_nsmul, add_assoc]
  have hz (x : L) : d (v 0 x) = 0 := firstZero x
  have ho (x : L) : d (v 1 x) = u 1 x := firstOne x
  have hu (x : L) : d (u 1 x) = 0 := secondOne x
  have ht (x : L) : d (d (v 2 x)) = (2 : ℕ) • u 2 x := secondTwo x
  have term (x y : L) :
      d (d (symmetricProduct (v p x) (v q y))) =
        (2 : ℕ) • symmetricProduct (u p x) (u q y) := by
    have indices : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by
      omega
    rw [secondProductRule]
    rcases indices with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      simp only [hz, ho, hu, ht, map_zero, ← equalZero, symmetricProduct,
        two_nsmul, zero_mul, mul_zero, add_zero, zero_add]
      <;> noncomm_ring
  change d (d (∑ α : ι, symmetricProduct (v p ⁅h, rootVector α⁆)
    (v q ⁅rootVector (opposite α), h⁆))) = _
  simp only [map_sum, term, two_nsmul, Finset.sum_add_distrib]
