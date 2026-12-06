import OMAStatements.S_mo_277257

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_277257.main := by
  classical
  intro k A ι σ _ _ _ _ x e hx g
  have coords (c : σ → k) (j : σ) :
      (e.repr (g * (∑ s, c s • e s))) j =
        ∑ s, c s * (e.repr (g * e s)) j := by
    simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro h i
    obtain ⟨w, hw⟩ := h (x i) 1
    refine ⟨fun s => (e.repr w) s, fun j => ?_⟩
    rw [← coords, e.sum_repr]
    simpa using congrArg (fun v => (e.repr v) j) hw
  · intro h
    have hgen (i : ι) : ∃ w : A, x i * g = g * w := by
      obtain ⟨c, hc⟩ := h i
      refine ⟨∑ s, c s • e s, e.repr.injective ?_⟩
      ext j
      rw [coords]
      exact hc j
    let S : Subalgebra k A :=
      { carrier := {a | ∃ w : A, a * g = g * w}
        mul_mem' := by
          rintro a b ⟨u, hu⟩ ⟨v, hv⟩
          exact ⟨u * v, by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro a b ⟨u, hu⟩ ⟨v, hv⟩
          exact ⟨u + v, by rw [add_mul, hu, hv, mul_add]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun t => ⟨algebraMap k A t, Algebra.commutes t g⟩ }
    have hs : Algebra.adjoin k (Set.range x) ≤ S := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      exact hgen i
    intro a z
    have ha : a ∈ S := hs (show a ∈ Algebra.adjoin k (Set.range x) by rw [hx]; trivial)
    obtain ⟨w, hw⟩ := ha
    exact ⟨w * z, by rw [← mul_assoc, hw, mul_assoc]⟩
