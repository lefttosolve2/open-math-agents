import OMAStatements.S_arxiv_2204_13202

open scoped TensorProduct Pointwise

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main := by
  classical
  intro k K A _ _ _ _ _ _ S
  let I := Fin (Module.finrank K A)
  let b : Module.Basis I K A := Module.finBasis K A
  let C := Set.range (fun t : I × I × I => b.repr (b t.1 * b t.2.1) t.2.2) ∪
    Set.range (fun t : S × I => b.repr t.1 t.2) ∪ Set.range (b.repr 1)
  let K₀ := IntermediateField.adjoin k C
  have hC : C.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let V := Submodule.span K₀ (Set.range b)
  have hb (i : I) : b i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  have hmem (a : A) (ha : ∀ i, b.repr a i ∈ C) : a ∈ V := by
    rw [← b.sum_repr a]
    exact V.sum_mem fun i _ => V.smul_mem (⟨b.repr a i,
      IntermediateField.subset_adjoin k C (ha i)⟩ : K₀) (hb i)
  have hmul : V * V ≤ V := by
    change Submodule.span K₀ (Set.range b) * Submodule.span K₀ (Set.range b) ≤ V
    rw [Submodule.span_mul_span, Submodule.span_le]
    intro a ha
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp ha
    exact hmem _ fun l => Or.inl (Or.inl ⟨(i, j, l), rfl⟩)
  let A₀ := V.toSubalgebra (hmem 1 fun i => Or.inr ⟨i, rfl⟩)
    (fun x y hx hy => Submodule.mul_le.mp hmul x hx y hy)
  refine ⟨K₀, IntermediateField.fg_adjoin_of_finite hC, A₀, ?_, ?_⟩
  · exact fun a ha => hmem a fun i => Or.inl (Or.inr ⟨(⟨a, ha⟩, i), rfl⟩)
  · let v (i : I) : A₀ := ⟨b i, hb i⟩
    let left := Algebra.ofId K A
    have hcomm (x : K) (a : A₀) : Commute (left x) (A₀.val a) :=
      Algebra.commutes x (a : A)
    let f := Algebra.TensorProduct.lift left A₀.val hcomm
    have hft (x : K) (a : A₀) : f (x ⊗ₜ a) = x • (a : A) :=
      (Algebra.TensorProduct.lift_tmul left A₀.val hcomm x a).trans
        (Algebra.smul_def x (a : A)).symm
    have hv : LinearIndependent K₀ v :=
      LinearIndependent.of_comp A₀.val.toLinearMap (b.linearIndependent.restrict_scalars' K₀)
    have hspan : Submodule.span K₀ (Set.range v) = ⊤ := by
      change Submodule.span K₀ (Set.range (fun i => (⟨b i, hb i⟩ : V))) = ⊤
      apply Submodule.map_injective_of_injective V.injective_subtype
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
      rfl
    let b₀ := Module.Basis.mk hv hspan.ge
    let bK := b₀.baseChange K
    let e := bK.equiv b (Equiv.refl I)
    have hf : f.toLinearMap = e.toLinearMap := by
      apply bK.ext
      intro i
      change f (b₀.baseChange K i) = e (bK i)
      rw [show e (bK i) = b i by exact bK.equiv_apply i b (Equiv.refl I)]
      rw [Module.Basis.baseChange_apply, hft, one_smul]
      change ((Module.Basis.mk hv hspan.ge i : A₀) : A) = b i
      rw [Module.Basis.mk_apply]
    refine ⟨AlgEquiv.ofBijective f (show Function.Bijective f.toLinearMap by
      rw [hf]
      exact e.bijective), hft⟩
