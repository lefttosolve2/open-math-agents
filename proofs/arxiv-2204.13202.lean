import OMAStatements.S_arxiv_2204_13202

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main := by
  intro k K A _ _ _ _ _ _ S
  classical
  set n := Module.finrank K A
  let b : Module.Basis (Fin n) K A := Module.finBasis K A
  let coeffs : Finset K :=
    ((Finset.univ : Finset (Fin n × Fin n × Fin n)).image
      (fun ijl => b.repr (b ijl.1 * b ijl.2.1) ijl.2.2)) ∪
    ((Finset.univ : Finset (Fin n)).image (fun l => b.repr 1 l)) ∪
    (S.biUnion fun x => (Finset.univ : Finset (Fin n)).image (fun l => b.repr x l))
  set K₀ : IntermediateField k K := IntermediateField.adjoin k (coeffs : Set K) with hK₀
  have hmem : ∀ c ∈ coeffs, c ∈ K₀ := fun c hc => IntermediateField.subset_adjoin k _ hc
  set V : Submodule K₀ A := Submodule.span K₀ (Set.range b) with hV
  have hinV : ∀ x : A, (∀ l, b.repr x l ∈ K₀) → x ∈ V := by
    intro x hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun l _ => ?_
    have : b.repr x l • b l = (⟨b.repr x l, hx l⟩ : K₀) • b l := by
      rw [← algebraMap_smul K]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h_one : (1 : A) ∈ V := hinV 1 fun l => hmem _ (by simp [coeffs])
  have h_mul : ∀ x y : A, x ∈ V → y ∈ V → x * y ∈ V := by
    intro x y hx hy
    have hle : V * V ≤ V := by
      rw [hV, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact hinV _ fun l => hmem _ (by
        simp only [coeffs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl ⟨(i, j, l), rfl⟩))
    exact hle (Submodule.mul_mem_mul hx hy)
  let A₀ : Subalgebra K₀ A := Submodule.toSubalgebra V h_one h_mul
  have hA₀ : ∀ x, x ∈ A₀ ↔ x ∈ V := fun x => Iff.rfl
  refine ⟨K₀, ⟨coeffs, rfl⟩, A₀, ?_, ?_⟩
  · intro x hx
    show x ∈ V
    exact hinV x fun l => hmem _ (by
      simp only [coeffs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      exact Or.inr ⟨x, hx, l, rfl⟩)
  · let b₀ : Fin n → A₀ := fun i => ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hli : LinearIndependent K₀ b₀ := by
      apply LinearIndependent.of_comp A₀.val.toLinearMap
      exact b.linearIndependent.restrict_scalars' K₀
    have hsp : ⊤ ≤ Submodule.span K₀ (Set.range b₀) := by
      rintro ⟨a, ha⟩ -
      have ha' : a ∈ Submodule.map A₀.val.toLinearMap (Submodule.span K₀ (Set.range b₀)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact ha
      obtain ⟨y, hy, hya⟩ := ha'
      have : y = ⟨a, ha⟩ := Subtype.ext hya
      rw [← this]; exact hy
    let B₀ : Module.Basis (Fin n) K₀ A₀ := Module.Basis.mk hli hsp
    let φ : K ⊗[K₀] A₀ →ₐ[K] A :=
      Algebra.TensorProduct.lift (Algebra.ofId K A) A₀.val
        (fun x a => Algebra.commutes x (a : A))
    have hφ : ∀ (x : K) (a : A₀), φ (x ⊗ₜ a) = x • (a : A) := by
      intro x a
      rw [Algebra.smul_def]
      exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
    let TB := Algebra.TensorProduct.basis K B₀
    let ψ : (K ⊗[K₀] A₀) ≃ₗ[K] A := TB.equiv b (Equiv.refl _)
    have hφψ : φ.toLinearMap = ψ.toLinearMap := by
      apply TB.ext
      intro i
      simp only [AlgHom.toLinearMap_apply, LinearEquiv.coe_coe]
      have h1 : ψ (TB i) = b i := by simp [ψ, Module.Basis.equiv_apply]
      rw [h1, show TB i = (1 : K) ⊗ₜ B₀ i by simp [TB, Algebra.TensorProduct.basis_apply], hφ,
        one_smul]
      simp [B₀, b₀, Module.Basis.mk_apply]
    have hbij : Function.Bijective φ := by
      have : (φ : K ⊗[K₀] A₀ → A) = ψ := by
        funext z; exact congrArg (fun f : K ⊗[K₀] A₀ →ₗ[K] A => f z) hφψ
      rw [this]; exact ψ.bijective
    exact ⟨AlgEquiv.ofBijective φ hbij, fun x a => hφ x a⟩
