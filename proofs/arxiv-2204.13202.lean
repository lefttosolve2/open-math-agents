import OMAStatements.S_arxiv_2204_13202

open OMA.S_arxiv_2204_13202
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main := by
  intro k K A _ _ _ _ _ _ S
  classical
  let b := Module.finBasis K A
  let ι := Fin (Module.finrank K A)
  let T1 : Finset K := Finset.univ.image fun i : ι => b.repr 1 i
  let Tmul : Finset K :=
    ((Finset.univ : Finset (ι × ι)) ×ˢ (Finset.univ : Finset ι)).image fun p =>
      b.repr (b p.1.1 * b p.1.2) p.2
  let TS : Finset K := (S ×ˢ (Finset.univ : Finset ι)).image fun p => b.repr p.1 p.2
  let T : Finset K := T1 ∪ Tmul ∪ TS
  let K₀ : IntermediateField k K := IntermediateField.adjoin k (T : Set K)
  have hFG : K₀.FG := IntermediateField.fg_adjoin_finset T
  have hT_sub : ∀ x ∈ T, x ∈ K₀ := fun x hx =>
    IntermediateField.subset_adjoin k (T : Set K) hx
  let M₀ : Submodule K₀ A := Submodule.span K₀ (Set.range b)
  have hb_mem : ∀ i : ι, b i ∈ M₀ := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hcomb : ∀ a : A, (∀ i : ι, b.repr a i ∈ K₀) → a ∈ M₀ := by
    intro a ha
    rw [← b.sum_repr a]
    refine Submodule.sum_mem M₀ fun i _ => ?_
    have hsmul : b.repr a i • b i = (⟨b.repr a i, ha i⟩ : K₀) • b i := rfl
    rw [hsmul]
    exact M₀.smul_mem ⟨b.repr a i, ha i⟩ (hb_mem i)
  have h1_mem : (1 : A) ∈ M₀ := by
    refine hcomb 1 fun i => hT_sub _ ?_
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
  have hmul_mem : ∀ x ∈ M₀, ∀ y ∈ M₀, x * y ∈ M₀ := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        refine hcomb (b i * b j) fun m => hT_sub _ ?_
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨((i, j), m), Finset.mem_univ _, rfl⟩))
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact M₀.add_mem hu hv
      · intro c u _ hu
        rw [mul_smul_comm]
        exact M₀.smul_mem c hu
    · intro y _; simp
    · intro u v _ _ hu hv y hy; rw [add_mul]; exact M₀.add_mem (hu y hy) (hv y hy)
    · intro c u _ hu y hy; rw [smul_mul_assoc]; exact M₀.smul_mem c (hu y hy)
  let A₀ : Subalgebra K₀ A :=
    { M₀ with
      one_mem' := h1_mem
      mul_mem' := fun {x y} hx hy => hmul_mem x hx y hy
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M₀.smul_mem c h1_mem }
  have hS_sub : (↑S : Set A) ⊆ A₀ := by
    intro s hs
    refine hcomb s fun i => hT_sub _ ?_
    exact Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(s, i), Finset.mem_product.2 ⟨hs, Finset.mem_univ i⟩, rfl⟩)
  -- Build K-algebra map φ : K ⊗[K₀] A₀ →ₐ[K] A
  let φ : K ⊗[K₀] A₀ →ₐ[K] A :=
    Algebra.TensorProduct.lift (Algebra.ofId K A) A₀.val
      (fun x a => Algebra.commutes x a.1)
  have hφ_tmul : ∀ (x : K) (a : A₀), φ (x ⊗ₜ a) = x • (a : A) := fun x a =>
    (Algebra.smul_def x (a : A)).symm
  -- Build explicit K-linear inverse ψ : A →ₗ[K] K ⊗[K₀] A₀
  let bA₀ : ι → A₀ := fun i => ⟨b i, hb_mem i⟩
  let ψ : A →ₗ[K] K ⊗[K₀] A₀ := b.constr K fun i => (1 : K) ⊗ₜ[K₀] bA₀ i
  have hψ_b : ∀ i : ι, ψ (b i) = (1 : K) ⊗ₜ[K₀] bA₀ i := fun i =>
    b.constr_basis K (fun j => (1 : K) ⊗ₜ[K₀] bA₀ j) i
  have hright : Function.RightInverse ψ φ := by
    intro a
    rw [← b.sum_repr a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hψ_b i, hφ_tmul]
    simp [bA₀]
  have hleft : Function.LeftInverse ψ φ := by
    intro z
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro x a
      have haM : (a : A) ∈ M₀ := a.2
      have hrep : ∀ (y : A) (hy : y ∈ M₀) (x : K), ψ (x • y) = x ⊗ₜ[K₀] (⟨y, hy⟩ : A₀) := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨i, rfl⟩ x
          rw [map_smul, hψ_b i, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        · intro x
          change ψ (x • (0 : A)) = x ⊗ₜ[K₀] (0 : A₀)
          rw [smul_zero, map_zero, TensorProduct.tmul_zero]
        · intro u v hu hv ihu ihv x
          have hadd : (⟨u + v, M₀.add_mem hu hv⟩ : A₀) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
          rw [smul_add, map_add, ihu x, ihv x, hadd, TensorProduct.tmul_add]
        · intro c u hu ihu x
          have hcu : x • (c • u) = (x * (c : K)) • u := by
            change x • ((c : K) • u) = (x * (c : K)) • u
            rw [smul_smul]
          have hsub : (⟨c • u, M₀.smul_mem c hu⟩ : A₀) = c • ⟨u, hu⟩ := rfl
          rw [hcu, ihu (x * (c : K)), hsub, ← TensorProduct.smul_tmul]
          congr 1
          change x * (c : K) = (c : K) * x
          ring
      rw [hφ_tmul x a]
      exact hrep a.1 haM x
    · intro u v ihu ihv
      rw [map_add, map_add, ihu, ihv]
  exact ⟨K₀, hFG, A₀, hS_sub, AlgEquiv.ofBijective φ ⟨hleft.injective, hright.surjective⟩, hφ_tmul⟩
