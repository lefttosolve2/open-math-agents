import OMAStatements.S_mo_239976

open OMA.S_mo_239976 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hspec
  -- Each `x i` is algebraic, hence integral over `ℚ`.
  have hx_int : ∀ i : Fin n, IsIntegral ℚ (x i) := by
    intro i
    rcases hspec i with ⟨hirr, _, _, haeval, _⟩
    exact IsAlgebraic.isIntegral ⟨p i, hirr.ne_zero, haeval⟩
  -- Adjoin the finite set `Set.range x` to `ℚ` inside `ℝ`.
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range x)
  have : Finite (Set.range x) := Set.finite_range x
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin
      (by rintro _ ⟨i, rfl⟩; exact hx_int i)
  -- Apply the Primitive Element Theorem to the finite separable extension `K / ℚ`.
  obtain ⟨θK, hθK⟩ := Field.exists_primitive_element ℚ K
  have hθK_int : IsIntegral ℚ θK := Algebra.IsIntegral.isIntegral θK
  let θ : ℝ := θK.val
  have hθ_int : IsIntegral ℚ θ := hθK_int.map K.val
  have hminpoly : minpoly ℚ θ = minpoly ℚ θK :=
    minpoly.algHom_eq K.val K.val.injective θK
  -- Power basis of `ℚ⟮θK⟯ = ⊤` inside `K`.
  let pb := IntermediateField.adjoin.powerBasis hθK_int
  let d : ℕ := pb.dim
  have hd : (minpoly ℚ θ).natDegree = d := by
    rw [hminpoly]
    exact (IntermediateField.adjoin.powerBasis_dim hθK_int).symm
  -- Embed each `x i` into `IntermediateField.adjoin ℚ {θK}` and extract rational coordinates `C`.
  have hx_memK : ∀ i : Fin n, x i ∈ K := fun i =>
    IntermediateField.subset_adjoin ℚ (Set.range x) ⟨i, rfl⟩
  let xiAdj : Fin n → IntermediateField.adjoin ℚ ({θK} : Set K) := fun i =>
    ⟨⟨x i, hx_memK i⟩, by rw [hθK]; trivial⟩
  let C : Matrix (Fin n) (Fin d) ℚ := fun i j => pb.basis.repr (xiAdj i) j
  -- The `ℚ`-algebra embedding `ℚ⟮θK⟯ →ₐ[ℚ] ℝ` sending `pb.gen ↦ θ`.
  let emb : IntermediateField.adjoin ℚ ({θK} : Set K) →ₐ[ℚ] ℝ :=
    K.val.comp (IntermediateField.adjoin ℚ ({θK} : Set K)).val
  have hemb_inj : Function.Injective emb :=
    K.val.injective.comp Subtype.val_injective
  have hemb_gen : emb pb.gen = θ := rfl
  have hemb_basis : ∀ j : Fin d, emb (pb.basis j) = θ ^ j.val := by
    intro j
    rw [pb.basis_eq_pow j, map_pow, hemb_gen]
  have hx_eq : ∀ i : Fin n, x i = ∑ j : Fin d, (C i j : ℝ) * θ ^ j.val := by
    intro i
    have hrepr : ∑ j : Fin d, C i j • pb.basis j = xiAdj i := pb.basis.sum_repr (xiAdj i)
    have hmap := congrArg emb hrepr
    rw [map_sum] at hmap
    change ∑ j : Fin d, emb (C i j • pb.basis j) = x i at hmap
    rw [← hmap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, emb.commutes, hemb_basis j]
    rfl
  -- Powers `1, θ, ..., θ^(d-1)` are `ℚ`-linearly independent in `ℝ`.
  have hpow_li : LinearIndependent ℚ (fun j : Fin d => θ ^ j.val) := by
    have hli : LinearIndependent ℚ (fun j : Fin d => emb (pb.basis j)) :=
      pb.basis.linearIndependent.map' emb.toLinearMap (LinearMap.ker_eq_bot.mpr hemb_inj)
    simpa only [hemb_basis] using hli
  refine ⟨θ, d, C, hθ_int, hd, hx_eq, ?_⟩
  -- Equivalence: `LinearIndependent ℚ x ↔ C.rank = n`.
  have hker_iff : ∀ c : Fin n → ℚ,
      ∑ i : Fin n, c i • x i = 0 ↔ C.transpose.mulVecLin c = 0 := by
    intro c
    have hsum : ∑ i : Fin n, c i • x i =
        ∑ j : Fin d, (C.transpose.mulVecLin c j) • (θ ^ j.val : ℝ) := by
      have h1 : ∑ i : Fin n, c i • x i =
          ∑ i : Fin n, ∑ j : Fin d, (c i * C i j) • (θ ^ j.val : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hx_eq i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def]
        change (c i : ℝ) * ((C i j : ℝ) * θ ^ j.val) = ((c i * C i j : ℚ) : ℝ) * θ ^ j.val
        push_cast
        ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum]
    constructor
    · intro h0
      have hcoeff := Fintype.linearIndependent_iff.mp hpow_li (C.transpose.mulVecLin c) h0
      ext j
      exact hcoeff j
    · intro h0
      rw [h0]
      simp
  rw [Fintype.linearIndependent_iff, ← Matrix.rank_transpose C]
  have hrank_add := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin C.transpose)
  rw [Module.finrank_fin_fun ℚ] at hrank_add
  change (∀ c : Fin n → ℚ, ∑ i : Fin n, c i • x i = 0 → ∀ i, c i = 0) ↔
    Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin C.transpose)) = n
  constructor
  · intro hli
    have hker : LinearMap.ker (Matrix.mulVecLin C.transpose) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      ext i
      exact hli c ((hker_iff c).mpr hc) i
    rw [hker, finrank_bot, add_zero] at hrank_add
    exact hrank_add
  · intro hrank c hc i
    have hker0 : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin C.transpose)) = 0 := by omega
    have hker_bot : LinearMap.ker (Matrix.mulVecLin C.transpose) = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    have hmem : c ∈ LinearMap.ker (Matrix.mulVecLin C.transpose) := (hker_iff c).mp hc
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact congrFun hmem i
