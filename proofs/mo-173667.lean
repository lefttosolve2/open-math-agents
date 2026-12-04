import OMAStatements.S_mo_173667


namespace OMA.X_mo_173667

open Module LieModule LieAlgebra
open scoped TensorProduct


open Module LieModule LieAlgebra

theorem trace_add_quot {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (f : M →ₗ[K] M) (N : Submodule K M) (h : ∀ m ∈ N, f m ∈ N) :
    LinearMap.trace K M f = LinearMap.trace K N (f.restrict h)
      + LinearMap.trace K (M ⧸ N) (N.mapQ N f h) := by
  obtain ⟨W, hW⟩ := N.exists_isCompl
  have e1 : f = f ∘ₗ (N.subtype ∘ₗ N.projectionOnto W hW)
      + f ∘ₗ (W.subtype ∘ₗ W.projectionOnto N hW.symm) := by
    rw [← LinearMap.comp_add]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.subtype_apply,
      Submodule.coe_projectionOnto_apply, Submodule.projection_add_projection_eq_self]
  have t1 : LinearMap.trace K M (f ∘ₗ (N.subtype ∘ₗ N.projectionOnto W hW))
      = LinearMap.trace K N (f.restrict h) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    congr 1
    ext x
    simp [LinearMap.restrict_apply, Submodule.projectionOnto_apply_of_mem_left hW (h x x.2)]
  have t2 : LinearMap.trace K M (f ∘ₗ (W.subtype ∘ₗ W.projectionOnto N hW.symm))
      = LinearMap.trace K (M ⧸ N) (N.mapQ N f h) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      ← LinearMap.trace_conj' (N.mapQ N f h) (N.quotientEquivOfIsCompl W hW)]
    congr 1
  rw [← t1, ← t2, ← map_add, ← e1]


theorem key (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (L : Type) [LieRing L]
    [LieAlgebra k L] [IsSolvable L] (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module k M]
    [LieRingModule L M] [LieModule k L M] [FiniteDimensional k M], finrank k M = n →
    ∀ x a b : L, LinearMap.trace k M (toEnd k L M x ∘ₗ toEnd k L M ⁅a, b⁆) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ _ hn x a b
  rcases subsingleton_or_nontrivial M with hM | hM
  · rw [Subsingleton.elim (toEnd k L M x ∘ₗ toEnd k L M ⁅a, b⁆) 0, map_zero]
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable k L M
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace M χ)
  have hv' : ∀ z : L, ⁅z, v⁆ = χ z • v := (mem_weightSpace χ v).mp hv
  have hv0' : v ≠ 0 := fun h => hv0 (by simp [h])
  let N : LieSubmodule k L M :=
    { toSubmodule := k ∙ v
      lie_mem := by
        intro z m hm
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
        rw [lie_smul, hv' z, smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨c * χ z, rfl⟩ }
  have hz : ∀ m ∈ N.toSubmodule, ⁅⁅a, b⁆, m⁆ = 0 := by
    intro m hm
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    rw [lie_smul, lie_lie, hv' a, hv' b, lie_smul, lie_smul, hv' a, hv' b, smul_smul,
      smul_smul, mul_comm, sub_self, smul_zero]
  let f := toEnd k L M x ∘ₗ toEnd k L M ⁅a, b⁆
  have hf : ∀ m ∈ N.toSubmodule, f m ∈ N.toSubmodule := by
    intro m hm
    show ⁅x, ⁅⁅a, b⁆, m⁆⁆ ∈ N.toSubmodule
    rw [hz m hm, lie_zero]
    exact zero_mem _
  rw [trace_add_quot f N.toSubmodule hf]
  have r0 : f.restrict hf = 0 := by
    ext m
    show ⁅x, ⁅⁅a, b⁆, (m : M)⁆⁆ = 0
    rw [hz m m.2, lie_zero]
  have q0 : N.toSubmodule.mapQ N.toSubmodule f hf
      = toEnd k L (M ⧸ N) x ∘ₗ toEnd k L (M ⧸ N) ⁅a, b⁆ := by
    apply Submodule.linearMap_qext
    rfl
  have hdim : finrank k (M ⧸ N) < n := by
    have h1 := Submodule.finrank_quotient_add_finrank N.toSubmodule
    have h2 : finrank k N.toSubmodule = 1 := finrank_span_singleton hv0'
    change finrank k (M ⧸ N.toSubmodule) < n
    omega
  rw [r0, map_zero, zero_add, q0]
  exact ih _ hdim (M ⧸ N) rfl x a b


open OMA.S_mo_173667 in
theorem hS {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [Fintype ι] (T : Module.Basis ι K L) (i j m : ι) :
    S T i j m = killingForm K L ⁅T i, T j⁆ (T m) := by
  classical
  have hM : ∀ (y : L) (i k : ι), LinearMap.toMatrix T T (-(LieAlgebra.ad K L y)) k i
      = T.repr ⁅T i, y⁆ k := by
    intro y i k
    rw [LinearMap.toMatrix_apply, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew]
  have hg : ∀ j m, g T j m = killingForm K L (T j) (T m) := by
    intro j m
    rw [LieModule.traceForm_comm, killingForm_apply_apply,
      ← neg_neg (LieAlgebra.ad K L (T m)), ← neg_neg (LieAlgebra.ad K L (T j)),
      LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, LinearMap.trace_eq_matrix_trace K T,
      LinearMap.toMatrix_comp T T T, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, hM, g, C]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  conv_rhs => rw [← T.sum_repr ⁅T i, T j⁆]
  simp only [S, hg, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, C]

open OMA.S_mo_173667 in
theorem main' : ∀ (K : Type) [Field K] [CharZero K] (L : Type) [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L], ¬ LieAlgebra.IsSemisimple K L →
    ∀ (ι : Type) [Fintype ι] (T : Module.Basis ι K L),
      ((∀ i j m : ι, S T i j m = 0) ↔ LieAlgebra.IsSolvable L) := by
  intro K _ _ L _ _ _ _ ι _ T
  simp only [hS]
  constructor
  · intro h0
    have h1 : ∀ i j, killingForm K L ⁅T i, T j⁆ = 0 := fun i j => T.ext fun m => by
      simpa using h0 i j m
    have h2 : ∀ (b : L) i, killingForm K L ⁅b, T i⁆ = 0 := by
      intro b i
      conv_lhs => rw [← T.sum_repr b]
      simp only [sum_lie, smul_lie, map_sum, map_smul, h1, smul_zero, Finset.sum_const_zero]
    have h3 : ∀ a b : L, killingForm K L ⁅a, b⁆ = 0 := by
      intro a b
      conv_lhs => rw [← T.sum_repr b]
      simp only [lie_sum, lie_smul, map_sum, map_smul, h2, smul_zero, Finset.sum_const_zero]
    apply LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := K)
    intro x y hy
    have hle : (derivedSeries K L 1).toSubmodule ≤ LinearMap.ker (killingForm K L).flip := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
        LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro _ ⟨a, -, b, -, rfl⟩
      ext z
      simp [LieModule.traceForm_comm K L L z, h3]
    have := hle hy
    simpa using LinearMap.congr_fun this x
  · intro hsol i j m
    rw [LieModule.traceForm_comm]
    have key2 := key (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L) _
      (AlgebraicClosure K ⊗[K] L) rfl ((1 : AlgebraicClosure K) ⊗ₜ T m)
      ((1 : AlgebraicClosure K) ⊗ₜ T i) ((1 : AlgebraicClosure K) ⊗ₜ T j)
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at key2
    have hb := LinearMap.congr_fun₂ (LieModule.traceForm_baseChange K L L (AlgebraicClosure K))
      ((1 : AlgebraicClosure K) ⊗ₜ T m) ((1 : AlgebraicClosure K) ⊗ₜ ⁅T i, T j⁆)
    rw [LieModule.traceForm_apply_apply, LinearMap.BilinForm.baseChange_tmul, mul_one,
      Algebra.smul_def, mul_one] at hb
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [map_zero, ← hb]
    exact key2

end OMA.X_mo_173667

theorem OMA.solution : type_of% @OMA.S_mo_173667.main := by
  exact OMA.X_mo_173667.main'
