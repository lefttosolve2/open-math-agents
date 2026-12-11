import OMAStatements.S_mo_514914

-- Reduction mo-514914.R1 of What are the best known results towards logarithmic diameter conjecture: $\operatorname{diam}(G) < C \log(\lvert G\rvert)$ ($G$—finite simple)?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

universe u

namespace OMA.R_mo_514914_R1

/-- The logarithmic word-length bound for subgroups over finite fields. -/
def H1 : Prop := ∀ (d : ℕ), 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type) [Field F] [Finite F] (G : Subgroup (Matrix.GeneralLinearGroup (Fin d) F))
      [Finite G] [IsSimpleGroup G],
      (∃ x y : G, x * y ≠ y * x) →
      ∀ S : Finset G, (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
        ∀ g : G, ∃ word : List G, (∀ x ∈ word, x ∈ S) ∧ word.prod = g ∧
          (word.length : ℝ) ≤ C * Real.log (Nat.card G : ℝ)

/-- The arithmetic input to specializing the matrices to a finite residue field. -/
def H2 : Prop := IsJacobsonRing ℤ

/-- The integer Jacobson argument from `ProfiniteDomain.Arithmetic.int_isJacobsonRing`
in `proofs/mo-361229.R1.H1.lean` (Left to Solve Wiki). -/
theorem int_jacobson : H2 := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    have hu := (Ideal.mem_jacobson_bot.mp hx) x
    rcases Int.isUnit_iff.mp hu with h | h <;> nlinarith [sq_nonneg x]
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finite_integer_algebra_field (F : Type u) [Field F] [Algebra.FiniteType ℤ F]
    [IsJacobsonRing ℤ] : Finite F := by
  have : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  let I := RingHom.ker (algebraMap ℤ F)
  have hI : I.IsMaximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ F
  have hne : I ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hI Int.not_isField
  have : NeZero (Submodule.IsPrincipal.generator I) :=
    ⟨fun h ↦ hne ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).2 h)⟩
  have : Finite (ℤ ⧸ I) := by
    rw [← Ideal.span_singleton_generator I]
    infer_instance
  let : Algebra (ℤ ⧸ I) F := (Ideal.Quotient.lift I (algebraMap ℤ F) fun _ h ↦ h).toAlgebra
  let : IsScalarTower ℤ (ℤ ⧸ I) F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (ℤ ⧸ I) F := Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ I) F
  exact Module.finite_of_finite (ℤ ⧸ I)

/-- A finite simple group represented faithfully over a field has a faithful
representation of the same degree over a finite field. -/
theorem specialize_representation (d : ℕ) (K G : Type u) [Field K] [Group G] [Finite G]
    [IsSimpleGroup G] [IsJacobsonRing ℤ]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) K) (hρ : Function.Injective ρ) :
    ∃ (F : Type u) (_ : Field F) (_ : Finite F),
      ∃ σ : G →* Matrix.GeneralLinearGroup (Fin d) F, Function.Injective σ := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hρg : ρ g ≠ ρ 1 := fun h ↦ hg (hρ h)
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin d, ρ g i j ≠ ρ 1 i j := by
    by_contra! h
    exact hρg (Units.ext (Matrix.ext h))
  let δ : K := ρ g i j - ρ 1 i j
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hij
  let entries : (G × Fin d × Fin d) → K := fun t ↦ ρ t.1 t.2.1 t.2.2
  let generators := Set.range entries ∪ {δ⁻¹}
  let A := Algebra.adjoin ℤ generators
  have : Algebra.FiniteType ℤ A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range entries).union (Set.finite_singleton _))
  let a (x : G) : Matrix (Fin d) (Fin d) A :=
    fun k l ↦ ⟨ρ x k l, Algebra.subset_adjoin (Or.inl ⟨(x, k, l), rfl⟩)⟩
  let incl : Matrix (Fin d) (Fin d) A →+* Matrix (Fin d) (Fin d) K := A.val.toRingHom.mapMatrix
  have hincl : Function.Injective incl := fun X Y h ↦
    Matrix.ext fun k l ↦ Subtype.ext (congrArg (fun M : Matrix (Fin d) (Fin d) K ↦ M k l) h)
  have ha_one : a 1 = 1 := by
    apply hincl
    rw [map_one]
    change (ρ 1).val = 1
    rw [map_one]
    rfl
  have ha_mul (x y : G) : a (x * y) = a x * a y := by
    apply hincl
    rw [map_mul]
    change (ρ (x * y)).val = (ρ x).val * (ρ y).val
    rw [map_mul]
    rfl
  let ρA : G →* Matrix.GeneralLinearGroup (Fin d) A :=
    { toFun := fun x ↦
        { val := a x
          inv := a x⁻¹
          val_inv := by rw [← ha_mul, mul_inv_cancel, ha_one]
          inv_val := by rw [← ha_mul, inv_mul_cancel, ha_one] }
      map_one' := Units.ext ha_one
      map_mul' := fun x y ↦ Units.ext (ha_mul x y) }
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let : m.IsMaximal := hm
  let F := A ⧸ m
  let fieldF : Field F := Ideal.Quotient.field m
  have hFiniteType : Algebra.FiniteType ℤ F := Algebra.FiniteType.quotient ℤ m
  have : Finite F := @finite_integer_algebra_field F fieldF hFiniteType inferInstance
  let q : A →+* F := Ideal.Quotient.mk m
  let σ := (Matrix.GeneralLinearGroup.map q).comp ρA
  let b : A := ⟨δ⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩
  have hunit : (a g i j - a 1 i j) * b = 1 := Subtype.ext (mul_inv_cancel₀ hδ)
  have hσg : σ g ≠ 1 := by
    intro h
    have heq : q (a g i j) = q (a 1 i j) :=
      congrArg (fun M : Matrix.GeneralLinearGroup (Fin d) F ↦ M i j) (h.trans (map_one σ).symm)
    have hprod := congrArg q hunit
    rw [map_mul, map_sub, heq, sub_self, zero_mul, map_one] at hprod
    exact zero_ne_one hprod
  refine ⟨F, fieldF, inferInstance, σ, (MonoidHom.ker_eq_bot_iff σ).mp ?_⟩
  apply (MonoidHom.normal_ker σ).eq_bot_or_eq_top.resolve_right
  intro h
  apply hσg
  apply MonoidHom.mem_ker.mp
  rw [h]
  exact Subgroup.mem_top g

theorem main : H1 → H2 → type_of% @OMA.S_mo_514914.main := by
  classical
  intro hfinite hJacobson d hd
  let : IsJacobsonRing ℤ := hJacobson
  obtain ⟨C, hC, hbound⟩ := hfinite d hd
  refine ⟨C, hC, ?_⟩
  intro K _ G _ _ hnoncomm S hsymm hgen g
  obtain ⟨F, fieldF, finiteF, σ, hσ⟩ :=
    specialize_representation d K G G.subtype Subtype.val_injective
  let : Field F := fieldF
  let : Finite F := finiteF
  let F₀ := Shrink.{0} F
  let r := (Shrink.ringEquiv.{0, _} F).symm
  let π := (Matrix.GeneralLinearGroup.map r.toRingHom).comp σ
  have hπ : Function.Injective π := by
    intro x y h
    apply hσ
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact r.injective (congrArg (fun M : Matrix.GeneralLinearGroup (Fin d) F₀ ↦ M i j) h)
  let e := MonoidHom.ofInjective hπ
  have : IsSimpleGroup π.range := e.symm.isSimpleGroup
  have hn : ∃ x y : π.range, x * y ≠ y * x := by
    obtain ⟨x, y, hxy⟩ := hnoncomm
    refine ⟨e x, e y, fun h ↦ hxy (e.injective ?_)⟩
    simpa only [map_mul] using h
  let T := S.map e.toEquiv.toEmbedding
  have ht (x : G) : e x ∈ T ↔ x ∈ S := by
    change e.toEquiv x ∈ S.map e.toEquiv.toEmbedding ↔ x ∈ S
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have htsymm : ∀ x ∈ T, x⁻¹ ∈ T := by
    intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← map_inv, ht]
    exact hsymm y ((ht y).mp hx)
  have htgen : Subgroup.closure (T : Set π.range) = ⊤ := by
    rw [Finset.coe_map]
    change Subgroup.closure (e.toMonoidHom '' (S : Set G)) = ⊤
    rw [← MonoidHom.map_closure, hgen]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  obtain ⟨word, hmem, hprod, hlen⟩ := hbound F₀ π.range hn T htsymm htgen (e g)
  refine ⟨word.map e.symm, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (ht _).mp (by simpa using hmem y hy)
  · rw [List.prod_hom word e.symm, hprod, e.symm_apply_apply]
  · have hcard : Nat.card G = Nat.card π.range := Nat.card_congr e.toEquiv
    rw [List.length_map, hcard]
    exact hlen

end OMA.R_mo_514914_R1
