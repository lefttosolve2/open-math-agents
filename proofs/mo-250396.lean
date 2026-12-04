import OMAStatements.S_mo_250396

namespace OMA.S_mo_250396

local instance : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ

private lemma isUnit_of_fst_ne_zero {a : A} (ha : a.fst ≠ 0) : IsUnit a := by
  let b : A := TrivSqZeroExt.inl a.fst⁻¹ + TrivSqZeroExt.inr (-(a.fst⁻¹ ^ 2 * a.snd))
  refine isUnit_iff_exists_inv.mpr ⟨b, ?_⟩
  ext
  · simp [b, mul_inv_cancel₀ ha]
  · simp [b]
    field_simp [ha]
    ring

private lemma isLocalRing_A : IsLocalRing A := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : a.fst = 0
  · right
    refine isUnit_of_fst_ne_zero ?_
    simp [ha]
  · left
    exact isUnit_of_fst_ne_zero ha

private lemma finiteDimensional_A : FiniteDimensional ℚ A := by
  let e : A ≃ₗ[ℚ] ℚ × ℚ :=
    { toFun := fun a => (a.fst, a.snd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun a => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  exact e.symm.finiteDimensional

private lemma injective_A : Module.Injective A A := by
  rw [← Module.Baer.iff_injective]
  intro I g
  by_cases hunit : ∃ a ∈ I, a.fst ≠ 0
  · rcases hunit with ⟨a, haI, hafst⟩
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I haI (isUnit_of_fst_ne_zero hafst)
    refine ⟨{ toFun := fun x => g ⟨x, htop.symm ▸ trivial⟩
              map_add' := fun x y => by
                have := g.map_add ⟨x, htop.symm ▸ trivial⟩ ⟨y, htop.symm ▸ trivial⟩
                simpa using this
              map_smul' := fun r x => by
                have := g.map_smul r ⟨x, htop.symm ▸ trivial⟩
                simpa using this }, fun x hx => rfl⟩
  · push_neg at hunit
    by_cases hnz : ∃ a ∈ I, a.snd ≠ 0
    · rcases hnz with ⟨a, haI, hasnd⟩
      let ε : A := TrivSqZeroExt.inr 1
      have hεI : ε ∈ I := by
        have heq : TrivSqZeroExt.inl a.snd⁻¹ * a = ε := by
          ext
          · simp [ε, hunit a haI]
          · simp [ε, inv_mul_cancel₀ hasnd]
        rw [← heq]
        exact I.mul_mem_left _ haI
      have hε2 : ε * ε = 0 := by ext <;> simp [ε]
      have hεg : ε * g ⟨ε, hεI⟩ = 0 := by
        have h1 : ε • g ⟨ε, hεI⟩ = g (ε • ⟨ε, hεI⟩) := (g.map_smul ε ⟨ε, hεI⟩).symm
        have h2 : ε • (⟨ε, hεI⟩ : I) = 0 := by
          apply Subtype.ext
          simpa [smul_eq_mul] using hε2
        rw [h2, map_zero] at h1
        simpa [smul_eq_mul] using h1
      have hgfst : (g ⟨ε, hεI⟩).fst = 0 := by
        have h := congrArg TrivSqZeroExt.snd hεg
        simpa [ε] using h
      let c : ℚ := (g ⟨ε, hεI⟩).snd
      have hgε : g ⟨ε, hεI⟩ = TrivSqZeroExt.inr c := by
        ext
        · exact hgfst
        · rfl
      refine ⟨LinearMap.mulLeft A (TrivSqZeroExt.inl c), fun x hx => ?_⟩
      have hxfst : x.fst = 0 := hunit x hx
      have hx_eq : (⟨x, hx⟩ : I) = (TrivSqZeroExt.inl x.snd : A) • ⟨ε, hεI⟩ := by
        apply Subtype.ext
        ext
        · simp [hxfst, ε]
        · simp [ε]
      rw [hx_eq, g.map_smul, hgε]
      simp only [LinearMap.mulLeft_apply, smul_eq_mul]
      ext
      · simp [hxfst]
      · simp [mul_comm]
    · push_neg at hnz
      refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by ext; exact hunit x hx; exact hnz x hx
      have hsub0 : (⟨x, hx⟩ : I) = 0 := Subtype.ext hx0
      rw [hsub0, map_zero]
      rfl

private lemma not_semisimple_A : ¬ IsSemisimpleRing A := by
  intro hss
  have hcomp : ComplementedLattice (Submodule A A) := inferInstance
  let ε : A := TrivSqZeroExt.inr 1
  let I : Ideal A := Ideal.span {ε}
  rcases hcomp.exists_isCompl I with ⟨J, hIJ⟩
  have h1 : (1 : A) ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp h1 with ⟨a, haI, b, hbJ, hab⟩
  rcases Ideal.mem_span_singleton.mp haI with ⟨r, rfl⟩
  have hbfst : b.fst = 1 := by
    have h := congrArg TrivSqZeroExt.fst hab
    simpa [ε] using h
  have hJtop : J = ⊤ := Ideal.eq_top_of_isUnit_mem J hbJ (isUnit_of_fst_ne_zero (by rw [hbfst]; norm_num))
  have hIbot : I = ⊥ := by
    have := hIJ.inf_eq_bot
    rw [hJtop, inf_top_eq] at this
    exact this
  have hε0 : ε = 0 := by
    have hmem : ε ∈ (⊥ : Ideal A) := hIbot ▸ Ideal.subset_span (Set.mem_singleton ε)
    exact Ideal.mem_bot.mp hmem
  have h10 : (1 : ℚ) = 0 := congrArg TrivSqZeroExt.snd hε0
  norm_num at h10

private lemma finite_A_Q : Module.Finite A ℚ := by
  refine ⟨⟨{1}, ?_⟩⟩
  rw [eq_top_iff]
  intro q _
  rw [Finset.coe_singleton, Submodule.mem_span_singleton]
  refine ⟨TrivSqZeroExt.inl q, ?_⟩
  change (TrivSqZeroExt.inl q).fst * (1 : ℚ) = q
  simp

private lemma not_projective_A_Q : ¬ Module.Projective A ℚ := by
  intro hproj
  let π : A →ₗ[A] ℚ := Algebra.linearMap A ℚ
  have hsurj : Function.Surjective π := fun q => ⟨(TrivSqZeroExt.inl q : A), by
    change (TrivSqZeroExt.inl q : A).fst = q; simp⟩
  rcases Module.projective_lifting_property π LinearMap.id hsurj with ⟨s, hs⟩
  let ε : A := TrivSqZeroExt.inr 1
  have hεq : ε • (1 : ℚ) = 0 := by
    change ε.fst * (1 : ℚ) = 0
    simp [ε]
  have hεs : ε * s 1 = 0 := by
    have h1 : ε • s 1 = s (ε • (1 : ℚ)) := (s.map_smul ε 1).symm
    rw [hεq, map_zero] at h1
    simpa [smul_eq_mul] using h1
  have hsfst : (s 1).fst = 0 := by
    have h := congrArg TrivSqZeroExt.snd hεs
    simpa [ε] using h
  have hπs : π (s 1) = 1 := LinearMap.congr_fun hs 1
  have hπ_eq : π (s 1) = (s 1).fst := rfl
  rw [hπ_eq, hsfst] at hπs
  norm_num at hπs

private lemma exists_derivation_ne_zero : ∃ d : Derivation ℚ A A, d ≠ 0 := by
  let d : Derivation ℚ A A :=
    { toFun := fun a => TrivSqZeroExt.inr a.snd
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun r a => by ext <;> simp
      map_one_eq_zero' := by ext <;> simp
      leibniz' := fun a b => by
        ext
        · simp
        · simp [smul_eq_mul]; ring }
  refine ⟨d, fun hd => ?_⟩
  have h := congrArg (fun f : Derivation ℚ A A => (f (TrivSqZeroExt.inr 1)).snd) hd
  simp [d] at h

private lemma derivation_fst_eq_zero (d : Derivation ℚ A A) (a : A) : (d a).fst = 0 := by
  let ε : A := TrivSqZeroExt.inr 1
  have hε2 : ε * ε = 0 := by ext <;> simp [ε]
  have hdε2 : d (ε * ε) = 0 := by rw [hε2, map_zero]
  rw [d.leibniz] at hdε2
  have hdε_fst : (d ε).fst = 0 := by
    have h := congrArg TrivSqZeroExt.snd hdε2
    simpa [ε, smul_eq_mul] using h
  have ha_decomp : a = algebraMap ℚ A a.fst + a.snd • ε := by
    ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl, ε]
    · simp [TrivSqZeroExt.algebraMap_eq_inl, ε]
  rw [ha_decomp, d.map_add, d.map_algebraMap, d.map_smul, zero_add]
  simp [hdε_fst]

private lemma solution_proof :
    IsLocalRing A ∧ FiniteDimensional ℚ A ∧ Module.Injective A A ∧
      ¬ IsSemisimpleRing A ∧ Module.Finite A ℚ ∧ ¬ Module.Projective A ℚ ∧
      (∃ d : Derivation ℚ A A, d ≠ 0) ∧
      ∀ (d : Derivation ℚ A A) (a : A), (d a).fst = 0 :=
  ⟨isLocalRing_A, finiteDimensional_A, injective_A, not_semisimple_A,
   finite_A_Q, not_projective_A_Q, exists_derivation_ne_zero, derivation_fst_eq_zero⟩

end OMA.S_mo_250396

theorem OMA.solution : type_of% @OMA.S_mo_250396.main :=
  OMA.S_mo_250396.solution_proof
