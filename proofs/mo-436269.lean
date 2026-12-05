import OMAStatements.S_mo_436269

namespace OMA.P_mo_436269

open Module

private lemma natCard_dual_fixed_eq {P K V : Type}
    [Field P] [Fintype P] [Field K] [Fintype K] [Algebra P K]
    [FiniteDimensional P K] [Algebra.IsSeparable P K]
    [AddCommGroup V] [Module K V] [Module P V] [IsScalarTower P K V] [Finite V]
    (eV : V ≃ₗ[P] V) (σe : K ≃ₐ[P] K)
    (hsem : ∀ (a : K) (v : V), eV (a • v) = σe a • eV v) :
    Nat.card { f : Dual K V // ∀ v, σe (f (eV.symm v)) = f v } =
      Nat.card { v : V // eV v = v } := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Dual K V) :=
    @Fintype.ofFinite (Dual K V) (Finite.of_injective _ DFunLike.coe_injective)
  let _ : Fintype (Dual P V) :=
    @Fintype.ofFinite (Dual P V) (Finite.of_injective _ DFunLike.coe_injective)
  let Φ : Dual K V → Dual P V := fun f =>
    (Algebra.trace P K).comp (f.restrictScalars P)
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ hfeq
    by_contra hne
    have hsub : f₁ - f₂ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨v, hv⟩ : ∃ v : V, (f₁ - f₂) v ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hsub (LinearMap.ext h0)
    obtain ⟨t, ht⟩ := Algebra.trace_surjective P K (1 : P)
    let a : K := t * ((f₁ - f₂) v)⁻¹
    have hval : Φ f₁ (a • v) = Φ f₂ (a • v) := congrFun (congrArg DFunLike.coe hfeq) (a • v)
    have hdiff : Algebra.trace P K ((f₁ - f₂) (a • v)) = 0 := by
      simp only [Φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearMap.sub_apply, map_sub, sub_eq_zero] at hval ⊢
      exact hval
    have h1 : (f₁ - f₂) (a • v) = t := by
      rw [map_smul, smul_eq_mul]
      dsimp only [a]
      rw [mul_assoc, inv_mul_cancel₀ hv, mul_one]
    rw [h1, ht] at hdiff
    exact one_ne_zero hdiff
  have hcard_duals : Fintype.card (Dual K V) = Fintype.card (Dual P V) := by
    have eK : Dual K V ≃ₗ[K] V :=
      LinearEquiv.ofFinrankEq (Dual K V) V Subspace.dual_finrank_eq
    have eP : V ≃ₗ[P] Dual P V :=
      LinearEquiv.ofFinrankEq V (Dual P V) Subspace.dual_finrank_eq.symm
    exact (Fintype.card_congr eK.toEquiv).trans (Fintype.card_congr eP.toEquiv)
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_duals⟩
  let eΦ : Dual K V ≃ Dual P V := Equiv.ofBijective Φ hΦ_bij
  have hΦ_equiv : ∀ f : Dual K V,
      (∀ v, σe (f (eV.symm v)) = f v) ↔ (∀ v, Φ f (eV.symm v) = Φ f v) := by
    intro f
    constructor
    · intro hf v
      simp only [Φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      rw [← Algebra.trace_eq_of_algEquiv σe, hf v]
    · intro hφ
      let f' : Dual K V :=
        { toFun := fun v => σe (f (eV.symm v))
          map_add' := fun x y => by simp
          map_smul' := fun a v => by
            have hsem' : eV.symm (a • v) = σe.symm a • eV.symm v := by
              apply eV.injective
              rw [eV.apply_symm_apply, hsem, eV.apply_symm_apply, σe.apply_symm_apply]
            simp [hsem', map_mul] }
      have hf'_eq : Φ f' = Φ f := by
        ext v
        simp only [Φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, f',
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [Algebra.trace_eq_of_algEquiv σe]
        simpa [Φ] using hφ v
      have hf' : f' = f := hΦ_inj hf'_eq
      intro v
      exact congrFun (congrArg DFunLike.coe hf') v
  have e1 : { f : Dual K V // ∀ v, σe (f (eV.symm v)) = f v } ≃
      { φ : Dual P V // ∀ v, φ (eV.symm v) = φ v } :=
    Equiv.subtypeEquiv eΦ fun f => hΦ_equiv f
  let T : V →ₗ[P] V := eV.toLinearMap - LinearMap.id
  have hφ_iff : ∀ φ : Dual P V, (∀ v, φ (eV.symm v) = φ v) ↔ ∀ v, φ (T v) = 0 := by
    intro φ
    constructor
    · intro hφ v
      have := hφ (eV v)
      simp only [LinearEquiv.symm_apply_apply] at this
      simp only [T, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub,
        sub_eq_zero]
      exact this.symm
    · intro hφ v
      have := hφ (eV.symm v)
      simp only [T, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        LinearEquiv.apply_symm_apply, map_sub, sub_eq_zero] at this
      exact this.symm
  let Q := V ⧸ LinearMap.range T
  have eAnn : { φ : Dual P V // ∀ v, φ (T v) = 0 } ≃ Dual P Q :=
    { toFun := fun φ => (LinearMap.range T).liftQ φ.1 (by
        rintro _ ⟨v, rfl⟩
        exact φ.2 v)
      invFun := fun ψ => ⟨ψ.comp (LinearMap.range T).mkQ, fun v => by
        have h0 : (LinearMap.range T).mkQ (T v) = 0 :=
          (Submodule.Quotient.mk_eq_zero (LinearMap.range T)).mpr (LinearMap.mem_range_self T v)
        simp [h0]⟩
      left_inv := fun φ => by
        ext v
        rfl
      right_inv := fun ψ => by
        ext
        rfl }
  have hker_eq : ∀ v : V, eV v = v ↔ v ∈ LinearMap.ker T := by
    intro v
    simp [T, LinearMap.mem_ker, sub_eq_zero]
  have hfin_eq : Module.finrank P (Dual P Q) = Module.finrank P (LinearMap.ker T) := by
    rw [Subspace.dual_finrank_eq]
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    change Module.finrank P Q + Module.finrank P (LinearMap.range T) = Module.finrank P V at h1
    omega
  have eQF : Dual P Q ≃ₗ[P] LinearMap.ker T :=
    LinearEquiv.ofFinrankEq (Dual P Q) (LinearMap.ker T) hfin_eq
  calc Nat.card { f : Dual K V // ∀ v, σe (f (eV.symm v)) = f v }
      = Nat.card { φ : Dual P V // ∀ v, φ (eV.symm v) = φ v } := Nat.card_congr e1
    _ = Nat.card { φ : Dual P V // ∀ v, φ (T v) = 0 } :=
        Nat.card_congr (Equiv.subtypeEquivRight hφ_iff)
    _ = Nat.card (Dual P Q) := Nat.card_congr eAnn
    _ = Nat.card (LinearMap.ker T) := Nat.card_congr eQF.toEquiv
    _ = Nat.card { v : V // eV v = v } :=
        Nat.card_congr (Equiv.subtypeEquivRight fun v => (hker_eq v).symm)

private lemma natCard_nz_fixed_eq {α : Type} [Zero α] [Finite α]
    (act : α → α) (hzero : act 0 = 0) :
    Nat.card { x : { a : α // a ≠ 0 } // act x.1 = x.1 } + 1 =
      Nat.card { a : α // act a = a } := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e : Option { x : { a : α // a ≠ 0 } // act x.1 = x.1 } ≃ { a : α // act a = a } :=
    { toFun := fun o => match o with
        | none => ⟨0, hzero⟩
        | some x => ⟨x.1.1, x.2⟩
      invFun := fun a => if h : a.1 = 0 then none else some ⟨⟨a.1, h⟩, a.2⟩
      left_inv := fun o => by
        rcases o with _ | ⟨⟨a, ha⟩, hact⟩
        · simp
        · simp [ha]
      right_inv := fun ⟨a, hact⟩ => by
        by_cases h : a = 0
        · subst h; simp
        · simp [h] }
  rw [← Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

private lemma solution_aux (P K V G : Type)
    [Field P] [Fintype P] [Field K] [Fintype K] [Algebra P K]
    [FiniteDimensional P K] [Algebra.IsSeparable P K]
    [AddCommGroup V] [Module K V] [Module P V] [IsScalarTower P K V] [Finite V]
    [Group G] [Fintype G]
    (ρ : G →* (V ≃ₗ[P] V)) (σ : G →* (K ≃ₐ[P] K))
    (hsem : ∀ g a v, ρ g (a • v) = σ g a • ρ g v)
    (htrans : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (f h : Dual K V) (hf : f ≠ 0) (hh : h ≠ 0) :
    ∃ g, ∀ v, σ g (f (ρ g⁻¹ v)) = h v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Dual K V) :=
    @Fintype.ofFinite (Dual K V) (Finite.of_injective _ DFunLike.coe_injective)
  let X := { v : V // v ≠ 0 }
  let Y := { φ : Dual K V // φ ≠ 0 }
  let smulDual : G → Dual K V → Dual K V := fun g φ =>
    { toFun := fun v => σ g (φ (ρ g⁻¹ v))
      map_add' := fun x y => by simp
      map_smul' := fun a v => by
        have hinv : ρ g⁻¹ (a • v) = σ g⁻¹ a • ρ g⁻¹ v := hsem g⁻¹ a v
        rw [hinv, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul,
          ← AlgEquiv.mul_apply, ← map_mul σ, mul_inv_cancel, map_one, AlgEquiv.one_apply] }
  have hsmulDual_one : ∀ φ : Dual K V, smulDual 1 φ = φ := fun φ => by
    ext v
    simp only [smulDual, LinearMap.coe_mk, AddHom.coe_mk, inv_one, map_one, AlgEquiv.one_apply]
    rfl
  have hsmulDual_mul : ∀ g₁ g₂ : G, ∀ φ : Dual K V,
      smulDual (g₁ * g₂) φ = smulDual g₁ (smulDual g₂ φ) := fun g₁ g₂ φ => by
    ext v
    simp only [smulDual, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, map_mul, AlgEquiv.mul_apply]
    rfl
  let actX : MulAction G X :=
    { smul := fun g v => ⟨ρ g v.1, fun h0 => v.2 (by
        have : ρ g v.1 = ρ g 0 := h0.trans (map_zero (ρ g)).symm
        exact (ρ g).injective this)⟩
      one_smul := fun v => Subtype.ext (by show ρ 1 v.1 = v.1; simp)
      mul_smul := fun g₁ g₂ v => Subtype.ext (by
        show ρ (g₁ * g₂) v.1 = ρ g₁ (ρ g₂ v.1)
        simp) }
  let actY : MulAction G Y :=
    { smul := fun g φ => ⟨smulDual g φ.1, fun h0 => φ.2 (by
        have h1 := congrArg (smulDual g⁻¹) h0
        have hzero : smulDual g⁻¹ 0 = 0 := by ext v; simp [smulDual]
        rw [← hsmulDual_mul, inv_mul_cancel, hsmulDual_one, hzero] at h1
        exact h1)⟩
      one_smul := fun φ => Subtype.ext (by show smulDual 1 φ.1 = φ.1; exact hsmulDual_one φ.1)
      mul_smul := fun g₁ g₂ φ => Subtype.ext (by
        show smulDual (g₁ * g₂) φ.1 = smulDual g₁ (smulDual g₂ φ.1)
        exact hsmulDual_mul g₁ g₂ φ.1) }
  have hcard_fixed : ∀ g : G,
      Fintype.card (MulAction.fixedBy Y g) = Fintype.card (MulAction.fixedBy X g) := by
    intro g
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hV : Nat.card (MulAction.fixedBy X g) + 1 = Nat.card { v : V // ρ g v = v } := by
      have hc := natCard_nz_fixed_eq (fun v => ρ g v) (map_zero (ρ g))
      have heq : (MulAction.fixedBy X g) ≃ { x : X // ρ g x.1 = x.1 } :=
        Equiv.subtypeEquivRight fun x => Subtype.ext_iff
      rwa [Nat.card_congr heq]
    have hD : Nat.card (MulAction.fixedBy Y g) + 1 =
        Nat.card { φ : Dual K V // ∀ v, σ g (φ (ρ g⁻¹ v)) = φ v } := by
      have hzero : smulDual g 0 = 0 := by ext v; simp [smulDual]
      have hc := natCard_nz_fixed_eq (smulDual g) hzero
      have heq1 : (MulAction.fixedBy Y g) ≃ { φ : Y // smulDual g φ.1 = φ.1 } :=
        Equiv.subtypeEquivRight fun φ => Subtype.ext_iff
      have heq2 : { φ : Dual K V // smulDual g φ = φ } ≃
          { φ : Dual K V // ∀ v, σ g (φ (ρ g⁻¹ v)) = φ v } :=
        Equiv.subtypeEquivRight fun φ => DFunLike.ext_iff
      calc Nat.card (MulAction.fixedBy Y g) + 1
          = Nat.card { φ : Y // smulDual g φ.1 = φ.1 } + 1 := by
            rw [Nat.card_congr heq1]
        _ = Nat.card { φ : Dual K V // smulDual g φ = φ } := hc
        _ = Nat.card { φ : Dual K V // ∀ v, σ g (φ (ρ g⁻¹ v)) = φ v } :=
            Nat.card_congr heq2
    have hdual := natCard_dual_fixed_eq (ρ g) (σ g) (hsem g)
    have hinv_eq : (ρ g).symm = ρ g⁻¹ := by
      ext v
      simp
    simp only [hinv_eq] at hdual
    omega
  have : MulAction.IsPretransitive G X :=
    ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => by
      obtain ⟨g, hg⟩ := htrans u v hu hv
      exact ⟨g, Subtype.ext hg⟩⟩
  have hx_nonempty : Nonempty X := by
    by_contra hX
    apply hf
    ext v
    by_cases hv : v = 0
    · simp [hv]
    · exact (hX ⟨v, hv⟩).elim
  have hX_orbits : Fintype.card (MulAction.orbitRel.Quotient G X) = 1 := by
    rw [Fintype.card_eq_one_iff]
    obtain ⟨x₀⟩ := hx_nonempty
    refine ⟨⟦x₀⟧, fun q => Quotient.inductionOn q fun x => ?_⟩
    rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact MulAction.exists_smul_eq G x₀ x
  have hburnX := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)
  have hburnY := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := Y)
  rw [hX_orbits, one_mul] at hburnX
  have hsum_eq : (∑ g : G, Fintype.card (MulAction.fixedBy Y g)) =
      ∑ g : G, Fintype.card (MulAction.fixedBy X g) :=
    Finset.sum_congr rfl fun g _ => hcard_fixed g
  rw [hsum_eq, hburnX] at hburnY
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos
  have hY_orbits : Fintype.card (MulAction.orbitRel.Quotient G Y) = 1 :=
    Nat.eq_of_mul_eq_mul_right hG_pos (hburnY.symm.trans (one_mul _).symm)
  have hsubY : Subsingleton (MulAction.orbitRel.Quotient G Y) :=
    Fintype.card_le_one_iff_subsingleton.mp hY_orbits.le
  have hrel : (⟦⟨h, hh⟩⟧ : MulAction.orbitRel.Quotient G Y) = ⟦⟨f, hf⟩⟧ :=
    Subsingleton.elim _ _
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
  obtain ⟨g, hg⟩ := hrel
  exact ⟨g, fun v => congrFun (congrArg DFunLike.coe (congrArg Subtype.val hg)) v⟩

/-- For a finite vector space, transitivity on nonzero vectors under a semilinear group action
implies transitivity on nonzero covectors via trace-duality to the prime subfield and
Burnside's orbit-counting lemma comparing fixed-point subspaces of `ρ g` and its adjoint. -/
theorem solution_main : type_of% @OMA.S_mo_436269.main :=
  solution_aux

end OMA.P_mo_436269

theorem OMA.solution : type_of% @OMA.S_mo_436269.main :=
  OMA.P_mo_436269.solution_main
