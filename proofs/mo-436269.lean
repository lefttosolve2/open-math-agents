import OMAStatements.S_mo_436269

-- Problem: MathOverflow 436269 — Semilinear transitivity on vectors implies transitivity on covectors
-- Upstream: statements/mo-436269.lean (declaration OMA.S_mo_436269.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

open Module

namespace MO436269Proof

lemma trace_algEquiv {P K : Type} [Field P] [Field K] [Algebra P K] [FiniteDimensional P K]
    (τ : K ≃ₐ[P] K) (x : K) : Algebra.trace P K (τ x) = Algebra.trace P K x := by
  have hconj : Algebra.lmul P K (τ x) =
      τ.toLinearEquiv.conj (Algebra.lmul P K x) := by
    ext y
    change τ x * y = τ (x * τ.symm y)
    rw [map_mul, AlgEquiv.apply_symm_apply]
  change LinearMap.trace P K (Algebra.lmul P K (τ x)) = LinearMap.trace P K (Algebra.lmul P K x)
  rw [hconj, LinearMap.trace_conj']

lemma finrank_ker_dualMap {P V : Type} [Field P] [AddCommGroup V] [Module P V]
    [FiniteDimensional P V] (T : V →ₗ[P] V) :
    finrank P (LinearMap.ker T.dualMap) = finrank P (LinearMap.ker T) := by
  let ψ : Dual P (V ⧸ LinearMap.range T) →ₗ[P] LinearMap.ker T.dualMap :=
    { toFun := fun φ =>
        ⟨φ.comp (LinearMap.range T).mkQ, by
          rw [LinearMap.mem_ker]
          ext v
          simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearMap.zero_apply]
          have hmem : T v ∈ LinearMap.range T := LinearMap.mem_range_self T v
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]⟩
      map_add' := fun _ _ => by ext v; simp
      map_smul' := fun _ _ => by ext v; simp }
  have hbij : Function.Bijective ψ := by
    constructor
    · intro φ₁ φ₂ h
      ext v
      have hv := congrArg (fun f : LinearMap.ker T.dualMap => f.1 v) h
      simpa [ψ] using hv
    · rintro ⟨f, hf⟩
      rw [LinearMap.mem_ker] at hf
      have hle : LinearMap.range T ≤ LinearMap.ker f := by
        rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker]
        have := LinearMap.congr_fun hf v
        simpa [LinearMap.dualMap_apply] using this
      refine ⟨(LinearMap.range T).liftQ f hle, ?_⟩
      ext v
      simp [ψ]
  let e : Dual P (V ⧸ LinearMap.range T) ≃ₗ[P] LinearMap.ker T.dualMap :=
    LinearEquiv.ofBijective ψ hbij
  rw [← e.finrank_eq, Subspace.dual_finrank_eq]
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  omega

end MO436269Proof

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hsemi htrans f h hf0 hh0
  classical
  haveI : Fintype V := Fintype.ofFinite V
  haveI : FiniteDimensional P V := Module.Finite.of_finite
  haveI : FiniteDimensional K V := Module.Finite.of_finite
  haveI : Finite (Dual K V) := Finite.of_injective (fun φ => (φ : V → K)) DFunLike.coe_injective
  haveI : Finite (Dual P V) := Finite.of_injective (fun φ => (φ : V → P)) DFunLike.coe_injective
  haveI : Fintype (Dual K V) := Fintype.ofFinite _
  haveI : Fintype (Dual P V) := Fintype.ofFinite _
  -- Action of G on V
  let actV : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; simp
      mul_smul := fun g₁ g₂ v => by change ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v); simp }
  -- Semilinear dual action of G on Dual K V
  let dualAction (g : G) (φ : Dual K V) : Dual K V :=
    { toFun := fun v => σ g (φ (ρ g⁻¹ v))
      map_add' := fun x y => by simp
      map_smul' := fun a v => by
        have h1 : ρ g⁻¹ (a • v) = σ g⁻¹ a • ρ g⁻¹ v := hsemi g⁻¹ a v
        rw [h1, map_smul, smul_eq_mul, map_mul, map_inv]
        simp [smul_eq_mul] }
  let actDualK : MulAction G (Dual K V) :=
    { smul := dualAction
      one_smul := fun φ => by ext v; change σ 1 (φ (ρ 1⁻¹ v)) = φ v; simp
      mul_smul := fun g₁ g₂ φ => by
        ext v
        change σ (g₁ * g₂) (φ (ρ (g₁ * g₂)⁻¹ v)) = σ g₁ (σ g₂ (φ (ρ g₂⁻¹ (ρ g₁⁻¹ v))))
        simp [mul_inv_rev] }
  -- Linear dual action of G on Dual P V
  let dualActionP (g : G) (φ : Dual P V) : Dual P V :=
    φ.comp (ρ g⁻¹).toLinearMap
  -- Trace map Φ : Dual K V →ₗ[P] Dual P V
  let Φ : Dual K V →ₗ[P] Dual P V :=
    { toFun := fun φ => (Algebra.trace P K).comp (φ.restrictScalars P)
      map_add' := fun φ₁ φ₂ => by ext v; simp
      map_smul' := fun c φ => by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
          map_smul]
        rfl }
  -- Show Φ is bijective (injective + same finrank over P)
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    by_contra hne
    have hv : ∃ v : V, φ v ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (by ext v; exact hall v)
    obtain ⟨v, hv0⟩ := hv
    have htr_ne : Algebra.trace P K ≠ 0 := by
      intro h0
      have htr := (traceForm_nondegenerate P K).1 (1 : K)
      simp_rw [Algebra.traceForm_apply] at htr
      exact one_ne_zero (htr (fun y => by simp [h0]))
    have hc : ∃ c : K, Algebra.trace P K c ≠ 0 := by
      by_contra hall; push_neg at hall; exact htr_ne (by ext c; exact hall c)
    obtain ⟨c, hc0⟩ := hc
    have hzero := LinearMap.congr_fun hφ ((c * (φ v)⁻¹) • v)
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearMap.zero_apply, map_smul, smul_eq_mul] at hzero
    rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one] at hzero
    exact hc0 hzero
  have hfin_eq : finrank P (Dual K V) = finrank P (Dual P V) := by
    rw [← Module.finrank_mul_finrank P K (Dual K V), Subspace.dual_finrank_eq,
      Module.finrank_mul_finrank P K V, Subspace.dual_finrank_eq]
  have hΦ_bij : Function.Bijective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ_inj |> fun hsurj => ⟨hΦ_inj, hsurj⟩
  let eΦ : Dual K V ≃ Dual P V := Equiv.ofBijective Φ hΦ_bij
  -- Φ is G-equivariant
  have hΦ_eqv : ∀ g : G, ∀ φ : Dual K V, Φ (dualAction g φ) = dualActionP g (Φ φ) := by
    intro g φ
    ext v
    simp only [Φ, dualAction, dualActionP, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
    exact MO436269Proof.trace_algEquiv (σ g) (φ (ρ g⁻¹ v))
  -- For every g : G, fixed points on Dual K V and V have the same cardinality
  have hfix_card : ∀ g : G,
      Fintype.card (@MulAction.fixedBy G (Dual K V) _ actDualK g) =
      Fintype.card (@MulAction.fixedBy G V _ actV g) := by
    intro g
    let T : V →ₗ[P] V := (ρ g).toLinearMap - LinearMap.id
    have hV_eq : Fintype.card (@MulAction.fixedBy G V _ actV g) = Fintype.card (LinearMap.ker T) := by
      refine Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ => ⟨v, by
            rw [LinearMap.mem_ker]
            change ρ g v - v = 0
            exact sub_eq_zero.mpr hv⟩
          invFun := fun ⟨v, hv⟩ => ⟨v, by
            rw [LinearMap.mem_ker] at hv
            change ρ g v = v
            exact sub_eq_zero.mp hv⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hD_eq : Fintype.card (@MulAction.fixedBy G (Dual K V) _ actDualK g) =
        Fintype.card (LinearMap.ker T.dualMap) := by
      refine Fintype.card_congr
        { toFun := fun ⟨φ, hφ⟩ => ⟨Φ φ, by
            rw [LinearMap.mem_ker]
            ext v
            have h1 : Φ (dualAction g φ) = Φ φ := congrArg Φ hφ
            rw [hΦ_eqv g φ] at h1
            have h2 := LinearMap.congr_fun h1 (ρ g v)
            simp only [dualActionP, LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
            have hinv : ρ g⁻¹ (ρ g v) = v := by
              change (ρ g⁻¹ * ρ g) v = v
              rw [← map_mul, inv_mul_cancel, map_one]; rfl
            rw [hinv] at h2
            simp only [LinearMap.dualMap_apply, LinearMap.zero_apply, T,
              LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub]
            exact sub_eq_zero.mpr h2.symm⟩
          invFun := fun ⟨ψ, hψ⟩ => ⟨eΦ.symm ψ, by
            apply hΦ_inj
            change Φ (dualAction g (eΦ.symm ψ)) = Φ (eΦ.symm ψ)
            rw [hΦ_eqv g, show Φ (eΦ.symm ψ) = ψ from eΦ.apply_symm_apply ψ]
            ext v
            rw [LinearMap.mem_ker] at hψ
            have h1 := LinearMap.congr_fun hψ (ρ g⁻¹ v)
            simp only [LinearMap.dualMap_apply, LinearMap.zero_apply, T,
              LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub] at h1
            have hmul : ρ g (ρ g⁻¹ v) = v := by
              change (ρ g * ρ g⁻¹) v = v
              rw [← map_mul, mul_inv_cancel, map_one]; rfl
            rw [hmul] at h1
            simp only [dualActionP, LinearMap.comp_apply, LinearEquiv.coe_coe]
            exact (sub_eq_zero.mp h1).symm⟩
          left_inv := fun ⟨φ, _⟩ => by ext1; exact eΦ.symm_apply_apply φ
          right_inv := fun ⟨ψ, _⟩ => by ext1; exact eΦ.apply_symm_apply ψ }
    rw [hV_eq, hD_eq]
    have hc1 := Module.card_eq_pow_finrank (K := P) (V := LinearMap.ker T.dualMap)
    have hc2 := Module.card_eq_pow_finrank (K := P) (V := LinearMap.ker T)
    rw [hc1, hc2, MO436269Proof.finrank_ker_dualMap T]
  -- Burnside's lemma on both V and Dual K V
  have hburnV := @MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G V _ actV _ _ _
  have hburnD := @MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Dual K V) _ actDualK _ _ _
  have hsum_eq :
      ∑ g : G, Fintype.card (@MulAction.fixedBy G (Dual K V) _ actDualK g) =
      ∑ g : G, Fintype.card (@MulAction.fixedBy G V _ actV g) :=
    Finset.sum_congr rfl (fun g _ => hfix_card g)
  rw [hsum_eq, hburnV] at hburnD
  have horb_eq :
      Fintype.card (@MulAction.orbitRel.Quotient G (Dual K V) _ actDualK) =
      Fintype.card (@MulAction.orbitRel.Quotient G V _ actV) :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos hburnD.symm
  -- Number of orbits on V is ≤ 2
  have horbV_le : Fintype.card (@MulAction.orbitRel.Quotient G V _ actV) ≤ 2 := by
    let q0 : @MulAction.orbitRel.Quotient G V _ actV := Quotient.mk'' (0 : V)
    by_cases hnt : ∃ v : V, v ≠ 0
    · obtain ⟨v0, hv0⟩ := hnt
      let q1 : @MulAction.orbitRel.Quotient G V _ actV := Quotient.mk'' v0
      have hsub : (Finset.univ : Finset (@MulAction.orbitRel.Quotient G V _ actV)) ⊆ {q0, q1} := by
        intro q _
        obtain ⟨v, rfl⟩ := Quotient.exists_rep q
        by_cases hv : v = 0
        · subst hv; simp [q0]
        · rw [Finset.mem_insert, Finset.mem_singleton]
          right
          change Quotient.mk'' v = Quotient.mk'' v0
          rw [Quotient.eq'']
          obtain ⟨g, hg⟩ := htrans v0 v hv0 hv
          exact ⟨g, hg⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    · push_neg at hnt
      have hsub : (Finset.univ : Finset (@MulAction.orbitRel.Quotient G V _ actV)) ⊆ {q0} := by
        intro q _
        obtain ⟨v, rfl⟩ := Quotient.exists_rep q
        rw [hnt v]; simp [q0]
      exact le_trans (Finset.card_le_card hsub) (by simp)
  have horbD_le : Fintype.card (@MulAction.orbitRel.Quotient G (Dual K V) _ actDualK) ≤ 2 :=
    horb_eq ▸ horbV_le
  -- Since f ≠ 0 and h ≠ 0, their orbits are ≠ orbit of 0, hence equal!
  let q0 : @MulAction.orbitRel.Quotient G (Dual K V) _ actDualK := Quotient.mk'' (0 : Dual K V)
  let qf : @MulAction.orbitRel.Quotient G (Dual K V) _ actDualK := Quotient.mk'' f
  let qh : @MulAction.orbitRel.Quotient G (Dual K V) _ actDualK := Quotient.mk'' h
  have hqf0 : qf ≠ q0 := by
    intro heq
    rw [Quotient.eq''] at heq
    obtain ⟨g, hg⟩ := heq
    apply hf0
    have h0 : dualAction g 0 = 0 := by ext v; simp [dualAction]
    exact (hg.symm.trans h0)
  have hqh0 : qh ≠ q0 := by
    intro heq
    rw [Quotient.eq''] at heq
    obtain ⟨g, hg⟩ := heq
    apply hh0
    have h0 : dualAction g 0 = 0 := by ext v; simp [dualAction]
    exact (hg.symm.trans h0)
  have hqfh : qf = qh := by
    by_contra hne
    have hcard3 : ({q0, qf, qh} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hqf0.symm, hqh0.symm]
    have hle : ({q0, qf, qh} : Finset _).card ≤
        Fintype.card (@MulAction.orbitRel.Quotient G (Dual K V) _ actDualK) :=
      Finset.card_le_univ _
    omega
  rw [Quotient.eq''] at hqfh
  obtain ⟨g, hg⟩ := hqfh
  refine ⟨g⁻¹, ?_⟩
  intro v
  have hg' : dualAction g h = f := hg
  rw [← hg']
  simp only [dualAction, LinearMap.coe_mk, AddHom.coe_mk, inv_inv]
  have hρ : ρ g⁻¹ (ρ g v) = v := by
    change (ρ g⁻¹ * ρ g) v = v
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  have hσ : σ g⁻¹ (σ g (h v)) = h v := by
    change (σ g⁻¹ * σ g) (h v) = h v
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  rw [hρ, hσ]
