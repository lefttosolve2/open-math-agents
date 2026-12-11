import OMAStatements.S_mo_224812
import Mathlib

namespace OMA_Helpers

structure Heis (q : ℕ) where
  a : ZMod q
  b : ZMod q
  c : ZMod q

variable {q : ℕ}

instance : Mul (Heis q) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One (Heis q) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis q) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

lemma hext {x y : Heis q} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : Group (Heis q) := Group.ofLeftAxioms
  (fun x y z => hext (show _ + _ + _ = _ + (_ + _) by ring) (show _ + _ + _ = _ + (_ + _) by ring)
    (show x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b
      = x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b) by ring))
  (fun x => hext (show 0 + _ = _ by ring) (show 0 + _ = _ by ring) (show 0 + _ + 0 * _ = _ by ring))
  (fun x => hext (show -x.a + x.a = 0 by ring) (show -x.b + x.b = 0 by ring)
    (show -x.c + x.a * x.b + x.c + -x.a * x.b = 0 by ring))

def heisEquiv : Heis q ≃ ZMod q × ZMod q × ZMod q where
  toFun x := (x.a, x.b, x.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma heis_card (hq : q.Prime) : Nat.card (Heis q) = q ^ 3 := by
  have := Fact.mk hq
  rw [Nat.card_congr heisEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

lemma heis_noncomm (hq : q.Prime) :
    (⟨1, 0, 0⟩ : Heis q) * ⟨0, 1, 0⟩ ≠ ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by
  have := Fact.mk hq
  intro h
  have h2 := congrArg Heis.c h
  change (0 : ZMod q) + 0 + 1 * 1 = 0 + 0 + 0 * 0 at h2
  simp at h2

noncomputable def phi0 (q : ℕ) :
    Heis q →* (MvPolynomial (Heis q) ℚ ≃ₐ[ℚ] MvPolynomial (Heis q) ℚ) where
  toFun g := MvPolynomial.renameEquiv ℚ (Equiv.mulLeft g)
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply MvPolynomial.algHom_ext
    intro i; simp
  map_mul' := by
    intro g h
    apply AlgEquiv.coe_toAlgHom_injective
    apply MvPolynomial.algHom_ext
    intro i; simp [mul_assoc]

lemma phi0_inj : Function.Injective (phi0 q) := by
  intro g h hgh
  have := congrArg (fun e => e (MvPolynomial.X 1)) hgh
  simpa [phi0, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X] using this

lemma exists_base (q : ℕ) (hq : q.Prime) :
    ∃ (K0 F : Type) (_ : Field K0) (_ : Field F) (_ : CharZero K0) (_ : Algebra K0 F),
      FiniteDimensional K0 F ∧ IsGalois K0 F ∧ Module.finrank K0 F = q ^ 3 ∧
      ∃ a b : Gal(F/K0), a * b ≠ b * a := by
  have : Fact q.Prime := ⟨hq⟩
  have hfin : Finite (Heis q) := Finite.of_equiv _ heisEquiv.symm
  let _ : Fintype (Heis q) := Fintype.ofFinite (Heis q)
  let R := MvPolynomial (Heis q) ℚ
  let F := FractionRing R
  let fHom := IsFractionRing.fieldEquivOfAlgEquivHom (A := ℚ) (B := R) ℚ F
  let psi : Heis q →* RingAut F :=
    { toFun := fun g => (fHom (phi0 q g)).toRingEquiv
      map_one' := by ext x; simp
      map_mul' := fun g h => by ext x; simp }
  have hpsi_inj : Function.Injective psi := by
    intro g h hgh
    apply phi0_inj
    apply IsFractionRing.fieldEquivOfAlgEquivHom_injective (A := ℚ) (B := R) ℚ F
    exact AlgEquiv.coe_ringEquiv_injective (by simpa [psi] using hgh)
  let _ : MulSemiringAction (Heis q) F := MulSemiringAction.compHom F psi
  have : FaithfulSMul (Heis q) F := by
    refine ⟨fun {g h} hgh => hpsi_inj ?_⟩
    ext x
    exact hgh x
  let K0 := FixedPoints.subfield (Heis q) F
  have : CharZero K0 := SubringClass.charZero K0
  have : IsGalois K0 F := IsGalois.of_fixed_field F (Heis q)
  have hfin_dim : FiniteDimensional K0 F :=
    Module.finite_of_finrank_pos (by
      rw [FixedPoints.finrank_eq_card (Heis q) F, Fintype.card_pos_iff]
      exact ⟨1⟩)
  refine ⟨K0, F, inferInstance, inferInstance, inferInstance, inferInstance,
    hfin_dim, inferInstance, ?_, ?_⟩
  · rw [FixedPoints.finrank_eq_card (Heis q) F, ← Nat.card_eq_fintype_card, heis_card hq]
  · refine ⟨FixedPoints.toAlgAutMulEquiv (Heis q) F ⟨1, 0, 0⟩,
      FixedPoints.toAlgAutMulEquiv (Heis q) F ⟨0, 1, 0⟩, ?_⟩
    intro h
    have h' := congrArg (FixedPoints.toAlgAutMulEquiv (Heis q) F).symm h
    simp only [← map_mul, MulEquiv.symm_apply_apply] at h'
    exact heis_noncomm hq h'

lemma exists_field_from_base (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (K0 F : Type) [Field K0] [Field F] [CharZero K0] [Algebra K0 F]
    [FiniteDimensional K0 F] [IsGalois K0 F]
    (hFcard : Module.finrank K0 F = q ^ 3)
    (hab : ∃ a b : Gal(F/K0), a * b ≠ b * a) :
    ∃ (K : Type) (_ : Field K),
      (∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
        ¬ p ∣ Module.finrank K L) ∧
      ∃ σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ * τ ≠ τ * σ := by
  let Ω := AlgebraicClosure F
  have : Algebra.IsAlgebraic K0 F := Algebra.IsAlgebraic.of_finite K0 F
  have : Algebra.IsAlgebraic K0 Ω := Algebra.IsAlgebraic.trans K0 F Ω
  let S : Set (IntermediateField K0 Ω) :=
    {K | ∀ E : IntermediateField K0 Ω, E ≤ K → FiniteDimensional K0 E → ¬ q ∣ Module.finrank K0 E}
  have hbot : (⊥ : IntermediateField K0 Ω) ∈ S := by
    intro E hE _
    rw [le_bot_iff.mp hE, IntermediateField.finrank_bot]
    exact hq.not_dvd_one
  have hS : ∀ c ⊆ S, IsChain (· ≤ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch ⟨K1, hK1c⟩
    refine ⟨sSup c, ?_, fun _ hz => le_sSup hz⟩
    intro E hEc hEfin
    have htop : (⊤ : IntermediateField K0 E).FG := IntermediateField.fg_top
    rw [IntermediateField.fg_def] at htop
    rcases htop with ⟨t, ht, hteq⟩
    have hEeq : IntermediateField.adjoin K0 (Subtype.val '' t) = E := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨x, _, rfl⟩
        exact x.2
      · intro x hx
        have hmem : (⟨x, hx⟩ : E) ∈ IntermediateField.adjoin K0 t := hteq.symm ▸ trivial
        have hle : IntermediateField.adjoin K0 t ≤
            (IntermediateField.adjoin K0 (Subtype.val '' t)).comap E.val := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          exact IntermediateField.subset_adjoin K0 _ ⟨y, hy, rfl⟩
        exact hle hmem
    have hcomp := IntermediateField.adjoin_finite_isCompactElement (F := K0) (ht.image Subtype.val)
    rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at hcomp
    rcases hcomp c ⟨K1, hK1c⟩ hch.directedOn (hEeq.symm ▸ hEc) with ⟨K2, hK2c, hEK2⟩
    exact hcS hK2c _ (hEeq ▸ hEK2) hEfin
  obtain ⟨K, -, hKS, hKmax⟩ := zorn_le_nonempty₀ S (fun c hcS hch y hyc => hS c hcS hch ⟨y, hyc⟩) ⊥ hbot
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top K0 K Ω
  have : CharZero K := SubringClass.charZero K
  have hdeg : ∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
      ¬ p ∣ Module.finrank K L := by
    intro L _ _ hLfin
    have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    let f : L →ₐ[K] Ω := IsAlgClosed.lift
    let L1 : IntermediateField K Ω := f.fieldRange
    have hL1_fin : FiniteDimensional K L1 := LinearEquiv.finiteDimensional
      (AlgEquiv.ofInjectiveField f).toLinearEquiv
    have hL1_eq : Module.finrank K L = Module.finrank K L1 :=
      (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq
    let M : IntermediateField K Ω := IntermediateField.normalClosure K L1 Ω
    have : FiniteDimensional K M := IntermediateField.normalClosure.is_finiteDimensional K L1 Ω
    have : IsGalois K M := IsGalois.normalClosure K L1 Ω
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨H⟩ := (Sylow.nonempty : Nonempty (Sylow q Gal(M / K)))
    let L' : IntermediateField K M := IntermediateField.fixedField H.toSubgroup
    have hL'_fin : FiniteDimensional K L' := inferInstance
    have hL'_ndvd : ¬ q ∣ Module.finrank K L' := by
      have hmul : Module.finrank K L' * Module.finrank L' M = Module.finrank K M :=
        Module.finrank_mul_finrank K L' M
      rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank K M] at hmul
      have hidx : Module.finrank K L' = H.toSubgroup.index := by
        have hcard := H.toSubgroup.card_mul_index
        rw [mul_comm] at hcard
        have hpos : 0 < Nat.card H.toSubgroup := Nat.card_pos
        exact mul_right_cancel₀ hpos.ne' (hmul.trans hcard.symm)
      rw [hidx]
      exact H.not_dvd_index
    let L'_Ω : IntermediateField K0 Ω := (L'.map (M.val)).restrictScalars K0
    have hKL'_Ω : K ≤ L'_Ω := by
      intro x hx
      have hmem : algebraMap K M ⟨x, hx⟩ ∈ L' := Subalgebra.algebraMap_mem L'.toSubalgebra ⟨x, hx⟩
      exact ⟨algebraMap K M ⟨x, hx⟩, hmem, rfl⟩
    have hL'_Ω_in_S : L'_Ω ∈ S := by
      intro E hEL hEfin
      obtain ⟨α_sub, hα_prim⟩ := Field.exists_primitive_element K L'
      let α : Ω := (M.val) α_sub.1
      have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
      let pb := IntermediateField.adjoin.powerBasis hα_int
      have hL'_map_eq : L'.map M.val = K⟮α⟯ := by
        have h1 : (⊤ : IntermediateField K L').map ((M.val).comp L'.val) = L'.map M.val := by
          ext y
          simp [IntermediateField.mem_map]
        rw [← hα_prim, IntermediateField.adjoin_map, Set.image_singleton] at h1
        exact h1.symm
      have hKa_ndvd : ¬ q ∣ Module.finrank K K⟮α⟯ := by
        have heq : (L' ≃ₐ[K] L'.map M.val) := IntermediateField.equivMap (H := L') M.val
        rw [← hL'_map_eq, ← heq.toLinearEquiv.finrank_eq]
        exact hL'_ndvd
      let g : Polynomial K := minpoly K α
      have hg_deg : g.natDegree = Module.finrank K K⟮α⟯ :=
        (IntermediateField.adjoin.finrank hα_int).symm
      let b := Module.finBasis K0 E
      let coeffFin (i : Fin (Module.finrank K0 E)) (j : Fin pb.dim) : K :=
        pb.basis.repr ⟨(b i : Ω), hL'_map_eq ▸ hEL (b i).2⟩ j
      let s1 : Finset Ω := (Finset.range (g.natDegree + 1)).image (fun k => (g.coeff k : Ω))
      let s2 : Finset Ω := Finset.univ.image (fun p : Fin (Module.finrank K0 E) × Fin pb.dim =>
        (coeffFin p.1 p.2 : Ω))
      let E1 : IntermediateField K0 Ω := IntermediateField.adjoin K0 (s1 ∪ s2 : Set Ω)
      have hE1_le_K : E1 ≤ K := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image] at hy
        rcases hy with ⟨k, _, rfl⟩ | ⟨⟨i, j⟩, _, rfl⟩ <;> exact Subtype.prop _
      have hE1_fin : FiniteDimensional K0 E1 := by
        apply IntermediateField.finiteDimensional_adjoin
        intro y _
        exact Algebra.IsIntegral.isIntegral y
      have hE1_ndvd : ¬ q ∣ Module.finrank K0 E1 := hKS E1 hE1_le_K hE1_fin
      let g1 : Polynomial E1 := ∑ k ∈ Finset.range (g.natDegree + 1),
        Polynomial.C ⟨(g.coeff k : Ω), IntermediateField.subset_adjoin K0 _ (by simp [s1])⟩ *
          Polynomial.X ^ k
      let ι : E1 →+* K := Subfield.inclusion hE1_le_K
      have hg1_map : g1.map ι = g := by
        ext k
        simp only [g1, Polynomial.coeff_map, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_range]
        split_ifs with hk
        · rfl
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have hg1_monic : g1.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff]
        have hdeg1 : g1.natDegree = g.natDegree := by
          have hle : g1.natDegree ≤ g.natDegree := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
            calc (Polynomial.C _ * Polynomial.X ^ k).natDegree
                ≤ (Polynomial.C (⟨(g.coeff k : Ω), _⟩ : E1)).natDegree + (Polynomial.X ^ k).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + k := by simp [Polynomial.natDegree_X_pow_le]
              _ ≤ g.natDegree := by simp only [Finset.mem_range] at hk; omega
          have hge : g.natDegree ≤ g1.natDegree := by
            rw [← hg1_map]
            exact Polynomial.natDegree_map_le
          omega
        rw [hdeg1]
        apply Subtype.ext
        change ((g1.coeff g.natDegree : E1) : Ω) = 1
        have hcoeff : g1.coeff g.natDegree = ⟨(g.coeff g.natDegree : Ω), _⟩ := by
          simp [g1, Polynomial.coeff_X_pow]
        rw [hcoeff]
        have hmon : g.leadingCoeff = 1 := minpoly.monic hα_int
        rw [Polynomial.leadingCoeff] at hmon
        exact congrArg (algebraMap K Ω) hmon
      have hg1_irr : Irreducible g1 := by
        apply hg1_monic.irreducible_of_irreducible_map ι
        rw [hg1_map]
        exact minpoly.irreducible hα_int
      have hg1_aeval : Polynomial.aeval α g1 = 0 := by
        have h1 : g1.map (algebraMap E1 Ω) = g.map (algebraMap K Ω) := by
          rw [← hg1_map, Polynomial.map_map]
          rfl
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, h1, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact minpoly.aeval K α
      have hmin_eq : minpoly E1 α = g1 :=
        minpoly.eq_of_irreducible_of_monic hg1_irr hg1_aeval hg1_monic
      have hα_int1 : IsIntegral E1 α := Algebra.IsIntegral.isIntegral α
      have hE1a_fin : Module.finrank E1 E1⟮α⟯ = Module.finrank K K⟮α⟯ := by
        rw [IntermediateField.adjoin.finrank hα_int1, hmin_eq, ← hg_deg, ← hg1_map]
        exact (Polynomial.natDegree_map_eq_of_injective (RingHom.injective ι) g1).symm
      let E2 : IntermediateField K0 Ω := (E1⟮α⟯).restrictScalars K0
      have hE_le_E2 : E ≤ E2 := by
        intro x hx
        have hx_sum : (⟨x, hx⟩ : E) = ∑ i, b.repr ⟨x, hx⟩ i • b i :=
          (b.sum_repr ⟨x, hx⟩).symm
        have hx_val : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : Ω) := by
          simpa using congrArg Subtype.val hx_sum
        rw [hx_val]
        refine sum_mem fun i _ => ?_
        refine smul_mem E2 _ ?_
        have hbi_mem : (b i : Ω) ∈ K⟮α⟯ := hL'_map_eq ▸ hEL (b i).2
        have hbi_eq : (⟨(b i : Ω), hbi_mem⟩ : K⟮α⟯) =
            ∑ j, coeffFin i j • pb.basis j := (pb.basis.sum_repr _).symm
        have hbi_val : (b i : Ω) = ∑ j, (coeffFin i j : Ω) * α ^ (j : ℕ) := by
          have hcongr := congrArg Subtype.val hbi_eq
          simp only [AddSubmonoidClass.coe_finset_sum, IntermediateField.coe_smul,
            Algebra.smul_def, PowerBasis.basis_eq_pow] at hcongr
          simpa [pb, IntermediateField.adjoin.powerBasis_gen] using hcongr
        rw [hbi_val]
        refine sum_mem fun j _ => mul_mem ?_ (pow_mem ?_ _)
        · exact IntermediateField.le_adjoin_simple _ _ <|
            IntermediateField.subset_adjoin K0 _ (by simp [s2])
        · exact IntermediateField.subset_adjoin E1 _ (Set.mem_singleton α)
      have : FiniteDimensional E1 E1⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int1
      have : FiniteDimensional K0 E2 := Module.Finite.trans E1 E1⟮α⟯
      have hdvd : Module.finrank K0 E ∣ Module.finrank K0 E2 :=
        IntermediateField.finrank_dvd_of_le_right hE_le_E2
      have hmul2 : Module.finrank K0 E2 = Module.finrank K0 E1 * Module.finrank E1 E1⟮α⟯ :=
        (Module.finrank_mul_finrank K0 E1 E1⟮α⟯).symm
      rw [hmul2, hE1a_fin] at hdvd
      exact fun hqE => hq.not_dvd_mul hE1_ndvd hKa_ndvd (hqE.trans hdvd)
    have hL'_le_K : L'_Ω ≤ K := hKmax hL'_Ω_in_S hKL'_Ω
    have hL'_eq_bot : L' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [IntermediateField.mem_bot]
      have hxK : (x : Ω) ∈ K := hL'_le_K ⟨x, hx, rfl⟩
      exact ⟨⟨(x : Ω), hxK⟩, Subtype.ext rfl⟩
    have hL'_fin1 : Module.finrank K L' = 1 := by
      rw [hL'_eq_bot, IntermediateField.finrank_bot]
    have hM_card : Module.finrank K M = Nat.card H.toSubgroup := by
      have hmul := Module.finrank_mul_finrank K L' M
      rw [hL'_fin1, one_mul, IntermediateField.finrank_fixedField_eq_card] at hmul
      exact hmul.symm
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp H.2
    have hL1_dvd : Module.finrank K L1 ∣ q ^ k := by
      rw [← hk, ← hM_card]
      exact IntermediateField.finrank_dvd_of_le_right (IntermediateField.le_normalClosure L1)
    rw [hL1_eq]
    intro hpL1
    have hpk : p ∣ q ^ k := hpL1.trans hL1_dvd
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpk
    exact hpq ((hq.dvd_iff_eq hp.ne_one).mp hpq')
  refine ⟨K, inferInstance, hdeg, ?_⟩
  let F0 : IntermediateField K0 Ω := (IsScalarTower.toAlgHom K0 F Ω).fieldRange
  let eF : F ≃ₐ[K0] F0 := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K0 F Ω)
  have : FiniteDimensional K0 F0 := LinearEquiv.finiteDimensional eF.toLinearEquiv
  have : IsGalois K0 F0 := IsGalois.of_algEquiv eF
  have hF0_card : Module.finrank K0 F0 = q ^ 3 := by
    rw [← eF.toLinearEquiv.finrank_eq, hFcard]
  have hinf : K ⊓ F0 = ⊥ := by
    have : FiniteDimensional K0 ↥(K ⊓ F0) := by
      let j : ↥(K ⊓ F0) →ₗ[K0] F0 := (IntermediateField.inclusion inf_le_right).toLinearMap
      exact FiniteDimensional.of_injective j (IntermediateField.inclusion inf_le_right).injective
    have hndvd : ¬ q ∣ Module.finrank K0 ↥(K ⊓ F0) := hKS (K ⊓ F0) inf_le_left inferInstance
    have hdvd : Module.finrank K0 ↥(K ⊓ F0) ∣ q ^ 3 := by
      rw [← hF0_card]
      exact IntermediateField.finrank_dvd_of_le_right inf_le_right
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    have hk0 : k = 0 := by
      by_contra hkne
      exact hndvd (hk ▸ dvd_pow_self q hkne)
    rw [hk0, pow_zero] at hk
    exact IntermediateField.finrank_eq_one_iff.mp hk
  let L0 : IntermediateField K Ω := IntermediateField.adjoin K (F0 : Set Ω)
  have hF0_le_L0 : (F0 : Set Ω) ⊆ L0 := IntermediateField.subset_adjoin K (F0 : Set Ω)
  have : FiniteDimensional K L0 := by
    have htop : (⊤ : IntermediateField K0 F0).FG := IntermediateField.fg_top
    rw [IntermediateField.fg_def] at htop
    rcases htop with ⟨t, ht, hteq⟩
    have hL0_eq : IntermediateField.adjoin K (Subtype.val '' t) = L0 := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨x, _, rfl⟩
        exact hF0_le_L0 x.2
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        have hmem : (⟨x, hx⟩ : F0) ∈ IntermediateField.adjoin K0 t := hteq.symm ▸ trivial
        have hle : IntermediateField.adjoin K0 t ≤
            ((IntermediateField.adjoin K (Subtype.val '' t)).restrictScalars K0).comap F0.val := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          exact IntermediateField.subset_adjoin K _ ⟨y, hy, rfl⟩
        exact hle hmem
    rw [← hL0_eq]
    apply IntermediateField.finiteDimensional_adjoin
    intro y _
    exact Algebra.IsIntegral.isIntegral y
  have h_nc : IntermediateField.normalClosure K L0 Ω = L0 := by
    apply le_antisymm _ (IntermediateField.le_normalClosure L0)
    rw [IntermediateField.normalClosure_le_iff]
    intro f y hy
    rcases hy with ⟨z, rfl⟩
    let g : F0 →ₐ[K0] Ω :=
      (f.restrictScalars K0).comp
        { toFun := fun x => ⟨x.1, hF0_le_L0 x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
    have hsub : L0 ≤ ((IntermediateField.adjoin K (F0 : Set Ω)).comap f).map L0.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      refine ⟨⟨x, hF0_le_L0 hx⟩, ?_, rfl⟩
      change f ⟨x, hF0_le_L0 hx⟩ ∈ L0
      have hgr : g.fieldRange = F0 := AlgHom.fieldRange_of_normal g
      have hfx : f ⟨x, hF0_le_L0 hx⟩ ∈ g.fieldRange := ⟨⟨x, hx⟩, rfl⟩
      rw [hgr] at hfx
      exact hF0_le_L0 hfx
    rcases hsub z.2 with ⟨w, hw, hweq⟩
    have hzw : z = w := Subtype.ext hweq.symm
    rw [← hzw]
    exact hw
  have : IsGalois K L0 :=
    IsGalois.of_algEquiv (IntermediateField.equivOfEq h_nc)
  let iotaF0 : F0 →ₐ[K0] L0 :=
    { toFun := fun x => ⟨x.1, hF0_le_L0 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hσF0 : ∀ (σ : L0 ≃ₐ[K] L0) (x : F0), (σ (iotaF0 x) : Ω) ∈ F0 := by
    intro σ x
    let g : F0 →ₐ[K0] Ω := (L0.val.restrictScalars K0).comp ((σ.toAlgHom.restrictScalars K0).comp iotaF0)
    have hgr : g.fieldRange = F0 := AlgHom.fieldRange_of_normal g
    rw [← hgr]
    exact ⟨x, rfl⟩
  let res : (L0 ≃ₐ[K] L0) →* (F0 ≃ₐ[K0] F0) :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨(σ (iotaF0 x) : Ω), hσF0 σ x⟩
          invFun := fun x => ⟨(σ.symm (iotaF0 x) : Ω), hσF0 σ.symm x⟩
          left_inv := fun x => Subtype.ext (by simp [iotaF0])
          right_inv := fun x => Subtype.ext (by simp [iotaF0])
          map_mul' := fun x y => Subtype.ext (by simp [iotaF0])
          map_add' := fun x y => Subtype.ext (by simp [iotaF0])
          commutes' := fun r => Subtype.ext (by
            change (σ (algebraMap K0 L0 r) : Ω) = algebraMap K0 Ω r
            have hr : algebraMap K0 L0 r = algebraMap K L0 (algebraMap K0 K r) := rfl
            rw [hr, σ.commutes]
            rfl) }
      map_one' := by ext x; rfl
      map_mul' := fun σ τ => by ext x; rfl }
  have hres_surj : Function.Surjective res := by
    rw [← MonoidHom.range_eq_top]
    let H := res.range
    let E := IntermediateField.fixedField H
    have hE_bot : E = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [IntermediateField.mem_bot]
      have hx_L0 : iotaF0 x ∈ IntermediateField.fixedField (⊤ : Subgroup (L0 ≃ₐ[K] L0)) := by
        rw [IntermediateField.mem_fixedField_iff]
        intro σ _
        have hτ : res σ ∈ H := ⟨σ, rfl⟩
        have hx' := (IntermediateField.mem_fixedField_iff H x).mp hx (res σ) hτ
        exact Subtype.ext (congrArg Subtype.val hx')
      rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hx_L0
      rcases hx_L0 with ⟨k, hk⟩
      have hk_mem : (x : Ω) ∈ K ⊓ F0 := ⟨by
        have h1 := congrArg Subtype.val hk
        simpa [iotaF0] using h1.symm, x.2⟩
      rw [hinf, IntermediateField.mem_bot] at hk_mem
      rcases hk_mem with ⟨r, hr⟩
      exact ⟨r, Subtype.ext hr⟩
    have hH : H = ⊤ := by
      rw [← IntermediateField.fixingSubgroup_fixedField H, hE_bot,
        IntermediateField.fixingSubgroup_bot]
    exact hH
  rcases hab with ⟨a, b, hab_ne⟩
  let a0 : F0 ≃ₐ[K0] F0 := eF.symm.trans (a.trans eF)
  let b0 : F0 ≃ₐ[K0] F0 := eF.symm.trans (b.trans eF)
  have ha0b0 : a0 * b0 ≠ b0 * a0 := by
    intro h
    apply hab_ne
    ext x
    have h1 := AlgEquiv.congr_fun h (eF x)
    simpa [a0, b0, AlgEquiv.mul_apply] using congrArg eF.symm h1
  obtain ⟨σ0, hσ0⟩ := hres_surj a0
  obtain ⟨τ0, hτ0⟩ := hres_surj b0
  have hστ0 : σ0 * τ0 ≠ τ0 * σ0 := by
    intro h
    apply ha0b0
    rw [← hσ0, ← hτ0, ← map_mul, ← map_mul, h]
  have : Normal K Ω := IsAlgClosure.normal K Ω
  have : Normal K L0 := IsGalois.to_normal
  obtain ⟨σ1, hσ1⟩ := AlgEquiv.restrictNormalHom_surjective L0 σ0
  obtain ⟨τ1, hτ1⟩ := AlgEquiv.restrictNormalHom_surjective L0 τ0
  have hστ1 : σ1 * τ1 ≠ τ1 * σ1 := by
    intro h
    apply hστ0
    rw [← hσ1, ← hτ1, ← map_mul, ← map_mul, h]
  let eAlg : Ω ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equivOfAlgebraic K F Ω (AlgebraicClosure K)
  refine ⟨eAlg.symm.trans (σ1.trans eAlg), eAlg.symm.trans (τ1.trans eAlg), ?_⟩
  intro h
  apply hστ1
  ext x
  have h1 := AlgEquiv.congr_fun h (eAlg x)
  simpa [AlgEquiv.mul_apply] using congrArg eAlg.symm h1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_224812.main := by
  intro p hp
  let q : ℕ := if p = 2 then 3 else 2
  have hq : q.Prime := by
    dsimp [q]
    split_ifs <;> decide
  have hpq : p ≠ q := by
    dsimp [q]
    split_ifs with h
    · omega
    · exact h
  obtain ⟨K0, F, _, _, _, _, _, _, hFcard, hab⟩ := OMA_Helpers.exists_base q hq
  exact OMA_Helpers.exists_field_from_base p q hp hq hpq K0 F hFcard hab
