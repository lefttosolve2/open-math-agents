import OMAStatements.S_mo_398554

/-! Counterexample: `Spec ℂ → Spec ℝ` with the action of `Gal(ℂ/ℝ)` by complex conjugation. -/

namespace OMA.X_mo_398554
open CategoryTheory Limits AlgebraicGeometry

abbrev Rr : CommRingCat := CommRingCat.of ℝ
abbrev Cc : CommRingCat := CommRingCat.of ℂ
abbrev G : Type := ℂ ≃ₐ[ℝ] ℂ

noncomputable abbrev pr : Spec Cc ⟶ Spec Rr := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
noncomputable def act (g : G) : Spec Cc ⟶ Spec Cc := Spec.map (CommRingCat.ofHom (g : ℂ →+* ℂ))

instance etaleRC : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

theorem act_one : act 1 = 𝟙 _ := by
  simp [act]; rfl

theorem act_mul (g h : G) : act (g * h) = act g ≫ act h := by
  simp only [act, ← Spec.map_comp]
  congr 1

theorem act_comp (g : G) : act g ≫ pr = pr := by
  simp only [act, pr, ← Spec.map_comp]
  congr 1
  ext x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
  exact g.commutes x

theorem flat_pr : Flat pr := by
  rw [pr, Flat.SpecMap_iff]
  simp [RingHom.flat_algebraMap_iff]
  infer_instance

theorem surj_pr : Surjective pr := by
  constructor
  intro x
  exact ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩

theorem etale_pr : Etale pr := by
  rw [pr, HasRingHomProperty.Spec_iff (P := @Etale)]
  simp [RingHom.etale_algebraMap]
  infer_instance

open TensorProduct

noncomputable def psiG (g : G) : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (g : ℂ →ₐ[ℝ] ℂ) (fun _ _ => Commute.all _ _)

noncomputable def psi : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] (G → ℂ) := AlgHom.pi psiG

theorem psi_tmul (a b : ℂ) (g : G) : psi (a ⊗ₜ b) g = a * g b := by
  simp [psi, psiG]

theorem G_cases (g : G) : g = 1 ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj (g : ℂ →ₐ[ℝ] ℂ) with h | h
  · left; ext x; exact congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f x) h
  · right; ext x; exact congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f x) h

theorem conj_ne : (Complex.conjAe : G) ≠ 1 := by
  intro h
  have := congrArg (fun f : G => f Complex.I) h
  simp [Complex.ext_iff] at this
  norm_num at this

theorem psi_surj : Function.Surjective psi := by
  intro v
  refine ⟨((v 1 + v Complex.conjAe) / 2) ⊗ₜ (1 : ℂ) +
    (Complex.I * (v Complex.conjAe - v 1) / 2) ⊗ₜ Complex.I, ?_⟩
  funext g
  rcases G_cases g with rfl | rfl
  · rw [map_add, Pi.add_apply, psi_tmul, psi_tmul]
    simp only [AlgEquiv.one_apply, mul_one]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [map_add, Pi.add_apply, psi_tmul, psi_tmul]
    simp only [Complex.conjAe_coe, map_one, mul_one, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring

theorem card_G : Nat.card G = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, Complex.conjAe, conj_ne.symm, ?_⟩
  ext g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact G_cases g

theorem psi_bij : Function.Bijective psi := by
  refine ⟨?_, psi_surj⟩
  have : Fintype G := Fintype.ofFinite G
  have h : Module.finrank ℝ (ℂ ⊗[ℝ] ℂ) = Module.finrank ℝ (G → ℂ) := by
    rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, ← Nat.card_eq_fintype_card, card_G]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := psi.toLinearMap)).mpr
    psi_surj

theorem lift_eq (g : G) : pullback.lift (𝟙 _) (act g) (by rw [Category.id_comp, act_comp g]) ≫
    (pullbackSpecIso ℝ ℂ ℂ).hom = Spec.map (CommRingCat.ofHom (psiG g : ℂ ⊗[ℝ] ℂ →+* ℂ)) := by
  rw [← Iso.eq_comp_inv]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp [psiG]
  · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, act]
    congr 1
    ext x
    simp [psiG]

noncomputable def Phi : (∐ fun _ : G => Spec Cc) ⟶ pullback pr pr :=
  Sigma.desc fun g => pullback.lift (𝟙 _) (act g) (by rw [Category.id_comp, act_comp g])

theorem Phi_eq : Phi ≫ (pullbackSpecIso ℝ ℂ ℂ).hom =
    sigmaSpec (fun _ : G => Cc) ≫ Spec.map (CommRingCat.ofHom (psi : ℂ ⊗[ℝ] ℂ →+* (G → ℂ))) := by
  apply Sigma.hom_ext
  intro g
  rw [Phi, Sigma.ι_desc_assoc, lift_eq, ι_sigmaSpec_assoc, ← Spec.map_comp]
  congr 1

instance : IsIso (CommRingCat.ofHom (psi : ℂ ⊗[ℝ] ℂ →+* (G → ℂ))) := by
  exact (RingEquiv.ofBijective (psi : ℂ ⊗[ℝ] ℂ →+* (G → ℂ)) psi_bij).toCommRingCatIso.isIso_hom

instance : IsIso Phi := by
  have h : Phi = (sigmaSpec (fun _ : G => Cc) ≫
      Spec.map (CommRingCat.ofHom (psi : ℂ ⊗[ℝ] ℂ →+* (G → ℂ)))) ≫ (pullbackSpecIso ℝ ℂ ℂ).inv := by
    rw [← Phi_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

noncomputable def Phi' : (∐ fun _ : G => Spec Cc) ⟶ pullback pr pr :=
  Phi ≫ (pullbackSymmetry pr pr).hom

instance : IsIso Phi' := by
  rw [Phi']
  infer_instance

theorem Phi'_snd : Phi' ≫ pullback.snd pr pr = Sigma.desc (fun _ : G => 𝟙 (Spec Cc)) := by
  apply Sigma.hom_ext
  intro g
  simp only [Phi', Phi, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.assoc,
    pullbackSymmetry_hom_comp_snd]
  exact pullback.lift_fst _ _ _

theorem Phi'_equiv (g : G) :
    Phi' ≫ pullback.map pr pr pr pr (act g) (𝟙 _) (𝟙 _)
        (by rw [act_comp g, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]) =
      Sigma.desc (fun h : G => Sigma.ι (fun _ : G => Spec Cc) (h * g)) ≫ Phi' := by
  apply Sigma.hom_ext
  intro h
  apply pullback.hom_ext
  · simp only [Phi', Phi, Sigma.ι_desc_assoc, Category.assoc, pullback.map,
      pullback.lift_fst, act_mul]
    erw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_fst]
    rw [pullback.lift_snd_assoc, pullback.lift_snd]
  · simp only [Phi', Phi, Sigma.ι_desc_assoc, Category.assoc, pullback.map,
      pullback.lift_snd, Category.comp_id]
    erw [pullbackSymmetry_hom_comp_snd]
    rw [pullback.lift_fst, pullback.lift_fst]

theorem triv : OMA.S_mo_398554.TrivialOver pr act act_comp pr := by
  refine ⟨(asIso Phi').symm, ?_, ?_⟩
  · simp only [Iso.symm_hom, asIso_inv]
    rw [IsIso.inv_comp_eq, Phi'_snd]
  · intro g
    simp only [Iso.symm_hom, asIso_inv]
    rw [IsIso.comp_inv_eq, Category.assoc, ← Phi'_equiv g, IsIso.inv_hom_id_assoc]

noncomputable def B : OMA.S_mo_398554.PrincipalBundle G (Spec Rr) where
  P := Spec Cc
  π := pr
  flat := flat_pr
  surjective := surj_pr
  act := act
  act_one := act_one
  act_mul := act_mul
  act_comp := act_comp
  free_transitive := (inferInstance : IsIso Phi)
  etale_locally_trivial := ⟨Unit, fun _ => Spec Cc, fun _ => pr, fun _ => etale_pr,
    fun x => ⟨(), surj_pr.surj x⟩, fun _ => triv⟩

theorem not_zar : ¬ OMA.S_mo_398554.ZariskiLocallyTrivial B := by
  rintro ⟨ι, U, u, hu, hcov, htr⟩
  obtain ⟨x⟩ : Nonempty (Spec Rr) := inferInstanceAs (Nonempty (PrimeSpectrum ℝ))
  obtain ⟨i, y, -⟩ := hcov x
  obtain ⟨e, -, -⟩ := htr i
  have hinj : Function.Injective (pullback.fst B.π (u i)) :=
    (pullback.fst B.π (u i)).isOpenEmbedding.injective
  have hsub : Subsingleton (Spec Cc) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have h1 : e.inv (Sigma.ι (fun _ : G => U i) (1 : G) y) ≠
      e.inv (Sigma.ι (fun _ : G => U i) Complex.conjAe y) := by
    intro h
    have h2 := congrArg e.hom h
    simp only [← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
    rw [sigmaι_eq_iff] at h2
    exact conj_ne (Sigma.mk.inj_iff.mp h2).1.symm
  exact h1 (hinj (Subsingleton.elim (α := Spec Cc) _ _))

end OMA.X_mo_398554

open AlgebraicGeometry OMA.X_mo_398554 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398554.main) := by
  intro h
  exact not_zar (h G (Spec Rr) B)
