import OMAStatements.S_mo_96688

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace TorLocus

private theorem liftMap {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Free R V] (J : Ideal R)
    (f : ((R ⧸ J) ⊗[R] V) →ₗ[R ⧸ J] ((R ⧸ J) ⊗[R] W)) :
    ∃ g : V →ₗ[R] W, g.baseChange (R ⧸ J) = f := by
  let b := Module.Free.chooseBasis R V
  have hs : ∀ z : (R ⧸ J) ⊗[R] W, ∃ w : W, (1 : R ⧸ J) ⊗ₜ[R] w = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a w =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨r • w, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨w₁, rfl⟩ := h₁
      obtain ⟨w₂, rfl⟩ := h₂
      exact ⟨w₁ + w₂, by rw [TensorProduct.tmul_add]⟩
  choose v hv using fun i => hs (f ((b.baseChange (R ⧸ J)) i))
  refine ⟨b.constr R v, (b.baseChange (R ⧸ J)).ext fun i => ?_⟩
  conv_lhs => rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
    Module.Basis.constr_basis]
  exact hv i

private theorem contraction {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {d : U →ₗ[K] V} {g : V →ₗ[K] W}
    (h : Function.Exact d g) :
    ∃ (a : V →ₗ[K] U) (b : W →ₗ[K] V), d.comp a + b.comp g = LinearMap.id := by
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨t, ht⟩ := g.range.subtype.exists_leftInverse_of_injective (by simp)
  let b := s.comp t
  have hb (v : V) : g (b (g v)) = g v := by
    have ht' : t (g v) = g.rangeRestrict v := LinearMap.congr_fun ht (g.rangeRestrict v)
    have hs' := LinearMap.congr_fun hs (t (g v))
    exact (congrArg Subtype.val hs').trans (congrArg Subtype.val ht')
  let e := d.codRestrict g.ker fun u => (h (d u)).2 ⟨u, rfl⟩
  have he : Function.Surjective e := by
    intro v
    obtain ⟨u, hu⟩ := (h v.val).1 v.property
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨r, hr⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  let p := (LinearMap.id - b.comp g).codRestrict g.ker (fun v => by
    change g (v - b (g v)) = 0
    rw [map_sub, hb, sub_self])
  refine ⟨r.comp p, b, ?_⟩
  ext v
  have hv : d (r (p v)) = v - b (g v) :=
    congrArg Subtype.val (LinearMap.congr_fun hr (p v))
  change d (r (p v)) + b (g v) = v
  rw [hv, sub_add_cancel]

private theorem exactOfDet {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup W] [Module K W]
    {d : U →ₗ[K] V} {g : V →ₗ[K] W} (hz : g.comp d = 0)
    (a : V →ₗ[K] U) (b : W →ₗ[K] V)
    (h : LinearMap.det (d.comp a + b.comp g) ≠ 0) : Function.Exact d g := by
  let T := d.comp a + b.comp g
  have hi : Function.Injective T := LinearMap.ker_eq_bot.mp
    (not_ne_iff.mp (LinearMap.det_eq_zero_iff_ker_ne_bot.not.mp h))
  have hd (u : U) : g (d u) = 0 := LinearMap.congr_fun hz u
  let S := (T.comp g.ker.subtype).codRestrict g.ker (fun v => by
    change g (d (a v.val) + b (g v.val)) = 0
    rw [show g v.val = 0 from v.property, map_zero, add_zero, hd])
  have hs : Function.Surjective S := LinearMap.surjective_of_injective fun x y hxy =>
    Subtype.ext (hi (congrArg Subtype.val hxy))
  intro v
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := hs ⟨v, hv⟩
    refine ⟨a w.val, ?_⟩
    have hw' : d (a w.val) + b (g w.val) = v := congrArg Subtype.val hw
    rwa [show g w.val = 0 from w.property, map_zero, add_zero] at hw'
  · rintro ⟨u, rfl⟩
    exact hd u

private theorem exact_iff_exists_det {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Module.Free R V] [AddCommGroup W] [Module R W]
    [Module.Free R W] {d : U →ₗ[R] V} {g : V →ₗ[R] W}
    (hz : g.comp d = 0) (J : Ideal R) [J.IsMaximal] :
    Function.Exact (d.baseChange (R ⧸ J)) (g.baseChange (R ⧸ J)) ↔
      ∃ (a : V →ₗ[R] U) (b : W →ₗ[R] V), LinearMap.det (d.comp a + b.comp g) ∉ J := by
  let : Field (R ⧸ J) := Ideal.Quotient.field J
  have hbase (a : V →ₗ[R] U) (b : W →ₗ[R] V) :
      Ideal.Quotient.mk J (LinearMap.det (d.comp a + b.comp g)) =
        LinearMap.det ((d.baseChange (R ⧸ J)).comp (a.baseChange (R ⧸ J)) +
          (b.baseChange (R ⧸ J)).comp (g.baseChange (R ⧸ J))) := by
    rw [← Ideal.Quotient.algebraMap_eq, ← LinearMap.det_baseChange]
    simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp]
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := contraction h
    obtain ⟨a', ha⟩ := liftMap J a
    obtain ⟨b', hb⟩ := liftMap J b
    refine ⟨a', b', ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, hbase, ha, hb, hab, LinearMap.det_id]
    exact one_ne_zero
  · rintro ⟨a, b, hab⟩
    apply exactOfDet (a := a.baseChange (R ⧸ J)) (b := b.baseChange (R ⧸ J))
    · rw [← LinearMap.baseChange_comp, hz, LinearMap.baseChange_zero]
    · rw [← hbase]
      exact Ideal.Quotient.eq_zero_iff_mem.not.mpr hab

private noncomputable def continueResolution {C : Type*} [Category C] [Abelian C]
    [EnoughProjectives C] {X Y : C} (f : X ⟶ Y) :
    Σ' (Z : C) (d : Z ⟶ X), d ≫ f = 0 :=
  ⟨Projective.syzygies f, Projective.d f, by
    change (Projective.π (kernel f) ≫ kernel.ι f) ≫ f = 0
    rw [Category.assoc, kernel.condition, comp_zero]⟩

private noncomputable def ofPresentation {C : Type*} [Category C] [Abelian C]
    [EnoughProjectives C] {P₀ P₁ M : C} [Projective P₀] [Projective P₁]
    (f : P₀ ⟶ M) [Epi f] (g : P₁ ⟶ P₀) (h : g ≫ f = 0)
    (hex : (ShortComplex.mk g f h).Exact) :
    ProjectiveResolution M := by
  let L := ChainComplex.mk' P₀ P₁ g (fun f => continueResolution f)
  have hg : L.d 1 0 = g := ChainComplex.mk'_d_1_0 _ _ _ _
  have hf : L.d 1 0 ≫ f = 0 := (congrArg (fun z : P₁ ⟶ P₀ => z ≫ f) hg).trans h
  let π := (ChainComplex.toSingle₀Equiv L M).symm ⟨f, hf⟩
  have hπ : π.f 0 = f := ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := L) (X := M) f hf
  refine { complex := L, π := π, projective := ?_, quasiIso := ?_ }
  · intro n
    cases n with
    | zero => change Projective P₀; infer_instance
    | succ n =>
      cases n with
      | zero => change Projective P₁; infer_instance
      | succ n =>
        let e : L.X (n + 2) ≅ Projective.syzygies (L.d (n + 1) n) :=
          ChainComplex.mk'XIso P₀ P₁ g (fun f => continueResolution f) n
        exact Projective.of_iso e.symm inferInstance
  · constructor
    intro n
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).mp ⟨hex, inferInstance⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · change 𝟙 P₁ ≫ (L.d 1 0 : P₁ ⟶ P₀) = g ≫ 𝟙 P₀
          exact (Category.id_comp _).trans (hg.trans (Category.comp_id _).symm)
        · change 𝟙 P₀ ≫ (π.f 0 : P₀ ⟶ M) = f ≫ 𝟙 M
          exact (Category.id_comp _).trans (hπ.trans (Category.comp_id _).symm)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [L.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)]
        let e : L.X (n + 2) ≅ Projective.syzygies (L.d (n + 1) n) :=
          ChainComplex.mk'XIso P₀ P₁ g (fun f => continueResolution f) n
        refine ShortComplex.exact_of_iso
          (S₁ := ShortComplex.mk (Projective.d (L.d (n + 1) n)) (L.d (n + 1) n)
            (continueResolution (L.d (n + 1) n)).2.2)
          ?_ (exact_d_f _)
        refine ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) ?_ ?_
        · have hd := ChainComplex.mk'_d P₀ P₁ g (fun f => continueResolution f) n
          change L.d (n + 2) (n + 1) = e.hom ≫ Projective.d (L.d (n + 1) n) at hd
          change e.inv ≫ L.d (n + 2) (n + 1) = Projective.d (L.d (n + 1) n) ≫ 𝟙 _
          rw [hd, Iso.inv_hom_id_assoc, Category.comp_id]
        · simp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
      · exact ChainComplex.exactAt_succ_single_obj _ _

private theorem locusOfResolution {R : Type} [CommRing R] {M : ModuleCat R}
    (P : ProjectiveResolution M) [Module.Finite R (P.complex.X 1)]
    [Module.Free R (P.complex.X 1)] [Module.Free R (P.complex.X 0)] :
    ∃ I : Ideal R, ∀ x : MaximalSpectrum R,
      (¬ IsZero (((Tor (ModuleCat R) 1).obj
        (ModuleCat.of R (R ⧸ x.asIdeal))).obj M)) ↔ I ≤ x.asIdeal := by
  let d := (P.complex.d 2 1).hom
  let g := (P.complex.d 1 0).hom
  have hz : g.comp d = 0 := by
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero] using
      congrArg ModuleCat.Hom.hom (P.complex.d_comp_d 2 1 0)
  let S : Set R := {r | ∃ (a : (P.complex.X 1) →ₗ[R] (P.complex.X 2))
    (b : (P.complex.X 0) →ₗ[R] (P.complex.X 1)), r = LinearMap.det (d.comp a + b.comp g)}
  refine ⟨Ideal.span S, fun x => ?_⟩
  let F := (MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R (R ⧸ x.asIdeal))
  let L := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let e := P.isoLeftDerivedObj F 1
  have hzero : IsZero (((Tor (ModuleCat R) 1).obj
      (ModuleCat.of R (R ⧸ x.asIdeal))).obj M) ↔ IsZero (L.homology 1) :=
    ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩
  have hex : IsZero (L.homology 1) ↔
      Function.Exact (d.baseChange (R ⧸ x.asIdeal)) (g.baseChange (R ⧸ x.asIdeal)) := by
    rw [← L.exactAt_iff_isZero_homology, L.exactAt_iff' 2 1 0 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff_ker_sub_range]
    let d' := d.baseChange (R ⧸ x.asIdeal)
    let g' := g.baseChange (R ⧸ x.asIdeal)
    have hz' : g'.comp d' = 0 := by
      change (g.baseChange _).comp (d.baseChange _) = 0
      rw [← LinearMap.baseChange_comp, hz, LinearMap.baseChange_zero]
    constructor
    · intro h
      exact LinearMap.exact_of_comp_eq_zero_of_ker_le_range hz' h
    · intro h
      exact (LinearMap.exact_iff.mp h).le
  rw [hzero, hex, exact_iff_exists_det hz, Ideal.span_le]
  push Not
  constructor
  · intro h r hr
    obtain ⟨a, b, rfl⟩ := hr
    exact h a b
  · intro h a b
    exact h ⟨a, b, rfl⟩

end TorLocus

theorem OMA.solution : type_of% @OMA.S_mo_96688.main := by
  intro k _ _ _ R _ _ _ M _ _ _
  obtain ⟨n, m, f, g, hf, hex⟩ := Module.FinitePresentation.exists_fin' R M
  let f' := ModuleCat.ofHom f
  let g' := ModuleCat.ofHom g
  let : Epi f' := (ModuleCat.epi_iff_surjective f').2 hf
  let : Projective (ModuleCat.of R (Fin n → R)) := ModuleCat.projective_of_free (Pi.basisFun R (Fin n))
  let : Projective (ModuleCat.of R (Fin m → R)) := ModuleCat.projective_of_free (Pi.basisFun R (Fin m))
  have hz : g' ≫ f' = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact (hex (g v)).2 ⟨v, rfl⟩
  have h : (ShortComplex.mk g' f' hz).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun v hv => (hex v).1 hv
  let P := TorLocus.ofPresentation f' g' hz h
  let : Module.Free R (P.complex.X 0) := by change Module.Free R (Fin n → R); infer_instance
  let : Module.Free R (P.complex.X 1) := by change Module.Free R (Fin m → R); infer_instance
  let : Module.Finite R (P.complex.X 1) := by change Module.Finite R (Fin m → R); infer_instance
  exact TorLocus.locusOfResolution P
