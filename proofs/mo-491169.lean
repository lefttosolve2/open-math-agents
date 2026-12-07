import OMAStatements.S_mo_491169

namespace OMA.P_mo_491169

open AlgebraicGeometry CategoryTheory OMA.S_mo_491169

open Classical

abbrev A0 : Type := MvPolynomial (Fin 2 ⊕ ℕ) ℤ

noncomputable def x0 : A0 := MvPolynomial.X (Sum.inl 0)
noncomputable def y0 : A0 := MvPolynomial.X (Sum.inl 1)
noncomputable def z0 (n : ℕ) : A0 := MvPolynomial.X (Sum.inr n)

noncomputable def K0 : Ideal A0 := Ideal.span (Set.range fun n : ℕ => y0 ^ (n + 1) * z0 n)

abbrev R0 : Type := A0 ⧸ K0

noncomputable def rx : R0 := Ideal.Quotient.mk K0 x0
noncomputable def ry : R0 := Ideal.Quotient.mk K0 y0
noncomputable def rz (n : ℕ) : R0 := Ideal.Quotient.mk K0 (z0 n)

noncomputable def I0 : Ideal R0 := Ideal.span ({rx, ry} : Set R0)

lemma I0_fg : I0.FG := ⟨{rx, ry}, by simp [I0]⟩

noncomputable def xT : reesAlgebra I0 :=
  ⟨Polynomial.monomial 1 rx, reesAlgebra.monomial_mem.mpr (by
    rw [pow_one, I0]; exact Ideal.subset_span (by simp))⟩

noncomputable def yT : reesAlgebra I0 :=
  ⟨Polynomial.monomial 1 ry, reesAlgebra.monomial_mem.mpr (by
    rw [pow_one, I0]; exact Ideal.subset_span (by simp))⟩

lemma xT_mem : xT ∈ reesPiece I0 1 := fun m hm => by
  change (Polynomial.monomial 1 rx).coeff m = 0
  simp [Polynomial.coeff_monomial, hm.symm]

lemma yT_mem : yT ∈ reesPiece I0 1 := fun m hm => by
  change (Polynomial.monomial 1 ry).coeff m = 0
  simp [Polynomial.coeff_monomial, hm.symm]

lemma irrelevant_le_span :
    (HomogeneousIdeal.irrelevant (reesPiece I0)).toIdeal ≤ Ideal.span (Set.range ![xT, yT]) := by
  intro p hp
  have hp0 : (GradedRing.proj (reesPiece I0) 0) p = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff (reesPiece I0) p).mp hp
  have hcoeff0 : (p : Polynomial R0).coeff 0 = 0 := by
    have hdec : DirectSum.decompose (reesPiece I0) p 0 = 0 := by
      simpa using hp0
    have hsum : DirectSum.decompose (reesPiece I0) p =
        (p : Polynomial R0).support.sum (reesDecomposeTerm I0 p) := rfl
    rw [hsum] at hdec
    have hval : ((∑ n ∈ (p : Polynomial R0).support, reesDecomposeTerm I0 p n) 0 : reesAlgebra I0) =
        ⟨Polynomial.monomial 0 ((p : Polynomial R0).coeff 0),
          reesAlgebra.monomial_mem.mpr (by simp)⟩ := by
      rw [DFinsupp.finsetSum_apply]
      rw [AddSubmonoidClass.coe_finsetSum]
      have hterm0 : ∀ b : ℕ, b ≠ 0 → ((reesDecomposeTerm I0 p b) 0 : reesAlgebra I0) = 0 := by
        intro b hb
        unfold reesDecomposeTerm
        have hne : (DirectSum.of (fun k => reesPiece I0 k) b
            ⟨⟨Polynomial.monomial b ((p : Polynomial R0).coeff b),
              reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff I0 (p : Polynomial R0)).mp p.2 b)⟩,
              fun m hm => by simp [Polynomial.coeff_monomial, hm.symm]⟩) 0 = 0 := by
          simp only [DirectSum.of_apply]
          split_ifs with h
          · exact absurd h hb
          · rfl
        exact congrArg Subtype.val hne
      by_cases h0 : 0 ∈ (p : Polynomial R0).support
      · rw [Finset.sum_eq_single 0]
        · unfold reesDecomposeTerm; simp
        · intro b _ hb; exact hterm0 b hb
        · intro hnot; exact absurd h0 hnot
      · have hc0 : (p : Polynomial R0).coeff 0 = 0 := Polynomial.notMem_support_iff.mp h0
        rw [Finset.sum_eq_zero]
        · ext1; simp [hc0]
        · intro b hb
          have hne : b ≠ 0 := fun h => by subst h; exact h0 hb
          exact hterm0 b hne
    have hdec_val := congrArg Subtype.val hdec
    rw [hval] at hdec_val
    have hc := congrArg (fun (q : reesAlgebra I0) => (q : Polynomial R0).coeff 0) hdec_val
    simpa using hc
  let J := Ideal.span (Set.range ![xT, yT])
  have hxJ : xT ∈ J := Ideal.subset_span ⟨0, rfl⟩
  have hyJ : yT ∈ J := Ideal.subset_span ⟨1, rfl⟩
  have hmon1 : ∀ u (hu : u ∈ I0),
      (⟨Polynomial.monomial 1 u, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hu)⟩ :
        reesAlgebra I0) ∈ J := by
    intro u hu
    rw [I0] at hu
    refine Submodule.span_induction (p := fun u (hu' : u ∈ Ideal.span ({rx, ry} : Set R0)) =>
      (⟨Polynomial.monomial 1 u,
        reesAlgebra.monomial_mem.mpr (by rw [pow_one, I0]; exact hu')⟩ : reesAlgebra I0) ∈ J)
      ?_ ?_ ?_ ?_ hu
    · intro v hv
      rcases hv with rfl | rfl
      · exact hxJ
      · exact hyJ
    · convert J.zero_mem
      simp
    · intro a b _ _ ha hb
      convert J.add_mem ha hb
      simp [map_add]
    · intro r a _ ha
      let r0 : reesAlgebra I0 := ⟨Polynomial.C r, (reesZeroRingEquiv I0 r).1.2⟩
      convert J.mul_mem_left r0 ha
      change Polynomial.monomial 1 (r * a) = Polynomial.C r * Polynomial.monomial 1 a
      simp [Polynomial.C_mul_monomial]
  have hmon_succ : ∀ (k : ℕ) (r : R0) (hr : r ∈ I0 ^ (k + 1)),
      (⟨Polynomial.monomial (k + 1) r, reesAlgebra.monomial_mem.mpr hr⟩ : reesAlgebra I0) ∈ J := by
    intro k r hr
    have hpow : I0 ^ (k + 1) = I0 ^ k * I0 := pow_succ I0 k
    have hr' : r ∈ I0 ^ k * I0 := by rwa [hpow] at hr
    have hmain : ∀ x ∈ I0 ^ k * I0, ∃ h : x ∈ I0 ^ (k + 1),
        (⟨Polynomial.monomial (k + 1) x, reesAlgebra.monomial_mem.mpr h⟩ : reesAlgebra I0) ∈ J := by
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro c hc u hu
        have hcu : c * u ∈ I0 ^ (k + 1) := by rw [hpow]; exact Ideal.mul_mem_mul hc hu
        refine ⟨hcu, ?_⟩
        let c_elem : reesAlgebra I0 := ⟨Polynomial.monomial k c, reesAlgebra.monomial_mem.mpr hc⟩
        convert J.mul_mem_left c_elem (hmon1 u hu)
        change Polynomial.monomial (k + 1) (c * u) = Polynomial.monomial k c * Polynomial.monomial 1 u
        simp [Polynomial.monomial_mul_monomial]
      · intro a b ha hb
        refine ⟨(I0 ^ (k + 1)).add_mem ha.1 hb.1, ?_⟩
        convert J.add_mem ha.2 hb.2
        simp [map_add]
    exact (hmain r hr').2
  have hp_eq : p = ∑ i ∈ (p : Polynomial R0).support,
      (⟨Polynomial.monomial i ((p : Polynomial R0).coeff i),
        reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff I0 (p : Polynomial R0)).mp p.2 i)⟩ :
        reesAlgebra I0) := by
    apply Subtype.ext
    push_cast
    exact (Polynomial.sum_monomial_eq (p : Polynomial R0)).symm
  rw [hp_eq]
  apply Ideal.sum_mem
  intro i _
  cases i with
  | zero =>
    convert J.zero_mem
    simp [hcoeff0]
  | succ k =>
    exact hmon_succ k ((p : Polynomial R0).coeff (k + 1))
      ((mem_reesAlgebra_iff I0 (p : Polynomial R0)).mp p.2 (k + 1))

lemma basicOpen_cover :
    Proj.basicOpen (reesPiece I0) xT ⊔ Proj.basicOpen (reesPiece I0) yT = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top (reesPiece I0) ![xT, yT] irrelevant_le_span
  rw [← h]
  ext p
  simp [Fin.exists_fin_two]

noncomputable def u_sec (n : ℕ) : reesAlgebra I0 :=
  ⟨Polynomial.monomial n (rz n * ry ^ n),
    reesAlgebra.monomial_mem.mpr
      (Ideal.mul_mem_left (I0 ^ n) (rz n)
        (Ideal.pow_mem_pow (by rw [I0]; exact Ideal.subset_span (by simp)) n))⟩

lemma u_sec_mem (n : ℕ) : u_sec n ∈ reesPiece I0 (n • 1) := fun m hm => by
  change (Polynomial.monomial n (rz n * ry ^ n)).coeff m = 0
  simp only [smul_eq_mul, mul_one] at hm
  simp [Polynomial.coeff_monomial, hm.symm]

noncomputable def alpha_sec (n : ℕ) : HomogeneousLocalization.Away (reesPiece I0) xT :=
  HomogeneousLocalization.Away.mk (reesPiece I0) xT_mem n (u_sec n) (u_sec_mem n)

lemma y_pow_mul_z (n : ℕ) : ry ^ (n + 1) * rz n = 0 := by
  change Ideal.Quotient.mk K0 (y0 ^ (n + 1) * z0 n) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨n, rfl⟩

lemma yT_pow_mul_u (n : ℕ) (hn : 0 < n) : yT ^ n * u_sec n = 0 := by
  ext1
  change (Polynomial.monomial 1 ry) ^ n * Polynomial.monomial n (rz n * ry ^ n) = 0
  have hpow : ∀ k : ℕ, (Polynomial.monomial 1 ry) ^ k = Polynomial.monomial k (ry ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ, hk, Polynomial.monomial_mul_monomial, pow_succ]
  rw [hpow n, Polynomial.monomial_mul_monomial]
  have hzero : ry ^ n * (rz n * ry ^ n) = 0 := by
    have h2n : n + 1 ≤ n + n := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2n
    calc ry ^ n * (rz n * ry ^ n)
        = ry ^ (n + n) * rz n := by ring
      _ = ry ^ (n + 1 + d) * rz n := by rw [hd]
      _ = (ry ^ (n + 1) * rz n) * ry ^ d := by rw [pow_add]; ring
      _ = 0 := by rw [y_pow_mul_z, zero_mul]
  simp [hzero]

lemma glued_section (n : ℕ) (hn : 0 < n) :
    ∃ s : ↥(Γ(Proj (reesPiece I0), ⊤) : CommRingCat),
      ((Proj (reesPiece I0)).presheaf.map (homOfLE le_top).op) s =
        Proj.awayToSection (reesPiece I0) xT (alpha_sec n) := by
  let U : Fin 2 → (Proj (reesPiece I0)).Opens :=
    ![Proj.basicOpen (reesPiece I0) xT, Proj.basicOpen (reesPiece I0) yT]
  let sf : (i : Fin 2) → ↥(Γ(Proj (reesPiece I0), U i) : CommRingCat) :=
    fun i => match i with
      | 0 => Proj.awayToSection (reesPiece I0) xT (alpha_sec n)
      | 1 => 0
  have hcover : (⊤ : (Proj (reesPiece I0)).Opens) ≤ iSup U := by
    rw [← basicOpen_cover]
    exact sup_le (le_iSup U 0) (le_iSup U 1)
  have h01 : ∀ {V : (Proj (reesPiece I0)).Opens} (hVx : V ≤ U 0) (hVy : V ≤ U 1),
      (Proj (reesPiece I0)).presheaf.map (homOfLE hVx).op (sf 0) = 0 := by
    intro V hVx hVy
    apply Subtype.ext
    ext p
    have := p.1.isPrime
    have hp_y : yT ∉ p.1.asHomogeneousIdeal := hVy p.2
    have hyn_mem : yT ^ n ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl :=
      Submonoid.pow_mem p.1.asHomogeneousIdeal.toIdeal.primeCompl hp_y n
    have hval : ((Proj (reesPiece I0)).presheaf.map (homOfLE hVx).op (sf 0)).1 p =
        (HomogeneousLocalization.mapId (reesPiece I0) _) (alpha_sec n) := rfl
    rw [hval]
    have h0_stalk : ((0 : ↥(Γ(Proj (reesPiece I0), V) : CommRingCat)).1 p) = 0 := rfl
    rw [h0_stalk]
    change ((HomogeneousLocalization.mapId (reesPiece I0) _) (alpha_sec n)).val =
      (0 : HomogeneousLocalization (reesPiece I0) p.1.asHomogeneousIdeal.toIdeal.primeCompl).val
    rw [HomogeneousLocalization.val_zero]
    let S := p.1.asHomogeneousIdeal.toIdeal.primeCompl
    have hmk : ((HomogeneousLocalization.mapId (reesPiece I0) (by
        intro z hz
        rcases hz with ⟨k, rfl⟩
        exact Submonoid.pow_mem S (hVx p.2) k)) (alpha_sec n)).val =
        Localization.mk (u_sec n) ⟨xT ^ n, Submonoid.pow_mem S (hVx p.2) n⟩ := rfl
    rw [hmk, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨yT ^ n, hyn_mem⟩, yT_pow_mul_u n hn⟩
  have hcompat : TopCat.Presheaf.IsCompatible (Proj (reesPiece I0)).sheaf.obj U sf := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01 (inf_le_left : U 0 ⊓ U 1 ≤ U 0) (inf_le_right : U 0 ⊓ U 1 ≤ U 1)
    · exact (h01 (inf_le_right : U 1 ⊓ U 0 ≤ U 0) (inf_le_left : U 1 ⊓ U 0 ≤ U 1)).symm
    · exact map_zero _
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' (Proj (reesPiece I0)).sheaf U ⊤
    (fun i => homOfLE le_top) hcover sf hcompat
  exact ⟨s, hs 0⟩

noncomputable def xTInvIso :
    Γ(Proj (reesPiece I0), Proj.basicOpen (reesPiece I0) xT) ⟶
      CommRingCat.of (HomogeneousLocalization.Away (reesPiece I0) xT) :=
  (Proj.basicOpen (reesPiece I0) xT).topIso.inv ≫
    (Proj.basicOpenIsoSpec (reesPiece I0) xT xT_mem Nat.zero_lt_one).inv.appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away (reesPiece I0) xT))).hom

lemma awayToSection_comp_xTInvIso :
    Proj.awayToSection (reesPiece I0) xT ≫ xTInvIso = 𝟙 _ := by
  let A := CommRingCat.of (HomogeneousLocalization.Away (reesPiece I0) xT)
  let B := Γ(Proj (reesPiece I0), Proj.basicOpen (reesPiece I0) xT)
  let iso := Proj.basicOpenIsoSpec (reesPiece I0) xT xT_mem Nat.zero_lt_one
  have hhom : (Scheme.ΓSpecIso A).inv ≫ iso.hom.appTop =
      Proj.awayToSection (reesPiece I0) xT ≫ (Proj.basicOpen (reesPiece I0) xT).topIso.inv := by
    have h1 : iso.hom = Proj.basicOpenToSpec (reesPiece I0) xT :=
      Proj.basicOpenIsoSpec_hom (reesPiece I0) xT xT_mem Nat.zero_lt_one
    rw [h1]
    unfold Proj.basicOpenToSpec
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    have hnat : (Scheme.ΓSpecIso A).inv ≫ (Spec.map (Proj.awayToSection (reesPiece I0) xT)).appTop =
        Proj.awayToSection (reesPiece I0) xT ≫ (Scheme.ΓSpecIso B).inv :=
      (Scheme.ΓSpecIso_inv_naturality (Proj.awayToSection (reesPiece I0) xT)).symm
    rw [hnat, Category.assoc, Scheme.Opens.toSpecΓ_appTop]
    rw [← Category.assoc (Scheme.ΓSpecIso B).inv (Scheme.ΓSpecIso B).hom,
      (Scheme.ΓSpecIso B).inv_hom_id, Category.id_comp]
  have hid2 : iso.hom.appTop ≫ iso.inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, iso.inv_hom_id]; rfl
  calc Proj.awayToSection (reesPiece I0) xT ≫ xTInvIso
      = (Proj.awayToSection (reesPiece I0) xT ≫ (Proj.basicOpen (reesPiece I0) xT).topIso.inv) ≫
          iso.inv.appTop ≫ (Scheme.ΓSpecIso A).hom := rfl
    _ = ((Scheme.ΓSpecIso A).inv ≫ iso.hom.appTop) ≫ iso.inv.appTop ≫ (Scheme.ΓSpecIso A).hom :=
        congrArg (· ≫ iso.inv.appTop ≫ (Scheme.ΓSpecIso A).hom) hhom.symm
    _ = (Scheme.ΓSpecIso A).inv ≫ (iso.hom.appTop ≫ iso.inv.appTop) ≫ (Scheme.ΓSpecIso A).hom := by
        simp only [Category.assoc]
    _ = (Scheme.ΓSpecIso A).inv ≫ (Scheme.ΓSpecIso A).hom := by
        rw [hid2, Category.id_comp]
    _ = 𝟙 A := (Scheme.ΓSpecIso A).inv_hom_id

lemma opens_topIso_homOfLE (X : Scheme) {U U1 : X.Opens} (hle : U ≤ U1) :
    U1.topIso.inv ≫ (X.homOfLE hle).appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE hle).op := by
  erw [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

lemma proj_basicOpen_toSpecZero_appTop
    {A₀ A : Type*} [CommRing A₀] [CommRing A] [Algebra A₀ A]
    (𝒜 : ℕ → Submodule A₀ A) [GradedAlgebra 𝒜] (x : A)
    {B : CommRingCat} (f0 : B ⟶ CommRingCat.of ↥(𝒜 0))
    (hle : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 (1 : A)) :
    ((Scheme.ΓSpecIso B).inv ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map f0).appTop) ≫
      (Proj 𝒜).presheaf.map (homOfLE le_top).op =
      f0 ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers 1)) ≫
        Proj.awayToSection 𝒜 1 ≫ (Proj 𝒜).presheaf.map (homOfLE hle).op := by
  let X := Proj 𝒜
  let U := Proj.basicOpen 𝒜 x
  let U1 := Proj.basicOpen 𝒜 (1 : A)
  have h1_top : U1 = ⊤ := by ext p; simp [U1]
  have hι : U.ι ≫ X.topIso.inv ≫ (X.isoOfEq h1_top).inv = X.homOfLE hle := by
    rw [← cancel_mono U1.ι, Category.assoc, Category.assoc]
    have h2 : (X.isoOfEq h1_top).inv ≫ U1.ι = (⊤ : X.Opens).ι := by
      rw [Scheme.isoOfEq_inv]
      exact Scheme.homOfLE_ι X h1_top.symm.le
    rw [h2]
    have h3 : X.topIso.inv ≫ (⊤ : X.Opens).ι = 𝟙 X := by
      change X.topIso.inv ≫ X.topIso.hom = 𝟙 X
      exact X.topIso.inv_hom_id
    rw [h3, Category.comp_id]
    exact (Scheme.homOfLE_ι X hle).symm
  let f1 : CommRingCat.of ↥(𝒜 0) ⟶ CommRingCat.of (HomogeneousLocalization.Away 𝒜 1) :=
    CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers 1))
  let g1 : Γ(X, U1) ⟶ Γ(↑U, ⊤) := U1.topIso.inv ≫ (X.homOfLE hle).appTop
  have hmor : U.ι ≫ Proj.toSpecZero 𝒜 ≫ Spec.map f0 =
      (↑U : Scheme).toSpecΓ ≫
        Spec.map g1 ≫
        Spec.map (Proj.awayToSection 𝒜 1) ≫
        Spec.map f1 ≫
        Spec.map f0 := by
    have hspec2 : Proj.toSpecZero 𝒜 =
        X.topIso.inv ≫ (X.isoOfEq h1_top).inv ≫ (↑U1 : Scheme).toSpecΓ ≫
          Spec.map U1.topIso.inv ≫ Spec.map (Proj.awayToSection 𝒜 1) ≫
          Spec.map f1 := rfl
    have hι' : (U.ι ≫ X.topIso.inv ≫ (X.isoOfEq h1_top).inv) ≫ (↑U1 : Scheme).toSpecΓ =
        (↑U : Scheme).toSpecΓ ≫ Spec.map ((X.homOfLE hle).appTop) := by
      rw [hι]
      exact Scheme.toSpecΓ_naturality (X.homOfLE hle)
    calc U.ι ≫ Proj.toSpecZero 𝒜 ≫ Spec.map f0
        = U.ι ≫ (X.topIso.inv ≫ (X.isoOfEq h1_top).inv ≫ (↑U1 : Scheme).toSpecΓ ≫
            Spec.map U1.topIso.inv ≫ Spec.map (Proj.awayToSection 𝒜 1) ≫
            Spec.map f1) ≫ Spec.map f0 := by rw [hspec2]
      _ = ((U.ι ≫ X.topIso.inv ≫ (X.isoOfEq h1_top).inv) ≫ (↑U1 : Scheme).toSpecΓ) ≫
            (Spec.map U1.topIso.inv ≫ Spec.map (Proj.awayToSection 𝒜 1) ≫
            Spec.map f1 ≫ Spec.map f0) := by simp only [Category.assoc]
      _ = ((↑U : Scheme).toSpecΓ ≫ Spec.map ((X.homOfLE hle).appTop)) ≫
            (Spec.map U1.topIso.inv ≫ Spec.map (Proj.awayToSection 𝒜 1) ≫
            Spec.map f1 ≫ Spec.map f0) := by rw [hι']
      _ = (↑U : Scheme).toSpecΓ ≫ (Spec.map ((X.homOfLE hle).appTop) ≫ Spec.map U1.topIso.inv) ≫
            Spec.map (Proj.awayToSection 𝒜 1) ≫ Spec.map f1 ≫ Spec.map f0 := by
          simp only [Category.assoc]
      _ = (↑U : Scheme).toSpecΓ ≫ Spec.map g1 ≫
            Spec.map (Proj.awayToSection 𝒜 1) ≫ Spec.map f1 ≫ Spec.map f0 := by
          rw [← Spec.map_comp]
  have hlhs : (Scheme.ΓSpecIso B).inv ≫
      (U.ι ≫ Proj.toSpecZero 𝒜 ≫ Spec.map f0).appTop ≫ U.topIso.hom =
      ((Scheme.ΓSpecIso B).inv ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map f0).appTop) ≫
        X.presheaf.map (homOfLE le_top).op := by
    have hu : U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top).op := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
      erw [← Functor.map_comp]
      rfl
    calc (Scheme.ΓSpecIso B).inv ≫
          (U.ι ≫ Proj.toSpecZero 𝒜 ≫ Spec.map f0).appTop ≫ U.topIso.hom
        = (Scheme.ΓSpecIso B).inv ≫
            ((Proj.toSpecZero 𝒜 ≫ Spec.map f0).appTop ≫ U.ι.appTop) ≫ U.topIso.hom := by
          rw [Scheme.Hom.comp_appTop]
      _ = ((Scheme.ΓSpecIso B).inv ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map f0).appTop) ≫
            (U.ι.appTop ≫ U.topIso.hom) := by simp only [Category.assoc]
      _ = ((Scheme.ΓSpecIso B).inv ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map f0).appTop) ≫
            X.presheaf.map (homOfLE le_top).op := by rw [hu]
  rw [← hlhs, hmor]
  have hstep0 : (Scheme.ΓSpecIso B).inv ≫ (Spec.map f0).appTop =
      f0 ≫ (Scheme.ΓSpecIso (CommRingCat.of ↥(𝒜 0))).inv :=
    (Scheme.ΓSpecIso_inv_naturality f0).symm
  have hstep1 : (Scheme.ΓSpecIso (CommRingCat.of ↥(𝒜 0))).inv ≫ (Spec.map f1).appTop =
      f1 ≫ (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 1))).inv :=
    (Scheme.ΓSpecIso_inv_naturality f1).symm
  have hstep2 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 1))).inv ≫
      (Spec.map (Proj.awayToSection 𝒜 1)).appTop =
      Proj.awayToSection 𝒜 1 ≫ (Scheme.ΓSpecIso Γ(X, U1)).inv :=
    (Scheme.ΓSpecIso_inv_naturality (Proj.awayToSection 𝒜 1)).symm
  have hstep3 : (Scheme.ΓSpecIso Γ(X, U1)).inv ≫ (Spec.map g1).appTop =
      g1 ≫ (Scheme.ΓSpecIso Γ(↑U, ⊤)).inv :=
    (Scheme.ΓSpecIso_inv_naturality g1).symm
  have hstep4 : (Scheme.ΓSpecIso Γ(↑U, ⊤)).inv ≫ (↑U : Scheme).toSpecΓ.appTop = 𝟙 Γ(↑U, ⊤) := by
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  have hmap : g1 ≫ U.topIso.hom = X.presheaf.map (homOfLE hle).op :=
    opens_topIso_homOfLE X hle
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Scheme.Hom.comp_appTop]
  simp only [Category.assoc]
  rw [← Category.assoc (Scheme.ΓSpecIso B).inv, hstep0, Category.assoc]
  rw [← Category.assoc (Scheme.ΓSpecIso (CommRingCat.of ↥(𝒜 0))).inv, hstep1, Category.assoc]
  rw [← Category.assoc (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 1))).inv,
    hstep2, Category.assoc]
  rw [← Category.assoc (Scheme.ΓSpecIso Γ(X, U1)).inv, hstep3, Category.assoc]
  rw [← Category.assoc (Scheme.ΓSpecIso Γ(↑U, ⊤)).inv, hstep4, Category.id_comp, hmap]

lemma proj_basicOpen_toSpecZero_apply
    {A₀ A B : Type} [CommRing A₀] [CommRing A] [Algebra A₀ A]
    (𝒜 : ℕ → Submodule A₀ A) [GradedAlgebra 𝒜] (x : A)
    [CommRing B] (e : B ≃+* ↥(𝒜 0)) (r : B) :
    ((Proj 𝒜).presheaf.map (homOfLE le_top).op)
      ((((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e.toRingHom)).appTop).hom) r) =
      Proj.awayToSection 𝒜 x
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x) (e r)) := by
  have h1_top : Proj.basicOpen 𝒜 (1 : A) = ⊤ := by ext p; simp
  have hle : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 (1 : A) := by rw [h1_top]; exact le_top
  let f0 : CommRingCat.of B ⟶ CommRingCat.of ↥(𝒜 0) := CommRingCat.ofHom e.toRingHom
  have happ := proj_basicOpen_toSpecZero_appTop 𝒜 x f0 hle
  have happ_r := ConcreteCategory.congr_hom happ r
  change ((Proj 𝒜).presheaf.map (homOfLE le_top).op)
      ((((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e.toRingHom)).appTop).hom) r) =
      ((Proj 𝒜).presheaf.map (homOfLE hle).op)
        (Proj.awayToSection 𝒜 1
          (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers 1) (e r))) at happ_r
  have hstalk : ((Proj 𝒜).presheaf.map (homOfLE hle).op)
      (Proj.awayToSection 𝒜 1
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers 1) (e r))) =
      Proj.awayToSection 𝒜 x
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x) (e r)) := by
    apply Subtype.ext
    ext p
    rfl
  exact happ_r.trans hstalk

lemma xTInvIso_res_blowupGlobal (r : R0) :
    xTInvIso (((Proj (reesPiece I0)).presheaf.map (homOfLE le_top).op) (blowupGlobalRingHom I0 r)) =
      HomogeneousLocalization.fromZeroRingHom (reesPiece I0) (Submonoid.powers xT)
        (reesZeroRingEquiv I0 r) := by
  dsimp only [blowupGlobalRingHom, blowupMor]
  rw [proj_basicOpen_toSpecZero_apply (reesPiece I0) xT (reesZeroRingEquiv I0) r]
  exact ConcreteCategory.congr_hom awayToSection_comp_xTInvIso _

noncomputable def evalOneHom : reesAlgebra I0 →+* R0 where
  toFun p := (p : Polynomial R0).eval 1
  map_one' := by simp
  map_mul' p q := by simp [Polynomial.eval_mul]
  map_zero' := by simp
  map_add' p q := by simp [Polynomial.eval_add]

lemma evalOneHom_xT : evalOneHom xT = rx := by
  change (Polynomial.monomial 1 rx).eval 1 = rx
  simp

noncomputable def awayToLocX_lift :
    Localization (Submonoid.powers xT) →+* Localization (Submonoid.powers rx) :=
  IsLocalization.lift (S := Localization (Submonoid.powers xT)) (M := Submonoid.powers xT)
    (g := (algebraMap R0 (Localization (Submonoid.powers rx))).comp evalOneHom)
    (fun y => by
      obtain ⟨k, hk⟩ := y.2
      change IsUnit (algebraMap R0 (Localization (Submonoid.powers rx)) (evalOneHom y.1))
      rw [← hk, map_pow, evalOneHom_xT]
      have hu : IsUnit (algebraMap R0 (Localization (Submonoid.powers rx)) rx) :=
        IsLocalization.map_units (Localization (Submonoid.powers rx))
          (⟨rx, ⟨1, pow_one rx⟩⟩ : Submonoid.powers rx)
      rw [map_pow]
      exact hu.pow k)

noncomputable def awayToLocX :
    HomogeneousLocalization.Away (reesPiece I0) xT →+* Localization (Submonoid.powers rx) where
  toFun z := awayToLocX_lift z.val
  map_one' := by simp [HomogeneousLocalization.val_one]
  map_mul' a b := by simp [HomogeneousLocalization.val_mul]
  map_zero' := by simp [HomogeneousLocalization.val_zero]
  map_add' a b := by simp [HomogeneousLocalization.val_add]

lemma awayToLocX_fromZero (r : R0) :
    awayToLocX (HomogeneousLocalization.fromZeroRingHom (reesPiece I0) (Submonoid.powers xT)
      (reesZeroRingEquiv I0 r)) =
      algebraMap R0 (Localization (Submonoid.powers rx)) r := by
  have hval : (HomogeneousLocalization.fromZeroRingHom (reesPiece I0) (Submonoid.powers xT)
      (reesZeroRingEquiv I0 r)).val =
      algebraMap (reesAlgebra I0) (Localization (Submonoid.powers xT))
        (reesZeroRingEquiv I0 r : reesAlgebra I0) := rfl
  change awayToLocX_lift _ = _
  rw [hval]
  unfold awayToLocX_lift
  rw [IsLocalization.lift_eq]
  simp [evalOneHom, reesZeroRingEquiv]

lemma awayToLocX_alpha (n : ℕ) :
    awayToLocX (alpha_sec n) =
      Localization.mk (rz n * ry ^ n) (⟨rx ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers rx) := by
  have hu : IsUnit (algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ n)) :=
    IsLocalization.map_units (Localization (Submonoid.powers rx)) (⟨rx ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers rx)
  apply hu.mul_right_cancel
  have hval : (alpha_sec n).val =
      Localization.mk (u_sec n) (⟨xT ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xT) := rfl
  change awayToLocX_lift (alpha_sec n).val * _ = _
  rw [hval]
  have hmk_xT : Localization.mk (u_sec n) (⟨xT ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers xT) *
      algebraMap (reesAlgebra I0) (Localization (Submonoid.powers xT)) (xT ^ n) =
      algebraMap (reesAlgebra I0) (Localization (Submonoid.powers xT)) (u_sec n) := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp; ring
  have hmk_rx : Localization.mk (rz n * ry ^ n) (⟨rx ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers rx) *
      algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ n) =
      algebraMap R0 (Localization (Submonoid.powers rx)) (rz n * ry ^ n) := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp; ring
  rw [hmk_rx]
  have hxT_map : algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ n) =
      awayToLocX_lift (algebraMap (reesAlgebra I0) (Localization (Submonoid.powers xT)) (xT ^ n)) := by
    unfold awayToLocX_lift
    rw [IsLocalization.lift_eq]
    simp [evalOneHom_xT]
  rw [hxT_map, ← map_mul, hmk_xT]
  unfold awayToLocX_lift
  rw [IsLocalization.lift_eq]
  simp [evalOneHom, u_sec]

lemma rx_pow_mul_ne_zero (N k : ℕ) (w : R0) :
    rx ^ k * (rz N * ry ^ N - rx * w) ≠ 0 := by
  intro heq
  let B := Polynomial ((Polynomial ℤ) ⧸ Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ)))
  let by_bar : (Polynomial ℤ) ⧸ Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ)) :=
    Ideal.Quotient.mk _ Polynomial.X
  let f_var : Fin 2 ⊕ ℕ → B := fun v => match v with
    | Sum.inl 0 => Polynomial.X
    | Sum.inl 1 => Polynomial.C by_bar
    | Sum.inr m => if m = N then 1 else 0
  let evalA : A0 →+* B := MvPolynomial.eval₂Hom (Int.castRingHom B) f_var
  have hK : K0 ≤ RingHom.ker evalA := by
    rw [K0, Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_mul, map_pow]
    by_cases hm : m = N
    · subst hm
      have hyN1 : evalA y0 ^ (m + 1) = 0 := by
        have hy_eq : evalA y0 = Polynomial.C by_bar := by
          unfold evalA y0; simp [f_var]
        rw [hy_eq, ← map_pow]
        have hby : by_bar ^ (m + 1) = 0 := by
          change Ideal.Quotient.mk _ (Polynomial.X ^ (m + 1)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
        rw [hby, map_zero]
      rw [hyN1, zero_mul]
    · have hz0 : evalA (z0 m) = 0 := by
        unfold evalA z0; simp [f_var, hm]
      rw [hz0, mul_zero]
  let evalR : R0 →+* B := Ideal.Quotient.lift K0 evalA hK
  have h0 := congrArg evalR heq
  rw [map_zero, map_mul, map_pow, map_sub, map_mul, map_mul, map_pow] at h0
  have hrx : evalR rx = Polynomial.X := by
    change evalA x0 = Polynomial.X
    unfold evalA x0; simp [f_var]
  have hry : evalR ry = Polynomial.C by_bar := by
    change evalA y0 = Polynomial.C by_bar
    unfold evalA y0; simp [f_var]
  have hrz : evalR (rz N) = 1 := by
    change evalA (z0 N) = 1
    unfold evalA z0; simp [f_var]
  rw [hrx, hry, hrz, one_mul, ← map_pow] at h0
  have hbyN : by_bar ^ N = 0 := by
    have hc0 : (Polynomial.X ^ k * (Polynomial.C (by_bar ^ N) - Polynomial.X * evalR w)).coeff (0 + k) = 0 := by
      rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_X_pow_mul] at hc0
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, sub_zero] at hc0
    exact hc0
  change Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial ℤ)))
    (Polynomial.X ^ N) = 0 at hbyN
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hbyN
  have hdeg := Polynomial.natDegree_le_of_dvd hbyN (pow_ne_zero N Polynomial.X_ne_zero)
  simp at hdeg

lemma loc_mul_eq_contradiction (N D : ℕ) (hN : N = D + 1) (w : R0)
    (hmulD : algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ D) *
        Localization.mk (rz N * ry ^ N) (⟨rx ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers rx) =
      algebraMap R0 (Localization (Submonoid.powers rx)) w) : False := by
  have hlhs : algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ D) *
      Localization.mk (rz N * ry ^ N) (⟨rx ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers rx) =
      Localization.mk (rz N * ry ^ N) (⟨rx, ⟨1, pow_one rx⟩⟩ : Submonoid.powers rx) := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, hN]
    rw [pow_succ]; ring
  rw [hlhs, ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at hmulD
  obtain ⟨⟨s, k, hk⟩, hks⟩ := hmulD
  dsimp only at hk hks
  rw [OneMemClass.coe_one, one_mul, ← hk] at hks
  have hzero : rx ^ k * (rz N * ry ^ N - rx * w) = 0 := by
    calc rx ^ k * (rz N * ry ^ N - rx * w)
        = rx ^ k * (rz N * ry ^ N) - rx ^ k * (rx * w) := by ring
      _ = rx ^ k * (rx * w) - rx ^ k * (rx * w) := by rw [hks]
      _ = 0 := by ring
  exact rx_pow_mul_ne_zero N k w hzero

lemma loc_term_mul_pow (D d : ℕ) (hd : d ≤ D) (c a : R0) :
    algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ D) *
      (algebraMap R0 (Localization (Submonoid.powers rx)) c *
        Localization.mk a (⟨rx ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers rx)) =
    algebraMap R0 (Localization (Submonoid.powers rx)) (c * rx ^ (D - d) * a) := by
  rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, Localization.mk_mul, ← Localization.mk_one_eq_algebraMap]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  have hpowD : rx ^ D = rx ^ (D - d) * rx ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hpowD]
  ring

noncomputable def phiX :
    ↥(Γ(Proj (reesPiece I0), ⊤) : CommRingCat) →+* Localization (Submonoid.powers rx) :=
  awayToLocX.comp
    (((Proj (reesPiece I0)).presheaf.map (homOfLE le_top).op ≫ xTInvIso).hom)

lemma phiX_smul (r : R0) (g : ↥(Γ(Proj (reesPiece I0), ⊤) : CommRingCat)) :
    phiX (blowupGlobalRingHom I0 r * g) =
      algebraMap R0 (Localization (Submonoid.powers rx)) r * phiX g := by
  rw [map_mul]
  congr 1
  dsimp only [phiX, RingHom.coe_comp, Function.comp_apply]
  rw [CommRingCat.hom_comp, RingHom.comp_apply, xTInvIso_res_blowupGlobal, awayToLocX_fromZero]

lemma finite_algebra_contradiction {M : Type*} [CommRing M] (f : R0 →+* M)
    (hfin : @Module.Finite R0 _ _ _ (RingHom.toAlgebra f).toModule)
    (φ : M →+* Localization (Submonoid.powers rx))
    (hsmul : ∀ r g, φ (f r * g) = algebraMap R0 (Localization (Submonoid.powers rx)) r * φ g)
    (hsec : ∀ N : ℕ, 0 < N → ∃ s : M,
      φ s = Localization.mk (rz N * ry ^ N) (⟨rx ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers rx)) :
    False := by
  let _ : Algebra R0 M := RingHom.toAlgebra f
  have hfg : (⊤ : Submodule R0 M).FG := hfin.fg_top
  obtain ⟨S_set, hS_fin, hS⟩ := Submodule.fg_def.mp hfg
  let S : Finset M := hS_fin.toFinset
  have hS_span : Submodule.span R0 (S : Set M) = ⊤ := by
    rw [Set.Finite.coe_toFinset]
    exact hS
  have hden : ∀ g ∈ S, ∃ (d : ℕ) (a : R0),
      φ g = Localization.mk a (⟨rx ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers rx) := by
    intro g _
    obtain ⟨⟨a, s, hs⟩, ha⟩ := IsLocalization.mk'_surjective (Submonoid.powers rx) (φ g)
    obtain ⟨d, hd⟩ := hs
    subst hd
    refine ⟨d, a, ?_⟩
    rw [← ha, ← Localization.mk_eq_mk']
  choose d_fun a_fun hda using fun g : S => hden g.1 g.2
  let D : ℕ := S.attach.sup d_fun
  let N : ℕ := D + 1
  obtain ⟨sN, hφ_sN⟩ := hsec N (Nat.succ_pos D)
  have hsN_mem : sN ∈ Submodule.span R0 (S : Set M) := by
    rw [hS_span]; trivial
  rw [Submodule.mem_span_finset] at hsN_mem
  obtain ⟨c, hc_sum⟩ := hsN_mem
  have hφ_eq := congrArg φ hc_sum.2.symm
  rw [hφ_sN, map_sum] at hφ_eq
  let w : R0 := ∑ g ∈ S.attach, c g.1 * rx ^ (D - d_fun g) * a_fun g
  have hmulD := congrArg (fun z => algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ D) * z) hφ_eq
  have hrhs : algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ D) *
      (∑ g ∈ S, φ (c g • g)) =
      algebraMap R0 (Localization (Submonoid.powers rx)) w := by
    rw [Finset.mul_sum, ← Finset.sum_attach S (fun g =>
      algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ D) * φ (c g • g))]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro g _
    change algebraMap R0 (Localization (Submonoid.powers rx)) (rx ^ D) *
      φ (f (c g.1) * g.1) = _
    rw [hsmul, hda g]
    exact loc_term_mul_pow D (d_fun g)
      (Finset.le_sup (f := d_fun) (Finset.mem_attach S g)) (c g.1) (a_fun g)
  rw [hrhs] at hmulD
  exact loc_mul_eq_contradiction N D rfl w hmulD

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_491169.main) := by
  intro hmain
  refine finite_algebra_contradiction (blowupGlobalRingHom I0) (hmain.1 R0 I0 I0_fg)
    phiX phiX_smul ?_
  intro N hN
  obtain ⟨sN, hsN⟩ := glued_section N hN
  refine ⟨sN, ?_⟩
  have hinv : xTInvIso ((Proj.awayToSection (reesPiece I0) xT) (alpha_sec N)) = alpha_sec N :=
    ConcreteCategory.congr_hom awayToSection_comp_xTInvIso (alpha_sec N)
  have hsN' : xTInvIso (((Proj (reesPiece I0)).presheaf.map (homOfLE le_top).op) sN) = alpha_sec N :=
    (congrArg xTInvIso hsN).trans hinv
  exact (congrArg awayToLocX hsN').trans (awayToLocX_alpha N)

end OMA.P_mo_491169

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491169.main) := by
  exact OMA.P_mo_491169.disproof_aux
