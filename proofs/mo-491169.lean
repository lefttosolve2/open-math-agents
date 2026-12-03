import OMAStatements.S_mo_491169

namespace OMA.P_mo_491169

open OMA.S_mo_491169
open Polynomial AlgebraicGeometry CategoryTheory Opposite

private inductive Var : Type
  | x
  | y
  | c (n : ℕ)
  deriving DecidableEq

private abbrev P := MvPolynomial Var ℚ

private noncomputable def relIdeal : Ideal P :=
  Ideal.span (Set.range fun n : ℕ => MvPolynomial.X .x * MvPolynomial.X .y ^ 2 * MvPolynomial.X (.c n))

private abbrev R := P ⧸ relIdeal

private noncomputable def mkR : P →+* R := Ideal.Quotient.mk relIdeal
private noncomputable def rx : R := mkR (MvPolynomial.X .x)
private noncomputable def ry : R := mkR (MvPolynomial.X .y)
private noncomputable def rc (n : ℕ) : R := mkR (MvPolynomial.X (.c n))

private lemma rx_ry2_rc (n : ℕ) : rx * ry ^ 2 * rc n = 0 := by
  change mkR (MvPolynomial.X .x * MvPolynomial.X .y ^ 2 * MvPolynomial.X (.c n)) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl⟩)

private noncomputable def I : Ideal R := Ideal.span {rx, ry}

private lemma I_fg : I.FG := by
  classical
  exact ⟨{rx, ry}, by simp [I]⟩

private lemma rx_mem_I : rx ∈ I := Ideal.subset_span (by simp)
private lemma ry_mem_I : ry ∈ I := Ideal.subset_span (by simp)

private noncomputable def x1 : reesGrade I 1 :=
  ⟨⟨monomial 1 rx, reesAlgebra.monomial_mem.mpr (by simpa using rx_mem_I)⟩,
    rx, by simpa using rx_mem_I, rfl⟩

private noncomputable def y1 : reesGrade I 1 :=
  ⟨⟨monomial 1 ry, reesAlgebra.monomial_mem.mpr (by simpa using ry_mem_I)⟩,
    ry, by simpa using ry_mem_I, rfl⟩

private noncomputable def cny1 (n : ℕ) : reesGrade I 1 :=
  ⟨⟨monomial 1 (rc n * ry), reesAlgebra.monomial_mem.mpr (by
    rw [pow_one]
    exact Ideal.mul_mem_left I (rc n) ry_mem_I)⟩,
    rc n * ry, by rw [pow_one]; exact Ideal.mul_mem_left I (rc n) ry_mem_I, rfl⟩

private lemma x1_mul_y1_mul_cny1 (n : ℕ) :
    (x1 : reesAlgebra I) * y1 * cny1 n = 0 := by
  apply Subtype.ext
  change monomial 1 rx * monomial 1 ry * monomial 1 (rc n * ry) = 0
  rw [monomial_mul_monomial, monomial_mul_monomial]
  have h : rx * ry * (rc n * ry) = rx * ry ^ 2 * rc n := by ring
  rw [h, rx_ry2_rc n, monomial_zero_right]

private lemma mem_irrelevant_span (p : reesAlgebra I)
    (hp : p ∈ HomogeneousIdeal.irrelevant (reesGrade I)) :
    p ∈ Ideal.span {(x1 : reesAlgebra I), (y1 : reesAlgebra I)} := by
  have hp0 : p.1.coeff 0 = 0 := by
    by_contra hne
    have hmem : 0 ∈ p.1.support := mem_support_iff.mpr hne
    have h : GradedRing.proj (reesGrade I) 0 p = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff (reesGrade I) p).mp hp
    have h0 : (GradedRing.proj (reesGrade I) 0 p).1 = monomial 0 (p.1.coeff 0) := by
      have hd : DirectSum.decompose (reesGrade I) p 0 =
          ⟨⟨monomial 0 (p.1.coeff 0), reesAlgebra.monomial_mem.mpr (p.2 0)⟩,
            p.1.coeff 0, p.2 0, rfl⟩ := by
        change (∑ n ∈ p.1.support, DirectSum.of (fun n => reesGrade I n) n
          ⟨⟨monomial n (p.1.coeff n), reesAlgebra.monomial_mem.mpr (p.2 n)⟩,
            p.1.coeff n, p.2 n, rfl⟩ : DirectSum ℕ _) 0 = _
        rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single 0]
        · exact DirectSum.of_eq_same _ _
        · intro b _ hb; exact DirectSum.of_eq_of_ne _ _ _ hb.symm
        · intro hnot; exact absurd hmem hnot
      change ((DirectSum.decompose (reesGrade I) p 0 : reesGrade I 0) : reesAlgebra I).1 = _
      rw [hd]
    rw [h] at h0
    exact hne (by simpa using congr_arg (fun q : R[X] => q.coeff 0) h0.symm)
  have hsum : p = ∑ n ∈ p.1.support, ⟨monomial n (p.1.coeff n),
      reesAlgebra.monomial_mem.mpr (p.2 n)⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact p.1.as_sum_support
  rw [hsum]
  refine Ideal.sum_mem _ fun n hn => ?_
  rcases n with _ | n
  · exfalso
    exact (mem_support_iff.mp hn) hp0
  · have hn1 : p.1.coeff (n + 1) ∈ I ^ (n + 1) := p.2 (n + 1)
    have hI : I = Ideal.span {rx} ⊔ Ideal.span {ry} := by
      rw [I, ← Ideal.span_union, Set.singleton_union]
    have hprod : I ^ (n + 1) = Ideal.span {rx} * I ^ n ⊔ Ideal.span {ry} * I ^ n := by
      rw [Submodule.pow_succ]
      nth_rw 2 [hI]
      rw [Submodule.mul_sup, mul_comm (I ^ n), mul_comm (I ^ n)]
    rw [hprod, Submodule.mem_sup] at hn1
    rcases hn1 with ⟨a, ha, b, hb, hab⟩
    rw [Ideal.mem_span_singleton_mul] at ha hb
    rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    have heq : (⟨monomial (n + 1) (p.1.coeff (n + 1)),
        reesAlgebra.monomial_mem.mpr (p.2 (n + 1))⟩ : reesAlgebra I) =
        x1.1 * ⟨monomial n u, reesAlgebra.monomial_mem.mpr hu⟩ +
        y1.1 * ⟨monomial n v, reesAlgebra.monomial_mem.mpr hv⟩ := by
      apply Subtype.ext
      change monomial (n + 1) (p.1.coeff (n + 1)) =
        monomial 1 rx * monomial n u + monomial 1 ry * monomial n v
      rw [monomial_mul_monomial, monomial_mul_monomial, add_comm 1 n, ← map_add, hab]
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

private lemma y1_notMem_of_x1_mem (p : ProjectiveSpectrum (reesGrade I))
    (hx : (x1 : reesAlgebra I) ∈ p.asHomogeneousIdeal) :
    (y1 : reesAlgebra I) ∉ p.asHomogeneousIdeal := by
  intro hy
  apply p.not_irrelevant_le
  intro z hz
  exact Ideal.span_le.mpr (by rintro w (rfl | rfl) <;> assumption) (mem_irrelevant_span z hz)

private noncomputable def secVal (n : ℕ) (x : ProjectiveSpectrum (reesGrade I)) :
    HomogeneousLocalization.AtPrime (reesGrade I) x.asHomogeneousIdeal.toIdeal := by
  classical
  exact if hx : (x1 : reesAlgebra I) ∈ x.asHomogeneousIdeal then 0
    else HomogeneousLocalization.mk ⟨1, cny1 n, x1, hx⟩

private lemma secVal_of_mem (n : ℕ) (p : ProjectiveSpectrum (reesGrade I))
    (hp : (x1 : reesAlgebra I) ∈ p.asHomogeneousIdeal) :
    secVal n p = 0 := by
  dsimp [secVal]
  exact dif_pos hp

private lemma secVal_of_notMem (n : ℕ) (p : ProjectiveSpectrum (reesGrade I))
    (hp : (x1 : reesAlgebra I) ∉ p.asHomogeneousIdeal) :
    secVal n p = HomogeneousLocalization.mk ⟨1, cny1 n, x1, hp⟩ := by
  dsimp [secVal]
  exact dif_neg hp

private noncomputable def globalSec (n : ℕ) :
    (Proj (reesGrade I)).presheaf.obj (op ⊤) :=
  ⟨fun x => secVal n x.1, fun x => by
    classical
    by_cases hx : (x1 : reesAlgebra I) ∈ x.1.asHomogeneousIdeal
    · refine ⟨ProjectiveSpectrum.basicOpen (reesGrade I) y1,
        y1_notMem_of_x1_mem x.1 hx, homOfLE le_top, 0,
        ⟨0, zero_mem _⟩, ⟨1, SetLike.one_mem_graded _⟩, fun z h => ?_, fun z => ?_⟩
      · exact z.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
      · by_cases hzx : (x1 : reesAlgebra I) ∈ z.1.asHomogeneousIdeal
        · change secVal n z.1 = _
          rw [secVal_of_mem n z.1 hzx]
          symm
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero]
          exact Localization.mk_zero _
        · change secVal n z.1 = _
          rw [secVal_of_notMem n z.1 hzx]
          symm
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
          have := z.1.isPrime
          have h0 : Localization.mk (0 : reesAlgebra I)
              (1 : z.1.asHomogeneousIdeal.toIdeal.primeCompl) = 0 :=
            Localization.mk_zero _
          change Localization.mk (0 : reesAlgebra I)
            (1 : z.1.asHomogeneousIdeal.toIdeal.primeCompl) = _
          rw [h0]
          symm
          rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
          refine ⟨⟨x1 * y1, ?_⟩, x1_mul_y1_mul_cny1 n⟩
          exact z.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem hzx z.2
    · refine ⟨ProjectiveSpectrum.basicOpen (reesGrade I) x1, hx, homOfLE le_top,
        1, cny1 n, x1, fun z => z.2, fun z => secVal_of_notMem n z.1 z.2⟩⟩

private lemma iso_hom_injective {X Y : CommRingCat} (e : X ≅ Y) :
    Function.Injective e.hom.hom := fun a b h => by
  have ha := ConcreteCategory.congr_hom e.hom_inv_id a
  have hb := ConcreteCategory.congr_hom e.hom_inv_id b
  simp only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp, RingHom.id_apply,
    Function.comp_apply] at ha hb
  rw [← ha, ← hb, h]

private lemma proj_resAway_eq_of_val {A : Type} [CommRing A] {σ : Type}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {m : ℕ} (f : 𝒜 m) (hm : 0 < m)
    (s : (Proj 𝒜).presheaf.obj (op ⊤))
    (z : HomogeneousLocalization.Away 𝒜 f.1)
    (h : ∀ (p : ProjectiveSpectrum 𝒜) (hp : f.1 ∉ p.asHomogeneousIdeal),
      (s.1 ⟨p, trivial⟩).val =
        IsLocalization.map (Localization p.asHomogeneousIdeal.toIdeal.primeCompl)
          (RingHom.id A) (Submonoid.powers_le.mpr (show f.1 ∈ Submonoid.comap (RingHom.id A)
            p.asHomogeneousIdeal.toIdeal.primeCompl from hp)) z.val) :
    (((Proj 𝒜).presheaf.map (homOfLE le_top).op ≫
      (Proj.basicOpenIsoAway 𝒜 f.1 f.2 hm).inv).hom) s = z := by
  apply iso_hom_injective (Proj.basicOpenIsoAway 𝒜 f.1 f.2 hm)
  have h1 : (Proj.basicOpenIsoAway 𝒜 f.1 f.2 hm).hom.hom
      ((((Proj 𝒜).presheaf.map (homOfLE le_top).op ≫
        (Proj.basicOpenIsoAway 𝒜 f.1 f.2 hm).inv).hom) s) =
      ((Proj 𝒜).presheaf.map (homOfLE le_top).op).hom s := by
    have hc : ((Proj 𝒜).presheaf.map (homOfLE le_top).op ≫
        (Proj.basicOpenIsoAway 𝒜 f.1 f.2 hm).inv) ≫
        (Proj.basicOpenIsoAway 𝒜 f.1 f.2 hm).hom =
        (Proj 𝒜).presheaf.map (homOfLE le_top).op := by
      simp
    exact congr_arg (fun φ => φ.hom s) hc
  rw [h1, Proj.basicOpenIsoAway_hom]
  apply Subtype.ext
  ext ⟨p, hp⟩
  have haway := ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 f.1 z ⟨p, hp⟩
  exact (h p hp).trans haway.symm

private noncomputable def resAwayHom {m : ℕ} (h : reesGrade I m) (hm : 0 < m) :
    (Proj (reesGrade I)).presheaf.obj (op ⊤) ⟶
      CommRingCat.of (HomogeneousLocalization.Away (reesGrade I) h.1) :=
  (Proj (reesGrade I)).presheaf.map (homOfLE le_top).op ≫
    (Proj.basicOpenIsoAway (reesGrade I) h.1 h.2 hm).inv

private noncomputable def resAway {m : ℕ} (h : reesGrade I m) (hm : 0 < m) :
    (Proj (reesGrade I)).presheaf.obj (op ⊤) →+*
      HomogeneousLocalization.Away (reesGrade I) h.1 :=
  (resAwayHom h hm).hom

private lemma resAway_globalSec_x1 (n : ℕ) :
    resAway x1 one_pos (globalSec n) =
      HomogeneousLocalization.mk ⟨1, cny1 n, x1, Submonoid.mem_powers _⟩ := by
  refine proj_resAway_eq_of_val (reesGrade I) x1 one_pos (globalSec n) _ fun p hp => ?_
  change (secVal n p).val = _
  rw [secVal_of_notMem n p hp]
  simp only [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.map_mk']
  rfl

private noncomputable def mainHom {S : Type} [CommRing S] (J : Ideal S) :
    S →+* (Proj (reesGrade J)).presheaf.obj (op ⊤) :=
  (CommRingCat.ofHom (reesZeroHom J) ≫
    (Scheme.ΓSpecIso (.of <| reesGrade J 0)).inv ≫
    (Proj.toSpecZero (reesGrade J)).appTop).hom

private lemma proj_resAway_algebraMap {S : Type} [CommRing S] (J : Ideal S)
    {m : ℕ} (h : reesGrade J m) (hm : 0 < m) (r : S) :
    (((Proj (reesGrade J)).presheaf.map (homOfLE le_top).op ≫
        (Proj.basicOpenIsoAway (reesGrade J) h.1 h.2 hm).inv).hom)
      (mainHom J r) =
      HomogeneousLocalization.fromZeroRingHom (reesGrade J) (.powers h.1) (reesZeroHom J r) := by
  let f0 : CommRingCat.of (reesGrade J 0) ⟶
      CommRingCat.of (HomogeneousLocalization.Away (reesGrade J) h.1) :=
    CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (reesGrade J) (.powers h.1))
  have hι : (Proj.basicOpen (reesGrade J) h.1).ι ≫ Proj.toSpecZero (reesGrade J) =
      Proj.basicOpenToSpec (reesGrade J) h.1 ≫ Spec.map f0 := by
    rw [← Proj.basicOpenIsoSpec_hom (reesGrade J) h.1 h.2 hm,
      ← Iso.inv_comp_eq, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero]
  have happ := congr_arg Scheme.Hom.appTop hι
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
  have htop : (Proj.basicOpenToSpec (reesGrade J) h.1).appTop =
      (Scheme.ΓSpecIso (.of <| HomogeneousLocalization.Away (reesGrade J) h.1)).hom ≫
        Proj.awayToSection (reesGrade J) h.1 ≫
        (Proj.basicOpen (reesGrade J) h.1).topIso.inv :=
    Proj.basicOpenToSpec_app_top (reesGrade J) h.1
  rw [htop] at happ
  have hmap : (Proj (reesGrade J)).presheaf.map (homOfLE le_top).op =
      (Proj.basicOpen (reesGrade J) h.1).ι.appTop ≫
      (Proj.basicOpen (reesGrade J) h.1).topIso.hom := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    change (Proj (reesGrade J)).presheaf.map _ =
      (Proj (reesGrade J)).presheaf.map _ ≫ (Proj (reesGrade J)).presheaf.map _
    rw [← Functor.map_comp]
    rfl
  have happ' := congr_arg (fun φ =>
    CommRingCat.ofHom (reesZeroHom J) ≫ (Scheme.ΓSpecIso (.of <| reesGrade J 0)).inv ≫
      φ ≫ (Proj.basicOpen (reesGrade J) h.1).topIso.hom ≫
      (Proj.basicOpenIsoAway (reesGrade J) h.1 h.2 hm).inv) happ
  simp only [Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc] at happ'
  rw [← Proj.basicOpenIsoAway_hom (reesGrade J) h.1 h.2 hm, Iso.hom_inv_id,
    Category.comp_id] at happ'
  have heq : CommRingCat.ofHom (reesZeroHom J) ≫
      (Scheme.ΓSpecIso (.of <| reesGrade J 0)).inv ≫
      (Proj.toSpecZero (reesGrade J)).appTop ≫
      ((Proj (reesGrade J)).presheaf.map (homOfLE le_top).op ≫
        (Proj.basicOpenIsoAway (reesGrade J) h.1 h.2 hm).inv) =
      CommRingCat.ofHom (reesZeroHom J) ≫ f0 := by
    rw [hmap]
    simpa only [Category.assoc] using happ'
  exact congr_arg (fun φ : CommRingCat.of S ⟶ CommRingCat.of _ => φ.hom r) heq

private lemma resAway_algebraMap {m : ℕ} (h : reesGrade I m) (hm : 0 < m) (r : R) :
    resAway h hm (mainHom I r) =
      HomogeneousLocalization.fromZeroRingHom (reesGrade I) (.powers h.1) (reesZeroHom I r) :=
  proj_resAway_algebraMap I h hm r

private lemma awayMap_resAway (g : (Proj (reesGrade I)).presheaf.obj (op ⊤)) :
    HomogeneousLocalization.awayMap (reesGrade I) y1.2 (rfl : x1.1 * y1.1 = x1.1 * y1.1)
        (resAway x1 one_pos g) =
      HomogeneousLocalization.awayMap (reesGrade I) x1.2 (mul_comm x1.1 y1.1)
        (resAway y1 one_pos g) := by
  have hxy_deg : x1.1 * y1.1 ∈ reesGrade I 2 := SetLike.mul_mem_graded x1.2 y1.2
  have h2 : (0 : ℕ) < 2 := by decide
  have hcat : resAwayHom x1 one_pos ≫ CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (reesGrade I) y1.2 (rfl : x1.1 * y1.1 = x1.1 * y1.1)) =
      resAwayHom y1 one_pos ≫ CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (reesGrade I) x1.2 (mul_comm x1.1 y1.1)) := by
    rw [← cancel_mono (Proj.basicOpenIsoAway (reesGrade I) (x1.1 * y1.1) hxy_deg h2).hom]
    simp only [Category.assoc, Proj.basicOpenIsoAway_hom,
      Proj.awayMap_awayToSection, resAwayHom]
    simp only [← Proj.basicOpenIsoAway_hom (reesGrade I) x1.1 x1.2 one_pos,
      ← Proj.basicOpenIsoAway_hom (reesGrade I) y1.1 y1.2 one_pos,
      Iso.inv_hom_id_assoc, ← Functor.map_comp]
    congr 1
  exact congr_arg (fun φ => φ.hom g) hcat

private abbrev P2 := MvPolynomial (Fin 2) ℚ

private noncomputable def evalP0 : P →+* P2 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun | .x => MvPolynomial.X 0 | .y => MvPolynomial.X 1 | .c _ => 0)

private noncomputable def pi0 : R →+* P2 :=
  Ideal.Quotient.lift relIdeal evalP0 (by
    intro p hp
    refine Submodule.span_induction (fun _ ⟨n, hn⟩ => by subst hn; simp [evalP0])
      (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun a _ _ hb => by simp [hb]) hp)

private noncomputable def evalRees0 : reesAlgebra I →+* P2 :=
  (Polynomial.eval₂RingHom pi0 1).comp (Subalgebra.val (reesAlgebra I)).toRingHom

private lemma evalRees0_x1 : evalRees0 x1.1 = MvPolynomial.X 0 := by
  change Polynomial.eval₂ pi0 1 (monomial 1 rx) = MvPolynomial.X 0
  simp [rx, mkR, pi0, evalP0]

private lemma evalRees0_y1 : evalRees0 y1.1 = MvPolynomial.X 1 := by
  change Polynomial.eval₂ pi0 1 (monomial 1 ry) = MvPolynomial.X 1
  simp [ry, mkR, pi0, evalP0]

private lemma mvpoly_x_dvd_of_mul_y_pow {a b : P2} {d e : ℕ}
    (h : a * MvPolynomial.X 1 ^ e = b * MvPolynomial.X 0 ^ d) :
    MvPolynomial.X 0 ^ d ∣ a := by
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, m 0 < d → MvPolynomial.coeff m a = 0 := by
    intro m hm
    have h1 : MvPolynomial.coeff (m + Finsupp.single 1 e) (a * MvPolynomial.X 1 ^ e) =
        MvPolynomial.coeff m a := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial]
      simp
    have h2 : MvPolynomial.coeff (m + Finsupp.single 1 e) (b * MvPolynomial.X 0 ^ d) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial]
      by_cases hle : Finsupp.single 0 d ≤ m + Finsupp.single 1 e
      · exfalso
        have h0 := hle 0
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
        omega
      · rw [MvPolynomial.coeff_mul_monomial']
        exact if_neg hle
    rw [← h1, h, h2]
  refine ⟨∑ m ∈ a.support, MvPolynomial.monomial (m - Finsupp.single 0 d) (a.coeff m), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [MvPolynomial.as_sum a]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hge : d ≤ m 0 := by
    by_contra hlt
    push Not at hlt
    exact (MvPolynomial.mem_support_iff.mp hm) (hcoeff m hlt)
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  refine congr_arg (fun e => MvPolynomial.monomial e (a.coeff m)) ?_
  ext i
  fin_cases i
  · simp [hge]
  · simp

private abbrev P3 := MvPolynomial (Fin 3) ℚ
private noncomputable def relN : Ideal P3 := Ideal.span {MvPolynomial.X 1 ^ 2}
private abbrev QN := P3 ⧸ relN
private noncomputable def mkQN : P3 →+* QN := Ideal.Quotient.mk relN

private noncomputable def evalPN (N : ℕ) : P →+* QN :=
  MvPolynomial.eval₂Hom (mkQN.comp MvPolynomial.C)
    (fun | .x => mkQN (MvPolynomial.X 0)
         | .y => mkQN (MvPolynomial.X 1)
         | .c n => if n = N then mkQN (MvPolynomial.X 2) else 0)

private noncomputable def piN (N : ℕ) : R →+* QN :=
  Ideal.Quotient.lift relIdeal (evalPN N) (by
    intro p hp
    refine Submodule.span_induction (fun _ ⟨n, hn⟩ => ?_)
      (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun a _ _ hb => by simp [hb]) hp
    subst hn
    simp only [evalPN, map_mul, map_pow, MvPolynomial.eval₂Hom_X']
    split_ifs with h
    · have hy2 : mkQN (MvPolynomial.X 1) ^ 2 = 0 := by
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [hy2, mul_zero, zero_mul]
    · simp)

private noncomputable def evalReesN (N : ℕ) : reesAlgebra I →+* QN :=
  (Polynomial.eval₂RingHom (piN N) 1).comp (Subalgebra.val (reesAlgebra I)).toRingHom

private lemma evalReesN_x1 (N : ℕ) : evalReesN N x1.1 = mkQN (MvPolynomial.X 0) := by
  change Polynomial.eval₂ (piN N) 1 (monomial 1 rx) = mkQN (MvPolynomial.X 0)
  simp [rx, mkR, piN, evalPN]

private noncomputable def liftLocN (N : ℕ) :
    Localization.Away x1.1 →+* Localization.Away (evalReesN N x1.1) :=
  IsLocalization.Away.lift x1.1
    (g := (algebraMap QN (Localization.Away (evalReesN N x1.1))).comp (evalReesN N))
    (by
      rw [RingHom.comp_apply]
      exact IsLocalization.Away.algebraMap_isUnit (evalReesN N x1.1))

private noncomputable def liftAwayN (N : ℕ) :
    HomogeneousLocalization.Away (reesGrade I) x1.1 →+*
      Localization.Away (evalReesN N x1.1) where
  toFun z := liftLocN N z.val
  map_one' := by rw [HomogeneousLocalization.val_one, map_one]
  map_mul' a b := by rw [HomogeneousLocalization.val_mul, map_mul]
  map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
  map_add' a b := by rw [HomogeneousLocalization.val_add, map_add]

private noncomputable def incl2to3 : P2 →+* QN :=
  MvPolynomial.eval₂Hom (mkQN.comp MvPolynomial.C)
    (fun | 0 => mkQN (MvPolynomial.X 0) | 1 => mkQN (MvPolynomial.X 1))

private lemma c_n_y_div_x_not_integral (N : ℕ) (p : QN) :
    Localization.mk (evalReesN N (cny1 N).1) ⟨evalReesN N x1.1, Submonoid.mem_powers _⟩ ≠
      algebraMap QN (Localization.Away (evalReesN N x1.1)) p := by
  intro heq
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at heq
  rcases heq with ⟨⟨_, k, rfl⟩, hk⟩
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
  have hcN : evalReesN N (cny1 N).1 = mkQN (MvPolynomial.X 2 * MvPolynomial.X 1) := by
    change Polynomial.eval₂ (piN N) 1 (monomial 1 (rc N * ry)) = _
    simp [rc, ry, mkR, piN, evalPN]
  rw [evalReesN_x1, hcN] at hk
  simp only [OneMemClass.coe_one, one_mul] at hk
  have hmem : MvPolynomial.X 0 ^ k * (MvPolynomial.X 2 * MvPolynomial.X 1) -
      MvPolynomial.X 0 ^ k * (MvPolynomial.X 0 * q) ∈ relN := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_mul, map_pow]
    exact sub_eq_zero.mpr hk
  rw [relN, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨u, hu⟩
  let m : Fin 3 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 1 + Finsupp.single 2 1
  have hL : MvPolynomial.coeff m ((MvPolynomial.X 0 ^ k * (MvPolynomial.X 2 * MvPolynomial.X 1) -
      MvPolynomial.X 0 ^ k * (MvPolynomial.X 0 * q)) : P3) = 1 := by
    rw [MvPolynomial.coeff_sub]
    have h1 : MvPolynomial.coeff m ((MvPolynomial.X 0 ^ k * (MvPolynomial.X 2 * MvPolynomial.X 1)) : P3) = 1 := by
      have heq1 : (MvPolynomial.X 0 ^ k * (MvPolynomial.X 2 * MvPolynomial.X 1) : P3) =
          MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
        simp [m, add_assoc, add_comm]
      rw [heq1, MvPolynomial.coeff_monomial]
      simp
    have h2 : MvPolynomial.coeff m ((MvPolynomial.X 0 ^ k * (MvPolynomial.X 0 * q)) : P3) = 0 := by
      rw [← mul_assoc, ← pow_succ, mul_comm (MvPolynomial.X 0 ^ (k + 1)),
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      apply if_neg
      intro hle
      have h0 := hle 0
      simp [m] at h0
    rw [h1, h2, sub_zero]
  have hR : MvPolynomial.coeff m (MvPolynomial.X 1 ^ 2 * u) = 0 := by
    rw [mul_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    apply if_neg
    intro hle
    have h1 := hle 1
    simp [m] at h1
  rw [hu] at hL
  linarith

private noncomputable def varIdx : Var → ℕ
  | .c n => n + 1
  | _ => 0

private lemma piN_eq_incl2to3_of_notMem (N : ℕ) (p : P) (hp : .c N ∉ p.vars) :
    piN N (mkR p) = incl2to3 (pi0 (mkR p)) := by
  change evalPN N p = incl2to3 (evalP0 p)
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [evalPN, evalP0, incl2to3, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    MvPolynomial.eval₂_C, map_mul, map_finsuppProd, map_pow, RingHom.coe_comp, Function.comp_apply]
  congr 1
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun v hv => ?_
  rcases v with _ | _ | k
  · simp
  · simp
  · have hne : k ≠ N := fun hkn =>
      hp ((MvPolynomial.mem_vars (.c N)).mpr ⟨m, hm, hkn ▸ hv⟩)
    simp [hne]

private lemma map_mk_mul_den {A B : Type*} [CommRing A] [CommRing B] (f : A)
    (g : Localization.Away f →+* B) (num : A) (den : Submonoid.powers f) :
    g (Localization.mk num den) * g (algebraMap A _ den.1) = g (algebraMap A _ num) := by
  rw [← map_mul, Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec']

private lemma liftLocN_mk (N : ℕ) (num : reesAlgebra I) (den : Submonoid.powers x1.1) :
    liftLocN N (Localization.mk num den) =
      Localization.mk (evalReesN N num)
        ⟨evalReesN N den.1, by
          rcases den.2 with ⟨k, hk⟩
          dsimp only at hk
          exact ⟨k, by dsimp only; rw [← map_pow, hk]⟩⟩ := by
  simp only [Localization.mk_eq_mk']
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  have h1 := map_mk_mul_den x1.1 (liftLocN N) num den
  have hlift : ∀ a : reesAlgebra I,
      liftLocN N (algebraMap (reesAlgebra I) (Localization.Away x1.1) a) =
        algebraMap QN (Localization.Away (evalReesN N x1.1)) (evalReesN N a) := fun a => by
    rw [liftLocN, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  rw [hlift, hlift, Localization.mk_eq_mk'] at h1
  exact h1

private lemma val_fromZeroRingHom {A : Type} [CommRing A] {σ : Type}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (x : Submonoid A) (r : 𝒜 0) :
    (HomogeneousLocalization.fromZeroRingHom 𝒜 x r).val =
      algebraMap A (Localization x) r.1 := by
  change (HomogeneousLocalization.mk ⟨0, r, ⟨1, SetLike.one_mem_graded _⟩, x.one_mem⟩).val = _
  rw [HomogeneousLocalization.val_mk]
  exact Localization.mk_one_eq_algebraMap r.1

private lemma awayLift_mul_den {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : A)
    (g : A →+* B) (hg : IsUnit (g f)) (φ : B →+* C) (num : A) (den : Submonoid.powers f) :
    φ (Localization.awayLift g f hg (Localization.mk num den)) * φ (g den.1) = φ (g num) := by
  have h := map_mk_mul_den f (φ.comp (Localization.awayLift g f hg)) num den
  simp only [RingHom.comp_apply, Localization.awayLift, IsLocalization.Away.lift_eq] at h
  exact h

private noncomputable def toFrac0 : reesAlgebra I →+* FractionRing P2 :=
  (algebraMap P2 (FractionRing P2)).comp evalRees0

private lemma toFrac0_unit (u : Submonoid.powers (x1.1 * y1.1)) : IsUnit (toFrac0 u.1) := by
  rcases u with ⟨u, k, rfl⟩
  have hne : evalRees0 (x1.1 * y1.1) ≠ 0 := by
    rw [map_mul, evalRees0_x1, evalRees0_y1]
    exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  rw [map_pow]
  exact (isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hne))).pow k

private noncomputable def liftXY : Localization.Away (x1.1 * y1.1) →+* FractionRing P2 :=
  IsLocalization.lift toFrac0_unit

private lemma liftXY_algebraMap (a : reesAlgebra I) :
    liftXY (algebraMap (reesAlgebra I) (Localization.Away (x1.1 * y1.1)) a) = toFrac0 a :=
  IsLocalization.lift_eq toFrac0_unit a

private lemma resAway_evalRees0_dvd (g : (Proj (reesGrade I)).presheaf.obj (op ⊤))
    (zg : HomogeneousLocalization.NumDenSameDeg (reesGrade I) (.powers x1.1))
    (hx : HomogeneousLocalization.mk zg = resAway x1 one_pos g)
    {d : ℕ} (hd : x1.1 ^ d = zg.den.1) :
    MvPolynomial.X 0 ^ d ∣ evalRees0 zg.num.1 := by
  obtain ⟨yg, hy⟩ := HomogeneousLocalization.mk_surjective (resAway y1 one_pos g)
  have hxy := awayMap_resAway g
  rw [← hx, ← hy] at hxy
  have hval := congr_arg HomogeneousLocalization.val hxy
  rw [HomogeneousLocalization.val_awayMap, HomogeneousLocalization.val_awayMap,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk] at hval
  have hφ := congr_arg liftXY hval
  obtain ⟨e, he⟩ := yg.den_mem
  have hx_unit : IsUnit (algebraMap (reesAlgebra I) (Localization.Away (x1.1 * y1.1)) x1.1) :=
    isUnit_of_mul_isUnit_left (by
      rw [← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit (x1.1 * y1.1))
  have hy_unit : IsUnit (algebraMap (reesAlgebra I) (Localization.Away (x1.1 * y1.1)) y1.1) :=
    isUnit_of_mul_isUnit_right (by
      rw [← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit (x1.1 * y1.1))
  have hdiv_x := awayLift_mul_den x1.1
    (algebraMap (reesAlgebra I) (Localization.Away (x1.1 * y1.1))) hx_unit liftXY zg.num.1
    ⟨zg.den.1, zg.den_mem⟩
  rw [liftXY_algebraMap, liftXY_algebraMap] at hdiv_x
  have hdiv_y := awayLift_mul_den y1.1
    (algebraMap (reesAlgebra I) (Localization.Away (x1.1 * y1.1))) hy_unit liftXY yg.num.1
    ⟨yg.den.1, yg.den_mem⟩
  rw [liftXY_algebraMap, liftXY_algebraMap] at hdiv_y
  have hmul : algebraMap P2 (FractionRing P2) (evalRees0 zg.num.1 * MvPolynomial.X 1 ^ e) =
      algebraMap P2 (FractionRing P2) (evalRees0 yg.num.1 * MvPolynomial.X 0 ^ d) := by
    have hzd : toFrac0 zg.den.1 = algebraMap P2 (FractionRing P2) (MvPolynomial.X 0 ^ d) := by
      simp [toFrac0, ← hd, map_pow, evalRees0_x1]
    have hye : toFrac0 yg.den.1 = algebraMap P2 (FractionRing P2) (MvPolynomial.X 1 ^ e) := by
      simp [toFrac0, ← he, map_pow, evalRees0_y1]
    rw [map_mul, map_mul, ← hzd, ← hye]
    change toFrac0 zg.num.1 * toFrac0 yg.den.1 = toFrac0 yg.num.1 * toFrac0 zg.den.1
    rw [← hdiv_x, ← hdiv_y, hφ]
    exact mul_right_comm _ _ _
  exact mvpoly_x_dvd_of_mul_y_pow (IsFractionRing.injective P2 (FractionRing P2) hmul)

private lemma resAway_section_integral (g : (Proj (reesGrade I)).presheaf.obj (op ⊤))
    (zg : HomogeneousLocalization.NumDenSameDeg (reesGrade I) (.powers x1.1))
    (hx : HomogeneousLocalization.mk zg = resAway x1 one_pos g)
    (N : ℕ)
    (hN : ∀ k ∈ zg.num.1.1.support, .c N ∉ (zg.num.1.1.coeff k).out.vars) :
    ∃ q : QN, liftAwayN N (resAway x1 one_pos g) =
      algebraMap QN (Localization.Away (evalReesN N x1.1)) q := by
  classical
  obtain ⟨d, hd⟩ := zg.den_mem
  obtain ⟨q, hq⟩ := resAway_evalRees0_dvd g zg hx hd
  refine ⟨incl2to3 q, ?_⟩
  have hevalN : evalReesN N zg.num.1 = evalReesN N x1.1 ^ d * incl2to3 q := by
    have heval : evalReesN N zg.num.1 = incl2to3 (evalRees0 zg.num.1) := by
      change Polynomial.eval₂ (piN N) 1 zg.num.1.1 =
        incl2to3 (Polynomial.eval₂ pi0 1 zg.num.1.1)
      rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [one_pow, mul_one]
      rw [← Quotient.out_eq (zg.num.1.1.coeff k)]
      exact piN_eq_incl2to3_of_notMem N _ (hN k hk)
    rw [heval, hq, map_mul, map_pow, evalReesN_x1]
    simp [incl2to3]
  rw [← hx]
  change liftLocN N (HomogeneousLocalization.val (HomogeneousLocalization.mk zg)) = _
  rw [HomogeneousLocalization.val_mk, liftLocN_mk, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, ← hd, map_pow, hevalN]

private lemma liftAwayN_fromZero (N : ℕ) (r : R) :
    liftAwayN N (HomogeneousLocalization.fromZeroRingHom (reesGrade I) (.powers x1.1)
        (reesZeroHom I r)) =
      algebraMap QN (Localization.Away (evalReesN N x1.1)) (piN N r) := by
  change liftLocN N (HomogeneousLocalization.fromZeroRingHom (reesGrade I) (.powers x1.1)
    (reesZeroHom I r)).val = _
  rw [val_fromZeroRingHom, liftLocN, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  congr 1
  change Polynomial.eval₂ (piN N) 1 (C r) = piN N r
  exact Polynomial.eval₂_C _ _

private lemma liftAwayN_resAway_smul_integral
    (S : Finset ((Proj (reesGrade I)).presheaf.obj (op ⊤)))
    (g : (Proj (reesGrade I)).presheaf.obj (op ⊤)) (hg : g ∈ S) (c : R) :
    let zg (h : (Proj (reesGrade I)).presheaf.obj (op ⊤)) :=
      (HomogeneousLocalization.mk_surjective (resAway x1 one_pos h)).choose
    let N : ℕ := 1 + S.sup fun h => (zg h).num.1.1.support.sup fun k =>
      ((zg h).num.1.1.coeff k).out.vars.sup varIdx
    ∃ q : QN,
      liftAwayN N (resAway x1 one_pos (mainHom I c * g)) =
      algebraMap QN (Localization.Away (evalReesN N x1.1)) q := by
  classical
  intro zg N
  have hg_int := resAway_section_integral g (zg g)
    (HomogeneousLocalization.mk_surjective (resAway x1 one_pos g)).choose_spec N (by
    intro k hk hmem
    have hle1 : varIdx (.c N) ≤ ((zg g).num.1.1.coeff k).out.vars.sup varIdx :=
      Finset.le_sup hmem
    have hle2 : ((zg g).num.1.1.coeff k).out.vars.sup varIdx ≤
        (zg g).num.1.1.support.sup fun k =>
          ((zg g).num.1.1.coeff k).out.vars.sup varIdx :=
      Finset.le_sup (f := fun k =>
        ((zg g).num.1.1.coeff k).out.vars.sup varIdx) hk
    have hle3 : (zg g).num.1.1.support.sup (fun k =>
          ((zg g).num.1.1.coeff k).out.vars.sup varIdx) ≤
        S.sup fun h => (zg h).num.1.1.support.sup fun k =>
          ((zg h).num.1.1.coeff k).out.vars.sup varIdx :=
      Finset.le_sup (f := fun h =>
        (zg h).num.1.1.support.sup fun k =>
          ((zg h).num.1.1.coeff k).out.vars.sup varIdx) hg
    dsimp [varIdx] at hle1
    omega)
  rcases hg_int with ⟨q, hq⟩
  refine ⟨piN N c * q, ?_⟩
  rw [map_mul, map_mul, resAway_algebraMap x1 one_pos c, hq, map_mul, liftAwayN_fromZero]

private lemma liftAwayN_mk_cny1 (N : ℕ) :
    liftAwayN N (HomogeneousLocalization.mk ⟨1, cny1 N, x1, Submonoid.mem_powers _⟩) =
      Localization.mk (evalReesN N (cny1 N).1)
        ⟨evalReesN N x1.1, Submonoid.mem_powers _⟩ := by
  change liftLocN N (HomogeneousLocalization.val _) = _
  rw [HomogeneousLocalization.val_mk, liftLocN_mk]

private lemma not_finite_ring {A : Type} [CommRing A] (φ : R →+* A)
    (f : A →+* HomogeneousLocalization.Away (reesGrade I) x1.1)
    (hsec : ∀ n : ℕ, ∃ s : A, f s =
      HomogeneousLocalization.mk ⟨1, cny1 n, x1, Submonoid.mem_powers _⟩)
    (hsmul : ∀ (S : Finset A) (g : A), g ∈ S → ∀ c : R,
      let zg (h : A) := (HomogeneousLocalization.mk_surjective (f h)).choose
      let N : ℕ := 1 + S.sup fun h => (zg h).num.1.1.support.sup fun k =>
        ((zg h).num.1.1.coeff k).out.vars.sup varIdx
      ∃ q : QN, liftAwayN N (f (φ c * g)) =
        algebraMap QN (Localization.Away (evalReesN N x1.1)) q)
    (hfin : letI : Algebra R A := RingHom.toAlgebra φ; Module.Finite R A) : False := by
  classical
  let : Algebra R A := RingHom.toAlgebra φ
  obtain ⟨S, hS⟩ := hfin.fg_top
  let zg (g : A) := (HomogeneousLocalization.mk_surjective (f g)).choose
  let N : ℕ := 1 + S.sup fun g => (zg g).num.1.1.support.sup fun k =>
    ((zg g).num.1.1.coeff k).out.vars.sup varIdx
  obtain ⟨sN, hsN⟩ := hsec N
  have hspan : sN ∈ Submodule.span R (S : Set A) := by
    rw [hS]; trivial
  rw [Submodule.mem_span_finset] at hspan
  rcases hspan with ⟨coeff, hcoeff⟩
  have hres := congr_arg (fun s => liftAwayN N (f s)) hcoeff.2.symm
  rw [hsN, liftAwayN_mk_cny1, map_sum, map_sum] at hres
  have hRHS : ∀ g ∈ S, ∃ q : QN,
      liftAwayN N (f (coeff g • g)) = algebraMap QN _ q := fun g hg => by
    rw [Algebra.smul_def]
    exact hsmul S g hg (coeff g)
  choose q hq using hRHS
  have hsum : ∑ g ∈ S, liftAwayN N (f (coeff g • g)) =
      algebraMap QN _ (∑ g ∈ S, (if hg : g ∈ S then q g hg else 0)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hq g hg, dif_pos hg]
  rw [hsum] at hres
  exact c_n_y_div_x_not_integral N _ hres

end OMA.P_mo_491169

open OMA.S_mo_491169 AlgebraicGeometry Opposite CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491169.main) := fun hmain =>
  OMA.P_mo_491169.not_finite_ring
    (OMA.P_mo_491169.mainHom OMA.P_mo_491169.I)
    (OMA.P_mo_491169.resAway OMA.P_mo_491169.x1 one_pos)
    (fun n => ⟨OMA.P_mo_491169.globalSec n, OMA.P_mo_491169.resAway_globalSec_x1 n⟩)
    (fun S g hg c => OMA.P_mo_491169.liftAwayN_resAway_smul_integral S g hg c)
    (hmain OMA.P_mo_491169.R OMA.P_mo_491169.I OMA.P_mo_491169.I_fg)
