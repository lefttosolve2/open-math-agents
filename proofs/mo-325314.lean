import OMAStatements.S_mo_325314
import Mathlib

/-!
# Disproof of MathOverflow 325314: Universal Property of the Zariski-Riemann Space

Source: https://mathoverflow.net/questions/325314

We refute the statement for `k = ℚ` and `K = ℚ(x, y) = FractionRing (MvPolynomial (Fin 2) ℚ)`
using the smooth integral affine generalized model `X = Spec ℚ[x, y]`:
1. `IsUniversalInitial ℚ K` fails: the total-degree valuation subring `V_∞` at infinity contains
   `ℚ` but does not contain `x`, whereas any `K`-compatible morphism `ZR(K/ℚ) ⟶ Spec ℚ[x, y]`
   would pull back the global section `x ∈ Γ(Spec ℚ[x, y], ⊤)` to a global section of `ZR(K/ℚ)`
   whose constant value `x` must lie in every valuation subring of `K` containing `ℚ`.
2. `IsUniversalTerminal ℚ K` fails: for any `K`-compatible morphism `Spec ℚ[x, y] ⟶ ZR(K/ℚ)`,
   the image `V` of the origin `(x, y)` is a valuation subring of `K` containing either `x/y` or
   `y/x`; pulling back the corresponding constant section and specializing from `(x, y)` to the
   generic point `(0)` forces `X i * b = X j * a` in `ℚ[x, y]` with `b(0, 0) ≠ 0`, impossible by
   comparing the coefficient of `X i`.
-/

namespace OMA_mo_325314_Proof

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite OMA.S_mo_325314

private abbrev R : Type := MvPolynomial (Fin 2) ℚ
private abbrev K : Type := FractionRing R

private noncomputable def xR : R := MvPolynomial.X 0
private noncomputable def yR : R := MvPolynomial.X 1
private noncomputable def xK : K := algebraMap R K xR
private noncomputable def yK : K := algebraMap R K yR

/-! ### Step 1: `K = ℚ(x, y)` is finitely generated over `ℚ` of finite transcendence degree -/

private lemma algebraMap_C (a : ℚ) : algebraMap R K (MvPolynomial.C a) = algebraMap ℚ K a :=
  (IsScalarTower.algebraMap_apply ℚ R K a).symm

private lemma algebraMap_mem_adjoin_xy (f : R) :
    algebraMap R K f ∈ IntermediateField.adjoin ℚ ({xK, yK} : Set K) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [algebraMap_C]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · exact IntermediateField.subset_adjoin ℚ ({xK, yK} : Set K) (by simp [xK, xR])
    · exact IntermediateField.subset_adjoin ℚ ({xK, yK} : Set K) (by simp [yK, yR])

private lemma top_fg_K : (⊤ : IntermediateField ℚ K).FG := by
  refine ⟨{xK, yK}, ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
  dsimp only
  rw [IsFractionRing.mk'_eq_div]
  have hS : (({xK, yK} : Finset K) : Set K) = ({xK, yK} : Set K) := by simp
  rw [hS]
  exact div_mem (algebraMap_mem_adjoin_xy a) (algebraMap_mem_adjoin_xy b)

private lemma algebraMap_mem_algAdjoin_xy (f : R) :
    algebraMap R K f ∈ Algebra.adjoin ℚ ({xK, yK} : Set K) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [algebraMap_C]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · exact Algebra.subset_adjoin (by simp [xK, xR])
    · exact Algebra.subset_adjoin (by simp [yK, yR])

private lemma trdeg_K_lt_aleph0 : Algebra.trdeg ℚ K < Cardinal.aleph0 := by
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin ℚ ({xK, yK} : Set K)) K := by
    refine ⟨fun z => ?_⟩
    obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : algebraMap R K b ≠ 0 := by
      intro h
      exact hb0 (IsFractionRing.injective R K (by simpa using h))
    let b' : Algebra.adjoin ℚ ({xK, yK} : Set K) :=
      ⟨algebraMap R K b, algebraMap_mem_algAdjoin_xy b⟩
    let a' : Algebra.adjoin ℚ ({xK, yK} : Set K) :=
      ⟨algebraMap R K a, algebraMap_mem_algAdjoin_xy a⟩
    refine ⟨Polynomial.C b' * Polynomial.X - Polynomial.C a', ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
      exact hbK (congrArg Subtype.val hc)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change algebraMap R K b * IsLocalization.mk' K a ⟨b, hb⟩ - algebraMap R K a = 0
      rw [IsFractionRing.mk'_eq_div, mul_div_cancel₀ _ hbK, sub_self]
  have hle : Algebra.trdeg ℚ K ≤ Cardinal.mk ({xK, yK} : Set K) :=
    @Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ K _ _ _ ({xK, yK} : Set K) _ hAlg
  have hfin : ({xK, yK} : Set K).Finite := Set.toFinite _
  have hFinInst : Finite ({xK, yK} : Set K) := hfin.to_subtype
  exact lt_of_le_of_lt hle (@Cardinal.lt_aleph0_of_finite _ hFinInst)

/-! ### Step 2: `Spec ℚ[x, y]` is a generalized model of `K/ℚ` -/

private noncomputable def etaPt : ↑(Spec (CommRingCat.of R)).toTopCat :=
  ⟨⊥, Ideal.isPrime_bot⟩

private lemma etaPt_mem_of_nonempty (U : Opens (Spec (CommRingCat.of R)).toLocallyRingedSpace)
    (hU : (U : Set (Spec (CommRingCat.of R)).toLocallyRingedSpace).Nonempty) :
    etaPt ∈ U := by
  obtain ⟨p, hp⟩ := hU
  have hbasis := PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ := hbasis.mem_nhds_iff.mp (U.isOpen.mem_nhds hp)
  apply hfU
  show f ∉ (⊥ : Ideal R)
  intro hf0
  rw [Ideal.mem_bot] at hf0
  subst hf0
  exact hpf (Ideal.zero_mem _)

private lemma bot_primeCompl_eq_nonZeroDivisors :
    (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
  ext f
  simp [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero]

private noncomputable def specStalkToK :
    (Spec (CommRingCat.of R)).presheaf.stalk etaPt ≅ CommRingCat.of K := by
  letI : Algebra R ↑((Spec (CommRingCat.of R)).presheaf.stalk etaPt) :=
    AlgebraicGeometry.StructureSheaf.stalkAlgebra R etaPt
  have hloc : IsLocalization (nonZeroDivisors R)
      ↑((Spec (CommRingCat.of R)).presheaf.stalk etaPt) := by
    rw [← bot_primeCompl_eq_nonZeroDivisors]
    exact AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk R etaPt
  letI : IsLocalization (nonZeroDivisors R)
      ↑((Spec (CommRingCat.of R)).presheaf.stalk etaPt) := hloc
  let e : ↑((Spec (CommRingCat.of R)).presheaf.stalk etaPt) ≃ₐ[R] K :=
    IsLocalization.algEquiv (nonZeroDivisors R) _ K
  exact RingEquiv.toCommRingCatIso e.toRingEquiv

private lemma specStalkToK_toStalk (r : R) :
    specStalkToK.hom.hom ((AlgebraicGeometry.StructureSheaf.toStalk R etaPt).hom r) =
      algebraMap R K r := by
  let _ : Algebra R ↑((Spec (CommRingCat.of R)).presheaf.stalk etaPt) :=
    AlgebraicGeometry.StructureSheaf.stalkAlgebra R etaPt
  have hloc : IsLocalization (nonZeroDivisors R)
      ↑((Spec (CommRingCat.of R)).presheaf.stalk etaPt) := by
    rw [← bot_primeCompl_eq_nonZeroDivisors]
    exact AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk R etaPt
  exact (@IsLocalization.algEquiv R _ (nonZeroDivisors R)
    ↑((Spec (CommRingCat.of R)).presheaf.stalk etaPt) _ _ hloc K _ _ _).commutes r

private noncomputable def specColimToStalkCocone :
    Limits.Cocone (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace) where
  pt := (Spec (CommRingCat.of R)).presheaf.stalk etaPt
  ι :=
    { app := fun U =>
        (Spec (CommRingCat.of R)).presheaf.germ U.unop.1 etaPt
          (etaPt_mem_of_nonempty U.unop.1 U.unop.2)
      naturality := fun _ V f =>
        (TopCat.Presheaf.germ_res (Spec (CommRingCat.of R)).presheaf
          (homOfLE (leOfHom f.unop)) etaPt
          (etaPt_mem_of_nonempty V.unop.1 V.unop.2)).trans (Category.comp_id _).symm }

private noncomputable def specStalkToColimCocone :
    Limits.Cocone ((OpenNhds.inclusion etaPt).op ⋙ (Spec (CommRingCat.of R)).presheaf) where
  pt := Limits.colimit (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace)
  ι :=
    { app := fun U =>
        Limits.colimit.ι (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace)
          (op ⟨U.unop.1, ⟨etaPt, U.unop.2⟩⟩)
      naturality := fun U V f =>
        let U' : NonemptyOpens (Spec (CommRingCat.of R)).toLocallyRingedSpace :=
          ⟨U.unop.1, ⟨etaPt, U.unop.2⟩⟩
        let V' : NonemptyOpens (Spec (CommRingCat.of R)).toLocallyRingedSpace :=
          ⟨V.unop.1, ⟨etaPt, V.unop.2⟩⟩
        let hle : V' ≤ U' := leOfHom f.unop
        (Limits.colimit.w
          (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace)
          (homOfLE hle).op).trans (Category.comp_id _).symm }

private noncomputable def specColimIsoStalk :
    Limits.colimit (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace) ≅
      (Spec (CommRingCat.of R)).presheaf.stalk etaPt where
  hom := Limits.colimit.desc _ specColimToStalkCocone
  inv := Limits.colimit.desc _ specStalkToColimCocone
  hom_inv_id := by
    apply Limits.colimit.hom_ext
    intro U
    exact (Limits.colimit.ι_desc_assoc specColimToStalkCocone U
        (Limits.colimit.desc _ specStalkToColimCocone)).trans
      ((Limits.colimit.ι_desc specStalkToColimCocone
          (op ⟨U.unop.1, etaPt_mem_of_nonempty U.unop.1 U.unop.2⟩)).trans
        (Category.comp_id _).symm)
  inv_hom_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hU
    exact (Limits.colimit.ι_desc_assoc specStalkToColimCocone (op ⟨U, hU⟩)
        (Limits.colimit.desc _ specColimToStalkCocone)).trans
      ((Limits.colimit.ι_desc specColimToStalkCocone (op ⟨U, ⟨etaPt, hU⟩⟩)).trans
        (Category.comp_id _).symm)

private noncomputable def specColimIsoK :
    Limits.colimit (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace) ≅
      CommRingCat.of K :=
  specColimIsoStalk ≪≫ specStalkToK

private lemma specColimIsoK_top_apply (r : R) :
    (specColimIsoK.hom.hom
      ((Limits.colimit.ι (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace)
        (op ⟨⊤, ⟨etaPt, trivial⟩⟩)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))) = algebraMap R K r := by
  let Utop : NonemptyOpens (Spec (CommRingCat.of R)).toLocallyRingedSpace :=
    ⟨⊤, ⟨etaPt, trivial⟩⟩
  let A := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  let B := Limits.colimit.ι
    (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace) (op Utop)
  let C := specColimIsoStalk.hom
  let D := specStalkToK.hom
  have h1 : B ≫ C = (Spec (CommRingCat.of R)).presheaf.germ ⊤ etaPt trivial :=
    Limits.colimit.ι_desc specColimToStalkCocone (op Utop)
  have h2 :
      A ≫ (Spec (CommRingCat.of R)).presheaf.germ ⊤ etaPt trivial =
        AlgebraicGeometry.StructureSheaf.toStalk R etaPt := by
    dsimp [A]
    rw [Scheme.ΓSpecIso_inv]
    rfl
  have hcomp : A ≫ B ≫ (C ≫ D) = AlgebraicGeometry.StructureSheaf.toStalk R etaPt ≫ D := by
    have ha : A ≫ B ≫ (C ≫ D) = (A ≫ (B ≫ C)) ≫ D :=
      (congrArg (fun f => A ≫ f) (Category.assoc B C D).symm).trans
        (Category.assoc A (B ≫ C) D).symm
    exact ha.trans ((congrArg (fun f => (A ≫ f) ≫ D) h1).trans (congrArg (· ≫ D) h2))
  have happ := congrArg (fun f => f.hom r) hcomp
  exact happ.trans (specStalkToK_toStalk r)

private noncomputable def affModel : GeneralizedModel ℚ K where
  scheme := Spec (CommRingCat.of R)
  struct := Spec.map (CommRingCat.ofHom (algebraMap ℚ R))
  nonempty := ⟨etaPt, trivial⟩
  colimIso := specColimIsoK
  colimIso_comm := by
    ext c
    dsimp [structToColimit]
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℚ R))
    have hnat_app := congrArg (fun f => f.hom c) hnat
    have htop :
        ((Spec.map (CommRingCat.ofHom (algebraMap ℚ R))).toLRSHom.c.app (op ⊤)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom c) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (algebraMap ℚ R c) :=
      hnat_app.symm
    change specColimIsoK.hom.hom
      ((Limits.colimit.ι (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace)
        (op ⟨⊤, ⟨etaPt, trivial⟩⟩)).hom
        (((Spec.map (CommRingCat.ofHom (algebraMap ℚ R))).toLRSHom.c.app (op ⊤)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom c))) = algebraMap ℚ K c
    rw [htop, specColimIsoK_top_apply]
    exact (IsScalarTower.algebraMap_apply ℚ R K c).symm

/-! ### Step 3: Degree valuation subring `V_∞` refutes `IsUniversalInitial ℚ K` -/

private def degValCarrier : Set K :=
  { z : K | ∃ (p q : R), q ≠ 0 ∧ z = algebraMap R K p / algebraMap R K q ∧
      (p = 0 ∨ p.totalDegree ≤ q.totalDegree) }

private lemma degVal_mul_deg {p q r : R} (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : p = 0 ∨ p.totalDegree ≤ q.totalDegree) :
    (p * r).totalDegree ≤ (q * r).totalDegree := by
  rcases hpq with rfl | hdeg
  · simp
  · by_cases hp0 : p = 0
    · simp [hp0]
    · rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hr,
          MvPolynomial.totalDegree_mul_of_isDomain hq hr]
      exact Nat.add_le_add_right hdeg _

private noncomputable def degValSubring : ValuationSubring K where
  carrier := degValCarrier
  zero_mem' := ⟨0, 1, one_ne_zero, by simp, Or.inl rfl⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp, Or.inr le_rfl⟩
  neg_mem' := by
    rintro z ⟨p, q, hq, rfl, hpq⟩
    refine ⟨-p, q, hq, by simp [neg_div], ?_⟩
    rcases hpq with rfl | hdeg
    · exact Or.inl neg_zero
    · right; simpa using hdeg
  mul_mem' := by
    rintro z₁ z₂ ⟨p₁, q₁, hq₁, rfl, hpq₁⟩ ⟨p₂, q₂, hq₂, rfl, hpq₂⟩
    refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_, ?_⟩
    · simp [map_mul, div_mul_div_comm]
    · rcases hpq₁ with rfl | h1
      · exact Or.inl (zero_mul _)
      · rcases hpq₂ with rfl | h2
        · exact Or.inl (mul_zero _)
        · by_cases hp1 : p₁ = 0
          · exact Or.inl (by simp [hp1])
          · by_cases hp2 : p₂ = 0
            · exact Or.inl (by simp [hp2])
            · right
              rw [MvPolynomial.totalDegree_mul_of_isDomain hp1 hp2,
                  MvPolynomial.totalDegree_mul_of_isDomain hq₁ hq₂]
              exact Nat.add_le_add h1 h2
  add_mem' := by
    rintro z₁ z₂ ⟨p₁, q₁, hq₁, rfl, hpq₁⟩ ⟨p₂, q₂, hq₂, rfl, hpq₂⟩
    have hq₁K : algebraMap R K q₁ ≠ 0 := fun h =>
      hq₁ (IsFractionRing.injective R K (by simpa using h))
    have hq₂K : algebraMap R K q₂ ≠ 0 := fun h =>
      hq₂ (IsFractionRing.injective R K (by simpa using h))
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_, ?_⟩
    · rw [div_add_div _ _ hq₁K hq₂K]
      simp [map_add, map_mul, mul_comm]
    · right
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact degVal_mul_deg hq₁ hq₂ hpq₁
      · rw [mul_comm q₁ q₂]
        exact degVal_mul_deg hq₂ hq₁ hpq₂
  mem_or_inv_mem' z := by
    obtain ⟨⟨p, ⟨q, hq⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    dsimp only
    rw [IsFractionRing.mk'_eq_div]
    by_cases hp0 : p = 0
    · left
      exact ⟨0, 1, one_ne_zero, by simp [hp0], Or.inl rfl⟩
    · rcases le_total p.totalDegree q.totalDegree with h | h
      · left; exact ⟨p, q, hq0, rfl, Or.inr h⟩
      · right; exact ⟨q, p, hp0, by rw [inv_div], Or.inr h⟩

private noncomputable def degValPt : ZRPoint ℚ K :=
  ⟨degValSubring, fun c =>
    ⟨MvPolynomial.C c, 1, one_ne_zero, by simp [algebraMap_C],
      Or.inr (by simp [MvPolynomial.totalDegree_C])⟩⟩

private lemma xK_not_mem_degVal : xK ∉ degValSubring := by
  rintro ⟨p, q, hq0, heq, hpq⟩
  have hqK : algebraMap R K q ≠ 0 := fun h =>
    hq0 (IsFractionRing.injective R K (by simpa using h))
  have hmulK : algebraMap R K (xR * q) = algebraMap R K p := by
    rw [map_mul]
    exact (eq_div_iff hqK).mp heq
  have hmul : xR * q = p := IsFractionRing.injective R K hmulK
  have hx0 : xR ≠ 0 := MvPolynomial.X_ne_zero 0
  have hp0 : p ≠ 0 := by
    rw [← hmul]
    exact mul_ne_zero hx0 hq0
  have hdeg : p.totalDegree ≤ q.totalDegree := hpq.resolve_left hp0
  rw [← hmul, MvPolynomial.totalDegree_mul_of_isDomain hx0 hq0,
      show xR.totalDegree = 1 from MvPolynomial.totalDegree_X 0] at hdeg
  omega

private lemma not_isUniversalInitial_Q_K : ¬ IsUniversalInitial ℚ K := by
  intro hInit
  obtain ⟨f, _⟩ := hInit affModel
  let Utop : NonemptyOpens affModel.toLRSModel.space := ⟨⊤, affModel.nonempty⟩
  let sx := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom xR
  have hcomm := congrArg (fun g => g.hom sx) (f.colim_comm Utop)
  have hrhs :
      (affModel.toLRSModel.colimIso.hom.hom
        ((Limits.colimit.ι (nonemptySectionsFunctor affModel.toLRSModel.space)
          (op Utop)).hom sx)) = xK :=
    specColimIsoK_top_apply xR
  let t : zrSectionSubring ℚ K ((Opens.map f.hom.base).obj ⊤) :=
    (f.hom.c.app (op ⊤)).hom sx
  have hlhs :
      ((zrModel ℚ K).colimIso.hom.hom
        ((Limits.colimit.ι (nonemptySectionsFunctor (zrSpace ℚ K))
          (op ⟨(Opens.map f.hom.base).obj ⊤, f.dominant Utop⟩)).hom t)) =
      (t.1 ⟨zrTopPoint ℚ K, trivial⟩ : K) := by
    have hi := congrArg (fun g => g.hom t)
      (Limits.colimit.ι_desc (zrColimCocone ℚ K)
        (op ⟨(Opens.map f.hom.base).obj ⊤, f.dominant Utop⟩))
    exact (CommRingCat.comp_apply _ _ _).symm.trans hi
  have hval : (t.1 ⟨zrTopPoint ℚ K, trivial⟩ : K) = xK := by
    have hcomm' :
        ((zrModel ℚ K).colimIso.hom.hom
          ((Limits.colimit.ι (nonemptySectionsFunctor (zrSpace ℚ K))
            (op ⟨(Opens.map f.hom.base).obj ⊤, f.dominant Utop⟩)).hom t)) =
        (affModel.toLRSModel.colimIso.hom.hom
          ((Limits.colimit.ι (nonemptySectionsFunctor affModel.toLRSModel.space)
            (op Utop)).hom sx)) := hcomm
    rw [hlhs, hrhs] at hcomm'
    exact hcomm'
  have hmem : xK ∈ degValSubring := by
    have heq := t.2 ⟨degValPt, trivial⟩ ⟨zrTopPoint ℚ K, trivial⟩
    rw [hval] at heq
    rw [← heq]
    exact (t.1 ⟨degValPt, trivial⟩).2
  exact xK_not_mem_degVal hmem

/-! ### Step 4: Origin `(x, y)` of `Spec ℚ[x, y]` refutes `IsUniversalTerminal ℚ K` -/

private noncomputable def evalZero : R →+* ℚ :=
  MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))

private noncomputable def originPt : ↑(Spec (CommRingCat.of R)).toTopCat :=
  ⟨RingHom.ker evalZero, RingHom.ker_isPrime evalZero⟩

private lemma coeff_zero_eq_evalZero (b : R) :
    MvPolynomial.coeff (0 : Fin 2 →₀ ℕ) b = evalZero b := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    simp [evalZero, MvPolynomial.coeff_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i _ =>
    rw [map_mul]
    have hX : evalZero (MvPolynomial.X i) = 0 := by simp [evalZero]
    rw [hX, mul_zero]
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨d₁, d₂⟩ hd
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hd
    have hd2 : d₂ = 0 := (add_eq_zero.mp hd).2
    rw [hd2, MvPolynomial.coeff_X]
    simp

private lemma coeff_single_X_mul_ne {i j : Fin 2} (hij : i ≠ j) (a : R) :
    MvPolynomial.coeff (Finsupp.single i 1) (MvPolynomial.X j * a) = 0 := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨d₁, d₂⟩ hd
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hd
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · exfalso
    dsimp only at h
    rw [← h] at hd
    have hval := congrArg (fun f : Fin 2 →₀ ℕ => f j) hd
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij.symm] at hval
    omega
  · simp

private lemma no_ratio_at_origin (g : ModelHom ℚ K affModel.toLRSModel (zrModel ℚ K))
    {i j : Fin 2} (hij : i ≠ j) :
    algebraMap R K (MvPolynomial.X i) / algebraMap R K (MvPolynomial.X j) ∉
      (g.hom.base originPt).1 := by
  intro hmem
  let rK : K := algebraMap R K (MvPolynomial.X i) / algebraMap R K (MvPolynomial.X j)
  let U : NonemptyOpens (zrSpace ℚ K) :=
    ⟨zrBasicOpen ℚ K rK, ⟨zrTopPoint ℚ K, trivial⟩⟩
  let s : zrSectionSubring ℚ K U.1 := zrConstSec rK fun Z => Z.2
  let W : Opens (Spec (CommRingCat.of R)).toLocallyRingedSpace :=
    (Opens.map g.hom.base).obj U.1
  have hmW : originPt ∈ W := hmem
  have hηW : etaPt ∈ W := etaPt_mem_of_nonempty W ⟨originPt, hmW⟩
  let t := (g.hom.c.app (op U.1)).hom s
  have hcomm := congrArg (fun f => f.hom s) (g.colim_comm U)
  have hrhs :
      ((zrModel ℚ K).colimIso.hom.hom
        ((Limits.colimit.ι (nonemptySectionsFunctor (zrSpace ℚ K)) (op U)).hom s)) = rK := by
    have hi := congrArg (fun f => f.hom s)
      (Limits.colimit.ι_desc (zrColimCocone ℚ K) (op U))
    exact (CommRingCat.comp_apply _ _ _).symm.trans hi
  have hlhs_stalk :
      (affModel.toLRSModel.colimIso.hom.hom
        ((Limits.colimit.ι (nonemptySectionsFunctor affModel.toLRSModel.space)
          (op ⟨W, g.dominant U⟩)).hom t)) =
      specStalkToK.hom.hom (((Spec (CommRingCat.of R)).presheaf.germ W etaPt hηW).hom t) := by
    have hi :
        (Limits.colimit.ι (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace)
          (op ⟨W, g.dominant U⟩) ≫ specColimIsoStalk.hom) =
        (Spec (CommRingCat.of R)).presheaf.germ W etaPt hηW :=
      Limits.colimit.ι_desc specColimToStalkCocone (op ⟨W, g.dominant U⟩)
    have hmor :
        Limits.colimit.ι (nonemptySectionsFunctor (Spec (CommRingCat.of R)).toLocallyRingedSpace)
          (op ⟨W, g.dominant U⟩) ≫ (specColimIsoStalk.hom ≫ specStalkToK.hom) =
        (Spec (CommRingCat.of R)).presheaf.germ W etaPt hηW ≫ specStalkToK.hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ specStalkToK.hom) hi)
    exact congrArg (fun f => f.hom t) hmor
  have hgerm_val :
      specStalkToK.hom.hom (((Spec (CommRingCat.of R)).presheaf.germ W etaPt hηW).hom t) = rK := by
    rw [← hlhs_stalk, ← hrhs]
    exact hcomm
  -- Express germ of `t` at `originPt` as `a / b` with `b ∉ originPt.asIdeal`.
  let germM : ↑((structurePresheafInCommRingCat R).stalk originPt) :=
    ((Spec (CommRingCat.of R)).presheaf.germ W originPt hmW).hom t
  let _ : Algebra R ↑((structurePresheafInCommRingCat R).stalk originPt) :=
    AlgebraicGeometry.StructureSheaf.stalkAlgebra R originPt
  have hprime : originPt.asIdeal.IsPrime := originPt.isPrime
  have hlocM : @IsLocalization.AtPrime R _
      ↑((structurePresheafInCommRingCat R).stalk originPt) _ _ originPt.asIdeal hprime :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk R originPt
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hloc⟩ :=
    @IsLocalization.mk'_surjective R _
      (@Ideal.primeCompl R _ originPt.asIdeal hprime) _ _ _ hlocM germM
  have hmulM :
      (AlgebraicGeometry.StructureSheaf.toStalk R originPt).hom b * germM =
        (AlgebraicGeometry.StructureSheaf.toStalk R originPt).hom a := by
    have hm := @IsLocalization.mk'_spec' R _
      (@Ideal.primeCompl R _ originPt.asIdeal hprime)
      (↑((structurePresheafInCommRingCat R).stalk originPt)) _ _ hlocM a ⟨b, hb⟩
    dsimp only at hloc
    rw [hloc] at hm
    exact hm
  -- Specialize from `originPt` to `etaPt` (`etaPt ⤳ originPt`).
  have hspec : etaPt ⤳ originPt :=
    specializes_iff_forall_open.mpr fun V hV hmV =>
      etaPt_mem_of_nonempty ⟨V, hV⟩ ⟨originPt, hmV⟩
  let spMap := (structurePresheafInCommRingCat R).stalkSpecializes hspec
  have hmulEta := (map_mul spMap.hom _ _).symm.trans (congrArg spMap.hom hmulM)
  have hsp_b :
      spMap.hom ((AlgebraicGeometry.StructureSheaf.toStalk R originPt).hom b) =
        (AlgebraicGeometry.StructureSheaf.toStalk R etaPt).hom b :=
    congrArg (fun f => f.hom b)
      (AlgebraicGeometry.StructureSheaf.toStalk_stalkSpecializes hspec)
  have hsp_a :
      spMap.hom ((AlgebraicGeometry.StructureSheaf.toStalk R originPt).hom a) =
        (AlgebraicGeometry.StructureSheaf.toStalk R etaPt).hom a :=
    congrArg (fun f => f.hom a)
      (AlgebraicGeometry.StructureSheaf.toStalk_stalkSpecializes hspec)
  have hsp_t :
      spMap.hom germM = ((Spec (CommRingCat.of R)).presheaf.germ W etaPt hηW).hom t :=
    congrArg (fun f => f.hom t)
      (TopCat.Presheaf.germ_stalkSpecializes (structurePresheafInCommRingCat R) hmW hspec)
  rw [hsp_b, hsp_a, hsp_t] at hmulEta
  have hmulK :
      specStalkToK.hom.hom ((AlgebraicGeometry.StructureSheaf.toStalk R etaPt).hom b) *
        specStalkToK.hom.hom (((Spec (CommRingCat.of R)).presheaf.germ W etaPt hηW).hom t) =
      specStalkToK.hom.hom ((AlgebraicGeometry.StructureSheaf.toStalk R etaPt).hom a) :=
    (map_mul specStalkToK.hom.hom _ _).symm.trans (congrArg specStalkToK.hom.hom hmulEta)
  rw [hgerm_val, specStalkToK_toStalk b, specStalkToK_toStalk a] at hmulK
  have hXj0 : algebraMap R K (MvPolynomial.X j) ≠ 0 := by
    intro h
    exact MvPolynomial.X_ne_zero j (IsFractionRing.injective R K (by simpa using h))
  have hpolyK :
      algebraMap R K (MvPolynomial.X i * b) = algebraMap R K (MvPolynomial.X j * a) := by
    rw [map_mul, map_mul]
    have hmulK' : algebraMap R K b * (algebraMap R K (MvPolynomial.X i) /
        algebraMap R K (MvPolynomial.X j)) = algebraMap R K a := hmulK
    calc algebraMap R K (MvPolynomial.X i) * algebraMap R K b
        = (algebraMap R K b * (algebraMap R K (MvPolynomial.X i) /
            algebraMap R K (MvPolynomial.X j))) * algebraMap R K (MvPolynomial.X j) := by
          field_simp [hXj0]
      _ = algebraMap R K a * algebraMap R K (MvPolynomial.X j) := by rw [hmulK']
      _ = algebraMap R K (MvPolynomial.X j) * algebraMap R K a := mul_comm _ _
  have hpoly : MvPolynomial.X i * b = MvPolynomial.X j * a :=
    IsFractionRing.injective R K hpolyK
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) hpoly
  have hlhs_c : MvPolynomial.coeff (Finsupp.single i 1) (MvPolynomial.X i * b) = evalZero b := by
    have h1 := MvPolynomial.coeff_X_mul (0 : Fin 2 →₀ ℕ) i b
    simpa [coeff_zero_eq_evalZero] using h1
  rw [hlhs_c, coeff_single_X_mul_ne hij] at hcoeff
  exact hb (show b ∈ RingHom.ker evalZero from hcoeff)

private lemma not_isUniversalTerminal_Q_K : ¬ IsUniversalTerminal ℚ K := by
  intro hTerm
  obtain ⟨g, _⟩ := hTerm affModel
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases (g.hom.base originPt).1.mem_or_inv_mem (xK / yK) with h | h
  · exact no_ratio_at_origin g h01 h
  · rw [inv_div] at h
    exact no_ratio_at_origin g h10 h

end OMA_mo_325314_Proof

/-- Disproof of MathOverflow 325314: for `k = ℚ` and `K = ℚ(x, y)`, the affine plane
`Spec ℚ[x, y]` is a generalized model of `K/k`, yet the Zariski-Riemann space `ZR(K/k)` admits
no `K`-compatible morphism to `Spec ℚ[x, y]` (the degree valuation at infinity does not contain
`x`) and no `K`-compatible morphism from `Spec ℚ[x, y]` (the local ring at the origin `(x, y)`
cannot dominate any valuation subring of `ℚ(x, y)` since it contains neither `x/y` nor `y/x`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325314.main) := by
  intro hmain
  rcases hmain ℚ OMA_mo_325314_Proof.K
      OMA_mo_325314_Proof.top_fg_K
      OMA_mo_325314_Proof.trdeg_K_lt_aleph0 with hInit | hTerm
  · exact OMA_mo_325314_Proof.not_isUniversalInitial_Q_K hInit
  · exact OMA_mo_325314_Proof.not_isUniversalTerminal_Q_K hTerm
