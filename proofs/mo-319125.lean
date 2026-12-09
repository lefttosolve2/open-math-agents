import OMAStatements.S_mo_319125
import Mathlib

namespace OMA.Mo319125Proof

open CategoryTheory Limits AlgebraicTopology OMA.S_mo_319125

/-! ### Section 1: Dual exactness and reduction from cohomology surjectivity to homology
    injectivity -/

noncomputable abbrev coeffC : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ

noncomputable abbrev sChain (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℂ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex coeffC

noncomputable abbrev sChainMap {X Y : TopCat.{0}} (f : X ⟶ Y) : sChain X ⟶ sChain Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) coeffC

noncomputable abbrev singChainMap {Y Z : TopCat.{0}} (f : Y ⟶ Z) : sChain Y ⟶ sChain Z :=
  sChainMap f

noncomputable abbrev singHom (Y : Type) [TopologicalSpace Y] (k : ℕ) : ModuleCat.{0} ℂ :=
  (sChain (TopCat.of Y)).homology k

noncomputable abbrev singHomMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (k : ℕ) : singHom Y k ⟶ singHom Z k :=
  HomologicalComplex.homologyMap (sChainMap (TopCat.ofHom f)) k

instance : dualFunctor.Additive where
  map_add {X Y} f g :=
    ModuleCat.hom_ext
      (LinearMap.ext fun (φ : Module.Dual ℂ X.unop) =>
        LinearMap.ext fun (x : Y.unop) => map_add φ (f.unop x) (g.unop x))

lemma linearMap_surjective_dualMap_iff_injective {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (u : V →ₗ[ℂ] W) :
    Function.Surjective u.dualMap ↔ Function.Injective u := by
  constructor
  · intro hsurj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hnot : v ∉ (⊥ : Submodule ℂ V) := by simp [hv0]
    obtain ⟨φ, -, hφv⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule ℂ V) →ₗ[ℂ] ℂ) hnot 1
    obtain ⟨ψ, hψ⟩ := hsurj φ
    have h1 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = φ v := hφv.symm
        _ = (u.dualMap ψ) v := by rw [hψ]
        _ = ψ (u v) := rfl
        _ = ψ 0 := by rw [LinearMap.mem_ker.mp hv]
        _ = 0 := map_zero ψ
    exact one_ne_zero h1
  · intro hinj φ
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective u (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨φ.comp r, ?_⟩
    ext v
    change φ (r (u v)) = φ v
    have hrv : r (u v) = v := LinearMap.congr_fun hr v
    rw [hrv]

lemma dualFunctor_preserves_shortExact (S : ShortComplex (ModuleCat.{0} ℂ)ᵒᵖ)
    (hS : S.ShortExact) : (S.map dualFunctor).ShortExact := by
  have hU : S.unop.ShortExact := hS.unop
  have hf_inj : Function.Injective S.unop.f := hU.moduleCat_injective_f
  have hg_surj : Function.Surjective S.unop.g := hU.moduleCat_surjective_g
  have hker : LinearMap.range S.unop.f.hom = LinearMap.ker S.unop.g.hom :=
    hU.exact.moduleCat_range_eq_ker
  obtain ⟨rL, hrL⟩ :=
    LinearMap.exists_leftInverse_of_injective S.unop.f.hom (LinearMap.ker_eq_bot.mpr hf_inj)
  have hfg0 : ∀ x, S.unop.g.hom (S.unop.f.hom x) = 0 := fun x => S.unop.moduleCat_zero_apply x
  -- Construct a splitting of S.unop, then dualize it
  have hs_exists : ∃ sL : S.unop.X₃ →ₗ[ℂ] S.unop.X₂,
      S.unop.g.hom.comp sL = LinearMap.id ∧
      S.unop.f.hom.comp rL + sL.comp S.unop.g.hom = LinearMap.id := by
    have hsplit : ∀ y : S.unop.X₃, ∃ x : S.unop.X₂, S.unop.g.hom x = y ∧ rL x = 0 := by
      intro y
      obtain ⟨x₀, hx₀⟩ := hg_surj y
      refine ⟨x₀ - S.unop.f.hom (rL x₀), ?_, ?_⟩
      · rw [map_sub, hfg0, sub_zero, hx₀]
      · rw [map_sub]
        have h1 : rL (S.unop.f.hom (rL x₀)) = rL x₀ := LinearMap.congr_fun hrL (rL x₀)
        rw [h1, sub_self]
    choose sFun hs_g hs_r using hsplit
    have hs_uniq : ∀ (y : S.unop.X₃) (x : S.unop.X₂),
        S.unop.g.hom x = y → rL x = 0 → x = sFun y := by
      intro y x hxg hxr
      have hdiff_ker : x - sFun y ∈ LinearMap.ker S.unop.g.hom := by
        rw [LinearMap.mem_ker, map_sub, hxg, hs_g y, sub_self]
      rw [← hker] at hdiff_ker
      obtain ⟨a, ha⟩ := hdiff_ker
      have ha0 : a = 0 := by
        have := LinearMap.congr_fun hrL a
        rw [LinearMap.comp_apply, LinearMap.id_apply, ha, map_sub, hxr, hs_r y, sub_self] at this
        exact this.symm
      rw [ha0, map_zero] at ha
      exact sub_eq_zero.mp ha.symm
    let sL : S.unop.X₃ →ₗ[ℂ] S.unop.X₂ :=
      { toFun := sFun
        map_add' := fun y₁ y₂ => by
          symm
          exact hs_uniq (y₁ + y₂) (sFun y₁ + sFun y₂)
            (by rw [map_add, hs_g, hs_g]) (by rw [map_add, hs_r, hs_r, add_zero])
        map_smul' := fun c y => by
          symm
          exact hs_uniq (c • y) (c • sFun y)
            (by rw [map_smul, hs_g]) (by rw [map_smul, hs_r, smul_zero]) }
    refine ⟨sL, LinearMap.ext hs_g, LinearMap.ext fun x => ?_⟩
    have hdiff : x - S.unop.f.hom (rL x) = sL (S.unop.g.hom x) :=
      hs_uniq (S.unop.g.hom x) (x - S.unop.f.hom (rL x))
        (by rw [map_sub, hfg0, sub_zero])
        (by
          rw [map_sub]
          have h1 : rL (S.unop.f.hom (rL x)) = rL x := LinearMap.congr_fun hrL (rL x)
          rw [h1, sub_self])
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [← hdiff]
    abel
  obtain ⟨sL, hgs, hsum⟩ := hs_exists
  let Sdual : ShortComplex (ModuleCat.{0} ℂ) :=
    ShortComplex.mk (ModuleCat.ofHom S.unop.g.hom.dualMap) (ModuleCat.ofHom S.unop.f.hom.dualMap)
      (by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun (φ : Module.Dual ℂ S.unop.X₃) =>
          LinearMap.ext fun (a : S.unop.X₁) => ?_
        change φ (S.unop.g.hom (S.unop.f.hom a)) = 0
        rw [hfg0, map_zero])
  let sp : Sdual.Splitting :=
    { r := ModuleCat.ofHom sL.dualMap
      s := ModuleCat.ofHom rL.dualMap
      f_r := ModuleCat.hom_ext
        (LinearMap.ext fun (φ : Module.Dual ℂ S.unop.X₃) =>
          LinearMap.ext fun (y : S.unop.X₃) => by
            change φ (S.unop.g.hom (sL y)) = φ y
            have h1 : S.unop.g.hom (sL y) = y := LinearMap.congr_fun hgs y
            rw [h1])
      s_g := ModuleCat.hom_ext
        (LinearMap.ext fun (φ : Module.Dual ℂ S.unop.X₁) =>
          LinearMap.ext fun (a : S.unop.X₁) => by
            change φ (rL (S.unop.f.hom a)) = φ a
            have h1 : rL (S.unop.f.hom a) = a := LinearMap.congr_fun hrL a
            rw [h1])
      id := ModuleCat.hom_ext
        (LinearMap.ext fun (φ : Module.Dual ℂ S.unop.X₂) =>
          LinearMap.ext fun (x : S.unop.X₂) => by
            dsimp only [Sdual]
            simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
              ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
              LinearMap.dualMap_apply, LinearMap.id_apply]
            rw [add_comm, ← map_add]
            have hx := LinearMap.congr_fun hsum x
            simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hx
            rw [hx]) }
  exact sp.shortExact

instance : dualFunctor.PreservesHomology :=
  ((Functor.exact_tfae dualFunctor).out 0 2).mp dualFunctor_preserves_shortExact

lemma singularCohomology_surjective_iff_homology_injective
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (k : ℕ) :
    Function.Surjective (singularCohomologyMap f k) ↔
      Function.Injective (singHomMap f k) := by
  let CY := singularChainComplex (TopCat.of Y)
  let CZ := singularChainComplex (TopCat.of Z)
  let φ : CY ⟶ CZ := singChainMap (TopCat.ofHom f)
  let φop : CZ.op ⟶ CY.op := (HomologicalComplex.opFunctor _ _).map φ.op
  -- Naturality of mapHomologyIso and homologyOp gives:
  -- singularCohomologyMap f k ≫ eY.hom = eZ.hom ≫ dualFunctor.map (singHomMap f k).op
  let eY : ((CY.op.sc k).map dualFunctor).homology ≅ dualFunctor.obj (Opposite.op (singHom Y k)) :=
    (CY.op.sc k).mapHomologyIso dualFunctor ≪≫ dualFunctor.mapIso (CY.homologyOp k)
  let eZ : ((CZ.op.sc k).map dualFunctor).homology ≅ dualFunctor.obj (Opposite.op (singHom Z k)) :=
    (CZ.op.sc k).mapHomologyIso dualFunctor ≪≫ dualFunctor.mapIso (CZ.homologyOp k)
  have hnat : (singularCohomologyMap f k :
        ((CZ.op.sc k).map dualFunctor).homology ⟶ ((CY.op.sc k).map dualFunctor).homology) ≫
          eY.hom =
      eZ.hom ≫ dualFunctor.map (singHomMap f k).op := by
    have h1 :
        (singularCohomologyMap f k :
          ((CZ.op.sc k).map dualFunctor).homology ⟶ ((CY.op.sc k).map dualFunctor).homology) ≫
          ((CY.op.sc k).mapHomologyIso dualFunctor).hom =
          ((CZ.op.sc k).mapHomologyIso dualFunctor).hom ≫
            dualFunctor.map (HomologicalComplex.homologyMap φop k) := by
      exact ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor _ _ k).map φop) dualFunctor
    have h2 := congrArg dualFunctor.map (HomologicalComplex.homologyOp_hom_naturality φ k)
    change dualFunctor.map (HomologicalComplex.homologyMap φop k ≫ (CY.homologyOp k).hom) =
      dualFunctor.map ((CZ.homologyOp k).hom ≫ (HomologicalComplex.homologyMap φ k).op) at h2
    rw [Functor.map_comp, Functor.map_comp] at h2
    dsimp only [eY, eZ, singHomMap, φ, Iso.trans_hom, Functor.mapIso_hom]
    erw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
  have hsurj_eq :
      Function.Surjective (singularCohomologyMap f k) ↔
        Function.Surjective (dualFunctor.map (singHomMap f k).op) := by
    have heY_inj : Function.Injective eY.hom :=
      (ModuleCat.mono_iff_injective eY.hom).mp inferInstance
    have hcomp_eq : ∀ x, eY.hom (singularCohomologyMap f k x) =
        (dualFunctor.map (singHomMap f k).op) (eZ.hom x) := by
      intro x
      exact congrArg (fun m => m.hom x) hnat
    constructor
    · intro hs y
      obtain ⟨z, hz⟩ := hs (eY.inv y)
      refine ⟨eZ.hom z, ?_⟩
      rw [← hcomp_eq z, hz]
      exact congrArg (fun m => m.hom y) eY.inv_hom_id
    · intro hs y
      obtain ⟨z, hz⟩ := hs (eY.hom y)
      refine ⟨eZ.inv z, ?_⟩
      apply heY_inj
      rw [hcomp_eq (eZ.inv z)]
      have hz' : eZ.hom (eZ.inv z) = z := congrArg (fun m => m.hom z) eZ.inv_hom_id
      rw [hz', hz]
  rw [hsurj_eq]
  exact linearMap_surjective_dualMap_iff_injective (singHomMap f k).hom

/-! ### Section 2: Barycentric subdivision and Mayer-Vietoris for singular homology -/

noncomputable def ssetDesc {S : SSet.{0}} {n : ℕ} {T : ModuleCat.{0} ℂ}
    (f : S.obj (.op (SimplexCategory.mk n)) → (coeffC ⟶ T)) :
    (S.chainComplex coeffC).X n ⟶ T :=
  (S.isColimitChainComplexXCofan coeffC n).desc (Cofan.mk T f)

lemma ι_ssetDesc {S : SSet.{0}} {n : ℕ} {T : ModuleCat.{0} ℂ}
    (f : S.obj (.op (SimplexCategory.mk n)) → (coeffC ⟶ T))
    (σ : S.obj (.op (SimplexCategory.mk n))) :
    S.ιChainComplex σ ≫ ssetDesc f = f σ :=
  (S.isColimitChainComplexXCofan coeffC n).fac (Cofan.mk T f) ⟨σ⟩

abbrev StdS (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

abbrev AffSimplex (n k : ℕ) : Type := Fin (k + 1) → StdS n

abbrev AffChain (n k : ℕ) : Type := AffSimplex n k →₀ ℂ

noncomputable def affFace {n k : ℕ} (j : Fin (k + 2)) (v : AffSimplex n (k + 1)) :
    AffSimplex n k :=
  v ∘ j.succAbove

noncomputable def affineMap {n k : ℕ} (v : AffSimplex n k) : C(StdS k, StdS n) where
  toFun t :=
    ⟨∑ i : Fin (k + 1), t i • (v i : Fin (n + 1) → ℝ),
      ⟨fun a => by
          rw [Finset.sum_apply]
          exact Finset.sum_nonneg fun i _ =>
            mul_nonneg (t.2.1 i) ((v i).2.1 a),
        by
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          have hsum : ∀ i : Fin (k + 1), ∑ a : Fin (n + 1), (v i : Fin (n + 1) → ℝ) a = 1 :=
            fun i => (v i).2.2
          simp_rw [hsum, mul_one]
          exact t.2.2⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i |>.comp continuous_subtype_val).smul continuous_const

lemma affineMap_comp_face {n k : ℕ} (v : AffSimplex n (k + 1)) (j : Fin (k + 2)) :
    (affineMap v).comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩ =
      affineMap (affFace j v) := by
  ext t a
  change (∑ i : Fin (k + 2), (stdSimplex.map j.succAbove t) i • (v i : Fin (n + 1) → ℝ)) a =
    (∑ i : Fin (k + 1), t i • (v (j.succAbove i) : Fin (n + 1) → ℝ)) a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succAbove _ j]
  have hj0 : (stdSimplex.map j.succAbove t) j = 0 := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (Fin.succAbove_ne j i hi).elim
  rw [hj0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hval : (stdSimplex.map j.succAbove t) (j.succAbove i) = t i := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hfilt : Finset.univ.filter (fun x : Fin (k + 1) => j.succAbove x = j.succAbove i) =
        {i} := by
      ext x
      simp [Fin.succAbove_right_injective.eq_iff]
    rw [hfilt, Finset.sum_singleton]
  rw [hval]

noncomputable def affBd (n k : ℕ) : AffChain n (k + 1) →ₗ[ℂ] AffChain n k :=
  Finsupp.lsum ℂ fun v =>
    LinearMap.smulRight LinearMap.id
      (∑ j : Fin (k + 2), (-1 : ℂ) ^ j.val • Finsupp.single (affFace j v) (1 : ℂ))

lemma affBd_single {n k : ℕ} (v : AffSimplex n (k + 1)) :
    affBd n k (Finsupp.single v 1) =
      ∑ j : Fin (k + 2), (-1 : ℂ) ^ j.val • Finsupp.single (affFace j v) 1 := by
  simp [affBd]

lemma affBd_comp_affBd (n k : ℕ) : (affBd n k).comp (affBd n (k + 1)) = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  ext w
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
  change (affBd n k (affBd n (k + 1) (Finsupp.single v 1))) w = 0
  rw [affBd_single, map_sum]
  simp_rw [map_smul, affBd_single, Finset.smul_sum, smul_smul]
  simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  let term : Fin (k + 3) → Fin (k + 2) → ℂ := fun i j =>
    (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val * (Finsupp.single (affFace j (affFace i v)) (1 : ℂ) w)
  change ∑ i : Fin (k + 3), ∑ j : Fin (k + 2), term i j = 0
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let S_lt : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter fun p => p.1.val ≤ p.2.val
  let S_gt : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter fun p => p.2.val < p.1.val
  have hpart : (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))) = S_lt ∪ S_gt := by
    ext p; simp [S_lt, S_gt, le_or_gt]
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hbij : ∑ p ∈ S_gt, term p.1 p.2 = - ∑ p ∈ S_lt, term p.1 p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp => (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      ext <;> omega
    · intro q hq
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩), ?_, ?_⟩
      · simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext <;> simp
    · intro p hp
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hface : affFace p.2 (affFace p.1 v) =
          affFace ⟨p.1.val - 1, by omega⟩ (affFace ⟨p.2.val, by omega⟩ v) := by
        funext x
        change v (p.1.succAbove (p.2.succAbove x)) =
          v ((⟨p.2.val, by omega⟩ : Fin (k + 3)).succAbove
            ((⟨p.1.val - 1, by omega⟩ : Fin (k + 2)).succAbove x))
        congr 1
        apply Fin.ext
        by_cases h1 : x.val < p.2.val
        · have hx1 : x.castSucc < p.2 := h1
          have hx2 : (x.castSucc : Fin (k + 2)).castSucc < p.1 := by
            change x.val < p.1.val; omega
          have hx3 : x.castSucc < (⟨p.1.val - 1, by omega⟩ : Fin (k + 2)) := by
            change x.val < p.1.val - 1; omega
          have hx4 : (x.castSucc : Fin (k + 2)).castSucc < (⟨p.2.val, by omega⟩ : Fin (k + 3)) :=
            h1
          rw [Fin.succAbove_of_castSucc_lt _ _ hx1, Fin.succAbove_of_castSucc_lt _ _ hx2,
            Fin.succAbove_of_castSucc_lt _ _ hx3, Fin.succAbove_of_castSucc_lt _ _ hx4]
        · by_cases h2 : x.val < p.1.val - 1
          · have hx1 : p.2 ≤ x.castSucc := Nat.le_of_not_lt h1
            have hx2 : x.succ.castSucc < p.1 := by
              change x.val + 1 < p.1.val; omega
            have hx3 : x.castSucc < (⟨p.1.val - 1, by omega⟩ : Fin (k + 2)) := h2
            have hx4 : (⟨p.2.val, by omega⟩ : Fin (k + 3)) ≤ (x.castSucc : Fin (k + 2)).castSucc :=
              Nat.le_of_not_lt h1
            rw [Fin.succAbove_of_le_castSucc _ _ hx1, Fin.succAbove_of_castSucc_lt _ _ hx2,
              Fin.succAbove_of_castSucc_lt _ _ hx3, Fin.succAbove_of_le_castSucc _ _ hx4]
            simp
          · have hx1 : p.2 ≤ x.castSucc := Nat.le_of_not_lt h1
            have hx2 : p.1 ≤ x.succ.castSucc := by
              change p.1.val ≤ x.val + 1; omega
            have hx3 : (⟨p.1.val - 1, by omega⟩ : Fin (k + 2)) ≤ x.castSucc :=
              Nat.le_of_not_lt h2
            have hx4 : (⟨p.2.val, by omega⟩ : Fin (k + 3)) ≤ x.succ.castSucc := by
              change p.2.val ≤ x.val + 1; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hx1, Fin.succAbove_of_le_castSucc _ _ hx2,
              Fin.succAbove_of_le_castSucc _ _ hx3, Fin.succAbove_of_le_castSucc _ _ hx4]
      dsimp only [term]
      rw [hface]
      have hpow : (-1 : ℂ) ^ p.1.val * (-1 : ℂ) ^ p.2.val =
          - ((-1 : ℂ) ^ p.2.val * (-1 : ℂ) ^ (p.1.val - 1)) := by
        have hsplit : p.1.val = (p.1.val - 1) + 1 := by omega
        conv_lhs => rw [hsplit, pow_succ]
        ring
      rw [hpow]
      ring
  rw [hbij, add_neg_cancel]

noncomputable def affAug (n : ℕ) : AffChain n 0 →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun _ => LinearMap.id

lemma affAug_single {n : ℕ} (v : AffSimplex n 0) :
    affAug n (Finsupp.single v 1) = 1 := by
  simp [affAug]

lemma affAug_comp_affBd (n : ℕ) : (affAug n).comp (affBd n 0) = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  ext
  change affAug n (affBd n 0 (Finsupp.single v 1)) = 0
  rw [affBd_single, Fin.sum_univ_two]
  simp [affAug_single]

noncomputable def affCone (n k : ℕ) (b : StdS n) : AffChain n k →ₗ[ℂ] AffChain n (k + 1) :=
  Finsupp.lsum ℂ fun v =>
    LinearMap.smulRight LinearMap.id (Finsupp.single (Fin.cons b v) (1 : ℂ))

lemma affCone_single {n k : ℕ} (b : StdS n) (v : AffSimplex n k) :
    affCone n k b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
  simp [affCone]

lemma affFace_zero_cons {n k : ℕ} (b : StdS n) (v : AffSimplex n k) :
    affFace (0 : Fin (k + 2)) (Fin.cons b v) = v := by
  funext i
  simp [affFace, Fin.succAbove_zero]

lemma affFace_succ_cons {n k : ℕ} (b : StdS n) (v : AffSimplex n (k + 1)) (j : Fin (k + 2)) :
    affFace j.succ (Fin.cons b v) = Fin.cons b (affFace j v) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [affFace]
  · intro m
    simp [affFace, Fin.succ_succAbove_succ]

lemma affBd_affCone_zero (n : ℕ) (b : StdS n) (c : AffChain n 0) :
    affBd n 0 (affCone n 0 b c) = c - affAug n c • Finsupp.single (fun _ => b) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v r =>
    have hsingle : Finsupp.single v r = r • Finsupp.single v (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, map_smul, map_smul, affCone_single, affBd_single, Fin.sum_univ_two,
      affAug_single]
    have h0 : affFace (0 : Fin 2) (Fin.cons b v) = v := affFace_zero_cons b v
    have h1 : affFace (1 : Fin 2) (Fin.cons b v) = (fun _ => b) := by
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [affFace, Fin.succAbove]
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, smul_add,
      smul_neg, smul_eq_mul, mul_one]
    abel

lemma affBd_affCone_succ (n k : ℕ) (b : StdS n) (c : AffChain n (k + 1)) :
    affBd n (k + 1) (affCone n (k + 1) b c) = c - affCone n k b (affBd n k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v r =>
    have hsingle : Finsupp.single v r = r • Finsupp.single v (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle]
    simp only [map_smul, affCone_single, affBd_single]
    rw [Fin.sum_univ_succ, affFace_zero_cons]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_smul, Finset.sum_neg_distrib, map_sum, map_smul, affCone_single]
    have hterm : ∀ j : Fin (k + 2),
        affFace j.succ (Fin.cons b v) = Fin.cons b (affFace j v) :=
      affFace_succ_cons b v
    simp_rw [hterm]
    rw [smul_add, smul_neg, sub_eq_add_neg]

noncomputable def affBary {n k : ℕ} (v : AffSimplex n k) : StdS n :=
  ⟨((k + 1 : ℝ)⁻¹) • ∑ i : Fin (k + 1), (v i : Fin (n + 1) → ℝ),
    ⟨fun a => by
        rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (by positivity))
          (Finset.sum_nonneg fun i _ => (v i).2.1 a),
      by
        simp_rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsum : ∀ i : Fin (k + 1), ∑ a : Fin (n + 1), (v i : Fin (n + 1) → ℝ) a = 1 :=
          fun i => (v i).2.2
        simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        have hcast : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by push_cast; ring
        rw [hcast]
        exact inv_mul_cancel₀ (by positivity : (k + 1 : ℝ) ≠ 0)⟩⟩

noncomputable def affSd (n : ℕ) : (k : ℕ) → AffChain n k →ₗ[ℂ] AffChain n k
  | 0 => LinearMap.id
  | k + 1 =>
    Finsupp.lsum ℂ fun v =>
      LinearMap.smulRight LinearMap.id
        (affCone n k (affBary v) (affSd n k (affBd n k (Finsupp.single v 1))))

lemma affSd_zero (n : ℕ) (c : AffChain n 0) : affSd n 0 c = c := rfl

lemma affSd_succ_single (n k : ℕ) (v : AffSimplex n (k + 1)) :
    affSd n (k + 1) (Finsupp.single v 1) =
      affCone n k (affBary v) (affSd n k (affBd n k (Finsupp.single v 1))) := by
  simp [affSd]

lemma affBd_affSd (n : ℕ) : (k : ℕ) →
    (affBd n k).comp (affSd n (k + 1)) = (affSd n k).comp (affBd n k)
  | 0 => by
    apply Finsupp.lhom_ext'
    intro v
    ext w
    change (affBd n 0 (affSd n 1 (Finsupp.single v 1))) w =
      (affSd n 0 (affBd n 0 (Finsupp.single v 1))) w
    rw [affSd_succ_single, affSd_zero, affBd_affCone_zero]
    have haug : affAug n (affBd n 0 (Finsupp.single v 1)) = 0 :=
      LinearMap.congr_fun (affAug_comp_affBd n) (Finsupp.single v 1)
    rw [haug, zero_smul, sub_zero]
  | k + 1 => by
    have ih := affBd_affSd n k
    apply Finsupp.lhom_ext'
    intro v
    ext w
    change (affBd n (k + 1) (affSd n (k + 2) (Finsupp.single v 1))) w =
      (affSd n (k + 1) (affBd n (k + 1) (Finsupp.single v 1))) w
    rw [affSd_succ_single, affBd_affCone_succ]
    have hzero : affBd n k (affSd n (k + 1) (affBd n (k + 1) (Finsupp.single v 1))) = 0 := by
      have h1 := LinearMap.congr_fun ih (affBd n (k + 1) (Finsupp.single v 1))
      simp only [LinearMap.comp_apply] at h1
      rw [h1]
      have h2 := LinearMap.congr_fun (affBd_comp_affBd n k) (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h2
      rw [h2, map_zero]
    rw [hzero, map_zero, sub_zero]

noncomputable def affT (n : ℕ) : (k : ℕ) → AffChain n k →ₗ[ℂ] AffChain n (k + 1)
  | 0 => 0
  | k + 1 =>
    Finsupp.lsum ℂ fun v =>
      LinearMap.smulRight LinearMap.id
        (affCone n (k + 1) (affBary v)
          (affSd n (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
            affT n k (affBd n k (Finsupp.single v 1))))

lemma affT_zero (n : ℕ) (c : AffChain n 0) : affT n 0 c = 0 := rfl

lemma affT_succ_single (n k : ℕ) (v : AffSimplex n (k + 1)) :
    affT n (k + 1) (Finsupp.single v 1) =
      affCone n (k + 1) (affBary v)
        (affSd n (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
          affT n k (affBd n k (Finsupp.single v 1))) := by
  simp [affT]

lemma affBd_affT_zero (n : ℕ) :
    (affBd n 0).comp (affT n 0) = affSd n 0 - LinearMap.id := by
  ext c w
  simp [affT_zero, affSd_zero]

lemma affBd_affT_succ (n : ℕ) : (k : ℕ) →
    (affBd n (k + 1)).comp (affT n (k + 1)) + (affT n k).comp (affBd n k) =
      affSd n (k + 1) - LinearMap.id
  | 0 => by
    apply Finsupp.lhom_ext'
    intro v
    ext w
    change (affBd n 1 (affT n 1 (Finsupp.single v 1)) +
        affT n 0 (affBd n 0 (Finsupp.single v 1))) w =
      (affSd n 1 (Finsupp.single v 1) - Finsupp.single v (1 : ℂ)) w
    rw [affT_succ_single, affT_zero, sub_zero, add_zero, affBd_affCone_succ]
    have hbd0 : affBd n 0 (affSd n 1 (Finsupp.single v 1) - Finsupp.single v 1) = 0 := by
      rw [map_sub]
      have := LinearMap.congr_fun (affBd_affSd n 0) (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, affSd_zero] at this
      rw [this, sub_self]
    rw [hbd0, map_zero, sub_zero]
  | k + 1 => by
    have ih := affBd_affT_succ n k
    apply Finsupp.lhom_ext'
    intro v
    ext w
    change (affBd n (k + 2) (affT n (k + 2) (Finsupp.single v 1)) +
        affT n (k + 1) (affBd n (k + 1) (Finsupp.single v 1))) w =
      (affSd n (k + 2) (Finsupp.single v 1) - Finsupp.single v (1 : ℂ)) w
    rw [affT_succ_single, affBd_affCone_succ]
    have hbd0 : affBd n (k + 1)
        (affSd n (k + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
          affT n (k + 1) (affBd n (k + 1) (Finsupp.single v 1))) = 0 := by
      rw [map_sub, map_sub]
      have h1 := LinearMap.congr_fun (affBd_affSd n (k + 1)) (Finsupp.single v 1)
      simp only [LinearMap.comp_apply] at h1
      have h2 := LinearMap.congr_fun ih (affBd n (k + 1) (Finsupp.single v 1))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at h2
      have h3 := LinearMap.congr_fun (affBd_comp_affBd n k) (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h3
      rw [h3, map_zero, add_zero] at h2
      rw [h1, h2, sub_self]
    rw [hbd0, map_zero, sub_zero, sub_add_cancel]

/-- Pushing an `AffChain m k` forward along an affine map `stdSimplex.map φ : StdS m → StdS n`. -/
noncomputable def mapAff {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (k : ℕ) :
    AffChain m k →ₗ[ℂ] AffChain n k :=
  Finsupp.lsum ℂ fun v =>
    LinearMap.smulRight LinearMap.id (Finsupp.single (stdSimplex.map φ ∘ v) 1)

lemma mapAff_single {m n k : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (v : AffSimplex m k) :
    mapAff φ k (Finsupp.single v 1) = Finsupp.single (stdSimplex.map φ ∘ v) 1 := by
  simp [mapAff]

lemma stdSimplex_map_affBary {m n k : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (v : AffSimplex m k) :
    stdSimplex.map φ (affBary v) = affBary (stdSimplex.map φ ∘ v) := by
  apply stdSimplex.ext
  rw [stdSimplex.map_coe]
  change FunOnFinite.linearMap ℝ ℝ φ
      (((k + 1 : ℝ)⁻¹) • ∑ i : Fin (k + 1), (v i : Fin (m + 1) → ℝ)) =
    ((k + 1 : ℝ)⁻¹) • ∑ i : Fin (k + 1), (stdSimplex.map φ (v i) : Fin (n + 1) → ℝ)
  rw [map_smul, map_sum]
  rfl

lemma mapAff_affBd {m n k : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    (mapAff φ k).comp (affBd m k) = (affBd n k).comp (mapAff φ (k + 1)) := by
  apply Finsupp.lhom_ext'
  intro v
  ext w
  change (mapAff φ k (affBd m k (Finsupp.single v 1))) w =
    (affBd n k (mapAff φ (k + 1) (Finsupp.single v 1))) w
  rw [affBd_single, mapAff_single, affBd_single, map_sum]
  simp_rw [map_smul, mapAff_single]
  rfl

lemma mapAff_affCone {m n k : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (b : StdS m) :
    (mapAff φ (k + 1)).comp (affCone m k b) =
      (affCone n k (stdSimplex.map φ b)).comp (mapAff φ k) := by
  apply Finsupp.lhom_ext'
  intro v
  ext w
  change (mapAff φ (k + 1) (affCone m k b (Finsupp.single v 1))) w =
    (affCone n k (stdSimplex.map φ b) (mapAff φ k (Finsupp.single v 1))) w
  rw [affCone_single, mapAff_single, mapAff_single, affCone_single]
  have hcons : stdSimplex.map φ ∘ Fin.cons b v =
      Fin.cons (stdSimplex.map φ b) (stdSimplex.map φ ∘ v) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hcons]

lemma mapAff_affSd {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    (k : ℕ) → (mapAff φ k).comp (affSd m k) = (affSd n k).comp (mapAff φ k)
  | 0 => rfl
  | k + 1 => by
    have ih := mapAff_affSd φ k
    apply Finsupp.lhom_ext'
    intro v
    ext w
    change (mapAff φ (k + 1) (affSd m (k + 1) (Finsupp.single v 1))) w =
      (affSd n (k + 1) (mapAff φ (k + 1) (Finsupp.single v 1))) w
    rw [affSd_succ_single, mapAff_single, affSd_succ_single]
    have hc := LinearMap.congr_fun (mapAff_affCone φ (affBary v))
      (affSd m k (affBd m k (Finsupp.single v 1)))
    simp only [LinearMap.comp_apply] at hc
    rw [hc, stdSimplex_map_affBary]
    have hsd := LinearMap.congr_fun ih (affBd m k (Finsupp.single v 1))
    simp only [LinearMap.comp_apply] at hsd
    rw [hsd]
    have hbd := LinearMap.congr_fun (mapAff_affBd φ (k := k)) (Finsupp.single v 1)
    simp only [LinearMap.comp_apply] at hbd
    rw [hbd, mapAff_single]

lemma mapAff_affT {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    (k : ℕ) → (mapAff φ (k + 1)).comp (affT m k) = (affT n k).comp (mapAff φ k)
  | 0 => by
    ext c w
    simp [affT_zero]
  | k + 1 => by
    have ih := mapAff_affT φ k
    apply Finsupp.lhom_ext'
    intro v
    ext w
    change (mapAff φ (k + 2) (affT m (k + 1) (Finsupp.single v 1))) w =
      (affT n (k + 1) (mapAff φ (k + 1) (Finsupp.single v 1))) w
    rw [affT_succ_single, mapAff_single, affT_succ_single]
    have hc := LinearMap.congr_fun (mapAff_affCone φ (affBary v))
      (affSd m (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
        affT m k (affBd m k (Finsupp.single v 1)))
    simp only [LinearMap.comp_apply] at hc
    rw [hc, stdSimplex_map_affBary, map_sub (mapAff φ (k + 1)), map_sub (mapAff φ (k + 1))]
    have hsd := LinearMap.congr_fun (mapAff_affSd φ (k + 1)) (Finsupp.single v 1)
    simp only [LinearMap.comp_apply] at hsd
    have ht := LinearMap.congr_fun ih (affBd m k (Finsupp.single v 1))
    simp only [LinearMap.comp_apply] at ht
    have hbd := LinearMap.congr_fun (mapAff_affBd φ (k := k)) (Finsupp.single v 1)
    simp only [LinearMap.comp_apply] at hbd
    rw [hsd, ht, hbd, mapAff_single]

/-! Diameter bound for barycentric subdivision -/

lemma finsupp_mem_support_sum {α ι : Type*} {s : Finset ι} {f : ι → α →₀ ℂ} {a : α}
    (h : a ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, a ∈ (f i).support := by
  by_contra hall
  push Not at hall
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero (fun i hi => Finsupp.notMem_support_iff.mp (hall i hi))] at h
  exact h rfl

noncomputable def affDiam {n k : ℕ} (v : AffSimplex n k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))

lemma dist_le_affDiam {n k : ℕ} (v : AffSimplex n k) (i j : Fin (k + 1)) :
    dist (v i) (v j) ≤ affDiam v :=
  Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

lemma affDiam_nonneg {n k : ℕ} (v : AffSimplex n k) : 0 ≤ affDiam v :=
  le_trans dist_nonneg (dist_le_affDiam v 0 0)

lemma affDiam_le_iff {n k : ℕ} (v : AffSimplex n k) (r : ℝ) :
    affDiam v ≤ r ↔ ∀ i j : Fin (k + 1), dist (v i) (v j) ≤ r := by
  dsimp [affDiam]
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i j; exact h (i, j) (Finset.mem_univ _)
  · intro h p _; exact h p.1 p.2

lemma dist_bary_vertex_le {n k : ℕ} (v : AffSimplex n (k + 1)) (r : Fin (k + 2)) :
    dist (affBary v) (v r) ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v := by
  change ‖(affBary v : Fin (n + 1) → ℝ) - (v r : Fin (n + 1) → ℝ)‖ ≤ _
  have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have heq : (affBary v : Fin (n + 1) → ℝ) - (v r : Fin (n + 1) → ℝ) =
      ((k + 2 : ℝ)⁻¹) • ∑ i : Fin (k + 2), ((v i : Fin (n + 1) → ℝ) - (v r : Fin (n + 1) → ℝ)) := by
    have hnorm : ((k + 1 : ℕ) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
    have hb : (affBary v : Fin (n + 1) → ℝ) =
        ((k + 2 : ℝ)⁻¹) • ∑ i : Fin (k + 2), (v i : Fin (n + 1) → ℝ) := by
      change (((k + 1 : ℕ) + 1 : ℝ)⁻¹) • ∑ i : Fin (k + 2), (v i : Fin (n + 1) → ℝ) = _
      rw [hnorm]
    rw [hb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hcast : ((k + 2 : ℕ) : ℝ) = (k + 2 : ℝ) := by push_cast; ring
    rw [hcast, inv_mul_cancel₀ (ne_of_gt hk2), one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hk2))]
  have hsum_le :
      ‖∑ i : Fin (k + 2), ((v i : Fin (n + 1) → ℝ) - (v r : Fin (n + 1) → ℝ))‖ ≤
        (k + 1 : ℝ) * affDiam v := by
    rw [Fin.sum_univ_succAbove _ r]
    simp only [sub_self, zero_add]
    calc ‖∑ i : Fin (k + 1), ((v (r.succAbove i) : Fin (n + 1) → ℝ) - (v r : Fin (n + 1) → ℝ))‖
        ≤ ∑ i : Fin (k + 1), ‖(v (r.succAbove i) : Fin (n + 1) → ℝ) - (v r : Fin (n + 1) → ℝ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin (k + 1), affDiam v :=
          Finset.sum_le_sum fun i _ => dist_le_affDiam v (r.succAbove i) r
      _ = (k + 1 : ℝ) * affDiam v := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (k + 2 : ℝ)⁻¹ *
        ‖∑ i : Fin (k + 2), ((v i : Fin (n + 1) → ℝ) - (v r : Fin (n + 1) → ℝ))‖
      ≤ (k + 2 : ℝ)⁻¹ * ((k + 1 : ℝ) * affDiam v) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hk2))
    _ = ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v := by ring

lemma dist_le_of_mem_convexHull {n k : ℕ} (v : AffSimplex n k) (b : StdS n) (r : ℝ)
    (hr : ∀ i : Fin (k + 1), dist b (v i) ≤ r)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ))) :
    dist (b : Fin (n + 1) → ℝ) x ≤ r := by
  have hsub : convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) ⊆
      Metric.closedBall (b : Fin (n + 1) → ℝ) r := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact hr i
  rw [dist_comm]
  exact Metric.mem_closedBall.mp (hsub hx)

lemma affineMap_mem_convexHull {n k : ℕ} (v : AffSimplex n k) (t : StdS k) :
    (affineMap v t : Fin (n + 1) → ℝ) ∈
      convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => t.2.1 i) t.2.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

lemma affBary_mem_convexHull {n k : ℕ} (v : AffSimplex n k) :
    (affBary v : Fin (n + 1) → ℝ) ∈
      convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) := by
  let b : StdS k :=
    ⟨fun _ => ((k + 1 : ℝ)⁻¹),
      ⟨fun _ => inv_nonneg.mpr (by positivity),
        by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcast : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by push_cast; ring
          rw [hcast, mul_inv_cancel₀ (by positivity)]⟩⟩
  have heq : (affBary v : Fin (n + 1) → ℝ) = (affineMap v b : Fin (n + 1) → ℝ) := by
    change ((k + 1 : ℝ)⁻¹) • ∑ i : Fin (k + 1), (v i : Fin (n + 1) → ℝ) =
      ∑ i : Fin (k + 1), ((k + 1 : ℝ)⁻¹) • (v i : Fin (n + 1) → ℝ)
    rw [Finset.smul_sum]
  rw [heq]
  exact affineMap_mem_convexHull v b

lemma affSd_support_diam_and_hull (n : ℕ) : (k : ℕ) → (v : AffSimplex n k) →
    (w : AffSimplex n k) → w ∈ (affSd n k (Finsupp.single v 1)).support →
    (∀ a : Fin (k + 1), (w a : Fin (n + 1) → ℝ) ∈
      convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ))) ∧
    affDiam w ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam v
  | 0, v, w, hw => by
    rw [affSd_zero, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hw
    subst hw
    refine ⟨fun a => subset_convexHull ℝ _ ⟨a, rfl⟩, ?_⟩
    rw [affDiam_le_iff]
    intro i j
    have hij : i = j := by rw [Fin.eq_zero i, Fin.eq_zero j]
    subst hij
    simp
  | k + 1, v, w, hw => by
    rw [affSd_succ_single, affBd_single, map_sum, map_sum] at hw
    have hmem_sum := finsupp_mem_support_sum hw
    obtain ⟨j, -, hwj⟩ := hmem_sum
    rw [map_smul, map_smul] at hwj
    have hwj' : w ∈ (affCone n k (affBary v) (affSd n k (Finsupp.single
      (affFace j v) 1))).support :=
      Finsupp.support_smul hwj
    have hcone_supp : ∃ u ∈ (affSd n k (Finsupp.single (affFace j v) 1)).support,
        w = Fin.cons (affBary v) u := by
      have hc_eq : affCone n k (affBary v) (affSd n k (Finsupp.single (affFace j v) 1)) =
          ∑ u ∈ (affSd n k (Finsupp.single (affFace j v) 1)).support,
            (affSd n k (Finsupp.single (affFace j v) 1) u) •
              Finsupp.single (Fin.cons (affBary v) u) (1 : ℂ) := by
        conv_lhs => rw [← Finsupp.sum_single (affSd n k (Finsupp.single (affFace j v) 1))]
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hs : Finsupp.single u (affSd n k (Finsupp.single (affFace j v) 1) u) =
            (affSd n k (Finsupp.single (affFace j v) 1) u) • Finsupp.single u (1 : ℂ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hs, map_smul, affCone_single]
      rw [hc_eq] at hwj'
      obtain ⟨u, hu, hwu⟩ := finsupp_mem_support_sum hwj'
      have hwu' := Finsupp.support_smul hwu
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hwu'
      exact ⟨u, hu, hwu'⟩
    obtain ⟨u, hu, rfl⟩ := hcone_supp
    obtain ⟨hu_hull, hu_diam⟩ := affSd_support_diam_and_hull n k (affFace j v) u hu
    have hsub_hull :
        convexHull ℝ (Set.range fun i => (affFace j v i : Fin (n + 1) → ℝ)) ⊆
          convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) := by
      apply convexHull_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨j.succAbove i, rfl⟩
    have hbary_hull := affBary_mem_convexHull v
    have hface_diam : affDiam (affFace j v) ≤ affDiam v := by
      rw [affDiam_le_iff]
      intro a b
      exact dist_le_affDiam v (j.succAbove a) (j.succAbove b)
    have hfrac_le : ((k : ℝ) / (k + 1 : ℝ)) ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨fun a => Fin.cases hbary_hull (fun m => hsub_hull (hu_hull m)) a, ?_⟩
    rw [affDiam_le_iff]
    intro a b
    have hcast_frac : ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) = (k + 1 : ℝ) / (k + 2 : ℝ) := by
      push_cast; ring
    rw [hcast_frac]
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
    · simp only [Fin.cons_zero, dist_self]
      exact mul_nonneg (by positivity) (affDiam_nonneg v)
    · intro m
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact dist_le_of_mem_convexHull v (affBary v) _ (dist_bary_vertex_le v)
        (hsub_hull (hu_hull m))
    · intro m
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [dist_comm]
      exact dist_le_of_mem_convexHull v (affBary v) _ (dist_bary_vertex_le v)
        (hsub_hull (hu_hull m))
    · intro m₁ m₂
      simp only [Fin.cons_succ]
      calc dist (u m₂) (u m₁)
          ≤ affDiam u := dist_le_affDiam u m₂ m₁
        _ ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam (affFace j v) := hu_diam
        _ ≤ ((k + 1 : ℝ) / (k + 2 : ℝ)) * affDiam v :=
            mul_le_mul hfrac_le hface_diam (affDiam_nonneg _) (by positivity)

lemma affSd_iter_support_diam (n k : ℕ) : (m : ℕ) → (v w : AffSimplex n k) →
    w ∈ (((affSd n k) ^ m) (Finsupp.single v 1)).support →
    affDiam w ≤ (((k : ℝ) / (k + 1 : ℝ)) ^ m) * affDiam v
  | 0, v, w, hw => by
    rw [pow_zero, Module.End.one_eq_id, LinearMap.id_apply,
      Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hw
    subst hw
    simp
  | m + 1, v, w, hw => by
    have hpow : ((affSd n k) ^ (m + 1)) (Finsupp.single v 1) =
        affSd n k (((affSd n k) ^ m) (Finsupp.single v 1)) := by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hpow] at hw
    have hexpand : affSd n k (((affSd n k) ^ m) (Finsupp.single v 1)) =
        ∑ u ∈ (((affSd n k) ^ m) (Finsupp.single v 1)).support,
          (((affSd n k) ^ m) (Finsupp.single v 1) u) • affSd n k (Finsupp.single u 1) := by
      conv_lhs => rw [← Finsupp.sum_single (((affSd n k) ^ m) (Finsupp.single v 1))]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hs : Finsupp.single u ((((affSd n k) ^ m) (Finsupp.single v 1)) u) =
          ((((affSd n k) ^ m) (Finsupp.single v 1)) u) • Finsupp.single u (1 : ℂ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul]
    rw [hexpand] at hw
    obtain ⟨u, hu, hwu⟩ := finsupp_mem_support_sum hw
    have hwu' := Finsupp.support_smul hwu
    have h1 := (affSd_support_diam_and_hull n k u w hwu').2
    have h2 := affSd_iter_support_diam n k m v u hu
    calc affDiam w
        ≤ ((k : ℝ) / (k + 1 : ℝ)) * affDiam u := h1
      _ ≤ ((k : ℝ) / (k + 1 : ℝ)) * ((((k : ℝ) / (k + 1 : ℝ)) ^ m) * affDiam v) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (((k : ℝ) / (k + 1 : ℝ)) ^ (m + 1)) * affDiam v := by rw [pow_succ']; ring

lemma dist_affineMap_le_affDiam {n k : ℕ} (v : AffSimplex n k) (x y : StdS k) :
    dist (affineMap v x) (affineMap v y) ≤ affDiam v := by
  have hx := affineMap_mem_convexHull v x
  have hy := affineMap_mem_convexHull v y
  apply dist_le_of_mem_convexHull v (affineMap v x) (affDiam v) _ hy
  intro i
  rw [dist_comm]
  exact dist_le_of_mem_convexHull v (v i) (affDiam v) (fun j => dist_le_affDiam v i j) hx

/-! Lifting `affSd` and `affT` to `singularChainComplex` and `UVSimplices` -/

noncomputable def toSimplex (X : TopCat.{0}) {n : ℕ} (f : C(StdS n, X)) :
    (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n)) :=
  (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n))).symm f

noncomputable abbrev fromSimplex (X : TopCat.{0}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) :
    C(StdS n, X) :=
  TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n)) σ

lemma fromSimplex_toSimplex (X : TopCat.{0}) {n : ℕ} (f : C(StdS n, X)) :
    fromSimplex X (toSimplex X f) = f :=
  (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n))).apply_symm_apply f

lemma toSimplex_fromSimplex (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) :
    toSimplex X (fromSimplex X σ) = σ :=
  (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n))).symm_apply_apply σ

lemma fromSimplex_map (X : TopCat.{0}) {m n : ℕ} (φ : (SimplexCategory.mk m) ⟶
    (SimplexCategory.mk n))
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) :
    fromSimplex X ((TopCat.toSSet.obj X).map φ.op σ) =
      (fromSimplex X σ).comp ⟨stdSimplex.map φ.toOrderHom, stdSimplex.continuous_map _⟩ := by
  ext t
  rfl

lemma fromSimplex_δ (X : TopCat.{0}) {n : ℕ} (j : Fin (n + 2))
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk (n + 1)))) :
    fromSimplex X ((TopCat.toSSet.obj X).δ j σ) =
      (fromSimplex X σ).comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩ :=
  fromSimplex_map X (SimplexCategory.δ j) σ

lemma fromSimplex_toSSet_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) :
    fromSimplex Y ((TopCat.toSSet.map f).app (.op (SimplexCategory.mk n)) σ) =
      f.hom.comp (fromSimplex X σ) := by
  ext t
  rfl

noncomputable def idVert (n : ℕ) : AffSimplex n n :=
  fun i => stdSimplex.vertex i

lemma affineMap_idVert (n : ℕ) : affineMap (idVert n) = ContinuousMap.id (StdS n) := by
  ext t a
  change (∑ i : Fin (n + 1), t i • (stdSimplex.vertex i : Fin (n + 1) → ℝ)) a = t a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdSimplex.vertex_coe]
  simp [Pi.single_apply]

/-- Push an `AffChain n k` into `Hom(ℂ, C_k(X))` along a singular `n`-simplex `σ`. -/
noncomputable def pushAff (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) (k : ℕ)
    (c : AffChain n k) : coeffC ⟶ (sChain X).X k :=
  c.sum fun v r =>
    r • (TopCat.toSSet.obj X).ιChainComplex (toSimplex X ((fromSimplex X σ).comp (affineMap v)))

lemma pushAff_zero (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) (k : ℕ) :
    pushAff X σ k 0 = 0 := by
  simp [pushAff]

lemma pushAff_add (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) (k : ℕ)
    (a b : AffChain n k) :
    pushAff X σ k (a + b) = pushAff X σ k a + pushAff X σ k b := by
  dsimp [pushAff]
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)

lemma pushAff_smul (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) (k : ℕ)
    (r : ℂ) (a : AffChain n k) :
    pushAff X σ k (r • a) = r • pushAff X σ k a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [pushAff_zero]
  | add x y hx hy => rw [smul_add, pushAff_add, hx, hy, pushAff_add, smul_add]
  | single v s =>
    rw [Finsupp.smul_single, smul_eq_mul]
    dsimp [pushAff]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_smul]

lemma pushAff_sub (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) (k : ℕ)
    (a b : AffChain n k) :
    pushAff X σ k (a - b) = pushAff X σ k a - pushAff X σ k b := by
  rw [sub_eq_add_neg, pushAff_add, ← neg_one_smul ℂ b, pushAff_smul, neg_one_smul, ← sub_eq_add_neg]

lemma pushAff_single (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) (k : ℕ)
    (v : AffSimplex n k) :
    pushAff X σ k (Finsupp.single v 1) =
      (TopCat.toSSet.obj X).ιChainComplex (toSimplex X ((fromSimplex X σ).comp (affineMap v))) := by
  dsimp [pushAff]
  rw [Finsupp.sum_single_index (h := fun v s => s • (TopCat.toSSet.obj X).ιChainComplex
        (toSimplex X ((fromSimplex X σ).comp (affineMap v)))) (zero_smul ℂ _), one_smul]

lemma pushAff_single_idVert (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) :
    pushAff X σ n (Finsupp.single (idVert n) 1) =
      (TopCat.toSSet.obj X).ιChainComplex σ := by
  rw [pushAff_single, affineMap_idVert, ContinuousMap.comp_id, toSimplex_fromSimplex]

lemma neg_one_pow_zsmul {M : Type*} [AddCommGroup M] [Module ℂ M] (m : ℕ) (x : M) :
    ((-1 : ℤ) ^ m) • x = ((-1 : ℂ) ^ m) • x := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, hm.neg_one_pow, one_zsmul, one_smul]
  · rw [hm.neg_one_pow, hm.neg_one_pow, neg_one_zsmul, neg_one_smul]

lemma pushAff_comp_d (X : TopCat.{0}) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op
    (SimplexCategory.mk n))) (k : ℕ)
    (c : AffChain n (k + 1)) :
    pushAff X σ (k + 1) c ≫ (sChain X).d (k + 1) k =
      pushAff X σ k (affBd n k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [pushAff_zero]
  | add a b ha hb =>
    rw [pushAff_add, Preadditive.add_comp, ha, hb, map_add, pushAff_add]
  | single v r =>
    have hs : Finsupp.single v r = r • Finsupp.single v (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, pushAff_smul, Linear.smul_comp, map_smul, pushAff_smul]
    congr 1
    rw [pushAff_single, affBd_single]
    have hd : (TopCat.toSSet.obj X).ιChainComplex
          (toSimplex X ((fromSimplex X σ).comp (affineMap v))) ≫
          (sChain X).d (k + 1) k =
        ∑ j : Fin (k + 2), (-1 : ℤ) ^ j.val •
          (TopCat.toSSet.obj X).ιChainComplex
            ((TopCat.toSSet.obj X).δ j (toSimplex X ((fromSimplex X σ).comp (affineMap v)))) :=
      SSet.ιChainComplex_d (TopCat.toSSet.obj X) coeffC _
    rw [hd]
    have hsum : pushAff X σ k
        (∑ j : Fin (k + 2), (-1 : ℂ) ^ j.val • Finsupp.single (affFace j v) 1) =
        ∑ j : Fin (k + 2), (-1 : ℂ) ^ j.val • pushAff X σ k (Finsupp.single (affFace j v) 1) := by
      induction (Finset.univ : Finset (Fin (k + 2))) using Finset.induction_on with
      | empty => simp [pushAff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, pushAff_add, pushAff_smul, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pushAff_single, neg_one_pow_zsmul]
    congr 2
    apply (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk k))).injective
    change fromSimplex X ((TopCat.toSSet.obj X).δ j _) = fromSimplex X (toSimplex X _)
    rw [fromSimplex_δ, fromSimplex_toSimplex, fromSimplex_toSimplex,
      ContinuousMap.comp_assoc, affineMap_comp_face]

lemma pushAff_δ (X : TopCat.{0}) {n : ℕ} (j : Fin (n + 2))
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk (n + 1)))) (k : ℕ) (c : AffChain n k) :
    pushAff X ((TopCat.toSSet.obj X).δ j σ) k c =
      pushAff X σ k (mapAff j.succAbove k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [pushAff_zero]
  | add a b ha hb =>
    rw [pushAff_add, map_add, pushAff_add, ha, hb]
  | single v r =>
    have hs : Finsupp.single v r = r • Finsupp.single v (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, pushAff_smul, map_smul, pushAff_smul]
    congr 1
    rw [pushAff_single, mapAff_single, pushAff_single]
    congr 2
    rw [fromSimplex_δ, ContinuousMap.comp_assoc]
    congr 1
    ext t a
    change (stdSimplex.map j.succAbove (affineMap v t)) a =
      (affineMap (stdSimplex.map j.succAbove ∘ v) t) a
    rw [stdSimplex.map_coe]
    have hlin : FunOnFinite.linearMap ℝ ℝ j.succAbove
        (∑ i : Fin (k + 1), t i • (v i : Fin (n + 1) → ℝ)) =
        ∑ i : Fin (k + 1), t i • (stdSimplex.map j.succAbove (v i) : Fin (n + 2) → ℝ) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, stdSimplex.map_coe]
    exact congrFun hlin a

lemma pushAff_comp_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (k : ℕ) (c : AffChain n k) :
    pushAff X σ k c ≫ (sChainMap f).f k =
      pushAff Y ((TopCat.toSSet.map f).app (.op (SimplexCategory.mk n)) σ) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [pushAff_zero]
  | add a b ha hb =>
    rw [pushAff_add, Preadditive.add_comp, ha, hb, pushAff_add]
  | single v r =>
    have hs : Finsupp.single v r = r • Finsupp.single v (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, pushAff_smul, Linear.smul_comp, pushAff_smul]
    congr 1
    rw [pushAff_single, pushAff_single]
    have hm : (TopCat.toSSet.obj X).ιChainComplex
          (toSimplex X ((fromSimplex X σ).comp (affineMap v))) ≫ (sChainMap f).f k =
        (TopCat.toSSet.obj Y).ιChainComplex
          ((TopCat.toSSet.map f).app (.op (SimplexCategory.mk k))
            (toSimplex X ((fromSimplex X σ).comp (affineMap v)))) :=
      SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map f) (R := coeffC)
        (x := toSimplex X ((fromSimplex X σ).comp (affineMap v)))
    rw [hm]
    rfl

/-! Simplicial subset of `(U, V)`-small simplices and its Mayer-Vietoris SES -/

noncomputable abbrev UVSimplices (X : TopCat.{0}) (U V : Set X) : SSet.{0} where
  obj n := { σ : (TopCat.toSSet.obj X).obj n //
    Set.range (TopCat.toSSetObjEquiv X n σ) ⊆ U ∨
    Set.range (TopCat.toSSetObjEquiv X n σ) ⊆ V }
  map f := TypeCat.ofHom fun σ => ⟨(TopCat.toSSet.obj X).map f σ.1, by
    have hsub : Set.range (TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).map f σ.1)) ⊆
        Set.range (TopCat.toSSetObjEquiv X _ σ.1) := by
      rintro y ⟨t, rfl⟩
      exact ⟨stdSimplex.map f.unop.toOrderHom t, rfl⟩
    exact σ.2.imp (fun h => Set.Subset.trans hsub h) (fun h => Set.Subset.trans hsub h)⟩
  map_id n := by
    ext σ
    exact congrArg (fun m => m σ.1) ((TopCat.toSSet.obj X).map_id n)
  map_comp f g := by
    ext σ
    exact congrArg (fun m => m σ.1) ((TopCat.toSSet.obj X).map_comp f g)

noncomputable def uvInclSSet (X : TopCat.{0}) (U V : Set X) : UVSimplices X U V ⟶
    TopCat.toSSet.obj X where
  app _ := TypeCat.ofHom fun σ => σ.1
  naturality _ _ _ := rfl

noncomputable abbrev uvChainComplex (X : TopCat.{0}) (U V : Set X) :
    ChainComplex (ModuleCat.{0} ℂ) ℕ :=
  (UVSimplices X U V).chainComplex coeffC

noncomputable abbrev uvInclChain (X : TopCat.{0}) (U V : Set X) :
    uvChainComplex X U V ⟶ sChain X :=
  SSet.chainComplexMap (uvInclSSet X U V) coeffC

/-- Push an `AffChain n k` into `uvChainComplex X U V` whenever every simplex in `c.support`
maps into `U` or `V` under `σ ∘ affineMap v`. -/
noncomputable def pushAffUV (X : TopCat.{0}) (U V : Set X) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (k : ℕ) (c : AffChain n k)
    (hc : ∀ v ∈ c.support,
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ V) :
    coeffC ⟶ (uvChainComplex X U V).X k :=
  ∑ v ∈ c.support.attach,
    (c v.1) • (UVSimplices X U V).ιChainComplex
      (show (UVSimplices X U V).obj (.op (SimplexCategory.mk k)) from
        ⟨toSimplex X ((fromSimplex X σ).comp (affineMap v.1)), by
          have hv := hc v.1 v.2
          rwa [show TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk k))
            (toSimplex X ((fromSimplex X σ).comp (affineMap v.1))) =
            (fromSimplex X σ).comp (affineMap v.1) from fromSimplex_toSimplex X _]⟩)

lemma pushAffUV_comp_incl (X : TopCat.{0}) (U V : Set X) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (k : ℕ) (c : AffChain n k)
    (hc : ∀ v ∈ c.support,
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ V) :
    pushAffUV X U V σ k c hc ≫ (uvInclChain X U V).f k = pushAff X σ k c := by
  dsimp [pushAffUV, pushAff, Finsupp.sum]
  rw [Preadditive.sum_comp, ← Finset.sum_attach c.support]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Linear.smul_comp]
  congr 1
  exact SSet.ι_chainComplexMap_f (f := uvInclSSet X U V) (R := coeffC)
    (x := show (UVSimplices X U V).obj (.op (SimplexCategory.mk k)) from
      ⟨toSimplex X ((fromSimplex X σ).comp (affineMap v.1)), _⟩)

lemma affineMap_range_subset_of_vertices_in_hull {n k l : ℕ}
    (v : AffSimplex n k) (w : AffSimplex n l)
    (hhull : ∀ a : Fin (l + 1), (w a : Fin (n + 1) → ℝ) ∈
      convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ))) :
    Set.range (affineMap w) ⊆ Set.range (affineMap v) := by
  rintro _ ⟨t, rfl⟩
  have hmem_hull : (affineMap w t : Fin (n + 1) → ℝ) ∈
      convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) := by
    have hsub : convexHull ℝ (Set.range fun a => (w a : Fin (n + 1) → ℝ)) ⊆
        convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) := by
      apply convexHull_min _ (convex_convexHull _ _)
      rintro _ ⟨a, rfl⟩
      exact hhull a
    exact hsub (affineMap_mem_convexHull w t)
  let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    ∑ i : Fin (k + 1), (LinearMap.proj i).smulRight (v i : Fin (n + 1) → ℝ)
  have hL : ∀ s : Fin (k + 1) → ℝ, L s = ∑ i : Fin (k + 1), s i • (v i : Fin (n + 1) → ℝ) := by
    intro s
    simp [L]
  have hsubL : convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) ⊆
      L '' stdSimplex ℝ (Fin (k + 1)) := by
    apply convexHull_min _ (Convex.linear_image (convex_stdSimplex ℝ (Fin (k + 1))) L)
    rintro _ ⟨i, rfl⟩
    refine ⟨(stdSimplex.vertex i : Fin (k + 1) → ℝ), (stdSimplex.vertex i).2, ?_⟩
    rw [hL]
    ext a
    simp only [stdSimplex.vertex_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  obtain ⟨s, hs, hLs⟩ := hsubL hmem_hull
  refine ⟨⟨s, hs⟩, ?_⟩
  apply stdSimplex.ext
  change ∑ i : Fin (k + 1), s i • (v i : Fin (n + 1) → ℝ) = (affineMap w t : Fin (n + 1) → ℝ)
  rw [← hL s, hLs]

lemma affSd_support_small_step {n k : ℕ} (X : TopCat.{0}) (U V : Set X)
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (c : AffChain n k)
    (hc : ∀ v ∈ c.support,
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ V) :
    ∀ w ∈ (affSd n k c).support,
      Set.range ((fromSimplex X σ).comp (affineMap w)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap w)) ⊆ V := by
  intro w hw
  have hexp : affSd n k c =
      ∑ v ∈ c.support, (c v) • affSd n k (Finsupp.single v 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : Finsupp.single v (c v) = c v • Finsupp.single v (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul]
  rw [hexp] at hw
  obtain ⟨v, hv, hwv⟩ := finsupp_mem_support_sum hw
  have hwv' := Finsupp.support_smul hwv
  have hrange := affineMap_range_subset_of_vertices_in_hull v w
    (affSd_support_diam_and_hull n k v w hwv').1
  have hcomp : Set.range ((fromSimplex X σ).comp (affineMap w)) ⊆
      Set.range ((fromSimplex X σ).comp (affineMap v)) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := hrange ⟨t, rfl⟩
    exact ⟨u, by change fromSimplex X σ (affineMap v u) = fromSimplex X σ (affineMap w t); rw [hu]⟩
  exact (hc v hv).imp (fun h => Set.Subset.trans hcomp h) (fun h => Set.Subset.trans hcomp h)

lemma affSd_iter_support_small {n k : ℕ} (X : TopCat.{0}) (U V : Set X)
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (c : AffChain n k)
    (hc : ∀ v ∈ c.support,
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ V) :
    (m : ℕ) → (w : AffSimplex n k) → w ∈ (((affSd n k) ^ m) c).support →
      Set.range ((fromSimplex X σ).comp (affineMap w)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap w)) ⊆ V
  | 0, w, hw => by
    rw [pow_zero, Module.End.one_eq_id, LinearMap.id_apply] at hw
    exact hc w hw
  | m + 1, w, hw => by
    have hpow : ((affSd n k) ^ (m + 1)) c = affSd n k (((affSd n k) ^ m) c) := by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hpow] at hw
    exact affSd_support_small_step X U V σ (((affSd n k) ^ m) c)
      (affSd_iter_support_small X U V σ c hc m) w hw

lemma affT_support_hull (n : ℕ) : (k : ℕ) → (v : AffSimplex n k) → (w : AffSimplex n (k + 1)) →
    w ∈ (affT n k (Finsupp.single v 1)).support →
    ∀ a : Fin (k + 2), (w a : Fin (n + 1) → ℝ) ∈
      convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ))
  | 0, v, w, hw => by
    rw [affT_zero] at hw
    simp at hw
  | k + 1, v, w, hw => by
    rw [affT_succ_single] at hw
    set inner := affSd n (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
      affT n k (affBd n k (Finsupp.single v 1)) with hinner
    have hc_eq : affCone n (k + 1) (affBary v) inner =
        ∑ u ∈ inner.support, (inner u) • Finsupp.single (Fin.cons (affBary v) u) (1 : ℂ) := by
      conv_lhs => rw [← Finsupp.sum_single inner]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hs : Finsupp.single u (inner u) = inner u • Finsupp.single u (1 : ℂ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, affCone_single]
    rw [hc_eq] at hw
    obtain ⟨u, hu, hwu⟩ := finsupp_mem_support_sum hw
    have hwu' := Finsupp.support_smul hwu
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hwu'
    subst hwu'
    have hbary_hull := affBary_mem_convexHull v
    have hu_hull : ∀ a : Fin (k + 2), (u a : Fin (n + 1) → ℝ) ∈
        convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) := by
      have hu1 := Finsupp.support_sub hu
      rw [Finset.mem_union] at hu1
      rcases hu1 with hu2 | huT
      · have hu3 := Finsupp.support_sub hu2
        rw [Finset.mem_union] at hu3
        rcases hu3 with huSd | huV
        · exact (affSd_support_diam_and_hull n (k + 1) v u huSd).1
        · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at huV
          subst huV
          exact fun a => subset_convexHull ℝ _ ⟨a, rfl⟩
      · rw [affBd_single, map_sum] at huT
        obtain ⟨j, -, huj⟩ := finsupp_mem_support_sum huT
        rw [map_smul] at huj
        have huj' := Finsupp.support_smul huj
        have hih := affT_support_hull n k (affFace j v) u huj'
        have hsub : convexHull ℝ (Set.range fun i => (affFace j v i : Fin (n + 1) → ℝ)) ⊆
            convexHull ℝ (Set.range fun i => (v i : Fin (n + 1) → ℝ)) := by
          apply convexHull_mono
          rintro _ ⟨i, rfl⟩
          exact ⟨j.succAbove i, rfl⟩
        exact fun a => hsub (hih a)
    exact fun a => Fin.cases hbary_hull hu_hull a

lemma affT_support_small {n k : ℕ} (X : TopCat.{0}) (U V : Set X)
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (c : AffChain n k)
    (hc : ∀ v ∈ c.support,
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ V) :
    ∀ w ∈ (affT n k c).support,
      Set.range ((fromSimplex X σ).comp (affineMap w)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap w)) ⊆ V := by
  intro w hw
  have hexp : affT n k c = ∑ v ∈ c.support, (c v) • affT n k (Finsupp.single v 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : Finsupp.single v (c v) = c v • Finsupp.single v (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul]
  rw [hexp] at hw
  obtain ⟨v, hv, hwv⟩ := finsupp_mem_support_sum hw
  have hwv' := Finsupp.support_smul hwv
  have hrange := affineMap_range_subset_of_vertices_in_hull v w (affT_support_hull n k v w hwv')
  have hcomp : Set.range ((fromSimplex X σ).comp (affineMap w)) ⊆
      Set.range ((fromSimplex X σ).comp (affineMap v)) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := hrange ⟨t, rfl⟩
    exact ⟨u, by change fromSimplex X σ (affineMap v u) = fromSimplex X σ (affineMap w t); rw [hu]⟩
  exact (hc v hv).imp (fun h => Set.Subset.trans hcomp h) (fun h => Set.Subset.trans hcomp h)

/-! Face-hereditary subdivision count `m(σ)` so `m(δ_j σ) ≤ m(σ)` is 2 lines -/

def isFaceSmallAt (X : TopCat.{0}) (U V : Set X) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (m : ℕ) : Prop :=
  ∀ (k : ℕ) (φ : Fin (k + 1) → Fin (n + 1)), StrictMono φ →
    ∀ v ∈ (((affSd k k) ^ m) (Finsupp.single (idVert k) 1)).support,
      Set.range ((fromSimplex X σ).comp
        ((⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩ : C(StdS k, StdS n)).comp
          (affineMap v))) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp
        ((⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩ : C(StdS k, StdS n)).comp
          (affineMap v))) ⊆ V

lemma dist_stdSimplex_map_le {k n : ℕ} (φ : Fin (k + 1) → Fin (n + 1)) (hφ : StrictMono φ)
    (x y : StdS k) : dist (stdSimplex.map φ x) (stdSimplex.map φ y) ≤ dist x y := by
  change ‖(stdSimplex.map φ x : Fin (n + 1) → ℝ) - (stdSimplex.map φ y : Fin (n + 1) → ℝ)‖ ≤
    ‖(x : Fin (k + 1) → ℝ) - (y : Fin (k + 1) → ℝ)‖
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro b
  simp only [Pi.sub_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases hb : ∃ a : Fin (k + 1), φ a = b
  · obtain ⟨a, rfl⟩ := hb
    have hfilt : Finset.univ.filter (fun z : Fin (k + 1) => φ z = φ a) = {a} := by
      ext z; simp [hφ.injective.eq_iff]
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
    exact norm_le_pi_norm ((x : Fin (k + 1) → ℝ) - (y : Fin (k + 1) → ℝ)) a
  · have hfilt : Finset.univ.filter (fun z : Fin (k + 1) => φ z = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _ hz; exact hb ⟨z, hz⟩
    rw [hfilt, Finset.sum_empty, Finset.sum_empty, sub_self, norm_zero]
    exact norm_nonneg _

lemma exists_face_sd_small (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) :
    ∃ m : ℕ, isFaceSmallAt X U V σ m := by
  let f := fromSimplex X σ
  have hcov : (Set.univ : Set (StdS n)) ⊆
      ⋃ b : Bool, (if b then f ⁻¹' U else f ⁻¹' V) := by
    intro t _
    have ht : f t ∈ U ∪ V := by rw [hUV]; trivial
    rcases ht with h | h
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
  have hopen : ∀ b : Bool, IsOpen (if b then f ⁻¹' U else f ⁻¹' V) := by
    intro b; cases b
    · exact hV.preimage f.continuous
    · exact hU.preimage f.continuous
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  have hr_lt : ((n : ℝ) / (n + 1 : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hr_nn : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) := by positivity
  have htend : Filter.Tendsto (fun m : ℕ => ((n : ℝ) / (n + 1 : ℝ)) ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (half_pos hδpos))).exists
  refine ⟨m, fun k φ hφ v hv => ?_⟩
  have hkn : k ≤ n := by
    have hcard := Fintype.card_le_of_injective φ hφ.injective
    simp only [Fintype.card_fin] at hcard
    omega
  have hkn_real : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have hfrac : ((k : ℝ) / (k + 1 : ℝ)) ≤ ((n : ℝ) / (n + 1 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiam0 : affDiam (idVert k) ≤ 1 := by
    rw [affDiam_le_iff]
    intro i j
    change dist (idVert k i : Fin (k + 1) → ℝ) (idVert k j : Fin (k + 1) → ℝ) ≤ 1
    exact le_trans
      (Metric.dist_le_diam_of_mem (bounded_stdSimplex (Fin (k + 1))) (idVert k i).2 (idVert k j).2)
      diam_stdSimplex_le
  have hdv : affDiam v < δ := by
    have h1 := affSd_iter_support_diam k k m (idVert k) v hv
    have h2 : ((k : ℝ) / (k + 1 : ℝ)) ^ m ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) hfrac m
    have h3 : ((k : ℝ) / (k + 1 : ℝ)) ^ m * affDiam (idVert k) ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ m := by
      calc ((k : ℝ) / (k + 1 : ℝ)) ^ m * affDiam (idVert k)
          ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ m * 1 :=
            mul_le_mul_of_nonneg_left hdiam0 (by positivity)
        _ = ((k : ℝ) / (k + 1 : ℝ)) ^ m := mul_one _
        _ ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ m := h2
    linarith
  let g : C(StdS k, StdS n) :=
    (⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩ : C(StdS k, StdS n)).comp (affineMap v)
  obtain ⟨b, hb⟩ := hleb (g (stdSimplex.vertex 0)) (Set.mem_univ _)
  have hball : Set.range g ⊆ Metric.ball (g (stdSimplex.vertex 0)) δ := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_ball, dist_comm]
    calc dist (g (stdSimplex.vertex 0)) (g t)
        ≤ dist (affineMap v (stdSimplex.vertex 0)) (affineMap v t) :=
          dist_stdSimplex_map_le φ hφ _ _
      _ ≤ affDiam v := dist_affineMap_le_affDiam v _ _
      _ < δ := hdv
  have hsub : Set.range g ⊆ (if b then f ⁻¹' U else f ⁻¹' V) :=
    Set.Subset.trans hball hb
  cases b
  · right; rintro _ ⟨t, rfl⟩; exact hsub ⟨t, rfl⟩
  · left; rintro _ ⟨t, rfl⟩; exact hsub ⟨t, rfl⟩

noncomputable def sdCountF (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V =
      Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) : ℕ :=
  letI := Classical.decPred (isFaceSmallAt X U V σ)
  Nat.find (exists_face_sd_small X U V hU hV hUV σ)

lemma sdCountF_spec (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) :
    ∀ v ∈ (((affSd n n) ^ (sdCountF X U V hU hV hUV σ)) (Finsupp.single (idVert n) 1)).support,
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ U ∨
      Set.range ((fromSimplex X σ).comp (affineMap v)) ⊆ V := by
  classical
  have h := Nat.find_spec (exists_face_sd_small X U V hU hV hUV σ) n id strictMono_id
  intro v hv
  have h1 := h v hv
  have hid : (⟨stdSimplex.map (id : Fin (n + 1) → Fin (n + 1)), stdSimplex.continuous_map _⟩ :
      C(StdS n, StdS n)) = ContinuousMap.id _ := by
    ext t; exact congrFun (congrArg Subtype.val (stdSimplex.map_id_apply t)) _
  rwa [hid, ContinuousMap.id_comp] at h1

lemma sdCountF_eq_zero (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n)))
    (hσ : Set.range (fromSimplex X σ) ⊆ U ∨ Set.range (fromSimplex X σ) ⊆ V) :
    sdCountF X U V hU hV hUV σ = 0 := by
  classical
  apply Nat.le_zero.mp
  dsimp [sdCountF]
  apply Nat.find_min'
  intro k φ _ v _
  have hsub : Set.range ((fromSimplex X σ).comp
      ((⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩ : C(StdS k, StdS n)).comp
        (affineMap v))) ⊆
      Set.range (fromSimplex X σ) := by
    rintro _ ⟨t, rfl⟩; exact ⟨stdSimplex.map φ (affineMap v t), rfl⟩
  exact hσ.imp (fun h => Set.Subset.trans hsub h) (fun h => Set.Subset.trans hsub h)

lemma sdCountF_δ_le (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ} (j : Fin (n + 2))
    (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk (n + 1)))) :
    sdCountF X U V hU hV hUV ((TopCat.toSSet.obj X).δ j σ) ≤
      sdCountF X U V hU hV hUV σ := by
  classical
  dsimp [sdCountF]
  apply Nat.find_min'
  intro k φ hφ v hv
  have hcomp_mono : StrictMono (j.succAbove ∘ φ) := (Fin.strictMono_succAbove j).comp hφ
  have h := Nat.find_spec (exists_face_sd_small X U V hU hV hUV σ) k (j.succAbove ∘ φ)
    hcomp_mono v hv
  have heq : (fromSimplex X ((TopCat.toSSet.obj X).δ j σ)).comp
      ((⟨stdSimplex.map φ, stdSimplex.continuous_map _⟩ : C(StdS k, StdS n)).comp (affineMap v)) =
      (fromSimplex X σ).comp
        ((⟨stdSimplex.map (j.succAbove ∘ φ), stdSimplex.continuous_map _⟩ :
          C(StdS k, StdS (n + 1))).comp (affineMap v)) := by
    rw [fromSimplex_δ]
    ext t
    change fromSimplex X σ (stdSimplex.map j.succAbove (stdSimplex.map φ (affineMap v t))) =
      fromSimplex X σ (stdSimplex.map (j.succAbove ∘ φ) (affineMap v t))
    rw [stdSimplex.map_comp_apply]
  rwa [heq]

/-! Hatcher's iterated subdivision homotopy `D_m`, `D`, and chain homotopy equivalence
    `uvInclChain` -/

noncomputable def affDm (n k m : ℕ) : AffChain n k →ₗ[ℂ] AffChain n (k + 1) :=
  ∑ j ∈ Finset.range m, (affT n k).comp ((affSd n k) ^ j)

lemma mapAff_affSd_pow {m n k : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) : (r : ℕ) →
    (mapAff φ k).comp ((affSd m k) ^ r) = ((affSd n k) ^ r).comp (mapAff φ k)
  | 0 => by simp only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]
  | r + 1 => by
    have ih := mapAff_affSd_pow (k := k) φ r
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, mapAff_affSd φ k, LinearMap.comp_assoc, ih,
      ← LinearMap.comp_assoc]

lemma mapAff_affDm {m n k r : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    (mapAff φ (k + 1)).comp (affDm m k r) = (affDm n k r).comp (mapAff φ k) := by
  apply LinearMap.ext
  intro c
  simp only [affDm, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := LinearMap.congr_fun (mapAff_affT φ k) (((affSd m k) ^ j) c)
  have h2 := LinearMap.congr_fun (mapAff_affSd_pow (k := k) φ j) c
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, h2]

lemma affBd_affSd_pow (n k : ℕ) : (r : ℕ) →
    (affBd n k).comp ((affSd n (k + 1)) ^ r) = ((affSd n k) ^ r).comp (affBd n k)
  | 0 => by simp only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]
  | r + 1 => by
    have ih := affBd_affSd_pow n k r
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, affBd_affSd n k, LinearMap.comp_assoc, ih,
      ← LinearMap.comp_assoc]

lemma affBd_affDm_zero (n m : ℕ) :
    (affBd n 0).comp (affDm n 0 m) = (affSd n 0) ^ m - LinearMap.id := by
  induction m with
  | zero =>
    rw [affDm, Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero, pow_zero,
      Module.End.one_eq_id]
    exact (sub_self (LinearMap.id : AffChain n 0 →ₗ[ℂ] AffChain n 0)).symm
  | succ m ih =>
    dsimp [affDm] at ih ⊢
    rw [Finset.sum_range_succ, LinearMap.comp_add, ih]
    have hstep : (affBd n 0).comp ((affT n 0).comp ((affSd n 0) ^ m)) =
        (affSd n 0) ^ (m + 1) - (affSd n 0) ^ m := by
      rw [← LinearMap.comp_assoc, affBd_affT_zero, LinearMap.sub_comp, LinearMap.id_comp,
        pow_succ', Module.End.mul_eq_comp]
    rw [hstep]
    abel

lemma affBd_affDm_succ (n k m : ℕ) :
    (affBd n (k + 1)).comp (affDm n (k + 1) m) + (affDm n k m).comp (affBd n k) =
      (affSd n (k + 1)) ^ m - LinearMap.id := by
  induction m with
  | zero =>
    rw [affDm, affDm, Finset.range_zero, Finset.sum_empty, Finset.sum_empty, LinearMap.comp_zero,
      LinearMap.zero_comp, add_zero, pow_zero, Module.End.one_eq_id]
    exact (sub_self (LinearMap.id : AffChain n (k + 1) →ₗ[ℂ] AffChain n (k + 1))).symm
  | succ m ih =>
    dsimp [affDm] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.comp_add, LinearMap.add_comp]
    have hstep :
        (affBd n (k + 1)).comp ((affT n (k + 1)).comp ((affSd n (k + 1)) ^ m)) +
        ((affT n k).comp ((affSd n k) ^ m)).comp (affBd n k) =
        (affSd n (k + 1)) ^ (m + 1) - (affSd n (k + 1)) ^ m := by
      apply LinearMap.ext
      intro c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply]
      have hcomm := LinearMap.congr_fun (affBd_affSd_pow n k m) c
      simp only [LinearMap.comp_apply] at hcomm
      rw [← hcomm]
      have hht := LinearMap.congr_fun (affBd_affT_succ n k) (((affSd n (k + 1)) ^ m) c)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at hht
      rw [hht, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    calc ((affBd n (k + 1)).comp (∑ j ∈ Finset.range m, (affT n (k + 1)).comp ((affSd n (k +
      1)) ^ j)) +
            (affBd n (k + 1)).comp ((affT n (k + 1)).comp ((affSd n (k + 1)) ^ m))) +
          ((∑ j ∈ Finset.range m, (affT n k).comp ((affSd n k) ^ j)).comp (affBd n k) +
            ((affT n k).comp ((affSd n k) ^ m)).comp (affBd n k))
        = ((affBd n (k + 1)).comp (∑ j ∈ Finset.range m, (affT n (k + 1)).comp ((affSd n (k +
          1)) ^ j)) +
            (∑ j ∈ Finset.range m, (affT n k).comp ((affSd n k) ^ j)).comp (affBd n k)) +
          ((affBd n (k + 1)).comp ((affT n (k + 1)).comp ((affSd n (k + 1)) ^ m)) +
            ((affT n k).comp ((affSd n k) ^ m)).comp (affBd n k)) := by abel
      _ = ((affSd n (k + 1)) ^ m - LinearMap.id) +
          ((affSd n (k + 1)) ^ (m + 1) - (affSd n (k + 1)) ^ m) := by rw [ih, hstep]
      _ = (affSd n (k + 1)) ^ (m + 1) - LinearMap.id := by abel

/-- Hatcher's homotopy `D : C_n(X) ⟶ C_{n+1}(X)` sending `σ` to `D_{m(σ)}(σ)`. -/
noncomputable def hatcherD (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (n : ℕ) :
    (sChain X).X n ⟶ (sChain X).X (n + 1) :=
  ssetDesc fun σ =>
    pushAff X σ (n + 1) (affDm n n (sdCountF X U V hU hV hUV σ) (Finsupp.single (idVert n) 1))

lemma ι_hatcherD (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ hatcherD X U V hU hV hUV n =
      pushAff X σ (n + 1)
        (affDm n n (sdCountF X U V hU hV hUV σ) (Finsupp.single (idVert n) 1)) :=
  ι_ssetDesc _ σ

/-- Hatcher's chain map `ρ' : C_n(X) ⟶ C_n(UVSimplices)` with `ρ' ≫ ι = id + dD + Dd` and `ι ≫
    ρ' = id`. -/
noncomputable def hatcherRhoTerm (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V =
      Set.univ) : (n : ℕ) → (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) →
    coeffC ⟶ (uvChainComplex X U V).X n
  | 0, σ =>
    pushAffUV X U V σ 0
      (((affSd 0 0) ^ (sdCountF X U V hU hV hUV σ)) (Finsupp.single (idVert 0) 1))
      (sdCountF_spec X U V hU hV hUV σ)
  | n + 1, σ =>
    let m := sdCountF X U V hU hV hUV σ
    pushAffUV X U V σ (n + 1)
      (((affSd (n + 1) (n + 1)) ^ m) (Finsupp.single (idVert (n + 1)) 1))
      (sdCountF_spec X U V hU hV hUV σ) -
    ∑ j : Fin (n + 2),
      let τ := (TopCat.toSSet.obj X).δ j σ
      let mτ := sdCountF X U V hU hV hUV τ
      (-1 : ℂ) ^ j.val •
        pushAffUV X U V τ (n + 1)
          (∑ r ∈ Finset.Ico mτ m, affT n n (((affSd n n) ^ r) (Finsupp.single (idVert n) 1)))
          (fun w hw => by
            obtain ⟨r, hr, hwr⟩ := finsupp_mem_support_sum hw
            rw [Finset.mem_Ico] at hr
            have hsmall_r :
                ∀ u ∈ (((affSd n n) ^ r) (Finsupp.single (idVert n) 1)).support,
                  Set.range ((fromSimplex X τ).comp (affineMap u)) ⊆ U ∨
                  Set.range ((fromSimplex X τ).comp (affineMap u)) ⊆ V := by
              have hsplit : r = (r - mτ) + mτ := by omega
              rw [hsplit, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]
              exact affSd_iter_support_small X U V τ _ (sdCountF_spec X U V hU hV hUV τ) (r - mτ)
            exact affT_support_small X U V τ _ hsmall_r w hwr)

lemma hatcherRhoTerm_comp_incl (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V =
      Set.univ) : (n : ℕ) → (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) →
    hatcherRhoTerm X U V hU hV hUV n σ ≫ (uvInclChain X U V).f n =
      (TopCat.toSSet.obj X).ιChainComplex σ +
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ hatcherD X U V hU hV hUV n ≫
        (sChain X).d (n + 1) n +
      match n with
      | 0 => 0
      | k + 1 => (TopCat.toSSet.obj X).ιChainComplex σ ≫
          (sChain X).d (k + 1) k ≫ hatcherD X U V hU hV hUV k
  | 0, σ => by
    dsimp [hatcherRhoTerm]
    rw [pushAffUV_comp_incl, add_zero, ← Category.assoc, ι_hatcherD, pushAff_comp_d]
    have h := LinearMap.congr_fun (affBd_affDm_zero 0 (sdCountF X U V hU hV hUV σ))
      (Finsupp.single (idVert 0) 1)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h
    rw [h, pushAff_sub, pushAff_single_idVert]
    abel
  | n + 1, σ => by
    dsimp [hatcherRhoTerm]
    rw [Preadditive.sub_comp, pushAffUV_comp_incl, Preadditive.sum_comp]
    set m := sdCountF X U V hU hV hUV σ with hm_def
    have hbd_dm := LinearMap.congr_fun (affBd_affDm_succ (n + 1) n m)
      (Finsupp.single (idVert (n + 1)) 1)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at hbd_dm
    have hterm1 :
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ hatcherD X U V hU hV hUV (n + 1) ≫
          (sChain X).d (n + 2) (n + 1) =
        pushAff X σ (n + 1) (((affSd (n + 1) (n + 1)) ^ m) (Finsupp.single (idVert (n + 1)) 1)) -
        (TopCat.toSSet.obj X).ιChainComplex σ -
        pushAff X σ (n + 1) (affDm (n + 1) n m (affBd (n + 1) n (Finsupp.single (idVert (n +
          1)) 1))) := by
      rw [← Category.assoc, ι_hatcherD, pushAff_comp_d]
      have heq : affBd (n + 1) (n + 1) (affDm (n + 1) (n + 1) m (Finsupp.single (idVert (n +
        1)) 1)) =
          ((affSd (n + 1) (n + 1)) ^ m) (Finsupp.single (idVert (n + 1)) 1) -
            Finsupp.single (idVert (n + 1)) 1 -
            affDm (n + 1) n m (affBd (n + 1) n (Finsupp.single (idVert (n + 1)) 1)) := by
        rw [← hbd_dm]; abel
      rw [heq, pushAff_sub, pushAff_sub, pushAff_single_idVert]
    have hterm_bd :
        pushAff X σ (n + 1)
          (affDm (n + 1) n m (affBd (n + 1) n (Finsupp.single (idVert (n + 1)) 1))) =
        ∑ j : Fin (n + 2), (-1 : ℂ) ^ j.val •
          pushAff X ((TopCat.toSSet.obj X).δ j σ) (n + 1)
            (affDm n n m (Finsupp.single (idVert n) 1)) := by
      rw [affBd_single, map_sum]
      have hpush_sum : ∀ (s : Finset (Fin (n + 2))) (g : Fin (n + 2) → AffChain (n + 1) (n + 1)),
          pushAff X σ (n + 1) (∑ j ∈ s, g j) = ∑ j ∈ s, pushAff X σ (n + 1) (g j) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp [pushAff_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pushAff_add, ih]
      rw [hpush_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, pushAff_smul]
      congr 1
      rw [pushAff_δ]
      congr 1
      have hmap := LinearMap.congr_fun (mapAff_affDm (m := n) (n := n + 1) (k := n) (r := m)
        j.succAbove) (Finsupp.single (idVert n) 1)
      simp only [LinearMap.comp_apply, mapAff_single] at hmap
      rw [hmap]
      congr 2
      funext i
      change affFace j (idVert (n + 1)) i = stdSimplex.map j.succAbove (idVert n i)
      simp [affFace, idVert, stdSimplex.map_vertex]
    have hterm2 :
        (TopCat.toSSet.obj X).ιChainComplex σ ≫
          (sChain X).d (n + 1) n ≫ hatcherD X U V hU hV hUV n =
        ∑ j : Fin (n + 2), (-1 : ℂ) ^ j.val •
          pushAff X ((TopCat.toSSet.obj X).δ j σ) (n + 1)
            (affDm n n (sdCountF X U V hU hV hUV ((TopCat.toSSet.obj X).δ j σ))
              (Finsupp.single (idVert n) 1)) := by
      rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_one_pow_zsmul, Linear.smul_comp, ι_hatcherD]
    have hsub_sum :
        (∑ j : Fin (n + 2),
          ((-1 : ℂ) ^ j.val •
            pushAff X ((TopCat.toSSet.obj X).δ j σ) (n + 1)
              (∑ r ∈ Finset.Ico (sdCountF X U V hU hV hUV ((TopCat.toSSet.obj X).δ j σ)) m,
                affT n n (((affSd n n) ^ r) (Finsupp.single (idVert n) 1))))) =
        pushAff X σ (n + 1)
          (affDm (n + 1) n m (affBd (n + 1) n (Finsupp.single (idVert (n + 1)) 1))) -
        (TopCat.toSSet.obj X).ιChainComplex σ ≫
          (sChain X).d (n + 1) n ≫ hatcherD X U V hU hV hUV n := by
      rw [hterm_bd, hterm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub]
      congr 1
      rw [← pushAff_sub]
      congr 1
      set mτ := sdCountF X U V hU hV hUV ((TopCat.toSSet.obj X).δ j σ)
      have hle : mτ ≤ m := sdCountF_δ_le X U V hU hV hUV j σ
      dsimp [affDm]
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      have hrange_eq : Finset.range m = Finset.range mτ ∪ Finset.Ico mτ m := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range mτ) (Finset.Ico mτ m) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
      rw [hrange_eq, Finset.sum_union hdisj, add_sub_cancel_left]
    simp_rw [Linear.smul_comp, pushAffUV_comp_incl]
    rw [hsub_sum, hterm1]
    abel

lemma mono_uvInclChain_f (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    Mono ((uvInclChain X U V).f n) := by
  classical
  let ret : (sChain X).X n ⟶ (uvChainComplex X U V).X n :=
    ssetDesc fun σ =>
      if h : Set.range (fromSimplex X σ) ⊆ U ∨ Set.range (fromSimplex X σ) ⊆ V then
        (UVSimplices X U V).ιChainComplex ⟨σ, h⟩
      else 0
  have hfac : (uvInclChain X U V).f n ≫ ret = 𝟙 ((uvChainComplex X U V).X n) := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, SSet.ι_chainComplexMap_f (x := σ), Category.comp_id]
    dsimp only [ret, uvInclSSet, TypeCat.ofHom_apply]
    rw [ι_ssetDesc, dif_pos σ.2]
  exact mono_of_mono_fac hfac

/-- Hatcher's retraction chain map `ρ' : C_•(X) ⟶ C_•(UVSimplices)`. -/
noncomputable def hatcherRho (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) :
    sChain X ⟶ uvChainComplex X U V where
  f n := ssetDesc (hatcherRhoTerm X U V hU hV hUV n)
  comm' := by
    intro i j hij
    have hi : i = j + 1 := (by simpa [ComplexShape.down_Rel] using hij : j + 1 = i).symm
    subst hi
    have hmono : Mono ((uvInclChain X U V).f j) := mono_uvInclChain_f X U V j
    rw [← cancel_mono ((uvInclChain X U V).f j)]
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [Category.assoc, Category.assoc, ← (uvInclChain X U V).comm (j + 1) j,
      ← Category.assoc ((TopCat.toSSet.obj X).ιChainComplex σ), ι_ssetDesc,
      ← Category.assoc (hatcherRhoTerm X U V hU hV hUV (j + 1) σ),
      hatcherRhoTerm_comp_incl X U V hU hV hUV (j + 1) σ]
    have hrhs :
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sChain X).d (j + 1) j ≫
          ssetDesc (hatcherRhoTerm X U V hU hV hUV j) ≫ (uvInclChain X U V).f j =
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sChain X).d (j + 1) j +
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sChain X).d (j + 1) j ≫
          hatcherD X U V hU hV hUV j ≫ (sChain X).d (j + 1) j := by
      have hcomp_eq : ssetDesc (hatcherRhoTerm X U V hU hV hUV j) ≫ (uvInclChain X U V).f j =
          𝟙 _ + hatcherD X U V hU hV hUV j ≫ (sChain X).d (j + 1) j +
          match j with
          | 0 => 0
          | k + 1 => (sChain X).d (k + 1) k ≫ hatcherD X U V hU hV hUV k := by
        apply SSet.chainComplex_hom_ext
        intro τ
        simp only [← Category.assoc, ι_ssetDesc, Preadditive.comp_add, Category.comp_id]
        cases j with
        | zero =>
          simp only [comp_zero, add_zero]
          simpa using hatcherRhoTerm_comp_incl X U V hU hV hUV 0 τ
        | succ k =>
          simpa [Category.assoc] using hatcherRhoTerm_comp_incl X U V hU hV hUV (k + 1) τ
      rw [hcomp_eq, Preadditive.comp_add, Preadditive.comp_add,
        Preadditive.comp_add, Preadditive.comp_add, Category.comp_id]
      cases j with
      | zero => simp
      | succ k =>
        have hdd : (sChain X).d (k + 2) (k + 1) ≫
            (sChain X).d (k + 1) k = 0 :=
          (sChain X).d_comp_d (k + 2) (k + 1) k
        simp only [reassoc_of% hdd, zero_comp, comp_zero, add_zero]
    rw [hrhs]
    simp only [Preadditive.add_comp, Category.assoc]
    have hdd2 : (sChain X).d (j + 2) (j + 1) ≫
        (sChain X).d (j + 1) j = 0 :=
      (sChain X).d_comp_d (j + 2) (j + 1) j
    rw [hdd2, comp_zero, comp_zero, add_zero]

lemma uvInclChain_comp_hatcherRho (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) :
    uvInclChain X U V ≫ hatcherRho X U V hU hV hUV = 𝟙 (uvChainComplex X U V) := by
  apply HomologicalComplex.hom_ext
  intro n
  have := mono_uvInclChain_f X U V n
  rw [← cancel_mono ((uvInclChain X U V).f n)]
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.id_comp, Category.assoc]
  rw [← Category.assoc ((UVSimplices X U V).ιChainComplex σ),
    SSet.ι_chainComplexMap_f (x := σ)]
  change (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫
      (hatcherRho X U V hU hV hUV).f n ≫ (uvInclChain X U V).f n =
    (TopCat.toSSet.obj X).ιChainComplex σ.1
  rw [← Category.assoc ((TopCat.toSSet.obj X).ιChainComplex σ.1)]
  dsimp [hatcherRho]
  rw [ι_ssetDesc, hatcherRhoTerm_comp_incl]
  have hm0 : sdCountF X U V hU hV hUV σ.1 = 0 := sdCountF_eq_zero X U V hU hV hUV σ.1 σ.2
  have hD0 : (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫ hatcherD X U V hU hV hUV n = 0 := by
    rw [ι_hatcherD, hm0]
    simp [affDm, pushAff_zero]
  rw [← Category.assoc _ (hatcherD _ _ _ _ _ _ n), hD0, zero_comp, add_zero]
  cases n with
  | zero =>
    rw [add_zero]
  | succ k =>
    have hDδ : (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫
        (sChain X).d (k + 1) k ≫ hatcherD X U V hU hV hUV k = 0 := by
      rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
      apply Finset.sum_eq_zero
      intro j _
      rw [neg_one_pow_zsmul, Linear.smul_comp, ι_hatcherD]
      have hmj : sdCountF X U V hU hV hUV ((TopCat.toSSet.obj X).δ j σ.1) = 0 := by
        have hle := sdCountF_δ_le X U V hU hV hUV j σ.1
        omega
      rw [hmj]
      simp [affDm, pushAff_zero]
    dsimp only
    rw [hDδ, add_zero]

noncomputable def hatcherRho_comp_uvInclChain_homotopy (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    _root_.Homotopy (hatcherRho X U V hU hV hUV ≫ uvInclChain X U V)
      (𝟙 (sChain X)) where
  hom i j :=
    if h : j = i + 1 then
      hatcherD X U V hU hV hUV i ≫ eqToHom (by rw [h])
    else 0
  zero i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    exact dif_neg (fun h => hij h.symm)
  comm i := by
    apply SSet.chainComplex_hom_ext
    intro σ
    dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    rw [Preadditive.comp_add, Preadditive.comp_add, Category.comp_id,
      ← Category.assoc ((TopCat.toSSet.obj X).ιChainComplex σ)]
    dsimp only [hatcherRho]
    rw [ι_ssetDesc, hatcherRhoTerm_comp_incl]
    have hprevD :
        (TopCat.toSSet.obj X).ιChainComplex σ ≫
          prevD i (fun a b => if h : b = a + 1 then
            hatcherD X U V hU hV hUV a ≫ eqToHom (by rw [h]) else 0) =
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ hatcherD X U V hU hV hUV i ≫
          (sChain X).d (i + 1) i := by
      rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)]
      simp
    cases i with
    | zero =>
      have hdNext0 :
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            dNext 0 (fun a b => if h : b = a + 1 then
              hatcherD X U V hU hV hUV a ≫ eqToHom (by rw [h]) else 0) = 0 := by
        rw [dNext_eq_zero _ 0 (by simp [ComplexShape.down_Rel]), comp_zero]
      dsimp only
      rw [hdNext0, hprevD]
      abel
    | succ k =>
      have hdNextS :
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            dNext (k + 1) (fun a b => if h : b = a + 1 then
              hatcherD X U V hU hV hUV a ≫ eqToHom (by rw [h]) else 0) =
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            (sChain X).d (k + 1) k ≫ hatcherD X U V hU hV hUV k := by
        rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)]
        simp
      dsimp only
      rw [hdNextS, hprevD]
      abel

lemma isIso_homologyMap_uvInclChain (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (uvInclChain X U V) k) := by
  refine ⟨⟨HomologicalComplex.homologyMap (hatcherRho X U V hU hV hUV) k, ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp, uvInclChain_comp_hatcherRho,
      HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp,
      (hatcherRho_comp_uvInclChain_homotopy X U V hU hV hUV).homologyMap_eq k,
      HomologicalComplex.homologyMap_id]

noncomputable def uvHomologyIso (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (k : ℕ) :
    (uvChainComplex X U V).homology k ≅ (sChain X).homology k :=
  haveI := isIso_homologyMap_uvInclChain X U V hU hV hUV k
  asIso (HomologicalComplex.homologyMap (uvInclChain X U V) k)

/-! Mayer-Vietoris Short Exact Sequence `0 → C_•(U ∩ V) → C_•(U) ⊞ C_•(V) → C_•(UV) → 0` -/

noncomputable def mvInclU (X : TopCat.{0}) (U V : Set X) :
    TopCat.of (↥(U ∩ V)) ⟶ TopCat.of (↥U) :=
  TopCat.ofHom ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

noncomputable def mvInclV (X : TopCat.{0}) (U V : Set X) :
    TopCat.of (↥(U ∩ V)) ⟶ TopCat.of (↥V) :=
  TopCat.ofHom ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩

noncomputable def mvSSetU (X : TopCat.{0}) (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of (↥U)) ⟶ UVSimplices X U V where
  app n := TypeCat.ofHom fun σ =>
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app n σ,
      Or.inl (by
        rintro _ ⟨t, rfl⟩
        exact (TopCat.toSSetObjEquiv (TopCat.of (↥U)) n σ t).2)⟩
  naturality _ _ _ := rfl

noncomputable def mvSSetV (X : TopCat.{0}) (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of (↥V)) ⟶ UVSimplices X U V where
  app n := TypeCat.ofHom fun σ =>
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app n σ,
      Or.inr (by
        rintro _ ⟨t, rfl⟩
        exact (TopCat.toSSetObjEquiv (TopCat.of (↥V)) n σ t).2)⟩
  naturality _ _ _ := rfl

noncomputable def mvMapF (X : TopCat.{0}) (U V : Set X) :
    sChain (TopCat.of (↥(U ∩ V))) ⟶
      sChain (TopCat.of (↥U)) ⊞ sChain (TopCat.of (↥V)) :=
  biprod.lift (sChainMap (mvInclU X U V)) (sChainMap (mvInclV X U V))

noncomputable def mvMapG (X : TopCat.{0}) (U V : Set X) :
    sChain (TopCat.of (↥U)) ⊞ sChain (TopCat.of (↥V)) ⟶
      uvChainComplex X U V :=
  biprod.desc (SSet.chainComplexMap (mvSSetU X U V) coeffC)
    (- SSet.chainComplexMap (mvSSetV X U V) coeffC)

lemma mvMapF_comp_mvMapG (X : TopCat.{0}) (U V : Set X) :
    mvMapF X U V ≫ mvMapG X U V = 0 := by
  dsimp [mvMapF, mvMapG]
  rw [biprod.lift_desc, Preadditive.comp_neg]
  have heq : sChainMap (mvInclU X U V) ≫ SSet.chainComplexMap (mvSSetU X U V) coeffC =
      sChainMap (mvInclV X U V) ≫ SSet.chainComplexMap (mvSSetV X U V) coeffC := by
    apply HomologicalComplex.hom_ext
    intro n
    apply SSet.chainComplex_hom_ext
    intro σ
    simp only [HomologicalComplex.comp_f, ← Category.assoc]
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
      SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
    congr 1
  rw [heq, add_neg_cancel]

noncomputable abbrev mvShortComplex (X : TopCat.{0}) (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℂ) ℕ) :=
  ShortComplex.mk (mvMapF X U V) (mvMapG X U V) (mvMapF_comp_mvMapG X U V)

lemma mvShortComplex_shortExact (X : TopCat.{0}) (U V : Set X) :
    (mvShortComplex X U V).ShortExact := by
  classical
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  -- Explicit degreewise splitting of 0 → C_n(U ∩ V) → C_n(U) ⊞ C_n(V) → C_n(UV) → 0
  let liftU (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (h : Set.range
    (fromSimplex X σ) ⊆ U) :
      (TopCat.toSSet.obj (TopCat.of (↥U))).obj (.op (SimplexCategory.mk n)) :=
    toSimplex (TopCat.of (↥U)) ⟨fun t => ⟨fromSimplex X σ t, h ⟨t, rfl⟩⟩,
      (fromSimplex X σ).continuous.subtype_mk _⟩
  let liftV (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) (h : Set.range
    (fromSimplex X σ) ⊆ V) :
      (TopCat.toSSet.obj (TopCat.of (↥V))).obj (.op (SimplexCategory.mk n)) :=
    toSimplex (TopCat.of (↥V)) ⟨fun t => ⟨fromSimplex X σ t, h ⟨t, rfl⟩⟩,
      (fromSimplex X σ).continuous.subtype_mk _⟩
  let liftUV (σ : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n)))
      (hU : Set.range (fromSimplex X σ) ⊆ U) (hV : Set.range (fromSimplex X σ) ⊆ V) :
      (TopCat.toSSet.obj (TopCat.of (↥(U ∩ V)))).obj (.op (SimplexCategory.mk n)) :=
    toSimplex (TopCat.of (↥(U ∩ V))) ⟨fun t => ⟨fromSimplex X σ t, ⟨hU ⟨t, rfl⟩, hV ⟨t, rfl⟩⟩⟩,
      (fromSimplex X σ).continuous.subtype_mk _⟩
  let evalBiprod :
      (sChain (TopCat.of (↥U)) ⊞ sChain (TopCat.of (↥V))).X n ≅
        (sChain (TopCat.of (↥U))).X n ⊞
          (sChain (TopCat.of (↥V))).X n :=
    (HomologicalComplex.eval (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) n).mapBiprod _ _
  let rBip :
      (sChain (TopCat.of (↥U))).X n ⊞ (sChain (TopCat.of (↥V))).X n ⟶
        (sChain (TopCat.of (↥(U ∩ V)))).X n :=
    biprod.desc 0 (ssetDesc fun τ =>
      if h : Set.range (fromSimplex X ((mvSSetV X U V).app (.op (SimplexCategory.mk n)) τ).1) ⊆
        U then
        (TopCat.toSSet.obj (TopCat.of (↥(U ∩ V)))).ιChainComplex
          (liftUV ((mvSSetV X U V).app (.op (SimplexCategory.mk n)) τ).1 h (by
            rintro _ ⟨t, rfl⟩; exact (fromSimplex (TopCat.of (↥V)) τ t).2))
      else 0)
  let sBip :
      (uvChainComplex X U V).X n ⟶
        (sChain (TopCat.of (↥U))).X n ⊞ (sChain (TopCat.of (↥V))).X n :=
    ssetDesc fun σ =>
      if h : Set.range (fromSimplex X σ.1) ⊆ U then
        (TopCat.toSSet.obj (TopCat.of (↥U))).ιChainComplex (liftU σ.1 h) ≫ biprod.inl
      else
        - ((TopCat.toSSet.obj (TopCat.of (↥V))).ιChainComplex
            (liftV σ.1 (σ.2.resolve_left h)) ≫ biprod.inr)
  have hlift : (mvMapF X U V).f n ≫ evalBiprod.hom =
      biprod.lift ((sChainMap (mvInclU X U V)).f n)
        ((sChainMap (mvInclV X U V)).f n) := by
    apply biprod.hom_ext
    · dsimp only [evalBiprod, Functor.mapBiprod_hom, HomologicalComplex.eval_obj,
        HomologicalComplex.eval_map]
      erw [Category.assoc, biprod.lift_fst, biprod.lift_fst,
        ← HomologicalComplex.comp_f, mvMapF, biprod.lift_fst]
    · dsimp only [evalBiprod, Functor.mapBiprod_hom, HomologicalComplex.eval_obj,
        HomologicalComplex.eval_map]
      erw [Category.assoc, biprod.lift_snd, biprod.lift_snd,
        ← HomologicalComplex.comp_f, mvMapF, biprod.lift_snd]
  have hdesc : evalBiprod.inv ≫ (mvMapG X U V).f n =
      biprod.desc ((SSet.chainComplexMap (mvSSetU X U V) coeffC).f n)
        (- (SSet.chainComplexMap (mvSSetV X U V) coeffC).f n) := by
    apply biprod.hom_ext'
    · dsimp only [evalBiprod, Functor.mapBiprod_inv, HomologicalComplex.eval_obj,
        HomologicalComplex.eval_map]
      erw [← Category.assoc, biprod.inl_desc, biprod.inl_desc,
        ← HomologicalComplex.comp_f, mvMapG, biprod.inl_desc]
    · dsimp only [evalBiprod, Functor.mapBiprod_inv, HomologicalComplex.eval_obj,
        HomologicalComplex.eval_map]
      erw [← Category.assoc, biprod.inr_desc, biprod.inr_desc,
        ← HomologicalComplex.comp_f, mvMapG, biprod.inr_desc]
      rfl
  let Sn : ShortComplex (ModuleCat.{0} ℂ) :=
    ShortComplex.mk ((mvMapF X U V).f n) ((mvMapG X U V).f n)
      (by rw [← HomologicalComplex.comp_f, mvMapF_comp_mvMapG, HomologicalComplex.zero_f])
  let sp : Sn.Splitting :=
    { r := evalBiprod.hom ≫ rBip
      s := sBip ≫ evalBiprod.inv
      f_r := by
        apply SSet.chainComplex_hom_ext
        intro σ
        dsimp only [Sn, rBip]
        rw [← Category.assoc ((mvMapF X U V).f n), hlift, biprod.lift_desc, comp_zero, zero_add,
          ← Category.assoc, SSet.ι_chainComplexMap_f, ι_ssetDesc, Category.comp_id]
        have hU : Set.range (fromSimplex X
            ((mvSSetV X U V).app (.op (SimplexCategory.mk n)) ((TopCat.toSSet.map
              (mvInclV X U V)).app (.op (SimplexCategory.mk n)) σ)).1) ⊆ U := by
          rintro _ ⟨t, rfl⟩
          exact (fromSimplex (TopCat.of (↥(U ∩ V))) σ t).2.1
        rw [dif_pos hU]
        congr 1
      s_g := by
        apply SSet.chainComplex_hom_ext
        intro σ
        dsimp only [Sn]
        rw [Category.assoc sBip, hdesc, ← Category.assoc, Category.comp_id]
        dsimp only [sBip]
        rw [ι_ssetDesc]
        by_cases hU : Set.range (fromSimplex X σ.1) ⊆ U
        · rw [dif_pos hU, Category.assoc, biprod.inl_desc, SSet.ι_chainComplexMap_f]
          congr 1
        · rw [dif_neg hU, Preadditive.neg_comp, Category.assoc, biprod.inr_desc,
            Preadditive.comp_neg, neg_neg, SSet.ι_chainComplexMap_f]
          congr 1
      id := by
        dsimp only [Sn]
        rw [← cancel_mono evalBiprod.hom, ← cancel_epi evalBiprod.inv]
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
          Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]
        rw [hlift, ← Category.assoc evalBiprod.inv, hdesc]
        apply biprod.hom_ext'
        · rw [Preadditive.comp_add, Category.comp_id]
          dsimp only [rBip]
          rw [← Category.assoc biprod.inl, biprod.inl_desc, zero_comp, zero_add,
            ← Category.assoc biprod.inl, biprod.inl_desc]
          apply SSet.chainComplex_hom_ext
          intro τ
          rw [← Category.assoc, SSet.ι_chainComplexMap_f]
          dsimp only [sBip]
          rw [ι_ssetDesc]
          have hU : Set.range (fromSimplex X ((mvSSetU X U V).app (.op
            (SimplexCategory.mk n)) τ).1) ⊆ U := by
            rintro _ ⟨t, rfl⟩
            exact (fromSimplex (TopCat.of (↥U)) τ t).2
          rw [dif_pos hU]
          congr 2
        · rw [Preadditive.comp_add, Category.comp_id]
          dsimp only [rBip]
          rw [← Category.assoc biprod.inr, biprod.inr_desc,
            ← Category.assoc biprod.inr, biprod.inr_desc, Preadditive.neg_comp]
          apply SSet.chainComplex_hom_ext
          intro τ
          rw [Preadditive.comp_add, ← Category.assoc, ι_ssetDesc, Preadditive.comp_neg,
            ← Category.assoc, SSet.ι_chainComplexMap_f]
          dsimp only [sBip]
          rw [ι_ssetDesc]
          by_cases hU : Set.range (fromSimplex X ((mvSSetV X U V).app (.op
            (SimplexCategory.mk n)) τ).1) ⊆ U
          · rw [dif_pos hU, dif_pos hU]
            have hV : Set.range (fromSimplex X ((mvSSetV X U V).app (.op
              (SimplexCategory.mk n)) τ).1) ⊆ V := by
              rintro _ ⟨t, rfl⟩
              exact (fromSimplex (TopCat.of (↥V)) τ t).2
            have h1 : (TopCat.toSSet.obj (TopCat.of (↥(U ∩ V)))).ιChainComplex
                (liftUV ((mvSSetV X U V).app (.op (SimplexCategory.mk n)) τ).1 hU hV) ≫
                biprod.lift ((sChainMap (mvInclU X U V)).f n)
                  ((sChainMap (mvInclV X U V)).f n) =
                (TopCat.toSSet.obj (TopCat.of (↥U))).ιChainComplex
                  (liftU ((mvSSetV X U V).app (.op (SimplexCategory.mk n)) τ).1 hU) ≫ biprod.inl +
                (TopCat.toSSet.obj (TopCat.of (↥V))).ιChainComplex τ ≫ biprod.inr := by
              apply biprod.hom_ext
              · simp only [Category.assoc, biprod.lift_fst, Preadditive.add_comp,
                  biprod.inl_fst, biprod.inr_fst, Category.comp_id, comp_zero, add_zero,
                  SSet.ι_chainComplexMap_f]
                congr 1
              · simp only [Category.assoc, biprod.lift_snd, Preadditive.add_comp,
                  biprod.inl_snd, biprod.inr_snd, Category.comp_id, comp_zero, zero_add,
                  SSet.ι_chainComplexMap_f]
                congr 1
            rw [h1]
            abel
          · rw [dif_neg hU, dif_neg hU, zero_comp, zero_add, neg_neg]
            congr 2 }
  exact sp.shortExact

/-! ### Section 3: Homotopy helpers, δ naturality, H_*(S¹), H_*(S²), and antipodal τ_* = -1 -/

lemma singHomMap_id (X : Type) [TopologicalSpace X] (k : ℕ) :
    singHomMap (ContinuousMap.id X) k = 𝟙 (singHom X k) := by
  have hm : sChainMap (TopCat.ofHom (ContinuousMap.id X)) = 𝟙 (sChain (TopCat.of X)) := by
    apply HomologicalComplex.hom_ext; intro n
    apply SSet.chainComplex_hom_ext; intro σ
    rw [SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id X)))
      (R := coeffC) (x := σ)]
    change (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ 𝟙 _
    rw [Category.comp_id]
  dsimp only [singHomMap]
  rw [hm, HomologicalComplex.homologyMap_id]

lemma singHomMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (k : ℕ) :
    singHomMap (g.comp f) k = singHomMap f k ≫ singHomMap g k := by
  have hm : sChainMap (TopCat.ofHom (g.comp f)) =
      sChainMap (TopCat.ofHom f) ≫ sChainMap (TopCat.ofHom g) := by
    apply HomologicalComplex.hom_ext; intro n
    apply SSet.chainComplex_hom_ext; intro σ
    rw [HomologicalComplex.comp_f, ← Category.assoc,
      SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom (g.comp f))) (R := coeffC),
      SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom f)) (R := coeffC),
      SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom g)) (R := coeffC)]
    rfl
  dsimp only [singHomMap]
  rw [hm, HomologicalComplex.homologyMap_comp]

lemma singHomMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (k : ℕ) :
    singHomMap f k = singHomMap g k :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H coeffC k

noncomputable def homotopyEquiv_singHomIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hfg : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (hgf : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y)) (k : ℕ) :
    singHom X k ≅ singHom Y k where
  hom := singHomMap f k
  inv := singHomMap g k
  hom_inv_id := by
    rw [← singHomMap_comp, singHomMap_eq_of_homotopy hfg, singHomMap_id]
  inv_hom_id := by
    rw [← singHomMap_comp, singHomMap_eq_of_homotopy hgf, singHomMap_id]

lemma isZero_singHom_of_contractible {X : Type} [TopologicalSpace X] (x₀ : X)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    {k : ℕ} (hk : k ≠ 0) : IsZero (singHom X k) := by
  let f : C(X, PUnit) := ContinuousMap.const X PUnit.unit
  let g : C(PUnit, X) := ContinuousMap.const PUnit x₀
  have hgf : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id PUnit) :=
    ContinuousMap.Homotopy.refl _
  have hfg : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X) := H.symm
  have e := homotopyEquiv_singHomIso f g hfg hgf k
  have hZ : IsZero (singHom PUnit k) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℂ) k coeffC (TopCat.of PUnit) hk
  exact IsZero.of_iso hZ e

lemma isZero_of_id_eq_zero {M : ModuleCat.{0} ℂ} (h : 𝟙 M = 0) : IsZero M :=
  ⟨fun _ => ⟨⟨⟨0⟩, fun f => by rw [← Category.id_comp f, h, zero_comp]; rfl⟩⟩,
   fun _ => ⟨⟨⟨0⟩, fun f => by rw [← Category.comp_id f, h, comp_zero]; rfl⟩⟩⟩

lemma isZero_biprod_homology {K L : ChainComplex (ModuleCat.{0} ℂ) ℕ} {k : ℕ}
    (hK : IsZero (K.homology k)) (hL : IsZero (L.homology k)) :
    IsZero ((K ⊞ L).homology k) := by
  apply isZero_of_id_eq_zero
  have hid : 𝟙 (K ⊞ L) = biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :=
    biprod.total.symm
  have h1 : HomologicalComplex.homologyMap (𝟙 (K ⊞ L)) k =
      HomologicalComplex.homologyMap (biprod.fst ≫ biprod.inl) k +
        HomologicalComplex.homologyMap (biprod.snd ≫ biprod.inr) k := by
    rw [hid]
    exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) k).map_add
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at h1
  rw [hK.eq_of_tgt (HomologicalComplex.homologyMap biprod.fst k) 0, zero_comp,
    hL.eq_of_tgt (HomologicalComplex.homologyMap biprod.snd k) 0, zero_comp, add_zero] at h1
  exact h1

lemma homology_δ_naturality {S S' : ShortComplex (ChainComplex (ModuleCat.{0} ℂ) ℕ)}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (Φ : S ⟶ S') (i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel i j) :
    HomologicalComplex.homologyMap Φ.τ₃ i ≫ hS'.δ i j hij =
      hS.δ i j hij ≫ HomologicalComplex.homologyMap Φ.τ₁ j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  have hπ_surj : Function.Surjective (S.X₃.homologyπ i) :=
    (ModuleCat.epi_iff_surjective (S.X₃.homologyπ i)).mp inferInstance
  obtain ⟨cy, hcy⟩ := hπ_surj y
  let x_cy : coeffC ⟶ S.X₃.cycles i :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (S.X₃.cycles i) cy)
  let x₃ : coeffC ⟶ S.X₃.X i := x_cy ≫ S.X₃.iCycles i
  have hx₃ : x₃ ≫ S.X₃.d i j = 0 := by
    rw [Category.assoc, S.X₃.iCycles_d i j, comp_zero]
  have hlift_x₃ : S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ = x_cy := by
    rw [← cancel_mono (S.X₃.iCycles i), S.X₃.liftCycles_i]
  have hSeval_i : (S.map (HomologicalComplex.eval (ModuleCat.{0} ℂ)
    (ComplexShape.down ℕ) i)).ShortExact :=
    hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) i)
  have hSeval_j : (S.map (HomologicalComplex.eval (ModuleCat.{0} ℂ)
    (ComplexShape.down ℕ) j)).ShortExact :=
    hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) j)
  have hg_surj : Function.Surjective (S.g.f i) := hSeval_i.moduleCat_surjective_g
  obtain ⟨z₂, hz₂⟩ := hg_surj ((S.X₃.iCycles i) cy)
  let x₂ : coeffC ⟶ S.X₂.X i := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (S.X₂.X i) z₂)
  have hx₂ : x₂ ≫ S.g.f i = x₃ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (c : ℂ)
    change (S.g.f i) (c • z₂) = (S.X₃.iCycles i) (c • cy)
    rw [map_smul, map_smul, hz₂]
  have hdz₂_ker : (S.X₂.d i j) z₂ ∈ LinearMap.ker (S.g.f j).hom := by
    rw [LinearMap.mem_ker]
    have h0 : (x₂ ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
      rw [Category.assoc, ← S.g.comm i j, ← Category.assoc, hx₂, hx₃]
    have hev := congrArg (fun m => m.hom (1 : ℂ)) h0
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul, ModuleCat.hom_zero, LinearMap.zero_apply,
      x₂] at hev
    exact hev
  have hker := hSeval_j.exact.moduleCat_range_eq_ker
  change (S.X₂.d i j) z₂ ∈ LinearMap.ker
    (S.map (HomologicalComplex.eval (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) j)).g.hom at hdz₂_ker
  rw [← hker] at hdz₂_ker
  obtain ⟨(z₁ : S.X₁.X j), hz₁⟩ := hdz₂_ker
  let x₁ : coeffC ⟶ S.X₁.X j := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (S.X₁.X j) z₁)
  have hx₁ : x₁ ≫ S.f.f j = x₂ ≫ S.X₂.d i j := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (c : ℂ)
    change (S.f.f j) (c • z₁) = (S.X₂.d i j) (c • z₂)
    rw [map_smul, map_smul]
    congr 1
  have hδ1 := hS.δ_eq i j hij x₃ hx₃ x₂ hx₂ x₁ hx₁ ((ComplexShape.down ℕ).next j) rfl
  have hx₃' : (x₃ ≫ Φ.τ₃.f i) ≫ S'.X₃.d i j = 0 := by
    rw [Category.assoc, Φ.τ₃.comm i j, ← Category.assoc, hx₃, zero_comp]
  have hx₂' : (x₂ ≫ Φ.τ₂.f i) ≫ S'.g.f i = x₃ ≫ Φ.τ₃.f i := by
    have hg_comm : S.g.f i ≫ Φ.τ₃.f i = Φ.τ₂.f i ≫ S'.g.f i :=
      congrArg (fun m => m.f i) Φ.comm₂₃.symm
    rw [Category.assoc, ← hg_comm, ← Category.assoc, hx₂]
  have hx₁' : (x₁ ≫ Φ.τ₁.f j) ≫ S'.f.f j = (x₂ ≫ Φ.τ₂.f i) ≫ S'.X₂.d i j := by
    have hf_comm : S.f.f j ≫ Φ.τ₂.f j = Φ.τ₁.f j ≫ S'.f.f j :=
      congrArg (fun m => m.f j) Φ.comm₁₂.symm
    rw [Category.assoc, ← hf_comm, ← Category.assoc, hx₁, Category.assoc, ← Φ.τ₂.comm i j,
      ← Category.assoc]
  have hδ2 := hS'.δ_eq i j hij (x₃ ≫ Φ.τ₃.f i) hx₃' (x₂ ≫ Φ.τ₂.f i) hx₂'
    (x₁ ≫ Φ.τ₁.f j) hx₁' ((ComplexShape.down ℕ).next j) rfl
  have h3eq : S'.X₃.liftCycles (x₃ ≫ Φ.τ₃.f i) j ((ComplexShape.down ℕ).next_eq' hij) hx₃' =
      S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ ≫
        HomologicalComplex.cyclesMap Φ.τ₃ i := by
    rw [← cancel_mono (S'.X₃.iCycles i), S'.X₃.liftCycles_i,
      Category.assoc (S.X₃.liftCycles _ _ _ _),
      HomologicalComplex.cyclesMap_i, ← Category.assoc, S.X₃.liftCycles_i]
  have hx₁_d : x₁ ≫ S.X₁.d j ((ComplexShape.down ℕ).next j) = 0 := by
    have : Mono (S.f.f ((ComplexShape.down ℕ).next j)) :=
      (hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{0} ℂ) (ComplexShape.down ℕ)
        ((ComplexShape.down ℕ).next j))).mono_f
    rw [← cancel_mono (S.f.f ((ComplexShape.down ℕ).next j)), zero_comp, Category.assoc,
      ← S.f.comm, ← Category.assoc, hx₁, Category.assoc, S.X₂.d_comp_d, comp_zero]
  have hx₁_d' : (x₁ ≫ Φ.τ₁.f j) ≫ S'.X₁.d j ((ComplexShape.down ℕ).next j) = 0 := by
    have : Mono (S'.f.f ((ComplexShape.down ℕ).next j)) :=
      (hS'.map_of_exact (HomologicalComplex.eval (ModuleCat.{0} ℂ) (ComplexShape.down ℕ)
        ((ComplexShape.down ℕ).next j))).mono_f
    rw [← cancel_mono (S'.f.f ((ComplexShape.down ℕ).next j)), zero_comp, Category.assoc,
      Category.assoc, ← S'.f.comm, ← Category.assoc x₁ (Φ.τ₁.f j),
      ← Category.assoc (x₁ ≫ Φ.τ₁.f j), hx₁', Category.assoc, S'.X₂.d_comp_d, comp_zero]
  have h1eq : S'.X₁.liftCycles (x₁ ≫ Φ.τ₁.f j) ((ComplexShape.down ℕ).next j) rfl hx₁_d' =
      S.X₁.liftCycles x₁ ((ComplexShape.down ℕ).next j) rfl hx₁_d ≫
        HomologicalComplex.cyclesMap Φ.τ₁ j := by
    rw [← cancel_mono (S'.X₁.iCycles j), S'.X₁.liftCycles_i,
      Category.assoc (S.X₁.liftCycles _ _ _ _),
      HomologicalComplex.cyclesMap_i, ← Category.assoc, S.X₁.liftCycles_i]
  rw [h3eq, h1eq] at hδ2
  have hcomb :
      S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ ≫ S.X₃.homologyπ i ≫
        (HomologicalComplex.homologyMap Φ.τ₃ i ≫ hS'.δ i j hij) =
      S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ ≫ S.X₃.homologyπ i ≫
        (hS.δ i j hij ≫ HomologicalComplex.homologyMap Φ.τ₁ j) := by
    calc S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ ≫ S.X₃.homologyπ i ≫
            (HomologicalComplex.homologyMap Φ.τ₃ i ≫ hS'.δ i j hij)
        = S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ ≫
            (S.X₃.homologyπ i ≫ HomologicalComplex.homologyMap Φ.τ₃ i) ≫ hS'.δ i j hij := by
          simp only [Category.assoc]
      _ = (S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ ≫
            HomologicalComplex.cyclesMap Φ.τ₃ i) ≫ S'.X₃.homologyπ i ≫ hS'.δ i j hij := by
          rw [HomologicalComplex.homologyπ_naturality Φ.τ₃ i]; simp only [Category.assoc]
      _ = (S.X₁.liftCycles x₁ ((ComplexShape.down ℕ).next j) rfl hx₁_d ≫
            HomologicalComplex.cyclesMap Φ.τ₁ j) ≫ S'.X₁.homologyπ j := hδ2
      _ = S.X₁.liftCycles x₁ ((ComplexShape.down ℕ).next j) rfl hx₁_d ≫
            (S.X₁.homologyπ j ≫ HomologicalComplex.homologyMap Φ.τ₁ j) := by
          rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality Φ.τ₁ j]
      _ = (S.X₁.liftCycles x₁ ((ComplexShape.down ℕ).next j) rfl hx₁_d ≫ S.X₁.homologyπ j) ≫
            HomologicalComplex.homologyMap Φ.τ₁ j := by rw [← Category.assoc]
      _ = (S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ ≫
            S.X₃.homologyπ i ≫ hS.δ i j hij) ≫ HomologicalComplex.homologyMap Φ.τ₁ j := by
          rw [← hδ1]
      _ = S.X₃.liftCycles x₃ j ((ComplexShape.down ℕ).next_eq' hij) hx₃ ≫ S.X₃.homologyπ i ≫
            (hS.δ i j hij ≫ HomologicalComplex.homologyMap Φ.τ₁ j) := by
          simp only [Category.assoc]
  rw [hlift_x₃] at hcomb
  have heval := congrArg (fun m => m (1 : ℂ)) hcomb
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply] at heval
  have hx1 : x_cy (1 : ℂ) = cy := by
    change (LinearMap.toSpanSingleton ℂ (S.X₃.cycles i) cy) 1 = cy
    simp
  rw [hx1, hcy] at heval
  change (HomologicalComplex.homologyMap Φ.τ₃ i ≫ hS'.δ i j hij) y =
    (hS.δ i j hij ≫ HomologicalComplex.homologyMap Φ.τ₁ j) y
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact heval

/-! Circle `S1` and its singular homology -/

abbrev S1 : Type := { z : ℂ // ‖z‖ = 1 }

lemma S1_ne_zero (z : S1) : z.1 ≠ 0 := by
  intro h; have := z.2; rw [h, norm_zero] at this; norm_num at this

noncomputable def antipodalS1 : C(S1, S1) :=
  ⟨fun z => ⟨-z.1, by simp [z.2]⟩, (continuous_subtype_val.neg).subtype_mk (fun z => by simp [z.2])⟩

noncomputable def antipodalS1_homotopy_id :
    ContinuousMap.Homotopy (ContinuousMap.id S1) antipodalS1 where
  toFun p :=
    ⟨Complex.exp (↑((p.1 : ℝ) * Real.pi) * Complex.I) * p.2.1, by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, p.2.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.mul ?_ (continuous_subtype_val.comp continuous_snd)
    refine Complex.continuous_exp.comp ?_
    exact (Complex.continuous_ofReal.comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul continuous_const
  map_zero_left z := by
    apply Subtype.ext
    dsimp [ContinuousMap.id]
    simp
  map_one_left z := by
    apply Subtype.ext
    dsimp [antipodalS1]
    rw [one_mul, Complex.exp_pi_mul_I, neg_one_mul]

lemma singHomMap_antipodalS1 (k : ℕ) : singHomMap antipodalS1 k = 𝟙 (singHom S1 k) := by
  rw [← singHomMap_eq_of_homotopy antipodalS1_homotopy_id, singHomMap_id]

def U1 : Set S1 := { z | z.1 ≠ -1 }
def V1 : Set S1 := { z | z.1 ≠ 1 }

lemma isOpen_U1 : IsOpen U1 := isOpen_ne.preimage continuous_subtype_val
lemma isOpen_V1 : IsOpen V1 := isOpen_ne.preimage continuous_subtype_val

lemma U1_union_V1 : U1 ∪ V1 = Set.univ := by
  ext z
  simp only [U1, V1, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : z.1 = -1
  · right; rw [h]; norm_num
  · left; exact h

lemma contractible_U1 :
    ∃ z₀ : ↥U1, Nonempty (ContinuousMap.Homotopy (ContinuousMap.id (↥U1))
      (ContinuousMap.const (↥U1) z₀)) := by
  let z₀ : ↥U1 := ⟨⟨1, norm_one⟩, by change (1 : ℂ) ≠ -1; norm_num⟩
  have hne : ∀ (t : ℝ) (z : ↥U1), 0 ≤ t → t ≤ 1 →
      ((1 - t : ℝ) : ℂ) * z.1.1 + (t : ℂ) ≠ 0 := by
    intro t z ht0 ht1 h
    by_cases ht : t = 1
    · subst ht; norm_num at h
    · have h1t : (0 : ℝ) < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht)
      have hz_eq : z.1.1 = -((t / (1 - t) : ℝ) : ℂ) := by
        have h1tc : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1t)
        have : ((1 - t : ℝ) : ℂ) * z.1.1 = -(t : ℂ) := eq_neg_of_add_eq_zero_left h
        rw [Complex.ofReal_div, ← neg_div]
        exact (eq_div_iff h1tc).mpr (by rw [mul_comm]; exact this)
      have hnorm : ‖z.1.1‖ = t / (1 - t) := by
        rw [hz_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht0 (le_of_lt h1t))]
      rw [z.1.2] at hnorm
      have ht_half : t / (1 - t) = 1 := hnorm.symm
      rw [ht_half] at hz_eq
      exact z.2 (by simpa using hz_eq)
  have hmem : ∀ (t : ℝ) (z : ↥U1), 0 ≤ t → t ≤ 1 →
      (((1 - t : ℝ) : ℂ) * z.1.1 + (t : ℂ)) /
        (‖((1 - t : ℝ) : ℂ) * z.1.1 + (t : ℂ)‖ : ℂ) ≠ -1 := by
    intro t z ht0 ht1 h
    set w := ((1 - t : ℝ) : ℂ) * z.1.1 + (t : ℂ)
    have hw : w ≠ 0 := hne t z ht0 ht1
    have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hw_neg : w = -(‖w‖ : ℂ) := by
      have := (div_eq_iff hwn).mp h
      simpa using this
    have ht_lt1 : t < 1 := by
      by_contra hge
      have ht1' : t = 1 := le_antisymm ht1 (not_lt.mp hge)
      subst ht1'
      have hw1 : w = 1 := by simp [w]
      rw [hw1] at hw_neg
      have hre := congrArg Complex.re hw_neg
      simp at hre
      linarith
    have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hz_eq : z.1.1 = -(((‖w‖ + t) / (1 - t) : ℝ) : ℂ) := by
      have h1tc : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1t)
      have hsub : ((1 - t : ℝ) : ℂ) * z.1.1 = -((‖w‖ + t : ℝ) : ℂ) := by
        push_cast [w] at hw_neg ⊢
        linear_combination hw_neg
      rw [Complex.ofReal_div, ← neg_div]
      exact (eq_div_iff h1tc).mpr (by rw [mul_comm]; exact hsub)
    have hnorm : ‖z.1.1‖ = (‖w‖ + t) / (1 - t) := by
      rw [hz_eq, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (add_nonneg (norm_nonneg _) ht0) (le_of_lt h1t))]
    rw [z.1.2] at hnorm
    rw [← hnorm] at hz_eq
    exact z.2 (by simpa using hz_eq)
  refine ⟨z₀, ⟨{
    toFun := fun p =>
      let w := ((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2.1.1 + ((p.1 : ℝ) : ℂ)
      ⟨⟨w / (‖w‖ : ℂ), by
        have hw : w ≠ 0 := hne p.1 p.2 p.1.2.1 p.1.2.2
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
          div_self (norm_ne_zero_iff.mpr hw)]⟩,
        hmem p.1 p.2 p.1.2.1 p.1.2.2⟩
    continuous_toFun := by
      let wf : unitInterval × ↥U1 → ℂ := fun p =>
        ((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2.1.1 + ((p.1 : ℝ) : ℂ)
      have hwc : Continuous wf :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
          ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).add
          (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
      refine ((hwc.div (Complex.continuous_ofReal.comp hwc.norm) fun p =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne p.1 p.2 p.1.2.1 p.1.2.2))).subtype_mk
        _).subtype_mk _
    map_zero_left := fun z => by
      apply Subtype.ext; apply Subtype.ext
      change (((1 - (0 : ℝ) : ℝ) : ℂ) * z.1.1 + ((0 : ℝ) : ℂ)) / _ = z.1.1
      simp [z.1.2]
    map_one_left := fun z => by
      apply Subtype.ext; apply Subtype.ext
      change (((1 - (1 : ℝ) : ℝ) : ℂ) * z.1.1 + ((1 : ℝ) : ℂ)) / _ = 1
      simp }⟩⟩

lemma contractible_V1 :
    ∃ z₀ : ↥V1, Nonempty (ContinuousMap.Homotopy (ContinuousMap.id (↥V1))
      (ContinuousMap.const (↥V1) z₀)) := by
  obtain ⟨z₀, ⟨H⟩⟩ := contractible_U1
  let e : (↥V1) ≃ₜ (↥U1) :=
    { toFun := fun z => ⟨⟨-z.1.1, by simp [z.1.2]⟩, fun h => z.2 (by simpa using h)⟩
      invFun := fun z => ⟨⟨-z.1.1, by simp [z.1.2]⟩,
        fun h => z.2 (by simpa [neg_eq_iff_eq_neg] using h)⟩
      left_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; simp
      continuous_toFun :=
        (((continuous_subtype_val.comp continuous_subtype_val).neg).subtype_mk
          (fun (z : ↥V1) => by simp [z.1.2])).subtype_mk (fun (z : ↥V1) h => z.2 (by simpa using h))
      continuous_invFun :=
        (((continuous_subtype_val.comp continuous_subtype_val).neg).subtype_mk
          (fun (z : ↥U1) => by simp [z.1.2])).subtype_mk (fun (z : ↥U1) h => z.2
            (by simpa [neg_eq_iff_eq_neg] using h)) }
  refine ⟨e.symm z₀, ⟨{
    toFun := fun p => e.symm (H (p.1, e p.2))
    continuous_toFun := e.symm.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp }⟩⟩

lemma isZero_singHom_U1 {k : ℕ} (hk : k ≠ 0) : IsZero (singHom (↥U1) k) := by
  obtain ⟨z₀, ⟨H⟩⟩ := contractible_U1
  exact isZero_singHom_of_contractible z₀ H hk

lemma isZero_singHom_V1 {k : ℕ} (hk : k ≠ 0) : IsZero (singHom (↥V1) k) := by
  obtain ⟨z₀, ⟨H⟩⟩ := contractible_V1
  exact isZero_singHom_of_contractible z₀ H hk

lemma im_ne_zero_of_mem_U1_inter_V1 (z : ↥(U1 ∩ V1)) : z.1.1.im ≠ 0 := by
  intro him
  have hre : z.1.1.re ^ 2 = 1 := by
    have hnorm : Complex.normSq z.1.1 = 1 := by
      rw [Complex.normSq_eq_norm_sq, z.1.2, one_pow]
    rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hnorm
    exact hnorm
  have h1 : z.1.1.re = 1 ∨ z.1.1.re = -1 := sq_eq_one_iff.mp hre
  rcases h1 with h | h
  · exact z.2.2 (Complex.ext h (by simpa using him))
  · exact z.2.1 (Complex.ext h (by simpa using him))

noncomputable def retrU1V1Bool : C(↥(U1 ∩ V1), Bool) where
  toFun z := decide (0 < z.1.1.im)
  continuous_toFun := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have heq : (fun z : ↥(U1 ∩ V1) => decide (0 < z.1.1.im)) ⁻¹' {false} =
          { z : ↥(U1 ∩ V1) | z.1.1.im < 0 } := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_lt,
          Set.mem_ofPred_eq]
        exact ⟨fun h => lt_of_le_of_ne h (im_ne_zero_of_mem_U1_inter_V1 z), le_of_lt⟩
      rw [heq]
      exact isOpen_lt (Complex.continuous_im.comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    · have heq : (fun z : ↥(U1 ∩ V1) => decide (0 < z.1.1.im)) ⁻¹' {true} =
          { z : ↥(U1 ∩ V1) | 0 < z.1.1.im } := by
        ext z; simp
      rw [heq]
      exact isOpen_lt continuous_const (Complex.continuous_im.comp
        (continuous_subtype_val.comp continuous_subtype_val))

noncomputable def inclBoolU1V1 : C(Bool, ↥(U1 ∩ V1)) where
  toFun b :=
    if b then ⟨⟨Complex.I, Complex.norm_I⟩,
      ⟨fun h => by have := congrArg Complex.im h; simp at this,
       fun h => by have := congrArg Complex.im h; simp at this⟩⟩
    else ⟨⟨-Complex.I, by simp⟩,
      ⟨fun h => by have := congrArg Complex.im h; simp at this,
       fun h => by have := congrArg Complex.im h; simp at this⟩⟩
  continuous_toFun := continuous_of_discreteTopology

lemma U1V1_homotopyEquiv_Bool :
    Nonempty (ContinuousMap.Homotopy (inclBoolU1V1.comp retrU1V1Bool) (ContinuousMap.id _)) := by
  let target : ↥(U1 ∩ V1) → ℂ := fun z => (inclBoolU1V1 (retrU1V1Bool z)).1.1
  have htarget_cont : Continuous target :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      (inclBoolU1V1.continuous.comp retrU1V1Bool.continuous)
  have him_same : ∀ (t : ℝ) (z : ↥(U1 ∩ V1)), 0 ≤ t → t ≤ 1 →
      (((1 - t : ℝ) : ℂ) * target z + (t : ℂ) * z.1.1).im ≠ 0 := by
    intro t z ht0 ht1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    by_cases hpos : 0 < z.1.1.im
    · have htim : (target z).im = 1 := by
        dsimp [target, inclBoolU1V1, retrU1V1Bool]
        rw [decide_eq_true hpos]; simp
      rw [htim, mul_one]
      have : 0 < (1 - t) + t * z.1.1.im := by
        by_cases ht : t = 0
        · subst ht; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          have : 0 < t * z.1.1.im := mul_pos htpos hpos
          linarith
      exact ne_of_gt this
    · have hneg : z.1.1.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) (im_ne_zero_of_mem_U1_inter_V1 z)
      have htim : (target z).im = -1 := by
        dsimp [target, inclBoolU1V1, retrU1V1Bool]
        rw [decide_eq_false hpos]; simp
      rw [htim, mul_neg_one]
      have : -(1 - t) + t * z.1.1.im < 0 := by
        by_cases ht : t = 0
        · subst ht; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          have : t * z.1.1.im < 0 := mul_neg_of_pos_of_neg htpos hneg
          linarith
      exact ne_of_lt this
  have hne : ∀ (t : ℝ) (z : ↥(U1 ∩ V1)), 0 ≤ t → t ≤ 1 →
      ((1 - t : ℝ) : ℂ) * target z + (t : ℂ) * z.1.1 ≠ 0 := fun t z ht0 ht1 h =>
    him_same t z ht0 ht1 (by rw [h]; rfl)
  refine ⟨{
    toFun := fun p =>
      let w := ((1 - (p.1 : ℝ) : ℝ) : ℂ) * target p.2 + ((p.1 : ℝ) : ℂ) * p.2.1.1
      ⟨⟨w / (‖w‖ : ℂ), by
        have hw := hne p.1 p.2 p.1.2.1 p.1.2.2
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
          div_self (norm_ne_zero_iff.mpr hw)]⟩,
        ⟨fun h => by
          have him0 : (w / (‖w‖ : ℂ)).im = 0 := by simpa using congrArg Complex.im h
          rw [Complex.div_ofReal_im, div_eq_zero_iff] at him0
          exact him0.elim (him_same p.1 p.2 p.1.2.1 p.1.2.2)
            (norm_ne_zero_iff.mpr (hne p.1 p.2 p.1.2.1 p.1.2.2)),
         fun h => by
          have him0 : (w / (‖w‖ : ℂ)).im = 0 := by simpa using congrArg Complex.im h
          rw [Complex.div_ofReal_im, div_eq_zero_iff] at him0
          exact him0.elim (him_same p.1 p.2 p.1.2.1 p.1.2.2)
            (norm_ne_zero_iff.mpr (hne p.1 p.2 p.1.2.1 p.1.2.2))⟩⟩
    continuous_toFun := by
      let wf : unitInterval × ↥(U1 ∩ V1) → ℂ := fun p =>
        ((1 - (p.1 : ℝ) : ℝ) : ℂ) * target p.2 + ((p.1 : ℝ) : ℂ) * p.2.1.1
      have hwc : Continuous wf :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
          (htarget_cont.comp continuous_snd)).add
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd))
      refine ((hwc.div (Complex.continuous_ofReal.comp hwc.norm) fun p =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne p.1 p.2 p.1.2.1 p.1.2.2))).subtype_mk
        _).subtype_mk _
    map_zero_left := fun z => by
      apply Subtype.ext; apply Subtype.ext
      change (((1 - (0 : ℝ) : ℝ) : ℂ) * target z + ((0 : ℝ) : ℂ) * z.1.1) / _ = target z
      have htn : ‖target z‖ = 1 := (inclBoolU1V1 (retrU1V1Bool z)).1.2
      simp [htn]
    map_one_left := fun z => by
      apply Subtype.ext; apply Subtype.ext
      change (((1 - (1 : ℝ) : ℝ) : ℂ) * target z + ((1 : ℝ) : ℂ) * z.1.1) / _ = z.1.1
      simp [z.1.2] }⟩

lemma isZero_singHom_U1V1 {k : ℕ} (hk : k ≠ 0) : IsZero (singHom (↥(U1 ∩ V1)) k) := by
  obtain ⟨H⟩ := U1V1_homotopyEquiv_Bool
  have hgf : ContinuousMap.Homotopy (retrU1V1Bool.comp inclBoolU1V1) (ContinuousMap.id Bool) := by
    have heq : retrU1V1Bool.comp inclBoolU1V1 = ContinuousMap.id Bool := by
      ext b; cases b <;> simp [retrU1V1Bool, inclBoolU1V1]
    rw [heq]
    exact ContinuousMap.Homotopy.refl _
  have e := homotopyEquiv_singHomIso retrU1V1Bool inclBoolU1V1 H hgf k
  have hZ : IsZero (singHom Bool k) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℂ) k coeffC (TopCat.of Bool) hk
  exact IsZero.of_iso hZ e

lemma isZero_singHom_S1_ge_two {k : ℕ} (hk : 2 ≤ k) : IsZero (singHom S1 k) := by
  have hk1 : k ≠ 0 := by omega
  have hkm : k - 1 ≠ 0 := by omega
  have hrel : (ComplexShape.down ℕ).Rel k (k - 1) := by
    simp only [ComplexShape.down_Rel]; omega
  have hSE := mvShortComplex_shortExact (TopCat.of S1) U1 V1
  have h2a : IsZero ((mvShortComplex (TopCat.of S1) U1 V1).X₂.homology k) :=
    isZero_biprod_homology (isZero_singHom_U1 hk1) (isZero_singHom_V1 hk1)
  have h2b : IsZero ((mvShortComplex (TopCat.of S1) U1 V1).X₂.homology (k - 1)) :=
    isZero_biprod_homology (isZero_singHom_U1 hkm) (isZero_singHom_V1 hkm)
  have eδ := hSE.δIso k (k - 1) hrel h2a h2b
  have eUV := uvHomologyIso (TopCat.of S1) U1 V1 isOpen_U1 isOpen_V1 U1_union_V1 k
  exact IsZero.of_iso (isZero_singHom_U1V1 hkm) (eUV.symm ≪≫ eδ)

/-! Degree-0 homology augmentation, H₁(S¹) ≠ 0, and H_*(S²) -/

noncomputable def descHomologyZero (Y : Type) [TopologicalSpace Y]
    (φ : (sChain (TopCat.of Y)).X 0 ⟶ coeffC)
    (hφ : (sChain (TopCat.of Y)).d 1 0 ≫ φ = 0) : singHom Y 0 ⟶ coeffC :=
  (sChain (TopCat.of Y)).homologyι 0 ≫
    (sChain (TopCat.of Y)).descOpcycles φ 1
      ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) hφ

lemma homologyπ_comp_descHomologyZero (Y : Type) [TopologicalSpace Y]
    (φ : (sChain (TopCat.of Y)).X 0 ⟶ coeffC)
    (hφ : (sChain (TopCat.of Y)).d 1 0 ≫ φ = 0) :
    (sChain (TopCat.of Y)).homologyπ 0 ≫ descHomologyZero Y φ hφ =
      (sChain (TopCat.of Y)).iCycles 0 ≫ φ := by
  dsimp only [descHomologyZero]
  rw [← Category.assoc]
  have hpi : (sChain (TopCat.of Y)).homologyπ 0 ≫ (sChain (TopCat.of Y)).homologyι 0 =
      (sChain (TopCat.of Y)).iCycles 0 ≫ (sChain (TopCat.of Y)).pOpcycles 0 :=
    (sChain (TopCat.of Y)).homology_π_ι 0
  rw [hpi, Category.assoc, (sChain (TopCat.of Y)).p_descOpcycles]

noncomputable def augChain (Y : Type) [TopologicalSpace Y] :
    (sChain (TopCat.of Y)).X 0 ⟶ coeffC :=
  ssetDesc (S := TopCat.toSSet.obj (TopCat.of Y)) (n := 0) (fun _ => 𝟙 coeffC)

lemma d_comp_augChain (Y : Type) [TopologicalSpace Y] :
    (sChain (TopCat.of Y)).d 1 0 ≫ augChain Y = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Preadditive.neg_comp, augChain, ι_ssetDesc, add_neg_cancel, comp_zero]

noncomputable def augHom (Y : Type) [TopologicalSpace Y] : singHom Y 0 ⟶ coeffC :=
  descHomologyZero Y (augChain Y) (d_comp_augChain Y)

lemma singHomMap_comp_augHom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    singHomMap f 0 ≫ augHom Y = augHom X := by
  rw [← cancel_epi ((sChain (TopCat.of X)).homologyπ 0)]
  have h1 : (sChain (TopCat.of X)).homologyπ 0 ≫ singHomMap f 0 =
      HomologicalComplex.cyclesMap (sChainMap (TopCat.ofHom f)) 0 ≫
        (sChain (TopCat.of Y)).homologyπ 0 :=
    HomologicalComplex.homologyπ_naturality (sChainMap (TopCat.ofHom f)) 0
  rw [← Category.assoc, h1, Category.assoc, augHom, augHom, homologyπ_comp_descHomologyZero,
    homologyπ_comp_descHomologyZero, ← Category.assoc, HomologicalComplex.cyclesMap_i,
    Category.assoc]
  congr 1
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom f))
    (R := coeffC) (x := σ)]
  simp only [augChain, ι_ssetDesc]

lemma stdSimplex_zero_eq_vertex (t : StdS 0) : t = stdSimplex.vertex 0 := by
  apply Subtype.ext
  funext i
  fin_cases i
  have hsum := t.2.2
  rw [Fin.sum_univ_one] at hsum
  change t.1 0 = (stdSimplex.vertex 0).1 0
  rw [hsum]
  simp

lemma singHom_zero_injective_of_pathConnected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(X, Y)) :
    Function.Injective (singHomMap f 0) := by
  have : Nonempty X := PathConnectedSpace.nonempty
  let x₀ : X := Nonempty.some inferInstance
  let σ₀ := toSimplex (TopCat.of X) (ContinuousMap.const (StdS 0) x₀)
  have hpop : (sChain (TopCat.of X)).pOpcycles 0 =
      augChain X ≫ ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ₀ ≫
        (sChain (TopCat.of X)).pOpcycles 0) := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, augChain, ι_ssetDesc, Category.id_comp]
    let x : X := fromSimplex (TopCat.of X) σ (stdSimplex.vertex 0)
    let γ : Path x₀ x := PathConnectedSpace.somePath x₀ x
    let τ_map : C(StdS 1, X) :=
      { toFun := fun t => γ ⟨t.1 0, t.2.1 0, by
          have hs := t.2.2
          rw [Fin.sum_univ_two] at hs
          linarith [t.2.1 1]⟩
        continuous_toFun := γ.continuous.comp
          (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).subtype_mk _) }
    let τ := toSimplex (TopCat.of X) τ_map
    have hd : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex τ ≫ (sChain (TopCat.of X)).d 1 0 =
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ₀ -
          (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ := by
      rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
        sub_eq_add_neg]
      have hδ0 : (TopCat.toSSet.obj (TopCat.of X)).δ (0 : Fin 2) τ = σ₀ := by
        apply (TopCat.toSSetObjEquiv (TopCat.of X) (.op (SimplexCategory.mk 0))).injective
        change fromSimplex (TopCat.of X) _ = fromSimplex (TopCat.of X) σ₀
        rw [fromSimplex_δ, fromSimplex_toSimplex, fromSimplex_toSimplex]
        ext t
        have ht : t = stdSimplex.vertex 0 := stdSimplex_zero_eq_vertex t
        subst ht
        have h0 : (stdSimplex.map (0 : Fin 2).succAbove (stdSimplex.vertex 0 : StdS 0)).1 0 =
            (0 : ℝ) := by
          rw [stdSimplex.map_vertex]
          simp
        change τ_map (stdSimplex.map (0 : Fin 2).succAbove (stdSimplex.vertex 0)) = x₀
        dsimp only [τ_map, ContinuousMap.coe_mk]
        convert γ.source
        exact Subtype.ext h0
      have hδ1 : (TopCat.toSSet.obj (TopCat.of X)).δ (1 : Fin 2) τ = σ := by
        apply (TopCat.toSSetObjEquiv (TopCat.of X) (.op (SimplexCategory.mk 0))).injective
        change fromSimplex (TopCat.of X) _ = fromSimplex (TopCat.of X) σ
        rw [fromSimplex_δ, fromSimplex_toSimplex]
        ext t
        have ht : t = stdSimplex.vertex 0 := stdSimplex_zero_eq_vertex t
        subst ht
        have h1 : (stdSimplex.map (1 : Fin 2).succAbove (stdSimplex.vertex 0 : StdS 0)).1 0 =
            (1 : ℝ) := by
          rw [stdSimplex.map_vertex]
          simp
        change τ_map (stdSimplex.map (1 : Fin 2).succAbove (stdSimplex.vertex 0)) = x
        dsimp only [τ_map, ContinuousMap.coe_mk]
        convert γ.target
        exact Subtype.ext h1
      rw [hδ0, hδ1]
    have h0 : ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ₀ -
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ) ≫
        (sChain (TopCat.of X)).pOpcycles 0 = 0 := by
      rw [← hd, Category.assoc, (sChain (TopCat.of X)).d_pOpcycles 1 0, comp_zero]
    rw [Preadditive.sub_comp, sub_eq_zero] at h0
    exact h0.symm
  have hfac : (sChain (TopCat.of X)).homologyι 0 =
      augHom X ≫ ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ₀ ≫
        (sChain (TopCat.of X)).pOpcycles 0) := by
    rw [← cancel_epi ((sChain (TopCat.of X)).homologyπ 0)]
    have hpi : (sChain (TopCat.of X)).homologyπ 0 ≫ (sChain (TopCat.of X)).homologyι 0 =
        (sChain (TopCat.of X)).iCycles 0 ≫ (sChain (TopCat.of X)).pOpcycles 0 :=
      (sChain (TopCat.of X)).homology_π_ι 0
    rw [hpi, ← Category.assoc, augHom, homologyπ_comp_descHomologyZero, Category.assoc, ← hpop]
  have hmono_ι : Mono ((sChain (TopCat.of X)).homologyι 0) :=
    inferInstanceAs (Mono (((sChain (TopCat.of X)).sc 0).homologyι))
  have hmono_aug : Mono (augHom X) := @mono_of_mono_fac _ _ _ _ _ _ _ _ hmono_ι hfac.symm
  have hmono_f : Mono (singHomMap f 0) :=
    @mono_of_mono_fac _ _ _ _ _ _ _ _ hmono_aug (singHomMap_comp_augHom f)
  exact (ModuleCat.mono_iff_injective (singHomMap f 0)).mp hmono_f

lemma nontrivial_singHom_S1_one : ∃ α : singHom S1 1, α ≠ 0 := by
  have hSE := mvShortComplex_shortExact (TopCat.of S1) U1 V1
  have hex := hSE.homology_exact₁ 1 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
  -- Degree-0 functional on Bool sending true ↦ 1, false ↦ 0
  let fBool : (sChain (TopCat.of Bool)).X 0 ⟶ coeffC :=
    ssetDesc (S := TopCat.toSSet.obj (TopCat.of Bool)) (n := 0)
      (fun σ => if fromSimplex (TopCat.of Bool) σ (stdSimplex.vertex 0) then 𝟙 coeffC else 0)
  have hfBool : (sChain (TopCat.of Bool)).d 1 0 ≫ fBool = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      Preadditive.neg_comp, fBool, ι_ssetDesc, comp_zero]
    let φ : C(unitInterval, Bool) :=
      { toFun := fun t => fromSimplex (TopCat.of Bool) σ
          ⟨fun i => if i = 0 then (1 - (t : ℝ)) else (t : ℝ),
           fun i => by
             fin_cases i
             · simp; linarith [t.2.2]
             · simp [t.2.1],
           by rw [Fin.sum_univ_two]; simp⟩
        continuous_toFun := (fromSimplex (TopCat.of Bool) σ).continuous.comp
          (Continuous.subtype_mk
            (continuous_pi fun i => by
              fin_cases i
              · exact continuous_const.sub continuous_subtype_val
              · exact continuous_subtype_val) _) }
    have hclopen : IsClopen (φ ⁻¹' {φ 0}) :=
      (isClopen_discrete {φ 0}).preimage φ.continuous
    have hne : (φ ⁻¹' {φ 0}).Nonempty := ⟨0, rfl⟩
    have huniv : φ ⁻¹' {φ 0} = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne.ne_empty
    have hφ10 : φ 1 = φ 0 := by
      have : (1 : unitInterval) ∈ φ ⁻¹' {φ 0} := by rw [huniv]; trivial
      exact this
    have hv0 : fromSimplex (TopCat.of Bool) ((TopCat.toSSet.obj (TopCat.of Bool)).δ 0 σ)
        (stdSimplex.vertex 0) = φ 1 := by
      rw [fromSimplex_δ]
      change fromSimplex (TopCat.of Bool) σ (stdSimplex.map (0 : Fin 2).succAbove
        (stdSimplex.vertex 0)) =
        fromSimplex (TopCat.of Bool) σ _
      congr 1; apply Subtype.ext; funext i; fin_cases i <;>
        simp [stdSimplex.map_vertex]
    have hv1 : fromSimplex (TopCat.of Bool) ((TopCat.toSSet.obj (TopCat.of Bool)).δ 1 σ)
        (stdSimplex.vertex 0) = φ 0 := by
      rw [fromSimplex_δ]
      change fromSimplex (TopCat.of Bool) σ (stdSimplex.map (1 : Fin 2).succAbove
        (stdSimplex.vertex 0)) =
        fromSimplex (TopCat.of Bool) σ _
      congr 1; apply Subtype.ext; funext i; fin_cases i <;>
        simp [stdSimplex.map_vertex]
    rw [hv0, hv1, hφ10, add_neg_cancel]
  let ψBool : singHom Bool 0 ⟶ coeffC := descHomologyZero Bool fBool hfBool
  -- Generator in H₀(PUnit)
  let σPUnit := toSimplex (TopCat.of PUnit) (ContinuousMap.const (StdS 0) PUnit.unit)
  let x0 : coeffC ⟶ (sChain (TopCat.of PUnit)).X 0 :=
    (TopCat.toSSet.obj (TopCat.of PUnit)).ιChainComplex σPUnit
  have hx0 : x0 ≫ (sChain (TopCat.of PUnit)).d 0 ((ComplexShape.down ℕ).next 0) = 0 := by
    rw [(sChain (TopCat.of PUnit)).shape 0 _ (by simp [ComplexShape.down_Rel]), comp_zero]
  let c0 : coeffC ⟶ (sChain (TopCat.of PUnit)).cycles 0 :=
    (sChain (TopCat.of PUnit)).liftCycles x0 ((ComplexShape.down ℕ).next 0) rfl hx0
  let one0 : singHom PUnit 0 := (c0 ≫ (sChain (TopCat.of PUnit)).homologyπ 0) (1 : ℂ)
  have hψ_const : ∀ b : Bool,
      ψBool (singHomMap (ContinuousMap.const PUnit b) 0 one0) = if b then (1 : ℂ) else 0 := by
    intro b
    have hcomp : c0 ≫ (sChain (TopCat.of PUnit)).homologyπ 0 ≫
        singHomMap (ContinuousMap.const PUnit b) 0 ≫ ψBool =
        if b then 𝟙 coeffC else 0 := by
      rw [← Category.assoc ((sChain (TopCat.of PUnit)).homologyπ 0),
        HomologicalComplex.homologyπ_naturality (sChainMap (TopCat.ofHom
          (ContinuousMap.const PUnit b))) 0,
        Category.assoc _ ((sChain (TopCat.of Bool)).homologyπ 0),
        homologyπ_comp_descHomologyZero, ← Category.assoc _ ((sChain (TopCat.of Bool)).iCycles 0),
        HomologicalComplex.cyclesMap_i, Category.assoc ((sChain (TopCat.of PUnit)).iCycles 0),
        ← Category.assoc c0 ((sChain (TopCat.of PUnit)).iCycles 0),
        (sChain (TopCat.of PUnit)).liftCycles_i,
        ← Category.assoc x0, SSet.ι_chainComplexMap_f (f :=
          TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const PUnit b)))
          (R := coeffC) (x := σPUnit)]
      dsimp only [fBool]
      rw [ι_ssetDesc]
      have hval : fromSimplex (TopCat.of Bool)
          ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const PUnit b))).app (.op
            (SimplexCategory.mk 0)) σPUnit)
          (stdSimplex.vertex 0) = b := rfl
      rw [hval]
    have hev := congrArg (fun m => m.hom (1 : ℂ)) hcomp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hev
    split_ifs at hev ⊢
    · simpa [one0] using hev
    · simpa [one0] using hev
  let ptI : C(PUnit, ↥(U1 ∩ V1)) := ContinuousMap.const PUnit (inclBoolU1V1 true)
  let ptNegI : C(PUnit, ↥(U1 ∩ V1)) := ContinuousMap.const PUnit (inclBoolU1V1 false)
  let γ : singHom (↥(U1 ∩ V1)) 0 := singHomMap ptI 0 one0 - singHomMap ptNegI 0 one0
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hmap0 : ψBool (singHomMap retrU1V1Bool 0 γ) = 0 := by rw [h0, map_zero, map_zero]
    rw [map_sub, map_sub, ← ModuleCat.comp_apply (singHomMap ptI 0), ← singHomMap_comp,
      ← ModuleCat.comp_apply (singHomMap ptNegI 0), ← singHomMap_comp] at hmap0
    have hT : retrU1V1Bool.comp ptI = ContinuousMap.const PUnit true := by
      ext _; simp [retrU1V1Bool, ptI, inclBoolU1V1]
    have hF : retrU1V1Bool.comp ptNegI = ContinuousMap.const PUnit false := by
      ext _; simp [retrU1V1Bool, ptNegI, inclBoolU1V1]
    rw [hT, hF, hψ_const true, hψ_const false] at hmap0
    norm_num at hmap0
  have hγ_ker : HomologicalComplex.homologyMap (mvMapF (TopCat.of S1) U1 V1) 0 γ = 0 := by
    set v := HomologicalComplex.homologyMap (mvMapF (TopCat.of S1) U1 V1) 0 γ
    let fst1 : (sChain (TopCat.of (↥U1)) ⊞ sChain (TopCat.of (↥V1))) ⟶ sChain (TopCat.of (↥U1)) :=
      biprod.fst
    let snd1 : (sChain (TopCat.of (↥U1)) ⊞ sChain (TopCat.of (↥V1))) ⟶ sChain (TopCat.of (↥V1)) :=
      biprod.snd
    let inl1 : sChain (TopCat.of (↥U1)) ⟶ (sChain (TopCat.of (↥U1)) ⊞ sChain (TopCat.of (↥V1))) :=
      biprod.inl
    let inr1 : sChain (TopCat.of (↥V1)) ⟶ (sChain (TopCat.of (↥U1)) ⊞ sChain (TopCat.of (↥V1))) :=
      biprod.inr
    have hfst : HomologicalComplex.homologyMap fst1 0 v = 0 := by
      change (HomologicalComplex.homologyMap (mvMapF (TopCat.of S1) U1 V1) 0 ≫
        HomologicalComplex.homologyMap fst1 0) γ = 0
      rw [← HomologicalComplex.homologyMap_comp, mvMapF, biprod.lift_fst]
      change singHomMap (mvInclU (TopCat.of S1) U1 V1).hom 0 γ = 0
      rw [map_sub, ← ModuleCat.comp_apply (singHomMap ptI 0), ← singHomMap_comp,
        ← ModuleCat.comp_apply (singHomMap ptNegI 0), ← singHomMap_comp]
      obtain ⟨z₀, ⟨HU⟩⟩ := contractible_U1
      have h1 : ContinuousMap.Homotopy
          ((mvInclU (TopCat.of S1) U1 V1).hom.comp ptI) (ContinuousMap.const PUnit z₀) :=
        { toFun := fun p => HU (p.1, (mvInclU (TopCat.of S1) U1 V1).hom (ptI p.2))
          continuous_toFun := HU.continuous.comp
            (continuous_fst.prodMk
              ((mvInclU (TopCat.of S1) U1 V1).hom.continuous.comp
                (ptI.continuous.comp continuous_snd)))
          map_zero_left := fun _ => HU.map_zero_left _
          map_one_left := fun _ => HU.map_one_left _ }
      have h2 : ContinuousMap.Homotopy
          ((mvInclU (TopCat.of S1) U1 V1).hom.comp ptNegI) (ContinuousMap.const PUnit z₀) :=
        { toFun := fun p => HU (p.1, (mvInclU (TopCat.of S1) U1 V1).hom (ptNegI p.2))
          continuous_toFun := HU.continuous.comp
            (continuous_fst.prodMk
              ((mvInclU (TopCat.of S1) U1 V1).hom.continuous.comp
                (ptNegI.continuous.comp continuous_snd)))
          map_zero_left := fun _ => HU.map_zero_left _
          map_one_left := fun _ => HU.map_one_left _ }
      rw [singHomMap_eq_of_homotopy h1, singHomMap_eq_of_homotopy h2, sub_self]
    have hsnd : HomologicalComplex.homologyMap snd1 0 v = 0 := by
      change (HomologicalComplex.homologyMap (mvMapF (TopCat.of S1) U1 V1) 0 ≫
        HomologicalComplex.homologyMap snd1 0) γ = 0
      rw [← HomologicalComplex.homologyMap_comp, mvMapF, biprod.lift_snd]
      change singHomMap (mvInclV (TopCat.of S1) U1 V1).hom 0 γ = 0
      rw [map_sub, ← ModuleCat.comp_apply (singHomMap ptI 0), ← singHomMap_comp,
        ← ModuleCat.comp_apply (singHomMap ptNegI 0), ← singHomMap_comp]
      obtain ⟨z₀, ⟨HV⟩⟩ := contractible_V1
      have h1 : ContinuousMap.Homotopy
          ((mvInclV (TopCat.of S1) U1 V1).hom.comp ptI) (ContinuousMap.const PUnit z₀) :=
        { toFun := fun p => HV (p.1, (mvInclV (TopCat.of S1) U1 V1).hom (ptI p.2))
          continuous_toFun := HV.continuous.comp
            (continuous_fst.prodMk
              ((mvInclV (TopCat.of S1) U1 V1).hom.continuous.comp
                (ptI.continuous.comp continuous_snd)))
          map_zero_left := fun _ => HV.map_zero_left _
          map_one_left := fun _ => HV.map_one_left _ }
      have h2 : ContinuousMap.Homotopy
          ((mvInclV (TopCat.of S1) U1 V1).hom.comp ptNegI) (ContinuousMap.const PUnit z₀) :=
        { toFun := fun p => HV (p.1, (mvInclV (TopCat.of S1) U1 V1).hom (ptNegI p.2))
          continuous_toFun := HV.continuous.comp
            (continuous_fst.prodMk
              ((mvInclV (TopCat.of S1) U1 V1).hom.continuous.comp
                (ptNegI.continuous.comp continuous_snd)))
          map_zero_left := fun _ => HV.map_zero_left _
          map_one_left := fun _ => HV.map_one_left _ }
      rw [singHomMap_eq_of_homotopy h1, singHomMap_eq_of_homotopy h2, sub_self]
    have htot : 𝟙 ((mvShortComplex (TopCat.of S1) U1 V1).X₂.homology 0) =
        HomologicalComplex.homologyMap fst1 0 ≫ HomologicalComplex.homologyMap inl1 0 +
        HomologicalComplex.homologyMap snd1 0 ≫ HomologicalComplex.homologyMap inr1 0 := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      symm
      calc HomologicalComplex.homologyMap (fst1 ≫ inl1) 0 + HomologicalComplex.homologyMap (snd1 ≫
        inr1) 0
          = HomologicalComplex.homologyMap (fst1 ≫ inl1 + snd1 ≫ inr1) 0 :=
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
              (ComplexShape.down ℕ) 0).map_add).symm
        _ = HomologicalComplex.homologyMap (𝟙 _) 0 := by rw [biprod.total]
        _ = 𝟙 _ := HomologicalComplex.homologyMap_id _ _
    have hv := congrArg (fun m => m.hom v) htot
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] at hv
    change v = (HomologicalComplex.homologyMap inl1 0) ((HomologicalComplex.homologyMap fst1 0) v) +
      (HomologicalComplex.homologyMap inr1 0) ((HomologicalComplex.homologyMap snd1 0) v) at hv
    rw [hfst, hsnd, map_zero, map_zero, add_zero] at hv
    exact hv
  have hmem : γ ∈ LinearMap.range (hSE.δ 1 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl)).hom :=
    by
    rw [hex.moduleCat_range_eq_ker]
    exact LinearMap.mem_ker.mpr hγ_ker
  obtain ⟨β, hβ⟩ := hmem
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, map_zero] at hβ; exact hγ_ne hβ.symm
  let eUV := uvHomologyIso (TopCat.of S1) U1 V1 isOpen_U1 isOpen_V1 U1_union_V1 1
  refine ⟨eUV.hom β, ?_⟩
  intro h0
  have := congrArg (fun x => eUV.inv x) h0
  rw [map_zero] at this
  have hid : eUV.inv (eUV.hom β) = β := congrArg (fun m => m β) eUV.hom_inv_id
  rw [hid] at this
  exact hβ_ne this

/-! 2-sphere `S2`, its homology, and `antipodalS2_* = -1` on `H₂(S²)` -/

abbrev S2 : Type := { p : Fin 3 → ℝ // (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = 1 }

noncomputable def antipodalS2 : C(S2, S2) :=
  ⟨fun p => ⟨fun i => -p.1 i, by have := p.2; nlinarith⟩,
   (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).neg).subtype_mk
     (fun p => by have := p.2; dsimp; nlinarith)⟩

def U2 : Set S2 := { p | -1 < p.1 2 }
def V2 : Set S2 := { p | p.1 2 < 1 }

lemma isOpen_U2 : IsOpen U2 :=
  isOpen_lt continuous_const ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)

lemma isOpen_V2 : IsOpen V2 :=
  isOpen_lt ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val) continuous_const

lemma U2_union_V2 : U2 ∪ V2 = Set.univ := by
  ext p
  simp only [U2, V2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : -1 < p.1 2
  · left; exact h
  · right; linarith

lemma contractible_U2 :
    ∃ p₀ : ↥U2, Nonempty (ContinuousMap.Homotopy (ContinuousMap.id (↥U2))
      (ContinuousMap.const (↥U2) p₀)) := by
  let N : S2 := ⟨![0, 0, 1], by simp⟩
  let p₀ : ↥U2 := ⟨N, by change (-1 : ℝ) < 1; norm_num⟩
  let wf : unitInterval × ↥U2 → (Fin 3 → ℝ) := fun q i =>
    (1 - (q.1 : ℝ)) * q.2.1.1 i + (q.1 : ℝ) * N.1 i
  have hsq_pos : ∀ q : unitInterval × ↥U2,
      0 < (wf q 0) ^ 2 + (wf q 1) ^ 2 + (wf q 2) ^ 2 := by
    intro q
    by_contra hle
    push Not at hle
    have h0 : wf q 0 = 0 := by
      nlinarith [sq_nonneg (wf q 0), sq_nonneg (wf q 1), sq_nonneg (wf q 2)]
    have h1 : wf q 1 = 0 := by
      nlinarith [sq_nonneg (wf q 0), sq_nonneg (wf q 1), sq_nonneg (wf q 2)]
    have h2 : wf q 2 = 0 := by
      nlinarith [sq_nonneg (wf q 0), sq_nonneg (wf q 1), sq_nonneg (wf q 2)]
    dsimp only [wf, N] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero,
      mul_one] at h0 h1 h2
    have ht0 : 0 ≤ (q.1 : ℝ) := q.1.2.1
    have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    have h1t : (q.1 : ℝ) < 1 := by
      by_contra hge
      have ht : (q.1 : ℝ) = 1 := le_antisymm ht1 (not_lt.mp hge)
      rw [ht] at h2; norm_num at h2
    have hp0 : q.2.1.1 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by linarith)
    have hp1 : q.2.1.1 1 = 0 := (mul_eq_zero.mp h1).resolve_left (by linarith)
    have hp2sq : (q.2.1.1 2) ^ 2 = 1 := by
      have := q.2.1.2; rw [hp0, hp1] at this; linarith
    have hp2_cases : q.2.1.1 2 = 1 ∨ q.2.1.1 2 = -1 := sq_eq_one_iff.mp hp2sq
    rcases hp2_cases with h | h
    · rw [h] at h2; linarith
    · exact absurd h (ne_of_gt q.2.2)
  have hmem : ∀ q : unitInterval × ↥U2,
      -1 < wf q 2 / Real.sqrt ((wf q 0) ^ 2 + (wf q 1) ^ 2 + (wf q 2) ^ 2) := by
    intro q
    set r := Real.sqrt ((wf q 0) ^ 2 + (wf q 1) ^ 2 + (wf q 2) ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (hsq_pos q)
    rw [lt_div_iff₀ hr, neg_one_mul]
    by_contra hle
    push Not at hle
    have hw2_neg : wf q 2 ≤ -r := hle
    have hsq : r ^ 2 ≤ (wf q 2) ^ 2 := by nlinarith
    have hr2 : r ^ 2 = (wf q 0) ^ 2 + (wf q 1) ^ 2 + (wf q 2) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hsq_pos q))
    have hw0 : wf q 0 = 0 := by nlinarith [sq_nonneg (wf q 0), sq_nonneg (wf q 1)]
    have hw1 : wf q 1 = 0 := by nlinarith [sq_nonneg (wf q 0), sq_nonneg (wf q 1)]
    dsimp only [wf, N] at hw0 hw1 hw2_neg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero,
      mul_one] at hw0 hw1 hw2_neg
    have h1t : (q.1 : ℝ) < 1 := by
      by_contra hge
      have ht : (q.1 : ℝ) = 1 := le_antisymm q.1.2.2 (not_lt.mp hge)
      rw [ht] at hw2_neg; linarith
    have hp0 : q.2.1.1 0 = 0 := (mul_eq_zero.mp hw0).resolve_left (by linarith)
    have hp1 : q.2.1.1 1 = 0 := (mul_eq_zero.mp hw1).resolve_left (by linarith)
    have hp2sq : (q.2.1.1 2) ^ 2 = 1 := by
      have := q.2.1.2; rw [hp0, hp1] at this; linarith
    rcases sq_eq_one_iff.mp hp2sq with h | h
    · rw [h] at hw2_neg; linarith
    · exact absurd h (ne_of_gt q.2.2)
  have hw_cont : ∀ i : Fin 3, Continuous (fun q : unitInterval × ↥U2 => wf q i) := fun i => by
    change Continuous (fun q : unitInterval × ↥U2 =>
      (1 - (q.1 : ℝ)) * q.2.1.1 i + (q.1 : ℝ) * N.1 i)
    have hq2 : Continuous (fun q : unitInterval × ↥U2 => q.2.1.1 i) :=
      (continuous_apply i).comp
        ((continuous_subtype_val : Continuous (Subtype.val : S2 → (Fin 3 → ℝ))).comp
          ((continuous_subtype_val : Continuous (Subtype.val : ↥U2 → S2)).comp continuous_snd))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hq2).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  let rf : unitInterval × ↥U2 → ℝ := fun q =>
    Real.sqrt ((wf q 0) ^ 2 + (wf q 1) ^ 2 + (wf q 2) ^ 2)
  have hrf_cont : Continuous rf :=
    Real.continuous_sqrt.comp
      ((((hw_cont 0).pow 2).add ((hw_cont 1).pow 2)).add ((hw_cont 2).pow 2))
  refine ⟨p₀, ⟨{
    toFun := fun q =>
      ⟨⟨fun i => wf q i / rf q, by
        have hr2 : (rf q) ^ 2 = (wf q 0) ^ 2 + (wf q 1) ^ 2 + (wf q 2) ^ 2 :=
          Real.sq_sqrt (le_of_lt (hsq_pos q))
        have hpos : (rf q) ^ 2 ≠ 0 := ne_of_gt (by rw [hr2]; exact hsq_pos q)
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hr2, div_self hpos]⟩,
        hmem q⟩
    continuous_toFun := by
      have hc1 : Continuous (fun q : unitInterval × ↥U2 => fun i => wf q i / rf q) :=
        continuous_pi fun i => (hw_cont i).div hrf_cont
          (fun q => ne_of_gt (Real.sqrt_pos.mpr (hsq_pos q)))
      have hc2 : Continuous (fun q : unitInterval × ↥U2 => (⟨fun i => wf q i / rf q, by
          have hr2 : (rf q) ^ 2 = (wf q 0) ^ 2 + (wf q 1) ^ 2 + (wf q 2) ^ 2 :=
            Real.sq_sqrt (le_of_lt (hsq_pos q))
          have hpos : (rf q) ^ 2 ≠ 0 := ne_of_gt (by rw [hr2]; exact hsq_pos q)
          rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hr2, div_self hpos]⟩ : S2)) :=
        hc1.subtype_mk (fun q => by
          have hr2 : (rf q) ^ 2 = (wf q 0) ^ 2 + (wf q 1) ^ 2 + (wf q 2) ^ 2 :=
            Real.sq_sqrt (le_of_lt (hsq_pos q))
          have hpos : (rf q) ^ 2 ≠ 0 := ne_of_gt (by rw [hr2]; exact hsq_pos q)
          rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hr2, div_self hpos])
      exact hc2.subtype_mk (fun q => hmem q)
    map_zero_left := fun p => by
      apply Subtype.ext; apply Subtype.ext; funext i
      dsimp only [wf, rf]
      simp [p.1.2]
    map_one_left := fun p => by
      apply Subtype.ext; apply Subtype.ext; funext i
      dsimp only [wf, rf, p₀, N]
      fin_cases i <;> simp }⟩⟩

lemma contractible_V2 :
    ∃ p₀ : ↥V2, Nonempty (ContinuousMap.Homotopy (ContinuousMap.id (↥V2))
      (ContinuousMap.const (↥V2) p₀)) := by
  obtain ⟨p₀, ⟨H⟩⟩ := contractible_U2
  let e : (↥V2) ≃ₜ (↥U2) :=
    { toFun := fun p => ⟨antipodalS2 p.1, by
        have hp2 : p.1.1 2 < 1 := p.2; change -1 < -p.1.1 2; linarith⟩
      invFun := fun p => ⟨antipodalS2 p.1, by
        have hp2 : -1 < p.1.1 2 := p.2; change -p.1.1 2 < 1; linarith⟩
      left_inv := fun p => by apply Subtype.ext; apply Subtype.ext; funext i; simp [antipodalS2]
      right_inv := fun p => by apply Subtype.ext; apply Subtype.ext; funext i; simp [antipodalS2]
      continuous_toFun := (antipodalS2.continuous.comp continuous_subtype_val).subtype_mk
        (fun (p : ↥V2) => by have hp2 : p.1.1 2 < 1 := p.2; change -1 < -p.1.1 2; linarith)
      continuous_invFun := (antipodalS2.continuous.comp continuous_subtype_val).subtype_mk
        (fun (p : ↥U2) => by have hp2 : -1 < p.1.1 2 := p.2; change -p.1.1 2 < 1; linarith) }
  refine ⟨e.symm p₀, ⟨{
    toFun := fun q => e.symm (H (q.1, e q.2))
    continuous_toFun := e.symm.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
    map_zero_left := fun p => by simp
    map_one_left := fun p => by simp }⟩⟩

lemma isZero_singHom_U2 {k : ℕ} (hk : k ≠ 0) : IsZero (singHom (↥U2) k) := by
  obtain ⟨p₀, ⟨H⟩⟩ := contractible_U2
  exact isZero_singHom_of_contractible p₀ H hk

lemma isZero_singHom_V2 {k : ℕ} (hk : k ≠ 0) : IsZero (singHom (↥V2) k) := by
  obtain ⟨p₀, ⟨H⟩⟩ := contractible_V2
  exact isZero_singHom_of_contractible p₀ H hk

lemma eqRad_pos (p : ↥(U2 ∩ V2)) : 0 < (p.1.1 0) ^ 2 + (p.1.1 1) ^ 2 := by
  have hsum := p.1.2
  have h1 : -1 < p.1.1 2 := p.2.1
  have h2 : p.1.1 2 < 1 := p.2.2
  nlinarith

noncomputable def retrU2V2S1 : C(↥(U2 ∩ V2), S1) where
  toFun p :=
    let r := Real.sqrt ((p.1.1 0) ^ 2 + (p.1.1 1) ^ 2)
    ⟨(p.1.1 0 / r : ℝ) + (p.1.1 1 / r : ℝ) * Complex.I, by
      have hr : 0 < r := Real.sqrt_pos.mpr (eqRad_pos p)
      have hr2 : r ^ 2 = (p.1.1 0) ^ 2 + (p.1.1 1) ^ 2 := Real.sq_sqrt (le_of_lt (eqRad_pos p))
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [div_pow, div_pow, ← add_div, ← hr2, div_self (ne_of_gt (sq_pos_of_pos hr)),
        Real.sqrt_one]⟩
  continuous_toFun := by
    let p0 : ↥(U2 ∩ V2) → ℝ := fun p => p.1.1 0
    let p1 : ↥(U2 ∩ V2) → ℝ := fun p => p.1.1 1
    have hc0 : Continuous p0 :=
      ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).comp continuous_subtype_val
    have hc1 : Continuous p1 :=
      ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).comp continuous_subtype_val
    let r : ↥(U2 ∩ V2) → ℝ := fun p => Real.sqrt ((p0 p) ^ 2 + (p1 p) ^ 2)
    have hcr : Continuous r := Real.continuous_sqrt.comp ((hc0.pow 2).add (hc1.pow 2))
    have hrne : ∀ p, r p ≠ 0 := fun p => ne_of_gt (Real.sqrt_pos.mpr (eqRad_pos p))
    exact ((Complex.continuous_ofReal.comp (hc0.div hcr hrne)).add
      ((Complex.continuous_ofReal.comp (hc1.div hcr hrne)).mul continuous_const)).subtype_mk _

noncomputable def inclS1U2V2 : C(S1, ↥(U2 ∩ V2)) where
  toFun z :=
    ⟨⟨![z.1.re, z.1.im, 0], by
      have hsq : Complex.normSq z.1 = 1 := by rw [Complex.normSq_eq_norm_sq, z.2, one_pow]
      rw [Complex.normSq_apply] at hsq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith⟩,
     ⟨by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩⟩
  continuous_toFun :=
    ((continuous_pi fun i => by
      fin_cases i
      · exact Complex.continuous_re.comp continuous_subtype_val
      · exact Complex.continuous_im.comp continuous_subtype_val
      · exact continuous_const).subtype_mk (fun z => by
        have hsq : Complex.normSq z.1 = 1 := by rw [Complex.normSq_eq_norm_sq, z.2, one_pow]
        rw [Complex.normSq_apply] at hsq
        dsimp
        nlinarith)).subtype_mk (fun _ => ⟨by change (-1 : ℝ) < 0; norm_num,
          by change (0 : ℝ) < 1; norm_num⟩)

lemma retrU2V2S1_comp_inclS1U2V2 : retrU2V2S1.comp inclS1U2V2 = ContinuousMap.id S1 := by
  ext z
  dsimp [retrU2V2S1, inclS1U2V2]
  have hsq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z.1
    rw [z.2, one_pow, Complex.normSq_apply] at this
    nlinarith
  rw [hsq, Real.sqrt_one, div_one, div_one]
  exact Complex.re_add_im z.1

noncomputable def U2V2_homotopy_S1 :
    ContinuousMap.Homotopy (inclS1U2V2.comp retrU2V2S1) (ContinuousMap.id (↥(U2 ∩ V2))) where
  toFun q :=
    let t : ℝ := q.1
    let p := q.2
    let r := Real.sqrt ((p.1.1 0) ^ 2 + (p.1.1 1) ^ 2)
    let s := Real.sqrt (1 - (t * p.1.1 2) ^ 2)
    ⟨⟨![s * (p.1.1 0 / r), s * (p.1.1 1 / r), t * p.1.1 2], by
      have hr : 0 < r := Real.sqrt_pos.mpr (eqRad_pos p)
      have hr2 : r ^ 2 = (p.1.1 0) ^ 2 + (p.1.1 1) ^ 2 := Real.sq_sqrt (le_of_lt (eqRad_pos p))
      have hs_nn : 0 ≤ 1 - (t * p.1.1 2) ^ 2 := by
        have ht0 : 0 ≤ t := q.1.2.1; have ht1 : t ≤ 1 := q.1.2.2
        have h1 : -1 < p.1.1 2 := p.2.1; have h2 : p.1.1 2 < 1 := p.2.2
        have htp : (t * p.1.1 2) ^ 2 ≤ 1 := by
          rw [mul_pow]
          have ht2 : t ^ 2 ≤ 1 := by nlinarith
          have hp2 : (p.1.1 2) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg t, sq_nonneg (p.1.1 2)]
        linarith
      have hs2 : s ^ 2 = 1 - (t * p.1.1 2) ^ 2 := Real.sq_sqrt hs_nn
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc (s * (p.1.1 0 / r)) ^ 2 + (s * (p.1.1 1 / r)) ^ 2 + (t * p.1.1 2) ^ 2
          = s ^ 2 * (((p.1.1 0) ^ 2 + (p.1.1 1) ^ 2) / r ^ 2) + (t * p.1.1 2) ^ 2 := by ring
        _ = s ^ 2 * (r ^ 2 / r ^ 2) + (t * p.1.1 2) ^ 2 := by rw [← hr2]
        _ = s ^ 2 * 1 + (t * p.1.1 2) ^ 2 := by rw [div_self (ne_of_gt (sq_pos_of_pos hr))]
        _ = 1 := by rw [mul_one, hs2]; ring⟩,
     ⟨by
        change -1 < t * p.1.1 2
        have ht0 := q.1.2.1; have ht1 := q.1.2.2
        have h1 : -1 < p.1.1 2 := p.2.1; have h2 : p.1.1 2 < 1 := p.2.2
        nlinarith,
      by
        change t * p.1.1 2 < 1
        have ht0 := q.1.2.1; have ht1 := q.1.2.2
        have h1 : -1 < p.1.1 2 := p.2.1; have h2 : p.1.1 2 < 1 := p.2.2
        nlinarith⟩⟩
  continuous_toFun := by
    let p0 : unitInterval × ↥(U2 ∩ V2) → ℝ := fun q => q.2.1.1 0
    let p1 : unitInterval × ↥(U2 ∩ V2) → ℝ := fun q => q.2.1.1 1
    let p2 : unitInterval × ↥(U2 ∩ V2) → ℝ := fun q => q.2.1.1 2
    let tf : unitInterval × ↥(U2 ∩ V2) → ℝ := fun q => q.1
    have hc0 : Continuous p0 :=
      (((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).comp
        continuous_subtype_val).comp continuous_snd
    have hc1 : Continuous p1 :=
      (((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).comp
        continuous_subtype_val).comp continuous_snd
    have hc2 : Continuous p2 :=
      (((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).comp
        continuous_subtype_val).comp continuous_snd
    have hct : Continuous tf := continuous_subtype_val.comp continuous_fst
    let r : unitInterval × ↥(U2 ∩ V2) → ℝ := fun q => Real.sqrt ((p0 q) ^ 2 + (p1 q) ^ 2)
    let s : unitInterval × ↥(U2 ∩ V2) → ℝ := fun q => Real.sqrt (1 - (tf q * p2 q) ^ 2)
    have hcr : Continuous r := Real.continuous_sqrt.comp ((hc0.pow 2).add (hc1.pow 2))
    have hcs : Continuous s :=
      Real.continuous_sqrt.comp (continuous_const.sub ((hct.mul hc2).pow 2))
    have hrne : ∀ q, r q ≠ 0 := fun q => ne_of_gt (Real.sqrt_pos.mpr (eqRad_pos q.2))
    exact ((continuous_pi fun i => by
      fin_cases i
      · exact hcs.mul (hc0.div hcr hrne)
      · exact hcs.mul (hc1.div hcr hrne)
      · exact hct.mul hc2).subtype_mk _).subtype_mk _
  map_zero_left p := by
    apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i <;> simp [inclS1U2V2, retrU2V2S1]
  map_one_left p := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have hr_pos : 0 < Real.sqrt ((p.1.1 0) ^ 2 + (p.1.1 1) ^ 2) :=
      Real.sqrt_pos.mpr (eqRad_pos p)
    have hs_eq : Real.sqrt (1 - (1 * p.1.1 2) ^ 2) =
        Real.sqrt ((p.1.1 0) ^ 2 + (p.1.1 1) ^ 2) := by
      congr 1; linarith [p.1.2]
    fin_cases i
    · change Real.sqrt (1 - (1 * p.1.1 2) ^ 2) * (p.1.1 0 / _) = p.1.1 0
      rw [hs_eq, mul_div_cancel₀ _ (ne_of_gt hr_pos)]
    · change Real.sqrt (1 - (1 * p.1.1 2) ^ 2) * (p.1.1 1 / _) = p.1.1 1
      rw [hs_eq, mul_div_cancel₀ _ (ne_of_gt hr_pos)]
    · change 1 * p.1.1 2 = p.1.1 2; ring

lemma pathConnectedSpace_S1 : PathConnectedSpace S1 := by
  let z0 : S1 := ⟨1, norm_one⟩
  have hjoin : ∀ z : S1, Joined z0 z := by
    intro z
    refine ⟨{
      toFun := fun t => ⟨Complex.exp (↑((t : ℝ) * Complex.arg z.1) * Complex.I),
        Complex.norm_exp_ofReal_mul_I _⟩
      continuous_toFun :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_subtype_val.mul continuous_const)).mul continuous_const)).subtype_mk _
      source' := by apply Subtype.ext; simp [z0]
      target' := by
        apply Subtype.ext
        have := Complex.norm_mul_exp_arg_mul_I z.1
        rw [z.2, Complex.ofReal_one, one_mul] at this
        simpa using this }⟩
  exact ⟨⟨z0⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩

lemma pathConnectedSpace_U2V2 : PathConnectedSpace (↥(U2 ∩ V2)) := by
  have := pathConnectedSpace_S1
  let p0 : ↥(U2 ∩ V2) := inclS1U2V2 ⟨1, norm_one⟩
  have hjoin : ∀ p : ↥(U2 ∩ V2), Joined p0 p := by
    intro p
    have h1 : Joined p0 (inclS1U2V2 (retrU2V2S1 p)) :=
      (PathConnectedSpace.joined ⟨1, norm_one⟩ (retrU2V2S1 p)).map inclS1U2V2.continuous
    have h2 : Joined (inclS1U2V2 (retrU2V2S1 p)) p :=
      ⟨{ toFun := fun t => U2V2_homotopy_S1 (t, p)
         continuous_toFun :=
           U2V2_homotopy_S1.continuous.comp (continuous_id.prodMk continuous_const)
         source' := U2V2_homotopy_S1.map_zero_left p
         target' := U2V2_homotopy_S1.map_one_left p }⟩
    exact h1.trans h2
  exact ⟨⟨p0⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩

lemma isZero_singHom_S2_one : IsZero (singHom S2 1) := by
  have := pathConnectedSpace_U2V2
  have hSE := mvShortComplex_shortExact (TopCat.of S2) U2 V2
  have hrel : (ComplexShape.down ℕ).Rel 1 0 := rfl
  have hex1 := hSE.homology_exact₁ 1 0 hrel
  have hex3 := hSE.homology_exact₃ 1 0 hrel
  have hX2 : IsZero ((mvShortComplex (TopCat.of S2) U2 V2).X₂.homology 1) :=
    isZero_biprod_homology (isZero_singHom_U2 (by omega)) (isZero_singHom_V2 (by omega))
  -- mvMapF_* is injective in degree 0
  have hF_inj : Function.Injective (HomologicalComplex.homologyMap (mvMapF
    (TopCat.of S2) U2 V2) 0) := by
    let fst2 : (sChain (TopCat.of (↥U2)) ⊞ sChain (TopCat.of (↥V2))) ⟶ sChain (TopCat.of (↥U2)) :=
      biprod.fst
    intro a b hab
    have hfst : singHomMap (mvInclU (TopCat.of S2) U2 V2).hom 0 a =
        singHomMap (mvInclU (TopCat.of S2) U2 V2).hom 0 b := by
      have hcomp : HomologicalComplex.homologyMap (mvMapF (TopCat.of S2) U2 V2) 0 ≫
          HomologicalComplex.homologyMap fst2 0 =
          singHomMap (mvInclU (TopCat.of S2) U2 V2).hom 0 := by
        rw [← HomologicalComplex.homologyMap_comp, mvMapF, biprod.lift_fst]; rfl
      have ha := congrArg (fun m => m a) hcomp
      have hb := congrArg (fun m => m b) hcomp
      rw [← ha, ← hb]
      simpa using congrArg (fun x => HomologicalComplex.homologyMap fst2 0 x) hab
    exact singHom_zero_injective_of_pathConnected (mvInclU (TopCat.of S2) U2 V2).hom hfst
  have hδ_zero : hSE.δ 1 0 hrel = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply hF_inj
    rw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
    exact LinearMap.mem_ker.mp (hex1.moduleCat_range_eq_ker ▸ ⟨x, rfl⟩)
  have hδ_inj : Function.Injective (hSE.δ 1 0 hrel) := by
    intro a b hab
    have hsub : hSE.δ 1 0 hrel (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hmem : a - b ∈ LinearMap.range
        (HomologicalComplex.homologyMap (mvShortComplex (TopCat.of S2) U2 V2).g 1).hom := by
      rw [hex3.moduleCat_range_eq_ker]
      exact LinearMap.mem_ker.mpr hsub
    obtain ⟨w, hw⟩ := hmem
    have hw0 : w = 0 := by
      have := congrArg (fun m => m w) (hX2.eq_of_src (𝟙 _) 0)
      simpa using this
    rw [hw0, map_zero] at hw
    exact sub_eq_zero.mp hw.symm
  have hZ3 : IsZero ((mvShortComplex (TopCat.of S2) U2 V2).X₃.homology 1) := by
    apply isZero_of_id_eq_zero
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply hδ_inj
    simp [hδ_zero]
  have eUV := uvHomologyIso (TopCat.of S2) U2 V2 isOpen_U2 isOpen_V2 U2_union_V2 1
  exact IsZero.of_iso hZ3 eUV.symm

lemma isZero_singHom_S2_ge_three {k : ℕ} (hk : 3 ≤ k) : IsZero (singHom S2 k) := by
  have hk1 : k ≠ 0 := by omega
  have hkm : k - 1 ≠ 0 := by omega
  have hrel : (ComplexShape.down ℕ).Rel k (k - 1) := by
    simp only [ComplexShape.down_Rel]; omega
  have hSE := mvShortComplex_shortExact (TopCat.of S2) U2 V2
  have h2a : IsZero ((mvShortComplex (TopCat.of S2) U2 V2).X₂.homology k) :=
    isZero_biprod_homology (isZero_singHom_U2 hk1) (isZero_singHom_V2 hk1)
  have h2b : IsZero ((mvShortComplex (TopCat.of S2) U2 V2).X₂.homology (k - 1)) :=
    isZero_biprod_homology (isZero_singHom_U2 hkm) (isZero_singHom_V2 hkm)
  have eδ := hSE.δIso k (k - 1) hrel h2a h2b
  have eUV := uvHomologyIso (TopCat.of S2) U2 V2 isOpen_U2 isOpen_V2 U2_union_V2 k
  have hgf : ContinuousMap.Homotopy (retrU2V2S1.comp inclS1U2V2) (ContinuousMap.id S1) := by
    rw [retrU2V2S1_comp_inclS1U2V2]; exact ContinuousMap.Homotopy.refl _
  have eS1 := homotopyEquiv_singHomIso retrU2V2S1 inclS1U2V2 U2V2_homotopy_S1 hgf (k - 1)
  have hZ1 : IsZero (singHom (↥(U2 ∩ V2)) (k - 1)) :=
    IsZero.of_iso (isZero_singHom_S1_ge_two (by omega)) eS1
  exact IsZero.of_iso hZ1 (eUV.symm ≪≫ eδ)

lemma singHomMap_antipodalS2_two :
    singHomMap antipodalS2 2 = - 𝟙 (singHom S2 2) := by
  let τUV : C(↥(U2 ∩ V2), ↥(U2 ∩ V2)) :=
    ⟨fun p => ⟨antipodalS2 p.1,
      ⟨by have hp2 : p.1.1 2 < 1 := p.2.2; change -1 < -p.1.1 2; linarith,
       by have hp1 : -1 < p.1.1 2 := p.2.1; change -p.1.1 2 < 1; linarith⟩⟩,
     (antipodalS2.continuous.comp continuous_subtype_val).subtype_mk (fun p =>
      ⟨by have hp2 : p.1.1 2 < 1 := p.2.2; change -1 < -p.1.1 2; linarith,
       by have hp1 : -1 < p.1.1 2 := p.2.1; change -p.1.1 2 < 1; linarith⟩)⟩
  let τU2V2 : C(↥U2, ↥V2) :=
    ⟨fun p => ⟨antipodalS2 p.1, by have hp2 : -1 < p.1.1 2 := p.2; change -p.1.1 2 < 1; linarith⟩,
     (antipodalS2.continuous.comp continuous_subtype_val).subtype_mk (fun p => by
       have hp2 : -1 < p.1.1 2 := p.2; change -p.1.1 2 < 1; linarith)⟩
  let τV2U2 : C(↥V2, ↥U2) :=
    ⟨fun p => ⟨antipodalS2 p.1, by have hp2 : p.1.1 2 < 1 := p.2; change -1 < -p.1.1 2; linarith⟩,
     (antipodalS2.continuous.comp continuous_subtype_val).subtype_mk (fun p => by
       have hp2 : p.1.1 2 < 1 := p.2; change -1 < -p.1.1 2; linarith)⟩
  -- Simplicial map on UVSimplices induced by antipodalS2
  let τSSet : UVSimplices (TopCat.of S2) U2 V2 ⟶ UVSimplices (TopCat.of S2) U2 V2 :=
    { app := fun n => TypeCat.ofHom fun σ =>
        ⟨(TopCat.toSSet.map (TopCat.ofHom antipodalS2)).app n σ.1, by
          rcases σ.2 with hU | hV
          · right
            rintro _ ⟨t, rfl⟩
            change -(fromSimplex (TopCat.of S2) σ.1 t).1 2 < 1
            have : -1 < (fromSimplex (TopCat.of S2) σ.1 t).1 2 := hU ⟨t, rfl⟩
            linarith
          · left
            rintro _ ⟨t, rfl⟩
            change -1 < -(fromSimplex (TopCat.of S2) σ.1 t).1 2
            have : (fromSimplex (TopCat.of S2) σ.1 t).1 2 < 1 := hV ⟨t, rfl⟩
            linarith⟩
      naturality := fun _ _ _ => rfl }
  let τ1 : sChain (TopCat.of (↥(U2 ∩ V2))) ⟶ sChain (TopCat.of (↥(U2 ∩ V2))) :=
    - sChainMap (TopCat.ofHom τUV)
  let τ2 : (sChain (TopCat.of (↥U2)) ⊞ sChain (TopCat.of (↥V2))) ⟶
      (sChain (TopCat.of (↥U2)) ⊞ sChain (TopCat.of (↥V2))) :=
    biprod.desc (- sChainMap (TopCat.ofHom τU2V2) ≫ biprod.inr)
      (- sChainMap (TopCat.ofHom τV2U2) ≫ biprod.inl)
  let τ3 : uvChainComplex (TopCat.of S2) U2 V2 ⟶ uvChainComplex (TopCat.of S2) U2 V2 :=
    SSet.chainComplexMap τSSet coeffC
  have hcomm12 : τ1 ≫ mvMapF (TopCat.of S2) U2 V2 = mvMapF (TopCat.of S2) U2 V2 ≫ τ2 := by
    apply biprod.hom_ext
    · rw [Category.assoc, mvMapF, biprod.lift_fst, Category.assoc]
      have hfst : τ2 ≫ biprod.fst = biprod.snd ≫ (- sChainMap (TopCat.ofHom τV2U2)) := by
        apply biprod.hom_ext'
        · simp [τ2]
        · simp [τ2]
      rw [hfst, ← Category.assoc, biprod.lift_snd]
      dsimp only [τ1]
      rw [Preadditive.neg_comp, Preadditive.comp_neg]
      congr 1
      apply HomologicalComplex.hom_ext; intro n
      apply SSet.chainComplex_hom_ext; intro σ
      simp only [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f]
      rfl
    · rw [Category.assoc, mvMapF, biprod.lift_snd, Category.assoc]
      have hsnd : τ2 ≫ biprod.snd = biprod.fst ≫ (- sChainMap (TopCat.ofHom τU2V2)) := by
        apply biprod.hom_ext'
        · simp [τ2]
        · simp [τ2]
      rw [hsnd, ← Category.assoc, biprod.lift_fst]
      dsimp only [τ1]
      rw [Preadditive.neg_comp, Preadditive.comp_neg]
      congr 1
      apply HomologicalComplex.hom_ext; intro n
      apply SSet.chainComplex_hom_ext; intro σ
      simp only [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f]
      rfl
  have hcomm23 : τ2 ≫ mvMapG (TopCat.of S2) U2 V2 = mvMapG (TopCat.of S2) U2 V2 ≫ τ3 := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_desc, Preadditive.neg_comp, Category.assoc,
        mvMapG, biprod.inr_desc, ← Category.assoc biprod.inl, biprod.inl_desc,
        Preadditive.comp_neg, neg_neg]
      apply HomologicalComplex.hom_ext; intro n
      apply SSet.chainComplex_hom_ext; intro σ
      simp only [τ3, HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f]
      rfl
    · rw [← Category.assoc, biprod.inr_desc, Preadditive.neg_comp, Category.assoc,
        mvMapG, biprod.inl_desc, ← Category.assoc biprod.inr, biprod.inr_desc,
        Preadditive.neg_comp]
      congr 1
      apply HomologicalComplex.hom_ext; intro n
      apply SSet.chainComplex_hom_ext; intro σ
      simp only [τ3, HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f]
      rfl
  let Φ : mvShortComplex (TopCat.of S2) U2 V2 ⟶ mvShortComplex (TopCat.of S2) U2 V2 :=
    { τ₁ := τ1, τ₂ := τ2, τ₃ := τ3, comm₁₂ := hcomm12, comm₂₃ := hcomm23 }
  have hSE := mvShortComplex_shortExact (TopCat.of S2) U2 V2
  have hrel : (ComplexShape.down ℕ).Rel 2 1 := rfl
  have hnat := homology_δ_naturality hSE hSE Φ 2 1 hrel
  -- τ1_* = -1 on H₁(U2 ∩ V2)
  have hτ1 : HomologicalComplex.homologyMap τ1 1 = - 𝟙 (singHom (↥(U2 ∩ V2)) 1) := by
    have hneg : HomologicalComplex.homologyMap τ1 1 = - singHomMap τUV 1 := by
      dsimp only [τ1, singHomMap]
      exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) 1).map_neg
    rw [hneg]
    congr 1
    have hgf : ContinuousMap.Homotopy (retrU2V2S1.comp inclS1U2V2) (ContinuousMap.id S1) := by
      rw [retrU2V2S1_comp_inclS1U2V2]; exact ContinuousMap.Homotopy.refl _
    let eS1 := homotopyEquiv_singHomIso retrU2V2S1 inclS1U2V2 U2V2_homotopy_S1 hgf 1
    have hconj : retrU2V2S1.comp τUV = antipodalS1.comp retrU2V2S1 := by
      ext p
      change ((-p.1.1 0 / Real.sqrt ((-p.1.1 0) ^ 2 + (-p.1.1 1) ^ 2) : ℝ) : ℂ) +
          ((-p.1.1 1 / Real.sqrt ((-p.1.1 0) ^ 2 + (-p.1.1 1) ^ 2) : ℝ) : ℂ) * Complex.I =
        -(((p.1.1 0 / Real.sqrt ((p.1.1 0) ^ 2 + (p.1.1 1) ^ 2) : ℝ) : ℂ) +
          ((p.1.1 1 / Real.sqrt ((p.1.1 0) ^ 2 + (p.1.1 1) ^ 2) : ℝ) : ℂ) * Complex.I)
      have hsq : (-p.1.1 0) ^ 2 + (-p.1.1 1) ^ 2 = (p.1.1 0) ^ 2 + (p.1.1 1) ^ 2 := by ring
      rw [hsq, neg_div, neg_div]
      push_cast
      ring
    have hmap : singHomMap τUV 1 ≫ eS1.hom = eS1.hom := by
      change singHomMap τUV 1 ≫ singHomMap retrU2V2S1 1 = singHomMap retrU2V2S1 1
      rw [← singHomMap_comp, hconj, singHomMap_comp, singHomMap_antipodalS1, Category.comp_id]
    rw [← cancel_mono eS1.hom, Category.id_comp, hmap]
  -- δ 2 1 is an isomorphism
  have h2a : IsZero ((mvShortComplex (TopCat.of S2) U2 V2).X₂.homology 2) :=
    isZero_biprod_homology (isZero_singHom_U2 (by omega)) (isZero_singHom_V2 (by omega))
  have h2b : IsZero ((mvShortComplex (TopCat.of S2) U2 V2).X₂.homology 1) :=
    isZero_biprod_homology (isZero_singHom_U2 (by omega)) (isZero_singHom_V2 (by omega))
  let eδ := hSE.δIso 2 1 hrel h2a h2b
  have hτ3 : HomologicalComplex.homologyMap τ3 2 = - 𝟙 _ := by
    have hδ_hom : eδ.hom = hSE.δ 2 1 hrel := by dsimp [eδ, ShortComplex.ShortExact.δIso]
    rw [← cancel_mono eδ.hom, hδ_hom]
    dsimp only [Φ] at hnat
    rw [hnat, hτ1, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]
  -- Transfer via uvHomologyIso
  have hcomm_incl : τ3 ≫ uvInclChain (TopCat.of S2) U2 V2 =
      uvInclChain (TopCat.of S2) U2 V2 ≫ sChainMap (TopCat.ofHom antipodalS2) := by
    apply HomologicalComplex.hom_ext; intro n
    apply SSet.chainComplex_hom_ext; intro σ
    simp only [τ3, uvInclChain, HomologicalComplex.comp_f, ← Category.assoc,
      SSet.ι_chainComplexMap_f]
    rfl
  let eUV := uvHomologyIso (TopCat.of S2) U2 V2 isOpen_U2 isOpen_V2 U2_union_V2 2
  have hnat_uv : HomologicalComplex.homologyMap τ3 2 ≫ eUV.hom =
      eUV.hom ≫ singHomMap antipodalS2 2 := by
    dsimp only [eUV, uvHomologyIso, asIso_hom, singHomMap]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hcomm_incl]
  rw [← cancel_epi eUV.hom, ← hnat_uv, hτ3, Preadditive.neg_comp, Preadditive.comp_neg,
    Category.id_comp, Category.comp_id]

/-! ### Section 4: Two-sheeted covers, simplex lifting, transfer map, and `H_*(ℝP²)` -/

structure TwoSheetedCover (E B : Type) [TopologicalSpace E] [TopologicalSpace B] where
  proj : C(E, B)
  inv : C(E, E)
  inv_inv : ∀ e, inv (inv e) = e
  inv_ne : ∀ e, inv e ≠ e
  proj_inv : ∀ e, proj (inv e) = proj e
  proj_surj : Function.Surjective proj
  fiber_eq : ∀ e₁ e₂, proj e₁ = proj e₂ → e₁ = e₂ ∨ e₁ = inv e₂
  local_triv : ∀ b : B, ∃ (W : Set B) (_ : IsOpen W) (_ : b ∈ W) (sec : C(↥W, E)),
    (∀ w : ↥W, proj (sec w) = w.1) ∧ IsOpen (Set.range sec)

lemma TwoSheetedCover.isOpen_range_inv_comp {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (C : TwoSheetedCover E B) {W : Set B} (sec : C(↥W, E))
    (hopen : IsOpen (Set.range sec)) : IsOpen (Set.range (C.inv.comp sec)) := by
  have heq : Set.range (C.inv.comp sec) = C.inv ⁻¹' Set.range sec := by
    ext e
    simp only [Set.mem_range, ContinuousMap.comp_apply, Set.mem_preimage]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨w, (C.inv_inv _).symm⟩
    · rintro ⟨w, hw⟩; exact ⟨w, by rw [hw, C.inv_inv]⟩
  rw [heq]
  exact hopen.preimage C.inv.continuous

lemma TwoSheetedCover.exists_sec_at {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (C : TwoSheetedCover E B) (e : E) :
    ∃ (W : Set B) (_ : IsOpen W) (he : C.proj e ∈ W) (sec : C(↥W, E)),
      (∀ w : ↥W, C.proj (sec w) = w.1) ∧ IsOpen (Set.range sec) ∧ sec ⟨C.proj e, he⟩ = e := by
  obtain ⟨W, hW, hb, sec, hproj, hopen⟩ := C.local_triv (C.proj e)
  have hfib := C.fiber_eq e (sec ⟨C.proj e, hb⟩) (hproj ⟨C.proj e, hb⟩).symm
  rcases hfib with h | h
  · exact ⟨W, hW, hb, sec, hproj, hopen, h.symm⟩
  · refine ⟨W, hW, hb, C.inv.comp sec, fun w => by simp [C.proj_inv, hproj],
      C.isOpen_range_inv_comp sec hopen, ?_⟩
    dsimp; exact h.symm

lemma TwoSheetedCover.lift_unique_of_connected {E B T : Type} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace T] [ConnectedSpace T] (C : TwoSheetedCover E B)
    {g₁ g₂ : C(T, E)} (hproj : ∀ t, C.proj (g₁ t) = C.proj (g₂ t))
    {t₀ : T} (ht₀ : g₁ t₀ = g₂ t₀) : g₁ = g₂ := by
  have hopen_eq : ∀ (a b : C(T, E)), (∀ t, C.proj (a t) = C.proj (b t)) →
      IsOpen { t : T | a t = b t } := by
    intro a b hab
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨W, _, _, sec, hsec_proj, hsec_open, hsec_eq⟩ := C.exists_sec_at (a t)
    refine ⟨a ⁻¹' Set.range sec ∩ b ⁻¹' Set.range sec, ?_,
      (hsec_open.preimage a.continuous).inter (hsec_open.preimage b.continuous),
      ⟨⟨_, hsec_eq⟩, ⟨_, by rw [← ht]; exact hsec_eq⟩⟩⟩
    rintro s ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    have hw : w₁ = w₂ := by
      apply Subtype.ext
      rw [← hsec_proj w₁, ← hsec_proj w₂, hw₁, hw₂, hab s]
    change a s = b s
    rw [← hw₁, ← hw₂, hw]
  have h1 : IsOpen { t : T | g₁ t = g₂ t } := hopen_eq g₁ g₂ hproj
  have h2 : IsOpen { t : T | g₁ t = C.inv (g₂ t) } :=
    hopen_eq g₁ (C.inv.comp g₂) (fun t => by simp [C.proj_inv, hproj])
  have hcompl : ({ t : T | g₁ t = g₂ t })ᶜ = { t : T | g₁ t = C.inv (g₂ t) } := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro hne; exact (C.fiber_eq (g₁ t) (g₂ t) (hproj t)).resolve_left hne
    · intro heq hsame; rw [hsame] at heq; exact C.inv_ne (g₂ t) heq.symm
  have hclopen : IsClopen { t : T | g₁ t = g₂ t } :=
    ⟨by rw [← isOpen_compl_iff, hcompl]; exact h2, h1⟩
  have huniv : { t : T | g₁ t = g₂ t } = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨t₀, ht₀⟩)
  ext t
  have : t ∈ ({ s : T | g₁ s = g₂ s } : Set T) := by rw [huniv]; trivial
  exact this

lemma TwoSheetedCover.exists_simplex_lift {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (C : TwoSheetedCover E B) {n : ℕ} (σ : C(StdS n, B)) :
    ∃ σ' : C(StdS n, E), ∀ t, C.proj (σ' t) = σ t := by
  let v₀ : StdS n := stdSimplex.vertex 0
  let H : C(unitInterval × StdS n, B) :=
    { toFun := fun q => σ ⟨fun i => (1 - (q.1 : ℝ)) * v₀.1 i + (q.1 : ℝ) * q.2.1 i,
        fun i => add_nonneg (mul_nonneg (by linarith [q.1.2.2]) (v₀.2.1 i))
          (mul_nonneg q.1.2.1 (q.2.2.1 i)),
        by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, v₀.2.2, q.2.2.2]; ring⟩
      continuous_toFun := σ.continuous.comp
        ((continuous_pi fun i =>
          ((continuous_const.sub (continuous_subtype_val.comp
            continuous_fst)).mul continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (((continuous_apply i).comp continuous_subtype_val).comp
                continuous_snd))).subtype_mk _) }
  -- Open cover of compact metric space I × StdS n
  have hcov : (Set.univ : Set (unitInterval × StdS n)) ⊆
      ⋃ (b : B), H ⁻¹' (C.local_triv b).choose := by
    intro q _
    rw [Set.mem_iUnion]
    exact ⟨H q, (C.local_triv (H q)).choose_spec.choose_spec.1⟩
  have hopen_cov : ∀ b : B, IsOpen (H ⁻¹' (C.local_triv b).choose) := fun b =>
    (C.local_triv b).choose_spec.choose.preimage H.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen_cov hcov
  let N : ℕ := Nat.ceil (2 / δ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_inv : (1 : ℝ) / (N : ℝ) < δ / 2 := by
    have h1 : 2 / δ < (N : ℝ) := by
      dsimp only [N]
      have := Nat.le_ceil (2 / δ)
      push_cast; linarith
    rw [div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  obtain ⟨e₀, he₀⟩ := C.proj_surj (σ v₀)
  -- Radial induction on m = 0..N
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ L : C({ r : unitInterval // (r : ℝ) ≤ (m : ℝ) / (N : ℝ) } × StdS n, E),
        (∀ q, C.proj (L q) = H (q.1.1, q.2)) ∧
        (∀ (x : StdS n) (h0 : ((0 : unitInterval) : ℝ) ≤ (m : ℝ) / (N : ℝ)),
          L (⟨0, h0⟩, x) = e₀) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨ContinuousMap.const _ e₀, fun q => ?_, fun _ _ => rfl⟩
      have hr0 : (q.1.1 : ℝ) = 0 := le_antisymm (by simpa using q.1.2) q.1.1.2.1
      change C.proj e₀ = H (q.1.1, q.2)
      rw [he₀]
      change σ v₀ = σ ⟨fun i => (1 - (q.1.1 : ℝ)) * v₀.1 i + (q.1.1 : ℝ) * q.2.1 i, _⟩
      congr 1; apply Subtype.ext; funext i; simp [hr0]
    | succ m ih =>
      intro hm
      obtain ⟨Lm, hLm_proj, hLm_zero⟩ := ih (by omega)
      let rm : unitInterval := ⟨(m : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg m) (le_of_lt hN_pos),
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr (by omega))⟩
      let J := { r : unitInterval // (m : ℝ) / (N : ℝ) ≤ (r : ℝ) ∧
        (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) }
      have hJ_conn : ConnectedSpace J := by
        let Jset : Set ℝ := Set.Icc ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ))
        have hne : (m : ℝ) / (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hN_pos)
        have hconn : _root_.IsConnected Jset := isConnected_Icc hne
        let eJ : Jset ≃ₜ J :=
          { toFun :=
            fun x => ⟨⟨x.1, le_trans (div_nonneg (Nat.cast_nonneg m) (le_of_lt hN_pos)) x.2.1,
              le_trans x.2.2 ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hm))⟩, x.2.1, x.2.2⟩
            invFun := fun r => ⟨r.1.1, r.2.1, r.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
            continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
        have : ConnectedSpace Jset := Subtype.connectedSpace hconn
        have huniv : _root_.IsConnected (Set.univ : Set J) := by
          rw [← eJ.surjective.range_eq]
          exact isConnected_range eJ.continuous
        exact connectedSpace_iff_univ.mpr huniv
      -- For each x, pick local section on J × U_x agreeing with Lm at rm
      have hloc : ∀ x : StdS n, ∃ (U : Set (StdS n)) (_ : IsOpen U) (_ : x ∈ U)
          (Fx : C(J × ↥U, E)),
          (∀ q, C.proj (Fx q) = H (q.1.1, q.2.1)) ∧
          (∀ (y : ↥U) (hrm : (m : ℝ) / (N : ℝ) ≤ (rm : ℝ) ∧ (rm : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ)),
            Fx (⟨rm, hrm⟩, y) = Lm (⟨rm, le_rfl⟩, y.1)) := by
        intro x
        classical
        obtain ⟨b, hb_ball⟩ := hδ (rm, x) (Set.mem_univ _)
        let W := (C.local_triv b).choose
        let hW : IsOpen W := (C.local_triv b).choose_spec.choose
        let sec0 : C(↥W, E) := (C.local_triv b).choose_spec.choose_spec.2.choose
        have hsec0_proj : ∀ w : ↥W, C.proj (sec0 w) = w.1 :=
          (C.local_triv b).choose_spec.choose_spec.2.choose_spec.1
        have hsec0_open : IsOpen (Set.range sec0) :=
          (C.local_triv b).choose_spec.choose_spec.2.choose_spec.2
        have hrect : ∀ (r : J) (y : StdS n), dist y x < δ / 2 → H (r.1, y) ∈ W := by
          intro r y hy
          apply hb_ball
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          constructor
          · change |(r.1 : ℝ) - (m : ℝ) / (N : ℝ)| < δ
            have hr1 : 0 ≤ (r.1 : ℝ) - (m : ℝ) / (N : ℝ) := sub_nonneg.mpr r.2.1
            rw [abs_of_nonneg hr1]
            have hr2 : (r.1 : ℝ) - (m : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
              have := r.2.2; push_cast at this; rw [add_div] at this; linarith
            linarith
          · linarith
        have hrm_mem : H (rm, x) ∈ W := by
          have : (m : ℝ) / (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hN_pos)
          exact hrect ⟨rm, le_rfl, this⟩ x (by rw [dist_self]; linarith)
        have hfib := C.fiber_eq (Lm (⟨rm, le_rfl⟩, x)) (sec0 ⟨H (rm, x), hrm_mem⟩)
          (by rw [hLm_proj, hsec0_proj])
        let sec : C(↥W, E) := if Lm (⟨rm, le_rfl⟩, x) = sec0 ⟨H (rm, x), hrm_mem⟩
          then sec0 else C.inv.comp sec0
        have hsec_proj : ∀ w : ↥W, C.proj (sec w) = w.1 := by
          intro w; dsimp only [sec]; split_ifs
          · exact hsec0_proj w
          · simp [C.proj_inv, hsec0_proj]
        have hsec_open : IsOpen (Set.range sec) := by
          dsimp only [sec]; split_ifs
          · exact hsec0_open
          · exact C.isOpen_range_inv_comp sec0 hsec0_open
        have hsec_at_x : sec ⟨H (rm, x), hrm_mem⟩ = Lm (⟨rm, le_rfl⟩, x) := by
          dsimp only [sec]; split_ifs with h
          · exact h.symm
          · dsimp; exact (hfib.resolve_left h).symm
        let sliceLm : C(StdS n, E) :=
          ⟨fun y => Lm (⟨rm, le_rfl⟩, y),
            Lm.continuous.comp (continuous_const.prodMk continuous_id)⟩
        let U : Set (StdS n) := Metric.ball x (δ / 2) ∩ sliceLm ⁻¹' Set.range sec
        have hU_open : IsOpen U := Metric.isOpen_ball.inter (hsec_open.preimage sliceLm.continuous)
        have hxU : x ∈ U := ⟨Metric.mem_ball_self (by linarith), ⟨⟨H (rm, x), hrm_mem⟩, hsec_at_x⟩⟩
        let Fx : C(J × ↥U, E) :=
          { toFun := fun q => sec ⟨H (q.1.1, q.2.1), hrect q.1 q.2.1 q.2.2.1⟩
            continuous_toFun := sec.continuous.comp
              ((H.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
                (continuous_subtype_val.comp continuous_snd))).subtype_mk _) }
        refine ⟨U, hU_open, hxU, Fx, fun q => hsec_proj _, fun y hrm => ?_⟩
        have hmem_sec : Lm (⟨rm, le_rfl⟩, y.1) ∈ Set.range sec := y.2.2
        obtain ⟨w, hw⟩ := hmem_sec
        have hw_eq : w = ⟨H (rm, y.1), hrect ⟨rm, hrm⟩ y.1 y.2.1⟩ := by
          apply Subtype.ext
          rw [← hsec_proj w, hw]
          exact hLm_proj (⟨rm, le_rfl⟩, y.1)
        change sec ⟨H (rm, y.1), hrect ⟨rm, hrm⟩ y.1 y.2.1⟩ = Lm (⟨rm, le_rfl⟩, y.1)
        rw [← hw_eq, hw]
      -- Assemble global continuous F : C(J × StdS n, E)
      have hrm_J : (m : ℝ) / (N : ℝ) ≤ (rm : ℝ) ∧ (rm : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) :=
        ⟨le_rfl, div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hN_pos)⟩
      let Ffun : J × StdS n → E := fun q =>
        let x := q.2
        (hloc x).choose_spec.choose_spec.choose_spec.choose
          (q.1, ⟨x, (hloc x).choose_spec.choose_spec.choose⟩)
      have hF_eq_loc : ∀ (x : StdS n) (r : J) (y : ↥(hloc x).choose),
          Ffun (r, y.1) = (hloc x).choose_spec.choose_spec.choose_spec.choose (r, y) := by
        intro x r y
        let Fx := (hloc x).choose_spec.choose_spec.choose_spec.choose
        let Fy := (hloc y.1).choose_spec.choose_spec.choose_spec.choose
        let g1 : C(J, E) := ⟨fun s => Fy (s, ⟨y.1, (hloc y.1).choose_spec.choose_spec.choose⟩),
          Fy.continuous.comp (continuous_id.prodMk continuous_const)⟩
        let g2 : C(J, E) := ⟨fun s => Fx (s, y),
          Fx.continuous.comp (continuous_id.prodMk continuous_const)⟩
        have heq := C.lift_unique_of_connected (g₁ := g1) (g₂ := g2)
          (fun s => by
            dsimp [g1, g2]
            rw [(hloc y.1).choose_spec.choose_spec.choose_spec.choose_spec.1,
              (hloc x).choose_spec.choose_spec.choose_spec.choose_spec.1])
          (t₀ := ⟨rm, hrm_J⟩)
          (by
            dsimp [g1, g2]
            rw [(hloc y.1).choose_spec.choose_spec.choose_spec.choose_spec.2,
              (hloc x).choose_spec.choose_spec.choose_spec.choose_spec.2])
        exact congrFun (congrArg DFunLike.coe heq) r
      have hF_cont : Continuous Ffun := by
        rw [continuous_def]
        intro O hO
        rw [isOpen_iff_forall_mem_open]
        rintro ⟨r, x⟩ hrx
        let U := (hloc x).choose
        have hU_open : IsOpen U := (hloc x).choose_spec.choose
        have hxU : x ∈ U := (hloc x).choose_spec.choose_spec.choose
        let Fx := (hloc x).choose_spec.choose_spec.choose_spec.choose
        have hpre : IsOpen (Fx ⁻¹' O) := hO.preimage Fx.continuous
        have hmap_open : IsOpenMap (Prod.map (id : J → J) (Subtype.val : ↥U → StdS n)) :=
          IsOpenMap.id.prodMap hU_open.isOpenMap_subtype_val
        refine ⟨Prod.map id Subtype.val '' (Fx ⁻¹' O), ?_, hmap_open _ hpre, ?_⟩
        · rintro _ ⟨⟨s, y⟩, hsy, rfl⟩
          change Ffun (s, y.1) ∈ O
          rw [hF_eq_loc x s y]
          exact hsy
        · refine ⟨(r, ⟨x, hxU⟩), ?_, rfl⟩
          change Fx (r, ⟨x, hxU⟩) ∈ O
          rw [← hF_eq_loc x r ⟨x, hxU⟩]
          exact hrx
      -- Glue Lm on {r ≤ m/N} × StdS n and Ffun on {m/N ≤ r ≤ (m+1)/N} × StdS n
      let I_next := { r : unitInterval // (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) }
      let LnextFun : I_next × StdS n → E := fun q =>
        if h : (q.1.1 : ℝ) ≤ (m : ℝ) / (N : ℝ) then
          Lm (⟨q.1.1, h⟩, q.2)
        else
          Ffun (⟨q.1.1, le_of_not_ge h, q.1.2⟩, q.2)
      have hLnext_eq_F : ∀ (q : I_next × StdS n) (h : (m : ℝ) / (N : ℝ) ≤ (q.1.1 : ℝ)),
          LnextFun q = Ffun (⟨q.1.1, h, q.1.2⟩, q.2) := by
        intro q h
        dsimp only [LnextFun]
        split_ifs with hle
        · have heq : q.1.1 = rm := Subtype.ext (le_antisymm hle h)
          have h1 : (⟨q.1.1, hle⟩ : { r : unitInterval // (r : ℝ) ≤ (m : ℝ) / (N : ℝ) }) =
              ⟨rm, le_rfl⟩ := Subtype.ext heq
          have h2 : (⟨q.1.1, h, q.1.2⟩ : J) = ⟨rm, hrm_J⟩ := Subtype.ext heq
          rw [h1, h2]
          dsimp only [Ffun]
          exact ((hloc q.2).choose_spec.choose_spec.choose_spec.choose_spec.2
            ⟨q.2, (hloc q.2).choose_spec.choose_spec.choose⟩ hrm_J).symm
        · rfl
      have hLnext_cont : Continuous LnextFun := by
        rw [continuous_iff_isClosed]
        intro K hK
        let A : Set (I_next × StdS n) := { q | (q.1.1 : ℝ) ≤ (m : ℝ) / (N : ℝ) }
        let Bset : Set (I_next × StdS n) := { q | (m : ℝ) / (N : ℝ) ≤ (q.1.1 : ℝ) }
        have hA_cl : IsClosed A :=
          isClosed_le ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst)
            continuous_const
        have hB_cl : IsClosed Bset :=
          isClosed_le continuous_const
            ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst)
        have hunion : LnextFun ⁻¹' K = (A ∩ LnextFun ⁻¹' K) ∪ (Bset ∩ LnextFun ⁻¹' K) := by
          ext q
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, A, Bset, Set.mem_ofPred_eq]
          constructor
          · intro hq; rcases le_total (q.1.1 : ℝ) ((m : ℝ) / (N : ℝ)) with h | h
            · left; exact ⟨h, hq⟩
            · right; exact ⟨h, hq⟩
          · rintro (⟨_, hq⟩ | ⟨_, hq⟩) <;> exact hq
        rw [hunion]
        apply IsClosed.union
        · -- A ∩ LnextFun ⁻¹' K is closed
          let eA : ↥A ≃ₜ ({ r : unitInterval // (r : ℝ) ≤ (m : ℝ) / (N : ℝ) } × StdS n) :=
            { toFun := fun q => (⟨q.1.1.1, q.2⟩, q.1.2)
              invFun := fun q => ⟨(⟨q.1.1, le_trans q.1.2 (div_le_div_of_nonneg_right
                (by push_cast; linarith) (le_of_lt hN_pos))⟩, q.2), q.1.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun :=
                (((continuous_subtype_val.comp (continuous_fst.comp
                  continuous_subtype_val)).subtype_mk _).prodMk
                  (continuous_snd.comp continuous_subtype_val))
              continuous_invFun :=
                ((((continuous_subtype_val.comp
                  continuous_fst).subtype_mk _).prodMk continuous_snd).subtype_mk _) }
          have hsub_cl : IsClosed ((Subtype.val : ↥A → I_next × StdS n) ⁻¹' (LnextFun ⁻¹' K)) := by
            have heq : (Subtype.val : ↥A → I_next × StdS n) ⁻¹' (LnextFun ⁻¹' K) =
                (Lm ∘ eA) ⁻¹' K := by
              ext q
              change LnextFun q.1 ∈ K ↔ Lm (eA q) ∈ K
              dsimp only [LnextFun, eA]
              have hq : (q.1.1.1 : ℝ) ≤ (m : ℝ) / (N : ℝ) := q.2
              rw [dif_pos hq]
              rfl
            rw [heq]
            exact hK.preimage (Lm.continuous.comp eA.continuous)
          have himg : A ∩ LnextFun ⁻¹' K =
              (Subtype.val : ↥A → I_next × StdS n) '' ((Subtype.val : ↥A →
                I_next × StdS n) ⁻¹' (LnextFun ⁻¹' K)) := by
            ext q
            simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Subtype.exists]
            constructor
            · rintro ⟨hqA, hqK⟩; exact ⟨q, hqA, hqK, rfl⟩
            · rintro ⟨_, hqA, hqK, rfl⟩; exact ⟨hqA, hqK⟩
          rw [himg]
          exact hA_cl.isClosedMap_subtype_val _ hsub_cl
        · -- Bset ∩ LnextFun ⁻¹' K is closed
          let eB : ↥Bset ≃ₜ (J × StdS n) :=
            { toFun := fun q => (⟨q.1.1.1, q.2, q.1.1.2⟩, q.1.2)
              invFun := fun q => ⟨(⟨q.1.1, q.1.2.2⟩, q.2), q.1.2.1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun :=
                (((continuous_subtype_val.comp (continuous_fst.comp
                  continuous_subtype_val)).subtype_mk _).prodMk
                  (continuous_snd.comp continuous_subtype_val))
              continuous_invFun :=
                ((((continuous_subtype_val.comp
                  continuous_fst).subtype_mk _).prodMk continuous_snd).subtype_mk _) }
          have hsub_cl : IsClosed ((Subtype.val : ↥Bset → I_next × StdS n) ⁻¹' (LnextFun ⁻¹' K)) :=
            by
            have heq : (Subtype.val : ↥Bset → I_next × StdS n) ⁻¹' (LnextFun ⁻¹' K) =
                (Ffun ∘ eB) ⁻¹' K := by
              ext q
              simp only [Set.mem_preimage, Function.comp_apply, eB]
              rw [hLnext_eq_F q.1 q.2]
              rfl
            rw [heq]
            exact hK.preimage (hF_cont.comp eB.continuous)
          have himg : Bset ∩ LnextFun ⁻¹' K =
              (Subtype.val : ↥Bset → I_next × StdS n) '' ((Subtype.val : ↥Bset →
                I_next × StdS n) ⁻¹' (LnextFun ⁻¹' K)) := by
            ext q
            simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Subtype.exists]
            constructor
            · rintro ⟨hqB, hqK⟩; exact ⟨q, hqB, hqK, rfl⟩
            · rintro ⟨_, hqB, hqK, rfl⟩; exact ⟨hqB, hqK⟩
          rw [himg]
          exact hB_cl.isClosedMap_subtype_val _ hsub_cl
      refine ⟨⟨LnextFun, hLnext_cont⟩, fun q => ?_, fun x h0 => ?_⟩
      · change C.proj (LnextFun q) = H (q.1.1, q.2)
        dsimp only [LnextFun]
        split_ifs with h
        · exact hLm_proj (⟨q.1.1, h⟩, q.2)
        · exact (hloc q.2).choose_spec.choose_spec.choose_spec.choose_spec.1 _
      · change LnextFun (⟨0, h0⟩, x) = e₀
        dsimp only [LnextFun]
        have h0m : ((0 : unitInterval) : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
          div_nonneg (Nat.cast_nonneg m) (le_of_lt hN_pos)
        rw [dif_pos h0m]
        exact hLm_zero x h0m
  obtain ⟨LN, hLN_proj, _⟩ := hind N le_rfl
  have h1N : ((1 : unitInterval) : ℝ) ≤ (N : ℝ) / (N : ℝ) := by
    rw [div_self (ne_of_gt hN_pos)]; rfl
  refine ⟨⟨fun x => LN (⟨1, h1N⟩, x), LN.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => ?_⟩
  change C.proj (LN (⟨1, h1N⟩, x)) = σ x
  rw [hLN_proj]
  change σ ⟨fun i => (1 - ((1 : unitInterval) : ℝ)) * v₀.1 i +
    ((1 : unitInterval) : ℝ) * x.1 i, _⟩ = σ x
  congr 1; apply Subtype.ext; funext i; simp

lemma connectedSpace_stdSimplex (n : ℕ) : ConnectedSpace (StdS n) := by
  have hconv : Convex ℝ (stdSimplex ℝ (Fin (n + 1))) := convex_stdSimplex ℝ (Fin (n + 1))
  have hne : (stdSimplex ℝ (Fin (n + 1))).Nonempty :=
    ⟨(stdSimplex.vertex 0).1, (stdSimplex.vertex 0).2⟩
  exact Subtype.connectedSpace (hconv.isConnected hne)

noncomputable def TwoSheetedCover.transferChainMap {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] (C : TwoSheetedCover E B) :
    sChain (TopCat.of B) ⟶ sChain (TopCat.of E) := by
  let liftOf : ∀ (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of B)).obj (.op (SimplexCategory.mk n))),
      C(StdS n, E) := fun n σ => (C.exists_simplex_lift (fromSimplex (TopCat.of B) σ)).choose
  have hliftOf : ∀ (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of B)).obj (.op (SimplexCategory.mk n)))
      (t : StdS n), C.proj (liftOf n σ t) = fromSimplex (TopCat.of B) σ t :=
    fun n σ => (C.exists_simplex_lift (fromSimplex (TopCat.of B) σ)).choose_spec
  have hsum_indep : ∀ (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of B)).obj (.op
    (SimplexCategory.mk n)))
      (g : C(StdS n, E)), (∀ t, C.proj (g t) = fromSimplex (TopCat.of B) σ t) →
      ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := coeffC) (toSimplex (TopCat.of E) g) +
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R :=
          coeffC) (toSimplex (TopCat.of E) (C.inv.comp g)) :
        coeffC ⟶ (sChain (TopCat.of E)).X n) =
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R :=
        coeffC) (toSimplex (TopCat.of E) (liftOf n σ)) +
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R :=
          coeffC) (toSimplex (TopCat.of E) (C.inv.comp (liftOf n σ))) := by
    intro n σ g hg
    have := connectedSpace_stdSimplex n
    have hfib := C.fiber_eq (g (stdSimplex.vertex 0)) (liftOf n σ (stdSimplex.vertex 0))
      (by rw [hg, hliftOf])
    rcases hfib with h | h
    · have hEq : g = liftOf n σ :=
        C.lift_unique_of_connected (fun t => by rw [hg, hliftOf]) h
      rw [hEq]
    · have hEq : g = C.inv.comp (liftOf n σ) :=
        C.lift_unique_of_connected (fun t => by simp [C.proj_inv, hg, hliftOf]) h
      have hinv : C.inv.comp g = liftOf n σ := by
        rw [hEq]; ext t; exact C.inv_inv _
      rw [hinv, hEq, add_comm]
  let f : ∀ n : ℕ, (sChain (TopCat.of B)).X n ⟶ (sChain (TopCat.of E)).X n := fun n =>
    ssetDesc (S := TopCat.toSSet.obj (TopCat.of B)) (n := n) fun σ =>
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R :=
        coeffC) (toSimplex (TopCat.of E) (liftOf n σ)) +
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R :=
          coeffC) (toSimplex (TopCat.of E) (C.inv.comp (liftOf n σ)))
  refine
    { f := f
      comm' := fun i j hij => ?_ }
  have hi : i = j + 1 := (by simpa [ComplexShape.down_Rel] using hij : j + 1 = i).symm
  subst hi
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ← Category.assoc]
  dsimp only [f]
  rw [ι_ssetDesc, Preadditive.add_comp, SSet.ιChainComplex_d, SSet.ιChainComplex_d,
    SSet.ιChainComplex_d, Preadditive.sum_comp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Linear.smul_comp, ι_ssetDesc, ← smul_add]
  congr 1
  let g_r : C(StdS j, E) :=
    (liftOf (j + 1) σ).comp ⟨stdSimplex.map r.succAbove, stdSimplex.continuous_map _⟩
  have hg_r : ∀ t, C.proj (g_r t) =
      fromSimplex (TopCat.of B) ((TopCat.toSSet.obj (TopCat.of B)).δ r σ) t := by
    intro t
    rw [fromSimplex_δ]
    exact hliftOf (j + 1) σ (stdSimplex.map r.succAbove t)
  have h1 : (TopCat.toSSet.obj (TopCat.of E)).δ r (toSimplex (TopCat.of E) (liftOf (j + 1) σ)) =
      toSimplex (TopCat.of E) g_r := by
    apply (TopCat.toSSetObjEquiv (TopCat.of E) (.op (SimplexCategory.mk j))).injective
    change fromSimplex (TopCat.of E) _ = fromSimplex (TopCat.of E) _
    rw [fromSimplex_δ, fromSimplex_toSimplex, fromSimplex_toSimplex]
  have h2 : (TopCat.toSSet.obj (TopCat.of E)).δ r (toSimplex (TopCat.of E) (C.inv.comp (liftOf (j +
    1) σ))) =
      toSimplex (TopCat.of E) (C.inv.comp g_r) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of E) (.op (SimplexCategory.mk j))).injective
    change fromSimplex (TopCat.of E) _ = fromSimplex (TopCat.of E) _
    rw [fromSimplex_δ, fromSimplex_toSimplex, fromSimplex_toSimplex]
    rfl
  rw [h1, h2]
  exact hsum_indep j ((TopCat.toSSet.obj (TopCat.of B)).δ r σ) g_r hg_r

lemma TwoSheetedCover.transfer_comp_proj {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (C : TwoSheetedCover E B) :
    C.transferChainMap ≫ sChainMap (TopCat.ofHom C.proj) = (2 : ℂ) • 𝟙 (sChain (TopCat.of B)) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f]
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc]
  dsimp only [TwoSheetedCover.transferChainMap]
  rw [ι_ssetDesc, Preadditive.add_comp,
    SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom C.proj)) (R := coeffC),
    SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom C.proj)) (R := coeffC)]
  have h1 : (TopCat.toSSet.map (TopCat.ofHom C.proj)).app (.op (SimplexCategory.mk n))
      (toSimplex (TopCat.of E) (C.exists_simplex_lift (fromSimplex (TopCat.of B) σ)).choose) = σ :=
        by
    apply (TopCat.toSSetObjEquiv (TopCat.of B) (.op (SimplexCategory.mk n))).injective
    ext t
    exact (C.exists_simplex_lift (fromSimplex (TopCat.of B) σ)).choose_spec t
  have h2 : (TopCat.toSSet.map (TopCat.ofHom C.proj)).app (.op (SimplexCategory.mk n))
      (toSimplex (TopCat.of E) (C.inv.comp
        (C.exists_simplex_lift (fromSimplex (TopCat.of B) σ)).choose)) = σ := by
    apply (TopCat.toSSetObjEquiv (TopCat.of B) (.op (SimplexCategory.mk n))).injective
    ext t
    change C.proj (C.inv _) = fromSimplex (TopCat.of B) σ t
    rw [C.proj_inv]
    exact (C.exists_simplex_lift (fromSimplex (TopCat.of B) σ)).choose_spec t
  rw [h1, h2]
  change _ + _ = (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σ ≫ ((2 : ℂ) • 𝟙 _)
  rw [Linear.comp_smul, Category.comp_id, two_smul]

lemma TwoSheetedCover.proj_comp_transfer {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (C : TwoSheetedCover E B) :
    sChainMap (TopCat.ofHom C.proj) ≫ C.transferChainMap =
      𝟙 (sChain (TopCat.of E)) + sChainMap (TopCat.ofHom C.inv) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f]
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [← Category.assoc,
    SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom C.proj)) (R := coeffC) (x := τ)]
  dsimp only [TwoSheetedCover.transferChainMap]
  rw [ι_ssetDesc]
  let σ := (TopCat.toSSet.map (TopCat.ofHom C.proj)).app (.op (SimplexCategory.mk n)) τ
  let g := (C.exists_simplex_lift (fromSimplex (TopCat.of B) σ)).choose
  have hg : ∀ t, C.proj (g t) = fromSimplex (TopCat.of B) σ t :=
    (C.exists_simplex_lift (fromSimplex (TopCat.of B) σ)).choose_spec
  have hτ_lift : ∀ t, C.proj (fromSimplex (TopCat.of E) τ t) = fromSimplex (TopCat.of B) σ t :=
    fun _ => rfl
  have := connectedSpace_stdSimplex n
  have hfib :=
    C.fiber_eq (g (stdSimplex.vertex 0)) (fromSimplex (TopCat.of E) τ (stdSimplex.vertex 0))
    (by rw [hg, hτ_lift])
  have hsum :
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := coeffC) (toSimplex (TopCat.of E) g) +
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R :=
          coeffC) (toSimplex (TopCat.of E) (C.inv.comp g)) =
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := coeffC) τ +
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := coeffC)
          ((TopCat.toSSet.map (TopCat.ofHom C.inv)).app (.op (SimplexCategory.mk n)) τ) := by
    have hinv_eq : toSimplex (TopCat.of E) (C.inv.comp (fromSimplex (TopCat.of E) τ)) =
        (TopCat.toSSet.map (TopCat.ofHom C.inv)).app (.op (SimplexCategory.mk n)) τ := by
      apply (TopCat.toSSetObjEquiv (TopCat.of E) (.op (SimplexCategory.mk n))).injective
      ext t; rfl
    rcases hfib with h | h
    · have hEq : g = fromSimplex (TopCat.of E) τ :=
        C.lift_unique_of_connected (fun t => by rw [hg, hτ_lift]) h
      rw [hEq, toSimplex_fromSimplex, hinv_eq]
    · have hEq : g = C.inv.comp (fromSimplex (TopCat.of E) τ) :=
        C.lift_unique_of_connected (fun t => by simp [C.proj_inv, hg, hτ_lift]) h
      have hinv : C.inv.comp g = fromSimplex (TopCat.of E) τ := by
        rw [hEq]; ext t; exact C.inv_inv _
      rw [hinv, hEq, toSimplex_fromSimplex, hinv_eq, add_comm]
  change (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := coeffC) (toSimplex (TopCat.of E) g) +
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R :=
        coeffC) (toSimplex (TopCat.of E) (C.inv.comp g)) = _
  rw [hsum]
  change _ =
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex τ ≫ (𝟙 _ + (sChainMap (TopCat.ofHom C.inv)).f n)
  rw [Preadditive.comp_add, Category.comp_id,
    SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom C.inv)) (R := coeffC) (x := τ)]

lemma TwoSheetedCover.isZero_of_isZero {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (C : TwoSheetedCover E B) {k : ℕ} (hE : IsZero (singHom E k)) : IsZero (singHom B k) := by
  apply isZero_of_id_eq_zero
  have h2 : HomologicalComplex.homologyMap C.transferChainMap k ≫ singHomMap C.proj k =
      (2 : ℂ) • 𝟙 (singHom B k) := by
    rw [← HomologicalComplex.homologyMap_comp, C.transfer_comp_proj]
    have hsmul : ((2 : ℂ) • 𝟙 (sChain (TopCat.of B))) =
      𝟙 (sChain (TopCat.of B)) + 𝟙 (sChain (TopCat.of B)) :=
      two_smul ℂ _
    rw [hsmul]
    change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) k).map
        (𝟙 (sChain (TopCat.of B)) + 𝟙 (sChain (TopCat.of B))) = (2 : ℂ) • 𝟙 (singHom B k)
    rw [Functor.map_add]
    change HomologicalComplex.homologyMap (𝟙 (sChain (TopCat.of B))) k +
      HomologicalComplex.homologyMap (𝟙 (sChain (TopCat.of B))) k = (2 : ℂ) • 𝟙 (singHom B k)
    rw [HomologicalComplex.homologyMap_id, two_smul]
  have hzero : HomologicalComplex.homologyMap C.transferChainMap k ≫ singHomMap C.proj k = 0 := by
    rw [hE.eq_of_src (singHomMap C.proj k) 0, comp_zero]
  rw [hzero] at h2
  have hinv := congrArg (fun m => ((2 : ℂ)⁻¹) • m) h2.symm
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hinv
  exact hinv

lemma TwoSheetedCover.isZero_of_inv_eq_neg {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (C : TwoSheetedCover E B) {k : ℕ} (hinv : singHomMap C.inv k = - 𝟙 (singHom E k)) :
    IsZero (singHom B k) := by
  apply isZero_of_id_eq_zero
  have htp : HomologicalComplex.homologyMap C.transferChainMap k ≫ singHomMap C.proj k =
      (2 : ℂ) • 𝟙 (singHom B k) := by
    rw [← HomologicalComplex.homologyMap_comp, C.transfer_comp_proj]
    have hsmul : ((2 : ℂ) • 𝟙 (sChain (TopCat.of B))) =
      𝟙 (sChain (TopCat.of B)) + 𝟙 (sChain (TopCat.of B)) :=
      two_smul ℂ _
    rw [hsmul]
    change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) k).map
        (𝟙 (sChain (TopCat.of B)) + 𝟙 (sChain (TopCat.of B))) = (2 : ℂ) • 𝟙 (singHom B k)
    rw [Functor.map_add]
    change HomologicalComplex.homologyMap (𝟙 (sChain (TopCat.of B))) k +
      HomologicalComplex.homologyMap (𝟙 (sChain (TopCat.of B))) k = (2 : ℂ) • 𝟙 (singHom B k)
    rw [HomologicalComplex.homologyMap_id, two_smul]
  have hpt : singHomMap C.proj k ≫ HomologicalComplex.homologyMap C.transferChainMap k = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, C.proj_comp_transfer]
    change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) k).map
        (𝟙 (sChain (TopCat.of E)) + sChainMap (TopCat.ofHom C.inv)) = 0
    rw [Functor.map_add]
    change HomologicalComplex.homologyMap (𝟙 (sChain (TopCat.of E))) k + singHomMap C.inv k = 0
    rw [HomologicalComplex.homologyMap_id, hinv, add_neg_cancel]
  have h4 : (4 : ℂ) • 𝟙 (singHom B k) = 0 := by
    have hsq : ((2 : ℂ) • 𝟙 (singHom B k)) ≫ ((2 : ℂ) • 𝟙 (singHom B k)) =
      (4 : ℂ) • 𝟙 (singHom B k) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]; norm_num
    rw [← hsq, ← htp, Category.assoc, ← Category.assoc (singHomMap C.proj k), hpt, zero_comp,
      comp_zero]
  have hmul := congrArg (fun m => ((4 : ℂ)⁻¹) • m) h4
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), one_smul, smul_zero] at hmul
  exact hmul

/-! Real projective plane `RP2 = S² / {±1}` and `H_k(ℝP²; ℂ) = 0` for `k ≥ 1` -/

abbrev RP2 : Type := Quot (fun p q : S2 => q = antipodalS2 p)

lemma quot_eq_iff_of_involution {X : Type} (τ : X → X) (hτ : ∀ x, τ (τ x) = x)
    (a b : X) : (Quot.mk (fun p q => q = τ p) a = Quot.mk (fun p q => q = τ p) b) ↔
      (a = b ∨ a = τ b) := by
  constructor
  · intro h
    let F : Quot (fun p q => q = τ p) → Prop :=
      Quot.lift (fun x => x = b ∨ x = τ b) fun x y hxy => by
        subst hxy
        apply propext
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (hτ b)
        · rintro (h1 | h2)
          · exact Or.inr (by rw [← h1, hτ])
          · exact Or.inl (by have := congrArg τ h2; rwa [hτ, hτ] at this)
    have hFb : F (Quot.mk (fun p q => q = τ p) b) := Or.inl rfl
    rw [← h] at hFb
    exact hFb
  · rintro (rfl | rfl)
    · rfl
    · exact (Quot.sound (r := fun p q => q = τ p) rfl).symm

noncomputable def twoSheetedCover_RP2 : TwoSheetedCover S2 RP2 where
  proj := ⟨Quot.mk _, continuous_quot_mk⟩
  inv := antipodalS2
  inv_inv p := by apply Subtype.ext; funext i; simp [antipodalS2]
  inv_ne p h := by
    have h0 : p.1 0 = 0 := by
      have := congrFun (congrArg Subtype.val h) 0; dsimp [antipodalS2] at this; linarith
    have h1 : p.1 1 = 0 := by
      have := congrFun (congrArg Subtype.val h) 1; dsimp [antipodalS2] at this; linarith
    have h2 : p.1 2 = 0 := by
      have := congrFun (congrArg Subtype.val h) 2; dsimp [antipodalS2] at this; linarith
    have := p.2; rw [h0, h1, h2] at this; norm_num at this
  proj_inv p := (Quot.sound (r := fun a b : S2 => b = antipodalS2 a) rfl).symm
  proj_surj b := Quot.exists_rep b
  fiber_eq p q h := (quot_eq_iff_of_involution antipodalS2
    (fun r => by apply Subtype.ext; funext i; simp [antipodalS2]) p q).mp h
  local_triv b := by
    obtain ⟨p₀, rfl⟩ := Quot.exists_rep b
    have hex : ∃ i : Fin 3, p₀.1 i ≠ 0 := by
      by_contra hall; push Not at hall
      have := p₀.2; rw [hall 0, hall 1, hall 2] at this; norm_num at this
    obtain ⟨i, hi⟩ := hex
    let W : Set RP2 := { q | ∀ p : S2, Quot.mk _ p = q → p.1 i ≠ 0 }
    have hpreW : (Quot.mk (fun p q : S2 => q = antipodalS2 p)) ⁻¹' W = { p : S2 | p.1 i ≠ 0 } := by
      ext p
      simp only [Set.mem_preimage, W, Set.mem_ofPred_eq]
      constructor
      · intro h; exact h p rfl
      · intro hp q hqp
        rcases (quot_eq_iff_of_involution antipodalS2
          (fun r => by apply Subtype.ext; funext j; simp [antipodalS2]) q p).mp hqp with rfl | rfl
        · exact hp
        · change -p.1 i ≠ 0; exact neg_ne_zero.mpr hp
    have hW_open : IsOpen W := by
      rw [isOpen_coinduced, hpreW]
      exact isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
    have hbW : Quot.mk _ p₀ ∈ W := by
      change p₀ ∈ (Quot.mk (fun p q : S2 => q = antipodalS2 p)) ⁻¹' W
      rw [hpreW]; exact hi
    let secUp : S2 → S2 := fun p => if 0 < p.1 i then p else antipodalS2 p
    have hsecUp_inv : ∀ p, p.1 i ≠ 0 → secUp (antipodalS2 p) = secUp p := by
      intro p hp
      dsimp only [secUp]
      change (if 0 < -p.1 i then antipodalS2 p else antipodalS2 (antipodalS2 p)) =
        if 0 < p.1 i then p else antipodalS2 p
      have hinv2 : antipodalS2 (antipodalS2 p) = p := by
        apply Subtype.ext; funext j; simp [antipodalS2]
      rw [hinv2]
      by_cases hpos : 0 < p.1 i
      · rw [if_pos hpos, if_neg (by linarith)]
      · have hneg : p.1 i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp
        rw [if_neg hpos, if_pos (by linarith)]
    let secFun : ↥W → S2 := fun w => secUp (Quot.exists_rep w.1).choose
    have hsec_mk : ∀ (p : S2) (hp : Quot.mk _ p ∈ W), secFun ⟨Quot.mk _ p, hp⟩ = secUp p := by
      intro p hp
      dsimp only [secFun]
      set q := (Quot.exists_rep (Quot.mk (fun a b : S2 => b = antipodalS2 a) p)).choose
      have hqp : Quot.mk (fun a b : S2 => b = antipodalS2 a) q = Quot.mk _ p :=
        (Quot.exists_rep _).choose_spec
      rcases (quot_eq_iff_of_involution antipodalS2
        (fun r => by apply Subtype.ext; funext j; simp [antipodalS2]) q p).mp hqp with h | h
      · rw [h]
      · rw [h]; exact hsecUp_inv p (hp p rfl)
    have hsec_cont : Continuous secFun := by
      rw [continuous_def]
      intro O hO
      -- Preimage in W is open iff its image in RP2 is open (since W is open)
      have hsub_open : IsOpen (Subtype.val '' (secFun ⁻¹' O)) := by
        rw [isOpen_coinduced]
        have heq : (Quot.mk (fun a b : S2 => b =
          antipodalS2 a)) ⁻¹' (Subtype.val '' (secFun ⁻¹' O)) =
            ({ p : S2 | 0 < p.1 i } ∩ O) ∪ ({ p : S2 | p.1 i < 0 } ∩ antipodalS2 ⁻¹' O) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Set.mem_union,
            Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, hpW, hmem, heq_mk⟩
            have hW_p : Quot.mk (fun a b : S2 => b = antipodalS2 a) p ∈ W := by
              rw [← heq_mk]; exact hpW
            have hsp : secUp p ∈ O := by
              rw [← hsec_mk p hW_p]
              convert hmem using 2
              exact Subtype.ext heq_mk.symm
            have hne : p.1 i ≠ 0 := hW_p p rfl
            by_cases hpos : 0 < p.1 i
            · left; refine ⟨hpos, ?_⟩; dsimp [secUp] at hsp; rwa [if_pos hpos] at hsp
            · right; refine ⟨lt_of_le_of_ne (not_lt.mp hpos) hne, ?_⟩
              dsimp [secUp] at hsp; rwa [if_neg hpos] at hsp
          · rintro (⟨hpos, hpO⟩ | ⟨hneg, hpO⟩)
            · have hpW : Quot.mk (fun a b : S2 => b = antipodalS2 a) p ∈ W := by
                change p ∈ (Quot.mk (fun a b : S2 => b = antipodalS2 a)) ⁻¹' W
                rw [hpreW]; exact ne_of_gt hpos
              refine ⟨_, hpW, ?_, rfl⟩
              rw [hsec_mk p hpW]; dsimp [secUp]; rwa [if_pos hpos]
            · have hpW : Quot.mk (fun a b : S2 => b = antipodalS2 a) p ∈ W := by
                change p ∈ (Quot.mk (fun a b : S2 => b = antipodalS2 a)) ⁻¹' W
                rw [hpreW]; exact ne_of_lt hneg
              refine ⟨_, hpW, ?_, rfl⟩
              rw [hsec_mk p hpW]; dsimp [secUp]; rwa [if_neg (not_lt.mpr (le_of_lt hneg))]
        rw [heq]
        exact ((isOpen_lt continuous_const ((continuous_apply i).comp
          continuous_subtype_val)).inter hO).union
          ((isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const).inter
            (hO.preimage antipodalS2.continuous))
      have heq_pre : secFun ⁻¹' O = Subtype.val ⁻¹' (Subtype.val '' (secFun ⁻¹' O)) :=
        (Set.preimage_image_eq _ Subtype.val_injective).symm
      rw [heq_pre]
      exact hsub_open.preimage continuous_subtype_val
    refine ⟨W, hW_open, hbW, ⟨secFun, hsec_cont⟩, fun w => ?_, ?_⟩
    · obtain ⟨p, hp⟩ := Quot.exists_rep w.1
      have hw : w = ⟨Quot.mk _ p, by rw [hp]; exact w.2⟩ := Subtype.ext hp.symm
      rw [hw]
      change Quot.mk _ (secFun ⟨Quot.mk _ p, _⟩) = Quot.mk _ p
      rw [hsec_mk p _]
      dsimp only [secUp]
      split_ifs
      · rfl
      · exact (Quot.sound (r := fun a b : S2 => b = antipodalS2 a) rfl).symm
    · have hrange : Set.range (⟨secFun, hsec_cont⟩ : C(↥W, S2)) = { p : S2 | 0 < p.1 i } := by
        ext p
        simp only [Set.mem_range, ContinuousMap.coe_mk, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨w, rfl⟩
          obtain ⟨q, hq⟩ := Quot.exists_rep w.1
          have hqW : Quot.mk (fun a b : S2 => b = antipodalS2 a) q ∈ W := by rw [hq]; exact w.2
          have hw : w = ⟨Quot.mk _ q, hqW⟩ := Subtype.ext hq.symm
          rw [hw, hsec_mk q hqW]
          dsimp only [secUp]
          split_ifs with hpos
          · exact hpos
          · change 0 < -q.1 i
            have hne : q.1 i ≠ 0 := hqW q rfl
            linarith [lt_of_le_of_ne (not_lt.mp hpos) hne]
        · intro hpos
          have hpW : Quot.mk (fun a b : S2 => b = antipodalS2 a) p ∈ W := by
            change p ∈ (Quot.mk (fun a b : S2 => b = antipodalS2 a)) ⁻¹' W
            rw [hpreW]; exact ne_of_gt hpos
          refine ⟨⟨Quot.mk _ p, hpW⟩, ?_⟩
          rw [hsec_mk p hpW]; dsimp [secUp]; rw [if_pos hpos]
      rw [hrange]
      exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

lemma isZero_singHom_RP2 (k : ℕ) (hk : k ≠ 0) : IsZero (singHom RP2 k) := by
  by_cases h1 : k = 1
  · subst h1; exact twoSheetedCover_RP2.isZero_of_isZero isZero_singHom_S2_one
  · by_cases h2 : k = 2
    · subst h2; exact twoSheetedCover_RP2.isZero_of_inv_eq_neg singHomMap_antipodalS2_two
    · exact twoSheetedCover_RP2.isZero_of_isZero (isZero_singHom_S2_ge_three (by omega))

/-! ### Section 5: Contractibility of `Eℂˣ` and `H₁(Eℂˣ / μ₂; ℂ) = 0` -/

noncomputable def shiftFun (z : lp (fun _ : ℕ => ℂ) 2) : ℕ → ℂ
  | 0 => 0
  | n + 1 => z n

lemma memℓp_shiftFun (z : lp (fun _ : ℕ => ℂ) 2) : Memℓp (shiftFun z) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hz : Summable (fun n : ℕ => ‖z n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp z)
  exact (summable_nat_add_iff (f := fun n : ℕ => ‖shiftFun z n‖ ^ (2 : ENNReal).toReal) 1).mp hz

noncomputable def shiftLp (z : lp (fun _ : ℕ => ℂ) 2) : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨shiftFun z, memℓp_shiftFun z⟩

lemma shiftLp_apply_zero (z : lp (fun _ : ℕ => ℂ) 2) : shiftLp z 0 = 0 := rfl
lemma shiftLp_apply_succ (z : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) : shiftLp z (n + 1) = z n := rfl

lemma shiftLp_sub (z w : lp (fun _ : ℕ => ℂ) 2) : shiftLp (z - w) = shiftLp z - shiftLp w := by
  ext n
  change shiftLp (z - w) n = shiftLp z n - shiftLp w n
  cases n
  · simp [shiftLp_apply_zero]
  · simp [shiftLp_apply_succ]

lemma norm_shiftLp (z : lp (fun _ : ℕ => ℂ) 2) : ‖shiftLp z‖ = ‖z‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  congr 1
  have hs : Summable (fun n : ℕ => ‖shiftLp z n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp (shiftLp z))
  rw [hs.tsum_eq_zero_add]
  simp [shiftLp_apply_zero, shiftLp_apply_succ]

lemma continuous_shiftLp : Continuous shiftLp := by
  have hiso : Isometry shiftLp := Isometry.of_dist_eq fun z w => by
    rw [dist_eq_norm, dist_eq_norm, ← shiftLp_sub, norm_shiftLp]
  exact hiso.continuous

lemma shiftLp_ne_zero {z : lp (fun _ : ℕ => ℂ) 2} (hz : z ≠ 0) : shiftLp z ≠ 0 := by
  intro h
  have := norm_shiftLp z
  rw [h, norm_zero] at this
  exact hz (norm_eq_zero.mp this.symm)

lemma contractible_ECStar :
    Nonempty (ContinuousMap.Homotopy (ContinuousMap.id ECStar)
      (ContinuousMap.const ECStar e0ECStar)) := by
  let shiftEC : C(ECStar, ECStar) :=
    ⟨fun z => ⟨shiftLp z.1, shiftLp_ne_zero z.2⟩,
     (continuous_shiftLp.comp continuous_subtype_val).subtype_mk (fun z => shiftLp_ne_zero z.2)⟩
  have hH1_ne : ∀ (t : unitInterval) (z : ECStar),
      ((1 - (t : ℝ) : ℝ) : ℂ) • z.1 + ((t : ℝ) : ℂ) • shiftLp z.1 ≠ 0 := by
    intro t z h0
    by_cases ht0 : (t : ℝ) = 0
    · rw [ht0] at h0; simp at h0; exact z.2 h0
    · by_cases ht1 : (t : ℝ) = 1
      · rw [ht1] at h0; simp at h0; exact shiftLp_ne_zero z.2 h0
      · have h1t : ((1 - (t : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith [lt_of_le_of_ne t.2.2 ht1])
        have hex : ∃ n : ℕ, z.1 n ≠ 0 := by
          by_contra hall; push Not at hall
          apply z.2; ext n; exact hall n
        classical
        let n₀ := Nat.find hex
        have hn₀ : z.1 n₀ ≠ 0 := Nat.find_spec hex
        have hev : (((1 - (t : ℝ) : ℝ) : ℂ) • z.1 + ((t : ℝ) : ℂ) • shiftLp z.1) n₀ = 0 := by
          rw [h0]; rfl
        cases hn : n₀ with
        | zero =>
          rw [hn] at hev hn₀
          simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            shiftLp_apply_zero, mul_zero, add_zero] at hev
          exact (mul_ne_zero h1t hn₀) hev
        | succ m =>
          have hm : z.1 m = 0 := by
            by_contra hne
            exact Nat.find_min hex (show m < n₀ by omega) hne
          rw [hn] at hev hn₀
          simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            shiftLp_apply_succ, hm, mul_zero, add_zero] at hev
          exact (mul_ne_zero h1t hn₀) hev
  let H1 : ContinuousMap.Homotopy (ContinuousMap.id ECStar) shiftEC :=
    { toFun := fun q =>
        ⟨((1 - (q.1 : ℝ) : ℝ) : ℂ) • q.2.1 + ((q.1 : ℝ) : ℂ) • shiftLp q.2.1,
         hH1_ne q.1 q.2⟩
      continuous_toFun :=
        (((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).smul
          (continuous_subtype_val.comp continuous_snd)).add
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_shiftLp.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk
          (fun q => hH1_ne q.1 q.2)
      map_zero_left := fun z => by apply Subtype.ext; simp
      map_one_left := fun z => by
        apply Subtype.ext
        change ((1 - (1 : ℝ) : ℝ) : ℂ) • z.1 + ((1 : ℝ) : ℂ) • shiftLp z.1 = shiftLp z.1
        simp }
  have hH2_ne : ∀ (t : unitInterval) (z : ECStar),
      ((1 - (t : ℝ) : ℝ) : ℂ) • shiftLp z.1 + ((t : ℝ) : ℂ) • e0ECStar.1 ≠ 0 := by
    intro t z h0
    by_cases ht0 : (t : ℝ) = 0
    · rw [ht0] at h0; simp at h0; exact shiftLp_ne_zero z.2 h0
    · have hev : (((1 - (t : ℝ) : ℝ) : ℂ) • shiftLp z.1 + ((t : ℝ) : ℂ) • e0ECStar.1) 0 = 0 := by
        rw [h0]; rfl
      have he0 : e0ECStar.1 0 = 1 := lp.single_apply_self (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ)
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        shiftLp_apply_zero, he0, mul_zero, zero_add, mul_one, Complex.ofReal_eq_zero] at hev
      exact ht0 hev
  let H2 : ContinuousMap.Homotopy shiftEC (ContinuousMap.const ECStar e0ECStar) :=
    { toFun := fun q =>
        ⟨((1 - (q.1 : ℝ) : ℝ) : ℂ) • shiftLp q.2.1 + ((q.1 : ℝ) : ℂ) • e0ECStar.1,
         hH2_ne q.1 q.2⟩
      continuous_toFun :=
        (((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).smul
          (continuous_shiftLp.comp (continuous_subtype_val.comp continuous_snd))).add
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
            continuous_const)).subtype_mk (fun q => hH2_ne q.1 q.2)
      map_zero_left := fun z => by
        apply Subtype.ext
        change ((1 - (0 : ℝ) : ℝ) : ℂ) • shiftLp z.1 + ((0 : ℝ) : ℂ) • e0ECStar.1 = shiftLp z.1
        simp
      map_one_left := fun z => by apply Subtype.ext; simp }
  exact ⟨H1.trans H2⟩

lemma isZero_singHom_ECStar {k : ℕ} (hk : k ≠ 0) : IsZero (singHom ECStar k) := by
  obtain ⟨H⟩ := contractible_ECStar
  exact isZero_singHom_of_contractible e0ECStar H hk

abbrev ECStarMod2 : Type := Quot (fun z w : ECStar => w = smulECStar (-1) z)

lemma continuous_lp_eval (i : ℕ) : Continuous (fun z : lp (fun _ : ℕ => ℂ) 2 => z i) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε, hε, fun w hw => ?_⟩
  rw [dist_eq_norm] at hw ⊢
  calc ‖w i - z i‖ = ‖(w - z) i‖ := rfl
    _ ≤ ‖w - z‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (w - z) i
    _ < ε := hw

noncomputable def negECStar : C(ECStar, ECStar) :=
  ⟨smulECStar (-1), by
    have hc : Continuous (fun z : ECStar => ((-1 : ℂˣ) : ℂ) • z.1) :=
      (continuous_const (y := ((-1 : ℂˣ) : ℂ))).smul continuous_subtype_val
    exact hc.subtype_mk (fun z => (smulECStar (-1) z).2)⟩

noncomputable def twoSheetedCover_ECStarMod2 : TwoSheetedCover ECStar ECStarMod2 where
  proj := ⟨Quot.mk _, continuous_quot_mk⟩
  inv := negECStar
  inv_inv z := by apply Subtype.ext; change ((-1 : ℂˣ) : ℂ) • (((-1 : ℂˣ) : ℂ) • z.1) = z.1; simp
  inv_ne z h := by
    have h1 : -z.1 = z.1 := by
      have h' : (smulECStar (-1) z).1 = z.1 := congrArg Subtype.val h
      simpa [smulECStar] using h'
    have h2 : (2 : ℂ) • z.1 = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr h1
    exact z.2 ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  proj_inv z := (Quot.sound (r := fun a c : ECStar => c = smulECStar (-1) a) rfl).symm
  proj_surj b := Quot.exists_rep b
  fiber_eq z w h := (quot_eq_iff_of_involution (smulECStar (-1))
    (fun r => by apply Subtype.ext; change ((-1 : ℂˣ) : ℂ) • (((-1 : ℂˣ) : ℂ) • r.1) = r.1; simp)
    z w).mp h
  local_triv b := by
    obtain ⟨z₀, rfl⟩ := Quot.exists_rep b
    have hex : ∃ i : ℕ, z₀.1 i ≠ 0 := by
      by_contra hall; push Not at hall
      apply z₀.2; ext i; exact hall i
    obtain ⟨i, hi⟩ := hex
    let φ : ECStar → ℝ := fun z => (z.1 i / z₀.1 i).re
    have hφ_cont : Continuous φ :=
      Complex.continuous_re.comp (((continuous_lp_eval i).comp continuous_subtype_val).div_const _)
    have hφ_neg : ∀ z : ECStar, φ (smulECStar (-1) z) = -φ z := by
      intro z
      dsimp only [φ, smulECStar]
      change ((((-1 : ℂˣ) : ℂ) • z.1) i / z₀.1 i).re = -(z.1 i / z₀.1 i).re
      simp [neg_div]
    have hφ_z0 : φ z₀ = 1 := by simp [φ, div_self hi]
    let W : Set ECStarMod2 := { q | ∀ z : ECStar, Quot.mk _ z = q → φ z ≠ 0 }
    have hpreW : (Quot.mk (fun a c : ECStar => c = smulECStar (-1) a)) ⁻¹' W =
      { z : ECStar | φ z ≠ 0 } := by
      ext z
      simp only [Set.mem_preimage, W, Set.mem_ofPred_eq]
      constructor
      · intro h; exact h z rfl
      · intro hz w hwz
        rcases (quot_eq_iff_of_involution (smulECStar (-1))
          (fun r => by
            apply Subtype.ext
            change ((-1 : ℂˣ) : ℂ) • (((-1 : ℂˣ) : ℂ) • r.1) = r.1
            simp)
          w z).mp hwz with rfl | rfl
        · exact hz
        · rw [hφ_neg]; exact neg_ne_zero.mpr hz
    have hW_open : IsOpen W := by
      rw [isOpen_coinduced, hpreW]
      exact isOpen_ne.preimage hφ_cont
    have hbW : Quot.mk _ z₀ ∈ W := by
      change z₀ ∈ (Quot.mk (fun a c : ECStar => c = smulECStar (-1) a)) ⁻¹' W
      rw [hpreW]
      change φ z₀ ≠ 0
      rw [hφ_z0]; norm_num
    let secUp : ECStar → ECStar := fun z => if 0 < φ z then z else smulECStar (-1) z
    have hsecUp_inv : ∀ z, φ z ≠ 0 → secUp (smulECStar (-1) z) = secUp z := by
      intro z hz
      dsimp only [secUp]
      have hinv2 : smulECStar (-1) (smulECStar (-1) z) = z := by
        apply Subtype.ext; change ((-1 : ℂˣ) : ℂ) • (((-1 : ℂˣ) : ℂ) • z.1) = z.1; simp
      rw [hφ_neg, hinv2]
      by_cases hpos : 0 < φ z
      · rw [if_pos hpos, if_neg (by linarith)]
      · have hneg : φ z < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz
        rw [if_neg hpos, if_pos (by linarith)]
    let secFun : ↥W → ECStar := fun w => secUp (Quot.exists_rep w.1).choose
    have hsec_mk : ∀ (z : ECStar) (hz : Quot.mk _ z ∈ W), secFun ⟨Quot.mk _ z, hz⟩ = secUp z := by
      intro z hz
      dsimp only [secFun]
      set u := (Quot.exists_rep (Quot.mk (fun a c : ECStar => c = smulECStar (-1) a) z)).choose
      have huz : Quot.mk (fun a c : ECStar => c = smulECStar (-1) a) u = Quot.mk _ z :=
        (Quot.exists_rep _).choose_spec
      rcases (quot_eq_iff_of_involution (smulECStar (-1))
        (fun r => by
          apply Subtype.ext
          change ((-1 : ℂˣ) : ℂ) • (((-1 : ℂˣ) : ℂ) • r.1) = r.1
          simp)
        u z).mp huz with h | h
      · rw [h]
      · rw [h]; exact hsecUp_inv z (hz z rfl)
    have hsec_cont : Continuous secFun := by
      rw [continuous_def]
      intro O hO
      have hsub_open : IsOpen (Subtype.val '' (secFun ⁻¹' O)) := by
        rw [isOpen_coinduced]
        have heq : (Quot.mk (fun a c : ECStar => c =
          smulECStar (-1) a)) ⁻¹' (Subtype.val '' (secFun ⁻¹' O)) =
            ({ z : ECStar | 0 < φ z } ∩ O) ∪ ({ z : ECStar | φ z < 0 } ∩ negECStar ⁻¹' O) := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Set.mem_union,
            Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, hzW, hmem, heq_mk⟩
            have hW_z : Quot.mk (fun a c : ECStar => c = smulECStar (-1) a) z ∈ W := by
              rw [← heq_mk]; exact hzW
            have hsz : secUp z ∈ O := by
              rw [← hsec_mk z hW_z]
              convert hmem using 2
              exact Subtype.ext heq_mk.symm
            have hne : φ z ≠ 0 := hW_z z rfl
            by_cases hpos : 0 < φ z
            · left; refine ⟨hpos, ?_⟩; dsimp [secUp] at hsz; rwa [if_pos hpos] at hsz
            · right; refine ⟨lt_of_le_of_ne (not_lt.mp hpos) hne, ?_⟩
              dsimp [secUp] at hsz; rwa [if_neg hpos] at hsz
          · rintro (⟨hpos, hzO⟩ | ⟨hneg, hzO⟩)
            · have hzW : Quot.mk (fun a c : ECStar => c = smulECStar (-1) a) z ∈ W := by
                change z ∈ (Quot.mk (fun a c : ECStar => c = smulECStar (-1) a)) ⁻¹' W
                rw [hpreW]; exact ne_of_gt hpos
              refine ⟨_, hzW, ?_, rfl⟩
              rw [hsec_mk z hzW]; dsimp [secUp]; rwa [if_pos hpos]
            · have hzW : Quot.mk (fun a c : ECStar => c = smulECStar (-1) a) z ∈ W := by
                change z ∈ (Quot.mk (fun a c : ECStar => c = smulECStar (-1) a)) ⁻¹' W
                rw [hpreW]; exact ne_of_lt hneg
              refine ⟨_, hzW, ?_, rfl⟩
              rw [hsec_mk z hzW]; dsimp [secUp]; rwa [if_neg (not_lt.mpr (le_of_lt hneg))]
        rw [heq]
        exact ((isOpen_lt continuous_const hφ_cont).inter hO).union
          ((isOpen_lt hφ_cont continuous_const).inter (hO.preimage negECStar.continuous))
      have heq_pre : secFun ⁻¹' O = Subtype.val ⁻¹' (Subtype.val '' (secFun ⁻¹' O)) :=
        (Set.preimage_image_eq _ Subtype.val_injective).symm
      rw [heq_pre]
      exact hsub_open.preimage continuous_subtype_val
    refine ⟨W, hW_open, hbW, ⟨secFun, hsec_cont⟩, fun w => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := Quot.exists_rep w.1
      have hw : w = ⟨Quot.mk _ z, by rw [hz]; exact w.2⟩ := Subtype.ext hz.symm
      rw [hw]
      change Quot.mk _ (secFun ⟨Quot.mk _ z, _⟩) = Quot.mk _ z
      rw [hsec_mk z _]
      dsimp only [secUp]
      split_ifs
      · rfl
      · exact (Quot.sound (r := fun a c : ECStar => c = smulECStar (-1) a) rfl).symm
    · have hrange : Set.range (⟨secFun, hsec_cont⟩ : C(↥W, ECStar)) = { z : ECStar | 0 < φ z } := by
        ext z
        simp only [Set.mem_range, ContinuousMap.coe_mk, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨w, rfl⟩
          obtain ⟨u, hu⟩ := Quot.exists_rep w.1
          have huW : Quot.mk (fun a c : ECStar => c = smulECStar (-1) a) u ∈ W := by
            rw [hu]; exact w.2
          have hw : w = ⟨Quot.mk _ u, huW⟩ := Subtype.ext hu.symm
          rw [hw, hsec_mk u huW]
          dsimp only [secUp]
          split_ifs with hpos
          · exact hpos
          · rw [hφ_neg]; linarith [lt_of_le_of_ne (not_lt.mp hpos) (huW u rfl)]
        · intro hpos
          have hzW : Quot.mk (fun a c : ECStar => c = smulECStar (-1) a) z ∈ W := by
            change z ∈ (Quot.mk (fun a c : ECStar => c = smulECStar (-1) a)) ⁻¹' W
            rw [hpreW]; exact ne_of_gt hpos
          refine ⟨⟨Quot.mk _ z, hzW⟩, ?_⟩
          rw [hsec_mk z hzW]; dsimp [secUp]; rw [if_pos hpos]
      rw [hrange]
      exact isOpen_lt continuous_const hφ_cont

lemma isZero_singHom_ECStarMod2_one : IsZero (singHom ECStarMod2 1) :=
  twoSheetedCover_ECStarMod2.isZero_of_isZero (isZero_singHom_ECStar (by omega))

/-! ### Section 6: Counterexample `X_ce = Q / μ₂`, smoothness, formality, and non-formality of
    `X_ce^{μ₂}` -/

abbrev R2 : Type := MvPolynomial (Fin 2) ℂ
noncomputable abbrev U2poly : R2 := MvPolynomial.X 0
noncomputable abbrev W2poly : R2 := MvPolynomial.X 1
abbrev L2 : Type := Localization.Away U2poly

instance : IsDomain L2 := by
  have hU_nzd : U2poly ∈ nonZeroDivisors R2 :=
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)
  have hle : Submonoid.powers U2poly ≤ nonZeroDivisors R2 :=
    Submonoid.powers_le.mpr hU_nzd
  exact IsLocalization.isDomain_of_le_nonZeroDivisors L2 hle

noncomputable def uL : L2 := algebraMap R2 L2 U2poly
noncomputable def wL : L2 := algebraMap R2 L2 W2poly
noncomputable def invUL : L2 := Localization.mk 1 ⟨U2poly, Submonoid.mem_powers U2poly⟩

lemma uL_mul_invUL : uL * invUL = 1 := by
  change Localization.mk U2poly 1 * Localization.mk 1 ⟨U2poly, Submonoid.mem_powers U2poly⟩ = 1
  rw [Localization.mk_mul, mul_one, one_mul]
  exact Localization.mk_self ⟨U2poly, Submonoid.mem_powers U2poly⟩

noncomputable def psiL : MvPolynomial (Fin 5) ℂ →+* L2 :=
  MvPolynomial.eval₂Hom ((algebraMap R2 L2).comp MvPolynomial.C)
    ![uL ^ 2, (wL ^ 2 + 1) ^ 2 * invUL ^ 2, wL ^ 2, uL * wL, wL * (wL ^ 2 + 1) * invUL]

noncomputable def I_ce : Ideal (MvPolynomial (Fin 5) ℂ) := RingHom.ker psiL

lemma isPrime_I_ce : I_ce.IsPrime := RingHom.ker_isPrime psiL

noncomputable def actPoly_ce : Fin 5 → MvPolynomial (Bool ⊕ Fin 5) ℂ
  | ⟨0, _⟩ => MvPolynomial.X (Sum.inl true) ^ 2 * MvPolynomial.X (Sum.inr 0)
  | ⟨1, _⟩ => MvPolynomial.X (Sum.inl false) ^ 2 * MvPolynomial.X (Sum.inr 1)
  | ⟨2, _⟩ => MvPolynomial.X (Sum.inr 2)
  | ⟨3, _⟩ => MvPolynomial.X (Sum.inl true) * MvPolynomial.X (Sum.inr 3)
  | ⟨4, _⟩ => MvPolynomial.X (Sum.inl false) * MvPolynomial.X (Sum.inr 4)

lemma evalAct_ce_apply (t : ℂˣ) (x : Fin 5 → ℂ) :
    evalAct actPoly_ce t x =
      ![(t : ℂ) ^ 2 * x 0, ((t⁻¹ : ℂˣ) : ℂ) ^ 2 * x 1, x 2,
        (t : ℂ) * x 3, ((t⁻¹ : ℂˣ) : ℂ) * x 4] := by
  funext i
  fin_cases i <;> simp [evalAct, actPoly_ce]

noncomputable def scalePoly (t : ℂˣ) : MvPolynomial (Fin 5) ℂ →+* MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C ((t : ℂ) ^ 2) * MvPolynomial.X 0,
      MvPolynomial.C (((t⁻¹ : ℂˣ) : ℂ) ^ 2) * MvPolynomial.X 1,
      MvPolynomial.X 2,
      MvPolynomial.C (t : ℂ) * MvPolynomial.X 3,
      MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ) * MvPolynomial.X 4]

lemma eval_evalAct_ce (t : ℂˣ) (x : Fin 5 → ℂ) (f : MvPolynomial (Fin 5) ℂ) :
    MvPolynomial.eval (evalAct actPoly_ce t x) f = MvPolynomial.eval x (scalePoly t f) := by
  have heq : (MvPolynomial.eval (evalAct actPoly_ce t x) : MvPolynomial (Fin 5) ℂ →+* ℂ) =
      (MvPolynomial.eval x).comp (scalePoly t) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [scalePoly]
    · intro i; rw [evalAct_ce_apply]; fin_cases i <;> simp [scalePoly]
  exact RingHom.congr_fun heq f

lemma scalePoly_mem_I_ce (t : ℂˣ) {f : MvPolynomial (Fin 5) ℂ} (hf : f ∈ I_ce) :
    scalePoly t f ∈ I_ce := by
  let autR : R2 →+* R2 :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.C (t : ℂ) * U2poly, W2poly]
  let fL : R2 →+* L2 := (algebraMap R2 L2).comp autR
  have hunit : IsUnit (fL U2poly) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨(algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ)) * invUL, ?_⟩
    have hfU : fL U2poly = (algebraMap R2 L2) (MvPolynomial.C (t : ℂ)) * uL := by
      simp [fL, autR, uL, U2poly]
    rw [hfU]
    have ht : (algebraMap R2 L2) (MvPolynomial.C (t : ℂ)) *
        (algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ)) = 1 := by
      rw [← map_mul, ← map_mul]
      have : (t : ℂ) * ((t⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv t
      rw [this, map_one, map_one]
    calc ((algebraMap R2 L2) (MvPolynomial.C (t : ℂ)) * uL) *
            ((algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ)) * invUL)
        = ((algebraMap R2 L2) (MvPolynomial.C (t : ℂ)) *
            (algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ))) * (uL * invUL) := by ring
      _ = 1 * 1 := by rw [ht, uL_mul_invUL]
      _ = 1 := one_mul 1
  let autL : L2 →+* L2 := IsLocalization.Away.lift U2poly hunit
  have hautU : autL uL = (algebraMap R2 L2) (MvPolynomial.C (t : ℂ)) * uL := by
    change IsLocalization.Away.lift U2poly hunit (algebraMap R2 L2 U2poly) = _
    rw [IsLocalization.Away.lift_eq]
    simp [fL, autR, uL, U2poly]
  have hautW : autL wL = wL := by
    change IsLocalization.Away.lift U2poly hunit (algebraMap R2 L2 W2poly) = _
    rw [IsLocalization.Away.lift_eq]
    simp [fL, autR, wL, W2poly]
  have hautInvU : autL invUL = (algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ)) * invUL := by
    have hmul : autL uL * autL invUL = 1 := by rw [← map_mul, uL_mul_invUL, map_one]
    rw [hautU] at hmul
    have ht : (algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ)) *
        (algebraMap R2 L2) (MvPolynomial.C (t : ℂ)) = 1 := by
      rw [← map_mul, ← map_mul]
      have : ((t⁻¹ : ℂˣ) : ℂ) * (t : ℂ) = 1 := Units.inv_mul t
      rw [this, map_one, map_one]
    calc autL invUL
        = (((algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ)) *
            (algebraMap R2 L2) (MvPolynomial.C (t : ℂ))) * (invUL * uL)) * autL invUL := by
          rw [ht, mul_comm invUL uL, uL_mul_invUL, mul_one, one_mul]
      _ = ((algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ)) * invUL) *
            (((algebraMap R2 L2) (MvPolynomial.C (t : ℂ)) * uL) * autL invUL) := by ring
      _ = (algebraMap R2 L2) (MvPolynomial.C ((t⁻¹ : ℂˣ) : ℂ)) * invUL := by rw [hmul, mul_one]
  have hcomm : psiL.comp (scalePoly t) = autL.comp psiL := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, scalePoly, psiL, MvPolynomial.eval₂Hom_C]
      change (algebraMap R2 L2) (MvPolynomial.C c) = autL ((algebraMap R2 L2) (MvPolynomial.C c))
      rw [IsLocalization.Away.lift_eq]
      simp [fL, autR]
    · intro i
      fin_cases i
      · simp [psiL, scalePoly, hautU, map_pow]; ring
      · simp [psiL, scalePoly, hautW, hautInvU]
        have hpow : (algebraMap R2 L2) (MvPolynomial.C (((t : ℂ) ^ 2)⁻¹)) =
            ((algebraMap R2 L2) (MvPolynomial.C ((t : ℂ)⁻¹))) ^ 2 := by
          rw [← inv_pow, map_pow, map_pow]
        rw [hpow]; ring
      · simp [psiL, scalePoly, hautW]
      · simp [psiL, scalePoly, hautU, hautW]; ring
      · simp [psiL, scalePoly, hautW, hautInvU]; ring
  change psiL (scalePoly t f) = 0
  have := RingHom.congr_fun hcomm f
  simp only [RingHom.comp_apply] at this
  rw [this, show psiL f = 0 from hf, map_zero]

noncomputable abbrev X_ce : AffineCStarVariety where
  n := 5
  I := I_ce
  actPoly := actPoly_ce
  act_mem t x hx f hf := by
    rw [eval_evalAct_ce]
    exact hx (scalePoly t f) (scalePoly_mem_I_ce t hf)
  act_one x _ := by
    rw [evalAct_ce_apply]
    funext i; fin_cases i <;> simp
  act_mul s t x _ := by
    rw [evalAct_ce_apply, evalAct_ce_apply, evalAct_ce_apply]
    funext i; fin_cases i <;> simp [mul_pow, mul_assoc, mul_comm]

/-! Quadric `Q = {(u, v, w) ∈ ℂ³ | u v - w² = 1}` and `X_ce.locus = im(π_Q)` -/

abbrev Q : Type := { q : ℂ × ℂ × ℂ // q.1 * q.2.1 - q.2.2 ^ 2 = 1 }

noncomputable def negQ : C(Q, Q) :=
  ⟨fun q => ⟨(-q.1.1, -q.1.2.1, -q.1.2.2), by have := q.2; linear_combination this⟩,
   (((continuous_fst.comp continuous_subtype_val).neg).prodMk
     (((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).neg).prodMk
       ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).neg))).subtype_mk
     (fun q => by have := q.2; dsimp; linear_combination this)⟩

noncomputable def piQFun (q : ℂ × ℂ × ℂ) : Fin 5 → ℂ :=
  ![q.1 ^ 2, q.2.1 ^ 2, q.2.2 ^ 2, q.1 * q.2.2, q.2.1 * q.2.2]

lemma piQFun_continuous : Continuous piQFun :=
  continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst.pow 2
    · exact (continuous_fst.comp continuous_snd).pow 2
    · exact (continuous_snd.comp continuous_snd).pow 2
    · exact continuous_fst.mul (continuous_snd.comp continuous_snd)
    · exact (continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)

lemma piQFun_mem_locus_of_u_ne (q : Q) (hu : q.1.1 ≠ 0) : piQFun q.1 ∈ X_ce.locus := by
  intro f hf
  let u := q.1.1; let v := q.1.2.1; let w := q.1.2.2
  have hv : v = (w ^ 2 + 1) * u⁻¹ := by
    have hq : u * v - w ^ 2 = 1 := q.2
    have hmul : u * v = w ^ 2 + 1 := by linear_combination hq
    rw [← hmul, mul_comm u v, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  let evR : R2 →+* ℂ := MvPolynomial.eval ![u, w]
  have hunit : IsUnit (evR U2poly) := by
    rw [isUnit_iff_ne_zero]; simpa [evR, U2poly] using hu
  let evL : L2 →+* ℂ := IsLocalization.Away.lift U2poly hunit
  have hevU : evL uL = u := by
    change IsLocalization.Away.lift U2poly hunit (algebraMap R2 L2 U2poly) = u
    rw [IsLocalization.Away.lift_eq]; simp [evR, U2poly]
  have hevW : evL wL = w := by
    change IsLocalization.Away.lift U2poly hunit (algebraMap R2 L2 W2poly) = w
    rw [IsLocalization.Away.lift_eq]; simp [evR, W2poly]
  have hevInvU : evL invUL = u⁻¹ := by
    have hmul : evL uL * evL invUL = 1 := by rw [← map_mul, uL_mul_invUL, map_one]
    rw [hevU] at hmul
    calc evL invUL = u⁻¹ * (u * evL invUL) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      _ = u⁻¹ := by rw [hmul, mul_one]
  have heq : (MvPolynomial.eval (piQFun q.1) : MvPolynomial (Fin 5) ℂ →+* ℂ) = evL.comp psiL := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, psiL, MvPolynomial.eval_C, MvPolynomial.eval₂Hom_C]
      change c = IsLocalization.Away.lift U2poly hunit (algebraMap R2 L2 (MvPolynomial.C c))
      rw [IsLocalization.Away.lift_eq]; simp [evR]
    · intro i
      fin_cases i
      · simp [piQFun, psiL, hevU, u]
      · simp only [piQFun, psiL, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        dsimp
        rw [map_mul, map_pow, map_pow, map_add, map_pow, map_one, hevW, hevInvU]
        change v ^ 2 = (w ^ 2 + 1) ^ 2 * u⁻¹ ^ 2
        rw [hv, mul_pow]
      · simp [piQFun, psiL, hevW, w]
      · simp [piQFun, psiL, hevU, hevW, u, w]
      · simp only [piQFun, psiL, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        dsimp
        rw [map_mul, map_mul, map_add, map_pow, map_one, hevW, hevInvU]
        change v * w = w * (w ^ 2 + 1) * u⁻¹
        rw [hv]; ring
  rw [RingHom.congr_fun heq f, RingHom.comp_apply, show psiL f = 0 from hf, map_zero]

lemma piQFun_mem_locus (q : Q) : piQFun q.1 ∈ X_ce.locus := by
  by_cases hu : q.1.1 ≠ 0
  · exact piQFun_mem_locus_of_u_ne q hu
  · push Not at hu
    let v := q.1.2.1; let w := q.1.2.2
    have hw2 : w ^ 2 = -1 := by
      have := q.2; dsimp [v, w] at *; rw [hu, zero_mul] at this; linear_combination -this
    have hw : w ≠ 0 := by intro h; rw [h] at hw2; norm_num at hw2
    intro f hf
    let curve : ℂ → ℂ × ℂ × ℂ := fun t =>
      (t, v + t * v ^ 2 / (4 * w ^ 2), w + t * v / (2 * w))
    have hcurve_Q : ∀ t : ℂ, (curve t).1 * (curve t).2.1 - (curve t).2.2 ^ 2 = 1 := by
      intro t
      dsimp only [curve]
      have h2w : (2 * w) ≠ 0 := mul_ne_zero (by norm_num) hw
      have h4w2 : (4 * w ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hw)
      have hcalc : t * (v + t * v ^ 2 / (4 * w ^ 2)) - (w + t * v / (2 * w)) ^ 2 = -(w ^ 2) := by
        field_simp [h2w, h4w2]; ring
      rw [hcalc, hw2]; norm_num
    have hcurve_cont : Continuous curve :=
      continuous_id.prodMk
        (((continuous_const (y := v)).add
          ((continuous_id.mul (continuous_const (y := v ^ 2))).div_const (4 * w ^ 2))).prodMk
          ((continuous_const (y := w)).add
            ((continuous_id.mul (continuous_const (y := v))).div_const (2 * w))))
    let g : ℂ → ℂ := fun t => MvPolynomial.eval (piQFun (curve t)) f
    have hg_cont : Continuous g :=
      (MvPolynomial.continuous_eval f).comp (piQFun_continuous.comp hcurve_cont)
    have hg_ne : ∀ n : ℕ, g ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) = 0 := by
      intro n
      have ht : ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) ≠ 0 :=
        one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      exact piQFun_mem_locus_of_u_ne ⟨curve _, hcurve_Q _⟩ ht f hf
    have htend0 : Filter.Tendsto (fun n : ℕ => ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)))
        Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hc : Filter.Tendsto (fun n : ℕ => (((1 : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
          Filter.atTop (nhds (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa using hc
    have hg_tend : Filter.Tendsto (fun n : ℕ => g ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)))
        Filter.atTop (nhds (g 0)) := (hg_cont.tendsto 0).comp htend0
    have hg_zero : Filter.Tendsto (fun n : ℕ => g ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)))
        Filter.atTop (nhds 0) := by
      simp_rw [hg_ne]; exact tendsto_const_nhds
    have hg0 : g 0 = 0 := tendsto_nhds_unique hg_tend hg_zero
    have hcurve0 : curve 0 = q.1 := by
      dsimp only [curve, v, w]
      ext
      · exact hu.symm
      · simp
      · simp
    simpa [g, hcurve0] using hg0

/-! Six explicit quadratics in `I_ce` -/

noncomputable def f1_ce : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 2 + 1) ^ 2
noncomputable def f2_ce : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 3 ^ 2
noncomputable def f3_ce : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 4 ^ 2
noncomputable def f4_ce : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 3 * (MvPolynomial.X 2 + 1)
noncomputable def f5_ce : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 4 * (MvPolynomial.X 2 + 1)
noncomputable def f6_ce : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 3 * MvPolynomial.X 4 - MvPolynomial.X 2 * (MvPolynomial.X 2 + 1)

lemma f1_mem_I_ce : f1_ce ∈ I_ce := by
  change psiL f1_ce = 0
  simp only [f1_ce, psiL, map_sub, map_mul, map_pow, map_add, map_one, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (wL ^ 2 + 1) ^ 2 * (uL * invUL + 1) * uL_mul_invUL

lemma f2_mem_I_ce : f2_ce ∈ I_ce := by
  change psiL f2_ce = 0
  simp only [f2_ce, psiL, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val]
  ring

lemma f3_mem_I_ce : f3_ce ∈ I_ce := by
  change psiL f3_ce = 0
  simp only [f3_ce, psiL, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma f4_mem_I_ce : f4_ce ∈ I_ce := by
  change psiL f4_ce = 0
  simp only [f4_ce, psiL, map_sub, map_mul, map_add, map_one, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val]
  linear_combination uL * wL * (wL ^ 2 + 1) * uL_mul_invUL

lemma f5_mem_I_ce : f5_ce ∈ I_ce := by
  change psiL f5_ce = 0
  simp only [f5_ce, psiL, map_sub, map_mul, map_add, map_one, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination invUL * wL * (wL ^ 2 + 1) ^ 2 * uL_mul_invUL

lemma f6_mem_I_ce : f6_ce ∈ I_ce := by
  change psiL f6_ce = 0
  simp only [f6_ce, psiL, map_sub, map_mul, map_add, map_one, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val]
  linear_combination wL ^ 2 * (wL ^ 2 + 1) * uL_mul_invUL

lemma mem_X_ce_locus_iff (x : Fin 5 → ℂ) :
    x ∈ X_ce.locus ↔ ∃ q : Q, piQFun q.1 = x := by
  constructor
  · intro hx
    have h1 : x 0 * x 1 - (x 2 + 1) ^ 2 = 0 := by simpa [f1_ce] using hx f1_ce f1_mem_I_ce
    have h2 : x 0 * x 2 - x 3 ^ 2 = 0 := by simpa [f2_ce] using hx f2_ce f2_mem_I_ce
    have h3 : x 1 * x 2 - x 4 ^ 2 = 0 := by simpa [f3_ce] using hx f3_ce f3_mem_I_ce
    have h4 : x 0 * x 4 - x 3 * (x 2 + 1) = 0 := by simpa [f4_ce] using hx f4_ce f4_mem_I_ce
    have h5 : x 1 * x 3 - x 4 * (x 2 + 1) = 0 := by simpa [f5_ce] using hx f5_ce f5_mem_I_ce
    by_cases ha : x 0 ≠ 0
    · obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self (x 0)
      have hu2 : u ^ 2 = x 0 := by rw [sq]; exact hu.symm
      have hu_ne : u ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at hu2; exact ha hu2.symm
      let w := x 3 / u
      let v := (x 2 + 1) / u
      have hw2 : w ^ 2 = x 2 := by
        dsimp only [w]; rw [div_pow, hu2, div_eq_iff ha]; linear_combination -h2
      have hQ : u * v - w ^ 2 = 1 := by
        dsimp only [v]; rw [mul_div_cancel₀ _ hu_ne, hw2]; ring
      refine ⟨⟨(u, v, w), hQ⟩, ?_⟩
      funext i; fin_cases i
      · exact hu2
      · change v ^ 2 = x 1
        dsimp only [v]; rw [div_pow, hu2, div_eq_iff ha]; linear_combination -h1
      · exact hw2
      · change u * w = x 3; dsimp only [w]; exact mul_div_cancel₀ _ hu_ne
      · change v * w = x 4
        dsimp only [v, w]; rw [div_mul_div_comm, ← sq, hu2, div_eq_iff ha]
        linear_combination -h4
    · push Not at ha
      by_cases hb : x 1 ≠ 0
      · obtain ⟨v, hv⟩ := IsAlgClosed.exists_eq_mul_self (x 1)
        have hv2 : v ^ 2 = x 1 := by rw [sq]; exact hv.symm
        have hv_ne : v ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at hv2; exact hb hv2.symm
        let w := x 4 / v
        let u := (x 2 + 1) / v
        have hw2 : w ^ 2 = x 2 := by
          dsimp only [w]; rw [div_pow, hv2, div_eq_iff hb]; linear_combination -h3
        have hQ : u * v - w ^ 2 = 1 := by
          dsimp only [u]; rw [div_mul_cancel₀ _ hv_ne, hw2]; ring
        refine ⟨⟨(u, v, w), hQ⟩, ?_⟩
        funext i; fin_cases i
        · change u ^ 2 = x 0
          dsimp only [u]; rw [div_pow, hv2, div_eq_iff hb]; linear_combination -h1
        · exact hv2
        · exact hw2
        · change u * w = x 3
          dsimp only [u, w]; rw [div_mul_div_comm, ← sq, hv2, div_eq_iff hb]
          linear_combination -h5
        · change v * w = x 4; dsimp only [w]; exact mul_div_cancel₀ _ hv_ne
      · push Not at hb
        have hc : x 2 = -1 := by
          rw [ha, zero_mul, zero_sub, neg_eq_zero, sq_eq_zero_iff] at h1
          linear_combination h1
        have hd : x 3 = 0 := by
          rw [ha, zero_mul, zero_sub, neg_eq_zero, sq_eq_zero_iff] at h2; exact h2
        have he : x 4 = 0 := by
          rw [hb, zero_mul, zero_sub, neg_eq_zero, sq_eq_zero_iff] at h3; exact h3
        refine ⟨⟨(0, 0, Complex.I), by simp⟩, ?_⟩
        funext i; fin_cases i <;> simp [piQFun, ha, hb, hc, hd, he]
  · rintro ⟨q, rfl⟩
    exact piQFun_mem_locus q

/-! Smoothness of `X_ce`: `finrank (span (gradAt x '' I_ce)) = 3 = 5 - 2` at every `x ∈
    X_ce.locus` -/

lemma hasDerivAt_eval_mvPolynomial {n : ℕ} (γ : ℂ → (Fin n → ℂ)) (v : Fin n → ℂ)
    (hγ : ∀ i, HasDerivAt (fun t => γ t i) (v i) 0) (f : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun t => MvPolynomial.eval (γ t) f) (∑ i : Fin n, gradAt (γ 0) f i * v i) 0 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hsum : (∑ i : Fin n, gradAt (γ 0) (MvPolynomial.C c) i * v i) = 0 := by
      simp [gradAt]
    rw [hsum]
    simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq =>
    have hsum : (∑ i : Fin n, gradAt (γ 0) (p + q) i * v i) =
        (∑ i : Fin n, gradAt (γ 0) p i * v i) + (∑ i : Fin n, gradAt (γ 0) q i * v i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [gradAt, add_mul]
    rw [hsum]
    exact (hp.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => map_add _ _ _)
  | mul_X p j hp =>
    have hsum : (∑ i : Fin n, gradAt (γ 0) (p * MvPolynomial.X j) i * v i) =
        (∑ i : Fin n, gradAt (γ 0) p i * v i) * (γ 0 j) + MvPolynomial.eval (γ 0) p * v j := by
      rw [Finset.sum_mul]
      have hterm : ∀ i : Fin n, gradAt (γ 0) (p * MvPolynomial.X j) i * v i =
          gradAt (γ 0) p i * v i * γ 0 j +
            if i = j then MvPolynomial.eval (γ 0) p * v j else 0 := by
        intro i
        dsimp only [gradAt]
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          MvPolynomial.eval_X]
        by_cases hij : i = j
        · subst hij; rw [MvPolynomial.pderiv_X_self, map_one, mul_one, if_pos rfl]; ring
        · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), map_zero, mul_zero, zero_add,
            if_neg hij, add_zero]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsum]
    exact (hp.mul (hγ j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [map_mul])

lemma gradAt_dot_eq_zero_of_curve (x : Fin 5 → ℂ) (γ : ℂ → (Fin 5 → ℂ)) (v : Fin 5 → ℂ)
    (hγ0 : γ 0 = x) (hγ_loc : ∀ t, γ t ∈ X_ce.locus)
    (hγ_deriv : ∀ i, HasDerivAt (fun t => γ t i) (v i) 0)
    {f : MvPolynomial (Fin 5) ℂ} (hf : f ∈ I_ce) :
    ∑ i : Fin 5, gradAt x f i * v i = 0 := by
  have hd1 := hasDerivAt_eval_mvPolynomial γ v hγ_deriv f
  rw [hγ0] at hd1
  have hzero : (fun t => MvPolynomial.eval (γ t) f) = fun _ => 0 := by
    funext t; exact hγ_loc t f hf
  rw [hzero] at hd1
  exact hd1.unique (hasDerivAt_const 0 0)

lemma gradAt_f1_ce (x : Fin 5 → ℂ) :
    gradAt x f1_ce = ![x 1, x 0, -2 * (x 2 + 1), 0, 0] := by
  funext i; fin_cases i <;>
    (simp [gradAt, f1_ce, Derivation.leibniz, Derivation.leibniz_pow]; try ring)

lemma gradAt_f2_ce (x : Fin 5 → ℂ) :
    gradAt x f2_ce = ![x 2, 0, x 0, -2 * x 3, 0] := by
  funext i; fin_cases i <;>
    simp [gradAt, f2_ce, Derivation.leibniz, Derivation.leibniz_pow]

lemma gradAt_f3_ce (x : Fin 5 → ℂ) :
    gradAt x f3_ce = ![0, x 2, x 1, 0, -2 * x 4] := by
  funext i; fin_cases i <;>
    simp [gradAt, f3_ce, Derivation.leibniz, Derivation.leibniz_pow]

lemma gradAt_f4_ce (x : Fin 5 → ℂ) :
    gradAt x f4_ce = ![x 4, 0, -x 3, -(x 2 + 1), x 0] := by
  funext i; fin_cases i <;>
    simp [gradAt, f4_ce, Derivation.leibniz]

lemma gradAt_f5_ce (x : Fin 5 → ℂ) :
    gradAt x f5_ce = ![0, x 3, -x 4, x 1, -(x 2 + 1)] := by
  funext i; fin_cases i <;>
    simp [gradAt, f5_ce, Derivation.leibniz]

lemma gradAt_f6_ce (x : Fin 5 → ℂ) :
    gradAt x f6_ce = ![0, 0, -(2 * x 2 + 1), x 4, x 3] := by
  funext i; fin_cases i <;>
    (simp [gradAt, f6_ce, Derivation.leibniz]; try ring)

lemma isSmooth_X_ce : X_ce.IsSmooth := by
  refine ⟨2, by decide, fun x hx => ?_⟩
  set Sx := Submodule.span ℂ (gradAt x '' (X_ce.I : Set (MvPolynomial (Fin 5) ℂ)))
  have hmem_Sx : ∀ {f : MvPolynomial (Fin 5) ℂ}, f ∈ I_ce → gradAt x f ∈ Sx := fun {f} hf =>
    Submodule.subset_span ⟨f, hf, rfl⟩
  have hge3 : 3 ≤ Module.finrank ℂ Sx := by
    have hli_to_ge : ∀ (g : Fin 3 → (Fin 5 → ℂ)), (∀ j, g j ∈ Sx) →
        LinearIndependent ℂ g → 3 ≤ Module.finrank ℂ Sx := by
      intro g hg hli
      let g' : Fin 3 → Sx := fun j => ⟨g j, hg j⟩
      have hli' : LinearIndependent ℂ g' := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro c hc
        apply hli c
        exact congrArg Subtype.val hc
      have hcard := hli'.fintype_card_le_finrank
      simpa using hcard
    by_cases ha : x 0 ≠ 0
    · refine hli_to_ge ![gradAt x f1_ce, gradAt x f2_ce, gradAt x f4_ce]
        (fun j => by
          fin_cases j
          · exact hmem_Sx f1_mem_I_ce
          · exact hmem_Sx f2_mem_I_ce
          · exact hmem_Sx f4_mem_I_ce)
        ?_
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 = 0 := by
        have := congrFun hc 1
        simp [Fin.sum_univ_three, gradAt_f1_ce, gradAt_f2_ce, gradAt_f4_ce] at this
        exact this.resolve_right ha
      have h2 : c 2 = 0 := by
        have := congrFun hc 4
        simp [Fin.sum_univ_three, gradAt_f1_ce, gradAt_f2_ce, gradAt_f4_ce] at this
        exact this.resolve_right ha
      have h1 : c 1 = 0 := by
        have := congrFun hc 2
        simp [Fin.sum_univ_three, gradAt_f1_ce, gradAt_f2_ce, gradAt_f4_ce, h0, h2] at this
        exact this.resolve_right ha
      intro i; fin_cases i <;> assumption
    · push Not at ha
      by_cases hb : x 1 ≠ 0
      · refine hli_to_ge ![gradAt x f1_ce, gradAt x f3_ce, gradAt x f5_ce]
          (fun j => by
            fin_cases j
            · exact hmem_Sx f1_mem_I_ce
            · exact hmem_Sx f3_mem_I_ce
            · exact hmem_Sx f5_mem_I_ce)
          ?_
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : c 0 = 0 := by
          have := congrFun hc 0
          simp [Fin.sum_univ_three, gradAt_f1_ce, gradAt_f3_ce, gradAt_f5_ce] at this
          exact this.resolve_right hb
        have h2 : c 2 = 0 := by
          have := congrFun hc 3
          simp [Fin.sum_univ_three, gradAt_f1_ce, gradAt_f3_ce, gradAt_f5_ce] at this
          exact this.resolve_right hb
        have h1 : c 1 = 0 := by
          have := congrFun hc 2
          simp [Fin.sum_univ_three, gradAt_f1_ce, gradAt_f3_ce, gradAt_f5_ce, h0, h2] at this
          exact this.resolve_right hb
        intro i; fin_cases i <;> assumption
      · push Not at hb
        have h1_val : x 0 * x 1 - (x 2 + 1) ^ 2 = 0 := by simpa [f1_ce] using hx f1_ce f1_mem_I_ce
        have hc_val : x 2 = -1 := by
          rw [ha, zero_mul, zero_sub, neg_eq_zero,
            sq_eq_zero_iff] at h1_val; linear_combination h1_val
        refine hli_to_ge ![gradAt x f2_ce, gradAt x f3_ce, gradAt x f6_ce]
          (fun j => by
            fin_cases j
            · exact hmem_Sx f2_mem_I_ce
            · exact hmem_Sx f3_mem_I_ce
            · exact hmem_Sx f6_mem_I_ce)
          ?_
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : c 0 = 0 := by
          have := congrFun hc 0
          simp [Fin.sum_univ_three, gradAt_f2_ce, gradAt_f3_ce, gradAt_f6_ce, hc_val] at this
          exact this
        have h1 : c 1 = 0 := by
          have := congrFun hc 1
          simp [Fin.sum_univ_three, gradAt_f2_ce, gradAt_f3_ce, gradAt_f6_ce, hc_val] at this
          exact this
        have h2 : c 2 = 0 := by
          have := congrFun hc 2
          simp [Fin.sum_univ_three, gradAt_f2_ce, gradAt_f3_ce, gradAt_f6_ce, ha, hb,
            hc_val] at this
          exact this.resolve_right (by norm_num)
        intro i; fin_cases i <;> assumption
  have hle3 : Module.finrank ℂ Sx ≤ 3 := by
    obtain ⟨q, hqx⟩ := (mem_X_ce_locus_iff x).mp hx
    let u := q.1.1; let v := q.1.2.1; let w := q.1.2.2
    have hq_eq : u * v - w ^ 2 = 1 := q.2
    have htwo_tang : ∃ (v₁ v₂ : Fin 5 → ℂ),
        (∀ f ∈ I_ce, (∑ i : Fin 5, gradAt x f i * v₁ i) = 0 ∧
          (∑ i : Fin 5, gradAt x f i * v₂ i) = 0) ∧
        Function.Surjective (fun g : Fin 5 → ℂ =>
          ![∑ i : Fin 5, g i * v₁ i, ∑ i : Fin 5, g i * v₂ i]) := by
      let γ1 : ℂ → (Fin 5 → ℂ) := fun t => piQFun (Complex.exp t * u, Complex.exp (-t) * v, w)
      let v1_exp : Fin 5 → ℂ := ![2 * u ^ 2, -2 * v ^ 2, 0, u * w, -v * w]
      have hγ1_0 : γ1 0 = x := by simp [γ1, ← hqx, u, v, w]
      have hγ1_loc : ∀ t, γ1 t ∈ X_ce.locus := fun t =>
        piQFun_mem_locus ⟨(Complex.exp t * u, Complex.exp (-t) * v, w), by
          have hexp : Complex.exp t * Complex.exp (-t) = 1 := by rw [← Complex.exp_add]; simp
          calc (Complex.exp t * u) * (Complex.exp (-t) * v) - w ^ 2
              = (Complex.exp t * Complex.exp (-t)) * (u * v) - w ^ 2 := by ring
            _ = u * v - w ^ 2 := by rw [hexp, one_mul]
            _ = 1 := hq_eq⟩
      have hγ1_deriv : ∀ i, HasDerivAt (fun t => γ1 t i) (v1_exp i) 0 := by
        have h1 : HasDerivAt (fun t : ℂ => Complex.exp t * u) u 0 := by
          simpa using (Complex.hasDerivAt_exp 0).mul_const u
        have h2 : HasDerivAt (fun t : ℂ => Complex.exp (-t) * v) (-v) 0 := by
          have hneg : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (-1) 0 := by
            have := (Complex.hasDerivAt_exp (-(0 : ℂ))).comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
            exact (this.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
          simpa using hneg.mul_const v
        intro i; fin_cases i
        · exact ((h1.mul h1).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t => by simp [γ1, piQFun, sq])).congr_deriv
            (by simp [v1_exp]; ring)
        · exact ((h2.mul h2).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t => by simp [γ1, piQFun, sq])).congr_deriv
            (by simp [v1_exp]; ring)
        · simpa [γ1, piQFun, v1_exp] using hasDerivAt_const (0 : ℂ) (w ^ 2)
        · simpa [γ1, piQFun, v1_exp] using h1.mul_const w
        · simpa [γ1, piQFun, v1_exp] using h2.mul_const w
      by_cases hu : u ≠ 0
      · let γ2 : ℂ → (Fin 5 → ℂ) := fun t => piQFun (u, v + (2 * t * w + t ^ 2) / u, w + t)
        let v2 : Fin 5 → ℂ := ![0, 4 * v * w / u, 2 * w, u, v + 2 * w ^ 2 / u]
        have hγ2_0 : γ2 0 = x := by simp [γ2, ← hqx, u, v, w]
        have hγ2_loc : ∀ t, γ2 t ∈ X_ce.locus := fun t =>
          piQFun_mem_locus ⟨(u, v + (2 * t * w + t ^ 2) / u, w + t), by
            calc u * (v + (2 * t * w + t ^ 2) / u) - (w + t) ^ 2
                = u * v + u * ((2 * t * w + t ^ 2) / u) - (w + t) ^ 2 := by ring
              _ = u * v + (2 * t * w + t ^ 2) - (w + t) ^ 2 := by rw [mul_div_cancel₀ _ hu]
              _ = u * v - w ^ 2 := by ring
              _ = 1 := hq_eq⟩
        have hγ2_deriv : ∀ i, HasDerivAt (fun t => γ2 t i) (v2 i) 0 := by
          have hw_d : HasDerivAt (fun t : ℂ => w + t) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add w
          have hv_d : HasDerivAt (fun t : ℂ => v + (2 * t * w + t ^ 2) / u) (2 * w / u) 0 := by
            have hlin : HasDerivAt (fun t : ℂ => 2 * t * w) (2 * w) 0 :=
              (((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).mul_const w).congr_deriv (by ring)
            have hsq : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 :=
              (hasDerivAt_pow 2 (0 : ℂ)).congr_deriv (by simp)
            have hnum : HasDerivAt (fun t : ℂ => 2 * t * w + t ^ 2) (2 * w) 0 :=
              ((hlin.add hsq).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
            exact (hnum.div_const u).const_add v
          intro i; fin_cases i
          · simpa [γ2, piQFun, v2] using hasDerivAt_const (0 : ℂ) (u ^ 2)
          · exact ((hv_d.mul hv_d).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun t => by simp [γ2, piQFun, sq])).congr_deriv
              (by simp [v2]; ring)
          · exact ((hw_d.mul hw_d).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun t => by simp [γ2, piQFun, sq])).congr_deriv
              (by simp [v2]; ring)
          · simpa [γ2, piQFun, v2] using hw_d.const_mul u
          · exact ((hv_d.mul hw_d).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun t => by simp [γ2, piQFun])).congr_deriv
              (by simp [v2]; ring)
        refine ⟨v1_exp, v2, fun f hf =>
          ⟨gradAt_dot_eq_zero_of_curve x γ1 v1_exp hγ1_0 hγ1_loc hγ1_deriv hf,
           gradAt_dot_eq_zero_of_curve x γ2 v2 hγ2_0 hγ2_loc hγ2_deriv hf⟩, fun y => ?_⟩
        have h2u2 : (2 * u ^ 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
        let g : Fin 5 → ℂ := ![(y 0 - (y 1 / u) * (u * w)) / (2 * u ^ 2), 0, 0, y 1 / u, 0]
        refine ⟨g, ?_⟩
        funext j; fin_cases j
        · simp [Fin.sum_univ_five, g, v1_exp, div_mul_cancel₀ _ h2u2]
        · simp [Fin.sum_univ_five, g, v2, div_mul_cancel₀ _ hu]
      · push Not at hu
        by_cases hv : v ≠ 0
        · let γ2 : ℂ → (Fin 5 → ℂ) := fun t => piQFun (u + (2 * t * w + t ^ 2) / v, v, w + t)
          let v2 : Fin 5 → ℂ := ![4 * u * w / v, 0, 2 * w, u + 2 * w ^ 2 / v, v]
          have hγ2_0 : γ2 0 = x := by simp [γ2, ← hqx, u, v, w]
          have hγ2_loc : ∀ t, γ2 t ∈ X_ce.locus := fun t =>
            piQFun_mem_locus ⟨(u + (2 * t * w + t ^ 2) / v, v, w + t), by
              calc (u + (2 * t * w + t ^ 2) / v) * v - (w + t) ^ 2
                  = u * v + (2 * t * w + t ^ 2) / v * v - (w + t) ^ 2 := by ring
                _ = u * v + (2 * t * w + t ^ 2) - (w + t) ^ 2 := by rw [div_mul_cancel₀ _ hv]
                _ = u * v - w ^ 2 := by ring
                _ = 1 := hq_eq⟩
          have hγ2_deriv : ∀ i, HasDerivAt (fun t => γ2 t i) (v2 i) 0 := by
            have hw_d : HasDerivAt (fun t : ℂ => w + t) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add w
            have hu_d : HasDerivAt (fun t : ℂ => u + (2 * t * w + t ^ 2) / v) (2 * w / v) 0 := by
              have hlin : HasDerivAt (fun t : ℂ => 2 * t * w) (2 * w) 0 :=
                (((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).mul_const w).congr_deriv (by ring)
              have hsq : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 :=
                (hasDerivAt_pow 2 (0 : ℂ)).congr_deriv (by simp)
              have hnum : HasDerivAt (fun t : ℂ => 2 * t * w + t ^ 2) (2 * w) 0 :=
                ((hlin.add hsq).congr_of_eventuallyEq
                  (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
              exact (hnum.div_const v).const_add u
            intro i; fin_cases i
            · exact ((hu_d.mul hu_d).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun t => by simp [γ2, piQFun, sq])).congr_deriv
                (by simp [v2]; ring)
            · simpa [γ2, piQFun, v2] using hasDerivAt_const (0 : ℂ) (v ^ 2)
            · exact ((hw_d.mul hw_d).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun t => by simp [γ2, piQFun, sq])).congr_deriv
                (by simp [v2]; ring)
            · exact ((hu_d.mul hw_d).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun t => by simp [γ2, piQFun])).congr_deriv
                (by simp [v2]; ring)
            · simpa [γ2, piQFun, v2] using hw_d.const_mul v
          refine ⟨v1_exp, v2, fun f hf =>
            ⟨gradAt_dot_eq_zero_of_curve x γ1 v1_exp hγ1_0 hγ1_loc hγ1_deriv hf,
             gradAt_dot_eq_zero_of_curve x γ2 v2 hγ2_0 hγ2_loc hγ2_deriv hf⟩, fun y => ?_⟩
          let g : Fin 5 → ℂ := ![0, (y 0 - (y 1 / v) * (-v * w)) / (-2 * v ^ 2), 0, 0, y 1 / v]
          refine ⟨g, ?_⟩
          funext j; fin_cases j
          · simp [Fin.sum_univ_five, g, v1_exp]; field_simp [hv]; ring
          · simp [Fin.sum_univ_five, g, v2, div_mul_cancel₀ _ hv]
        · push Not at hv
          have hw2 : w ^ 2 = -1 := by rw [hu, zero_mul] at hq_eq; linear_combination -hq_eq
          have hw : w ≠ 0 := by intro h; rw [h] at hw2; norm_num at hw2
          let γa : ℂ → (Fin 5 → ℂ) := fun t => piQFun (t, 0, w)
          let γb : ℂ → (Fin 5 → ℂ) := fun t => piQFun (0, t, w)
          let va : Fin 5 → ℂ := ![0, 0, 0, w, 0]
          let vb : Fin 5 → ℂ := ![0, 0, 0, 0, w]
          have hq_eq0 : q.1 = (0, 0, w) := Prod.ext hu (Prod.ext hv rfl)
          have hγa_0 : γa 0 = x := by rw [← hqx, hq_eq0]
          have hγb_0 : γb 0 = x := by rw [← hqx, hq_eq0]
          have hγa_loc : ∀ t, γa t ∈ X_ce.locus := fun t =>
            piQFun_mem_locus ⟨(t, 0, w), by rw [mul_zero, hw2]; ring⟩
          have hγb_loc : ∀ t, γb t ∈ X_ce.locus := fun t =>
            piQFun_mem_locus ⟨(0, t, w), by rw [zero_mul, hw2]; ring⟩
          have hγa_deriv : ∀ i, HasDerivAt (fun t => γa t i) (va i) 0 := by
            intro i; fin_cases i
            · simpa [γa, piQFun, va] using hasDerivAt_pow 2 (0 : ℂ)
            · simpa [γa, piQFun, va] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
            · simpa [γa, piQFun, va] using hasDerivAt_const (0 : ℂ) (w ^ 2)
            · simpa [γa, piQFun, va] using (hasDerivAt_id (0 : ℂ)).mul_const w
            · simpa [γa, piQFun, va] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
          have hγb_deriv : ∀ i, HasDerivAt (fun t => γb t i) (vb i) 0 := by
            intro i; fin_cases i
            · simpa [γb, piQFun, vb] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
            · simpa [γb, piQFun, vb] using hasDerivAt_pow 2 (0 : ℂ)
            · simpa [γb, piQFun, vb] using hasDerivAt_const (0 : ℂ) (w ^ 2)
            · simpa [γb, piQFun, vb] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
            · simpa [γb, piQFun, vb] using (hasDerivAt_id (0 : ℂ)).mul_const w
          refine ⟨va, vb, fun f hf =>
            ⟨gradAt_dot_eq_zero_of_curve x γa va hγa_0 hγa_loc hγa_deriv hf,
             gradAt_dot_eq_zero_of_curve x γb vb hγb_0 hγb_loc hγb_deriv hf⟩, fun y => ?_⟩
          refine ⟨![0, 0, 0, y 0 / w, y 1 / w], ?_⟩
          funext j; fin_cases j
          · simp [Fin.sum_univ_five, va, div_mul_cancel₀ _ hw]
          · simp [Fin.sum_univ_five, vb, div_mul_cancel₀ _ hw]
    obtain ⟨v₁, v₂, hv_orth, hv_surj⟩ := htwo_tang
    let Lx : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun g => ![∑ i : Fin 5, g i * v₁ i, ∑ i : Fin 5, g i * v₂ i]
        map_add' := fun g₁ g₂ => by
          funext j; fin_cases j <;>
            simp [Finset.sum_add_distrib, add_mul]
        map_smul' := fun c g => by
          funext j; fin_cases j <;>
            simp [Finset.mul_sum, mul_assoc] }
    have hle_ker : Sx ≤ LinearMap.ker Lx := by
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext j; fin_cases j
      · exact (hv_orth f hf).1
      · exact (hv_orth f hf).2
    have hrange : LinearMap.range Lx = ⊤ := LinearMap.range_eq_top.mpr hv_surj
    have hrn := LinearMap.finrank_range_add_finrank_ker Lx
    rw [hrange, finrank_top, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hrn
    have hker3 : Module.finrank ℂ (LinearMap.ker Lx) = 3 := by omega
    exact hker3 ▸ Submodule.finrank_mono hle_ker
  change Module.finrank ℂ Sx = 5 - 2
  omega

/-! Topology of `X_ce.locus`: `X_ce.locus ≃ₜ Q / μ₂ ≃ ℝP²` and equivariant formality of `X_ce` -/

abbrev QMod2 : Type := Quot (fun q₁ q₂ : Q => q₂ = negQ q₁)

lemma piQFun_eq_iff (q₁ q₂ : Q) : piQFun q₁.1 = piQFun q₂.1 ↔ q₁ = q₂ ∨ q₁ = negQ q₂ := by
  constructor
  · intro h
    have h0 : q₁.1.1 ^ 2 = q₂.1.1 ^ 2 := congrFun h 0
    have h1 : q₁.1.2.1 ^ 2 = q₂.1.2.1 ^ 2 := congrFun h 1
    have h2 : q₁.1.2.2 ^ 2 = q₂.1.2.2 ^ 2 := congrFun h 2
    have h3 : q₁.1.1 * q₁.1.2.2 = q₂.1.1 * q₂.1.2.2 := congrFun h 3
    have h4 : q₁.1.2.1 * q₁.1.2.2 = q₂.1.2.1 * q₂.1.2.2 := congrFun h 4
    by_cases hu : q₁.1.1 ≠ 0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with hu_eq | hu_eq
      · left
        apply Subtype.ext; ext
        · exact hu_eq
        · have hv : q₁.1.1 * q₁.1.2.1 = q₂.1.1 * q₂.1.2.1 := by
            linear_combination q₁.2 - q₂.2 + h2
          rw [hu_eq] at hv
          exact mul_left_cancel₀ (hu_eq ▸ hu) hv
        · rw [hu_eq] at h3
          exact mul_left_cancel₀ (hu_eq ▸ hu) h3
      · right
        apply Subtype.ext; ext
        · exact hu_eq
        · have hv : q₁.1.1 * q₁.1.2.1 = q₂.1.1 * q₂.1.2.1 := by
            linear_combination q₁.2 - q₂.2 + h2
          rw [hu_eq] at hv
          have : q₂.1.1 * q₁.1.2.1 = q₂.1.1 * (-q₂.1.2.1) := by linear_combination -hv
          exact mul_left_cancel₀ (by intro h0'; rw [h0', neg_zero] at hu_eq; exact hu hu_eq) this
        · rw [hu_eq] at h3
          have : q₂.1.1 * q₁.1.2.2 = q₂.1.1 * (-q₂.1.2.2) := by linear_combination -h3
          exact mul_left_cancel₀ (by intro h0'; rw [h0', neg_zero] at hu_eq; exact hu hu_eq) this
    · push Not at hu
      have hu2 : q₂.1.1 = 0 := by
        rw [hu, zero_pow (by norm_num)] at h0; exact sq_eq_zero_iff.mp h0.symm
      by_cases hv : q₁.1.2.1 ≠ 0
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hv_eq | hv_eq
        · left
          apply Subtype.ext; ext
          · rw [hu, hu2]
          · exact hv_eq
          · rw [hv_eq] at h4; exact mul_left_cancel₀ (hv_eq ▸ hv) h4
        · right
          apply Subtype.ext; ext
          · change q₁.1.1 = -q₂.1.1; rw [hu, hu2, neg_zero]
          · exact hv_eq
          · rw [hv_eq] at h4
            have : q₂.1.2.1 * q₁.1.2.2 = q₂.1.2.1 * (-q₂.1.2.2) := by linear_combination -h4
            exact mul_left_cancel₀ (by intro h0'; rw [h0', neg_zero] at hv_eq; exact hv hv_eq) this
      · push Not at hv
        have hv2 : q₂.1.2.1 = 0 := by
          rw [hv, zero_pow (by norm_num)] at h1; exact sq_eq_zero_iff.mp h1.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hw_eq | hw_eq
        · left; apply Subtype.ext; ext <;> simp [hu, hu2, hv, hv2, hw_eq]
        · right; apply Subtype.ext; ext <;> simp [negQ, hu, hu2, hv, hv2, hw_eq]
  · rintro (rfl | rfl)
    · rfl
    · funext i; fin_cases i <;> simp [piQFun, negQ]

noncomputable def QMod2HomeoLocus : QMod2 ≃ₜ X_ce.locus := by
  let piMap : C(Q, X_ce.locus) :=
    ⟨fun q => ⟨piQFun q.1, piQFun_mem_locus q⟩,
     (piQFun_continuous.comp continuous_subtype_val).subtype_mk (fun q => piQFun_mem_locus q)⟩
  have hinv_inv : ∀ q : Q, negQ (negQ q) = q := fun q => by
    apply Subtype.ext; ext <;> simp [negQ]
  let f : QMod2 → X_ce.locus :=
    Quot.lift piMap fun q₁ q₂ h => by
      subst h; apply Subtype.ext; exact (piQFun_eq_iff q₁ (negQ q₁)).mpr (Or.inr (hinv_inv q₁).symm)
  have hf_cont : Continuous f := continuous_quot_lift _ piMap.continuous
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨q₁, rfl⟩ := Quot.exists_rep a
      obtain ⟨q₂, rfl⟩ := Quot.exists_rep b
      rw [quot_eq_iff_of_involution negQ hinv_inv]
      exact (piQFun_eq_iff q₁ q₂).mp (congrArg Subtype.val hab)
    · intro x
      obtain ⟨q, hq⟩ := (mem_X_ce_locus_iff x.1).mp x.2
      exact ⟨Quot.mk _ q, Subtype.ext hq⟩
  have hf_closed : IsClosedMap f := by
    intro K hK
    rw [← isSeqClosed_iff_isClosed]
    intro yn x hyn htend
    choose an han_K han_eq using hyn
    choose qn hqn using fun n => Quot.exists_rep (an n)
    have hpi_qn : ∀ n, piQFun (qn n).1 = (yn n).1 := fun n => by
      have : f (Quot.mk _ (qn n)) = yn n := by rw [hqn n]; exact han_eq n
      exact congrArg Subtype.val this
    have htend_val : Filter.Tendsto (fun n => piQFun (qn n).1) Filter.atTop (nhds x.1) := by
      simp_rw [hpi_qn]
      exact (continuous_subtype_val.tendsto x).comp htend
    let qCoord : Fin 3 → Q → ℂ := fun j q => match j with
      | 0 => q.1.1 | 1 => q.1.2.1 | 2 => q.1.2.2
    have hbdd_coord : ∀ j : Fin 3, ∃ R : ℝ, ∀ n, ‖qCoord j (qn n)‖ ≤ R := by
      intro j
      let idx : Fin 5 := ⟨j.val, by omega⟩
      have ht_j : Filter.Tendsto (fun n => piQFun (qn n).1 idx)
          Filter.atTop (nhds ((x.1 : Fin 5 → ℂ) idx)) :=
        ((continuous_apply idx).tendsto (x.1 : Fin 5 → ℂ)).comp htend_val
      have hnorm_t := ht_j.norm
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_t) 1 zero_lt_one
      let R1 : ℝ := max (‖(x.1 : Fin 5 → ℂ) idx‖ + 1)
        (∑ m ∈ Finset.range N, ‖piQFun (qn m).1 idx‖)
      refine ⟨Real.sqrt (max R1 0), fun n => ?_⟩
      have hsq_le : ‖piQFun (qn n).1 idx‖ ≤ max R1 0 := by
        by_cases hn : N ≤ n
        · have hdist := hN n hn
          rw [Real.dist_eq, abs_lt] at hdist
          exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
        · push Not at hn
          have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
          have hle_sum : ‖piQFun (qn n).1 idx‖ ≤
              ∑ m ∈ Finset.range N, ‖piQFun (qn m).1 idx‖ :=
            Finset.single_le_sum (f :=
              fun m => ‖piQFun (qn m).1 idx‖) (fun m _ => norm_nonneg _) hmem
          exact le_trans hle_sum (le_trans (le_max_right _ _) (le_max_left _ _))
      have hsq_eq : ‖qCoord j (qn n)‖ ^ 2 = ‖piQFun (qn n).1 idx‖ := by
        fin_cases j <;> simp [qCoord, idx, piQFun, norm_pow]
      rw [← Real.sqrt_sq (norm_nonneg (qCoord j (qn n))), hsq_eq]
      exact Real.sqrt_le_sqrt hsq_le
    obtain ⟨R0, hR0⟩ := hbdd_coord 0
    obtain ⟨R1, hR1⟩ := hbdd_coord 1
    obtain ⟨R2, hR2⟩ := hbdd_coord 2
    let R := max R0 (max R1 R2)
    have hmem_ball : ∀ n, (qn n).1 ∈ Metric.closedBall (0 : ℂ × ℂ × ℂ) R := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Prod.norm_def,
        max_le_iff]
      exact ⟨le_trans (hR0 n) (le_max_left _ _),
        ⟨le_trans (hR1 n) (le_trans (le_max_left _ _) (le_max_right _ _)),
         le_trans (hR2 n) (le_trans (le_max_right _ _) (le_max_right _ _))⟩⟩
    obtain ⟨q_lim, -, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : ℂ × ℂ × ℂ) R).tendsto_subseq hmem_ball
    have hq_lim_Q : q_lim.1 * q_lim.2.1 - q_lim.2.2 ^ 2 = 1 := by
      have hcont_eq : Continuous (fun p : ℂ × ℂ × ℂ => p.1 * p.2.1 - p.2.2 ^ 2) :=
        (continuous_fst.mul (continuous_fst.comp continuous_snd)).sub
          ((continuous_snd.comp continuous_snd).pow 2)
      have ht1 := (hcont_eq.tendsto q_lim).comp hφ_tend
      have ht2 : Filter.Tendsto (fun n => (qn (φ n)).1.1 * (qn (φ n)).1.2.1 - (qn (φ n)).1.2.2 ^ 2)
          Filter.atTop (nhds 1) := by
        simp_rw [fun n => (qn (φ n)).2]; exact tendsto_const_nhds
      exact tendsto_nhds_unique ht1 ht2
    let qL : Q := ⟨q_lim, hq_lim_Q⟩
    have hq_tend_Q : Filter.Tendsto (fun n => qn (φ n)) Filter.atTop (nhds qL) :=
      tendsto_subtype_rng.mpr hφ_tend
    have hquot_tend : Filter.Tendsto (fun n => an (φ n)) Filter.atTop (nhds (Quot.mk _ qL)) := by
      simp_rw [← hqn]
      exact (continuous_quot_mk.tendsto qL).comp hq_tend_Q
    have hqL_K : Quot.mk (fun a b : Q => b = negQ a) qL ∈ K :=
      hK.mem_of_tendsto hquot_tend (Filter.Eventually.of_forall fun n => han_K (φ n))
    have hfx : f (Quot.mk _ qL) = x := by
      have ht1 := (hf_cont.tendsto (Quot.mk _ qL)).comp hquot_tend
      have ht2 : Filter.Tendsto (fun n => f (an (φ n))) Filter.atTop (nhds x) := by
        simp_rw [han_eq]; exact htend.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique ht1 ht2
    exact ⟨Quot.mk _ qL, hqL_K, hfx⟩
  let eqv := Equiv.ofBijective f hf_bij
  refine
    { toEquiv := eqv
      continuous_toFun := hf_cont
      continuous_invFun := by
        rw [continuous_iff_isClosed]
        intro K hK
        have hpre : eqv.symm ⁻¹' K = f '' K := by
          ext y
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro hy; exact ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩
          · rintro ⟨a, ha, rfl⟩; simpa [eqv] using ha
        change IsClosed (eqv.symm ⁻¹' K)
        rw [hpre]
        exact hf_closed K hK }

/-! Equivariant strong deformation retraction of `Q` onto `S²`, descending to `QMod2 ≃ ℝP²` -/

noncomputable def inclS2Q : C(S2, Q) where
  toFun p :=
    ⟨((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I,
      (p.1 0 : ℂ) - (p.1 1 : ℂ) * Complex.I,
      -(p.1 2 : ℂ) * Complex.I), by
      have h := p.2
      have hc : ((p.1 0 : ℂ) ^ 2 + (p.1 1 : ℂ) ^ 2 + (p.1 2 : ℂ) ^ 2) = 1 := by
        exact_mod_cast h
      calc ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I) * ((p.1 0 : ℂ) - (p.1 1 : ℂ) * Complex.I) -
            (-(p.1 2 : ℂ) * Complex.I) ^ 2
          = (p.1 0 : ℂ) ^ 2 - (p.1 1 : ℂ) ^ 2 * Complex.I ^ 2 -
              (p.1 2 : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (p.1 0 : ℂ) ^ 2 + (p.1 1 : ℂ) ^ 2 + (p.1 2 : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
        _ = 1 := hc⟩
  continuous_toFun := by
    have hc : ∀ i : Fin 3, Continuous (fun p : S2 => (p.1 i : ℂ)) := fun i =>
      Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
    exact (((hc 0).add ((hc 1).mul continuous_const)).prodMk
      (((hc 0).sub ((hc 1).mul continuous_const)).prodMk
        ((hc 2).neg.mul continuous_const))).subtype_mk _

noncomputable def qToZ (q : ℂ × ℂ × ℂ) : Fin 3 → ℂ :=
  ![(q.1 + q.2.1) / 2, (q.1 - q.2.1) / (2 * Complex.I), Complex.I * q.2.2]

noncomputable def zToQ (z : Fin 3 → ℂ) : ℂ × ℂ × ℂ :=
  (z 0 + Complex.I * z 1, z 0 - Complex.I * z 1, -Complex.I * z 2)

lemma zToQ_qToZ (q : ℂ × ℂ × ℂ) : zToQ (qToZ q) = q := by
  ext
  · change (q.1 + q.2.1) / 2 + Complex.I * ((q.1 - q.2.1) / (2 * Complex.I)) = q.1
    field_simp [Complex.I_ne_zero]; ring
  · change (q.1 + q.2.1) / 2 - Complex.I * ((q.1 - q.2.1) / (2 * Complex.I)) = q.2.1
    field_simp [Complex.I_ne_zero]; ring
  · change -Complex.I * (Complex.I * q.2.2) = q.2.2
    calc -Complex.I * (Complex.I * q.2.2) = -(Complex.I ^ 2) * q.2.2 := by ring
      _ = q.2.2 := by rw [Complex.I_sq]; ring

lemma qToZ_sq_sum (q : Q) :
    (qToZ q.1 0) ^ 2 + (qToZ q.1 1) ^ 2 + (qToZ q.1 2) ^ 2 = 1 := by
  change ((q.1.1 + q.1.2.1) / 2) ^ 2 + ((q.1.1 - q.1.2.1) / (2 * Complex.I)) ^ 2 +
      (Complex.I * q.1.2.2) ^ 2 = 1
  calc ((q.1.1 + q.1.2.1) / 2) ^ 2 + ((q.1.1 - q.1.2.1) / (2 * Complex.I)) ^ 2 +
        (Complex.I * q.1.2.2) ^ 2
      = (q.1.1 + q.1.2.1) ^ 2 / 4 - (q.1.1 - q.1.2.1) ^ 2 / 4 - q.1.2.2 ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, Complex.I_sq]; ring
    _ = q.1.1 * q.1.2.1 - q.1.2.2 ^ 2 := by ring
    _ = 1 := q.2

lemma qToZ_re_im (q : Q) :
    ((qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2) -
      ((qToZ q.1 0).im ^ 2 + (qToZ q.1 1).im ^ 2 + (qToZ q.1 2).im ^ 2) = 1 ∧
    (qToZ q.1 0).re * (qToZ q.1 0).im + (qToZ q.1 1).re * (qToZ q.1 1).im +
      (qToZ q.1 2).re * (qToZ q.1 2).im = 0 := by
  have h := qToZ_sq_sum q
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im] at hre him
  constructor <;> linarith

lemma qToZ_re_sq_pos (q : Q) :
    0 < (qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2 := by
  have h1 := (qToZ_re_im q).1
  nlinarith [sq_nonneg (qToZ q.1 0).im, sq_nonneg (qToZ q.1 1).im, sq_nonneg (qToZ q.1 2).im]

lemma continuous_qToZ (i : Fin 3) : Continuous (fun q : ℂ × ℂ × ℂ => qToZ q i) := by
  fin_cases i
  · exact (continuous_fst.add (continuous_fst.comp continuous_snd)).div_const 2
  · exact (continuous_fst.sub (continuous_fst.comp continuous_snd)).div_const (2 * Complex.I)
  · exact continuous_const.mul (continuous_snd.comp continuous_snd)

noncomputable def retrQS2 : C(Q, S2) where
  toFun q :=
    let r := Real.sqrt ((qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2)
    ⟨fun i => (qToZ q.1 i).re / r, by
      have hr2 : r ^ 2 = (qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2 :=
        Real.sq_sqrt (le_of_lt (qToZ_re_sq_pos q))
      have hpos : r ^ 2 ≠ 0 := ne_of_gt (by rw [hr2]; exact qToZ_re_sq_pos q)
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hr2, div_self hpos]⟩
  continuous_toFun := by
    have hre : ∀ i : Fin 3, Continuous (fun q : Q => (qToZ q.1 i).re) := fun i =>
      Complex.continuous_re.comp ((continuous_qToZ i).comp continuous_subtype_val)
    let rf : Q → ℝ := fun q =>
      Real.sqrt ((qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2)
    have hrf : Continuous rf :=
      Real.continuous_sqrt.comp ((((hre 0).pow 2).add ((hre 1).pow 2)).add ((hre 2).pow 2))
    exact (continuous_pi fun i => (hre i).div hrf
      (fun q => ne_of_gt (Real.sqrt_pos.mpr (qToZ_re_sq_pos q)))).subtype_mk _

lemma retrQS2_comp_inclS2Q : retrQS2.comp inclS2Q = ContinuousMap.id S2 := by
  ext p i
  have hz : ∀ j : Fin 3, (qToZ (inclS2Q p).1 j).re = p.1 j := by
    intro j; fin_cases j
    · change (((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I +
        ((p.1 0 : ℂ) - (p.1 1 : ℂ) * Complex.I)) / 2).re = p.1 0
      have : ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I + ((p.1 0 : ℂ) - (p.1 1 : ℂ) * Complex.I)) / 2 =
        (p.1 0 : ℂ) := by ring
      rw [this, Complex.ofReal_re]
    · change (((p.1 0 : ℂ) +
        (p.1 1 : ℂ) * Complex.I - ((p.1 0 : ℂ) - (p.1 1 : ℂ) * Complex.I)) / (2 * Complex.I)).re =
          p.1 1
      have : ((p.1 0 : ℂ) +
        (p.1 1 : ℂ) * Complex.I - ((p.1 0 : ℂ) - (p.1 1 : ℂ) * Complex.I)) / (2 * Complex.I) =
          (p.1 1 : ℂ) := by
        field_simp [Complex.I_ne_zero]; ring
      rw [this, Complex.ofReal_re]
    · change (Complex.I * (-(p.1 2 : ℂ) * Complex.I)).re = p.1 2
      have : Complex.I * (-(p.1 2 : ℂ) * Complex.I) = (p.1 2 : ℂ) := by
        calc Complex.I * (-(p.1 2 : ℂ) * Complex.I) = -(Complex.I ^ 2) * (p.1 2 : ℂ) := by ring
          _ = (p.1 2 : ℂ) := by rw [Complex.I_sq]; ring
      rw [this, Complex.ofReal_re]
  change (qToZ (inclS2Q p).1 i).re /
      Real.sqrt ((qToZ (inclS2Q p).1 0).re ^ 2 + (qToZ (inclS2Q p).1 1).re ^ 2 +
        (qToZ (inclS2Q p).1 2).re ^ 2) = p.1 i
  rw [hz 0, hz 1, hz 2, hz i, p.2, Real.sqrt_one, div_one]

lemma inclS2Q_antipodal (p : S2) : inclS2Q (antipodalS2 p) = negQ (inclS2Q p) := by
  apply Subtype.ext; ext <;> simp [inclS2Q, antipodalS2, negQ] <;> ring

lemma retrQS2_negQ (q : Q) : retrQS2 (negQ q) = antipodalS2 (retrQS2 q) := by
  apply Subtype.ext; funext i
  have hneg : ∀ j : Fin 3, (qToZ (negQ q).1 j).re = -(qToZ q.1 j).re := by
    intro j; fin_cases j
    · change ((-q.1.1 + -q.1.2.1) / 2).re = -((q.1.1 + q.1.2.1) / 2).re
      have : (-q.1.1 + -q.1.2.1) / 2 = -((q.1.1 + q.1.2.1) / 2) := by ring
      rw [this, Complex.neg_re]
    · change ((-q.1.1 - -q.1.2.1) / (2 * Complex.I)).re = -((q.1.1 - q.1.2.1) / (2 * Complex.I)).re
      have : (-q.1.1 - -q.1.2.1) / (2 * Complex.I) = -((q.1.1 - q.1.2.1) / (2 * Complex.I)) := by
        ring
      rw [this, Complex.neg_re]
    · change (Complex.I * -q.1.2.2).re = -(Complex.I * q.1.2.2).re
      rw [mul_neg, Complex.neg_re]
  dsimp [retrQS2, antipodalS2]
  rw [hneg 0, hneg 1, hneg 2, hneg i]
  simp [neg_div]

noncomputable def homotopyQ : ContinuousMap.Homotopy (inclS2Q.comp
    retrQS2) (ContinuousMap.id Q) where
  toFun p :=
    let t : ℝ := p.1
    let q := p.2
    let r2 := (qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2
    let s2 := (qToZ q.1 0).im ^ 2 + (qToZ q.1 1).im ^ 2 + (qToZ q.1 2).im ^ 2
    let lam := Real.sqrt (1 + t ^ 2 * s2) / Real.sqrt r2
    let zt : Fin 3 → ℂ := fun i =>
      ((lam * (qToZ q.1 i).re : ℝ) : ℂ) + ((t * (qToZ q.1 i).im : ℝ) : ℂ) * Complex.I
    ⟨zToQ zt, by
      have hre_im := qToZ_re_im q
      have hr2_eq : r2 = 1 + s2 := by dsimp [r2, s2]; linarith [hre_im.1]
      have hr2_pos : 0 < r2 := qToZ_re_sq_pos q
      have hs2_nn : 0 ≤ s2 := by
        dsimp [s2]; positivity
      have hlam2 : lam ^ 2 * r2 = 1 + t ^ 2 * s2 := by
        dsimp only [lam]
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hr2_pos),
          div_mul_cancel₀ _ (ne_of_gt hr2_pos)]
      have hz_sq : (zt 0) ^ 2 + (zt 1) ^ 2 + (zt 2) ^ 2 = 1 := by
        have hzt_re : ∀ i : Fin 3, (zt i).re = lam * (qToZ q.1 i).re := fun i => by simp [zt]
        have hzt_im : ∀ i : Fin 3, (zt i).im = t * (qToZ q.1 i).im := fun i => by simp [zt]
        apply Complex.ext
        · simp only [Complex.add_re, sq, Complex.mul_re, hzt_re, hzt_im, Complex.one_re]
          have : lam * (qToZ q.1 0).re * (lam * (qToZ q.1 0).re) -
            t * (qToZ q.1 0).im * (t * (qToZ q.1 0).im) +
              (lam * (qToZ q.1 1).re * (lam * (qToZ q.1 1).re) -
                t * (qToZ q.1 1).im * (t * (qToZ q.1 1).im)) +
              (lam * (qToZ q.1 2).re * (lam * (qToZ q.1 2).re) -
                t * (qToZ q.1 2).im * (t * (qToZ q.1 2).im)) =
              lam ^ 2 * r2 - t ^ 2 * s2 := by dsimp [r2, s2]; ring
          rw [this, hlam2]; ring
        · simp only [Complex.add_im, sq, Complex.mul_im, hzt_re, hzt_im, Complex.one_im]
          linear_combination 2 * lam * t * hre_im.2
      dsimp only [zToQ]
      calc (zt 0 + Complex.I * zt 1) * (zt 0 - Complex.I * zt 1) - (-Complex.I * zt 2) ^ 2
          = zt 0 ^ 2 - Complex.I ^ 2 * zt 1 ^ 2 - Complex.I ^ 2 * zt 2 ^ 2 := by ring
        _ = zt 0 ^ 2 + zt 1 ^ 2 + zt 2 ^ 2 := by rw [Complex.I_sq]; ring
        _ = 1 := hz_sq⟩
  continuous_toFun := by
    have hre : ∀ i : Fin 3, Continuous (fun p : unitInterval × Q => (qToZ p.2.1 i).re) := fun i =>
      Complex.continuous_re.comp ((continuous_qToZ i).comp (continuous_subtype_val.comp
        continuous_snd))
    have him : ∀ i : Fin 3, Continuous (fun p : unitInterval × Q => (qToZ p.2.1 i).im) := fun i =>
      Complex.continuous_im.comp ((continuous_qToZ i).comp (continuous_subtype_val.comp
        continuous_snd))
    have hct : Continuous (fun p : unitInterval × Q => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    let r2f : unitInterval × Q → ℝ := fun p =>
      (qToZ p.2.1 0).re ^ 2 + (qToZ p.2.1 1).re ^ 2 + (qToZ p.2.1 2).re ^ 2
    let s2f : unitInterval × Q → ℝ := fun p =>
      (qToZ p.2.1 0).im ^ 2 + (qToZ p.2.1 1).im ^ 2 + (qToZ p.2.1 2).im ^ 2
    have hr2c : Continuous r2f := (((hre 0).pow 2).add ((hre 1).pow 2)).add ((hre 2).pow 2)
    have hs2c : Continuous s2f := (((him 0).pow 2).add ((him 1).pow 2)).add ((him 2).pow 2)
    let lamf : unitInterval × Q → ℝ := fun p =>
      Real.sqrt (1 + (p.1 : ℝ) ^ 2 * s2f p) / Real.sqrt (r2f p)
    have hlamc : Continuous lamf :=
      (Real.continuous_sqrt.comp (continuous_const.add ((hct.pow 2).mul hs2c))).div
        (Real.continuous_sqrt.comp hr2c)
        (fun p => ne_of_gt (Real.sqrt_pos.mpr (qToZ_re_sq_pos p.2)))
    have hzc : ∀ i : Fin 3, Continuous (fun p : unitInterval × Q =>
        ((lamf p * (qToZ p.2.1 i).re : ℝ) : ℂ) +
          (((p.1 : ℝ) * (qToZ p.2.1 i).im : ℝ) : ℂ) * Complex.I) :=
      fun i => (Complex.continuous_ofReal.comp (hlamc.mul (hre i))).add
        ((Complex.continuous_ofReal.comp (hct.mul (him i))).mul continuous_const)
    exact (((hzc 0).add (continuous_const.mul (hzc 1))).prodMk
      (((hzc 0).sub (continuous_const.mul (hzc 1))).prodMk
        (continuous_const.mul (hzc 2)))).subtype_mk _
  map_zero_left q := by
    apply Subtype.ext
    dsimp [inclS2Q, retrQS2, zToQ]
    ext <;> simp [div_eq_mul_inv, mul_comm]
  map_one_left q := by
    apply Subtype.ext
    have hre_im := qToZ_re_im q
    have hr2_eq : (qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2 =
        1 + ((qToZ q.1 0).im ^ 2 + (qToZ q.1 1).im ^ 2 + (qToZ q.1 2).im ^ 2) := by
      linarith [hre_im.1]
    have hr_pos : 0 < Real.sqrt ((qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2) :=
      Real.sqrt_pos.mpr (qToZ_re_sq_pos q)
    have hlam1 : Real.sqrt (1 + (1 : ℝ) ^ 2 *
        ((qToZ q.1 0).im ^ 2 + (qToZ q.1 1).im ^ 2 + (qToZ q.1 2).im ^ 2)) /
        Real.sqrt ((qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2) = 1 := by
      rw [one_pow, one_mul, ← hr2_eq, div_self (ne_of_gt hr_pos)]
    change zToQ (fun i =>
      (((Real.sqrt (1 + (1 : ℝ) ^ 2 *
        ((qToZ q.1 0).im ^ 2 + (qToZ q.1 1).im ^ 2 + (qToZ q.1 2).im ^ 2)) /
        Real.sqrt ((qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2)) *
        (qToZ q.1 i).re : ℝ) : ℂ) + (((1 : ℝ) * (qToZ q.1 i).im : ℝ) : ℂ) * Complex.I) = q.1
    have hz_eq : (fun i =>
      (((Real.sqrt (1 + (1 : ℝ) ^ 2 *
        ((qToZ q.1 0).im ^ 2 + (qToZ q.1 1).im ^ 2 + (qToZ q.1 2).im ^ 2)) /
        Real.sqrt ((qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2)) *
        (qToZ q.1 i).re : ℝ) : ℂ) + (((1 : ℝ) * (qToZ q.1 i).im : ℝ) : ℂ) * Complex.I) =
        qToZ q.1 := by
      funext i; rw [hlam1, one_mul, one_mul, Complex.re_add_im]
    rw [hz_eq, zToQ_qToZ]

lemma homotopyQ_equivariant (t : unitInterval) (q : Q) :
    homotopyQ (t, negQ q) = negQ (homotopyQ (t, q)) := by
  have hneg : ∀ j : Fin 3, qToZ (negQ q).1 j = -(qToZ q.1 j) := by
    intro j; fin_cases j
    · change (-q.1.1 + -q.1.2.1) / 2 = -((q.1.1 + q.1.2.1) / 2); ring
    · change (-q.1.1 - -q.1.2.1) / (2 * Complex.I) = -((q.1.1 - q.1.2.1) / (2 * Complex.I)); ring
    · change Complex.I * -q.1.2.2 = -(Complex.I * q.1.2.2); ring
  apply Subtype.ext
  have hL : (homotopyQ (t, negQ q)).1 = zToQ (fun i =>
      (((Real.sqrt (1 + (t : ℝ) ^ 2 *
        ((qToZ (negQ q).1 0).im ^ 2 + (qToZ (negQ q).1 1).im ^ 2 + (qToZ (negQ q).1 2).im ^ 2)) /
        Real.sqrt ((qToZ (negQ q).1 0).re ^ 2 + (qToZ (negQ q).1 1).re ^ 2 +
          (qToZ (negQ q).1 2).re ^ 2)) *
        (qToZ (negQ q).1 i).re : ℝ) : ℂ) +
      (((t : ℝ) * (qToZ (negQ q).1 i).im : ℝ) : ℂ) * Complex.I) := rfl
  have hR : (negQ (homotopyQ (t, q))).1 =
      let z := zToQ (fun i =>
        (((Real.sqrt (1 + (t : ℝ) ^ 2 *
          ((qToZ q.1 0).im ^ 2 + (qToZ q.1 1).im ^ 2 + (qToZ q.1 2).im ^ 2)) /
          Real.sqrt ((qToZ q.1 0).re ^ 2 + (qToZ q.1 1).re ^ 2 + (qToZ q.1 2).re ^ 2)) *
          (qToZ q.1 i).re : ℝ) : ℂ) +
        (((t : ℝ) * (qToZ q.1 i).im : ℝ) : ℂ) * Complex.I)
      (-z.1, -z.2.1, -z.2.2) := rfl
  rw [hL, hR]
  dsimp only [zToQ]
  simp only [hneg, Complex.neg_re, Complex.neg_im, neg_sq, mul_neg, Complex.ofReal_neg]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

lemma continuous_quot_prod_lift {T X Y : Type} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace Y] (τ : C(X, X)) (hτ : ∀ x, τ (τ x) = x)
    (F : C(T × X, Y)) (hF : ∀ t x, F (t, τ x) = F (t, x)) :
    Continuous (fun p : T × Quot (fun a b : X => b = τ a) =>
      Quot.lift (fun x => F (p.1, x)) (fun a b hab => by subst hab; exact (hF p.1 a).symm) p.2) :=
        by
  let G : T × Quot (fun a b : X => b = τ a) → Y := fun p =>
    Quot.lift (fun x => F (p.1, x)) (fun a b hab => by subst hab; exact (hF p.1 a).symm) p.2
  rw [continuous_def]
  intro O hO
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨t₀, b₀⟩ hmem
  obtain ⟨x₀, rfl⟩ := Quot.exists_rep b₀
  have hW_open : IsOpen (F ⁻¹' O) := hO.preimage F.continuous
  have h1 : (t₀, x₀) ∈ F ⁻¹' O := hmem
  have h2 : (t₀, τ x₀) ∈ F ⁻¹' O := by change F (t₀, τ x₀) ∈ O; rw [hF]; exact hmem
  obtain ⟨A₁, B₁, hA₁, hB₁, ht₁, hx₁, hsub₁⟩ := isOpen_prod_iff.mp hW_open t₀ x₀ h1
  obtain ⟨A₂, B₂, hA₂, hB₂, ht₂, hx₂, hsub₂⟩ := isOpen_prod_iff.mp hW_open t₀ (τ x₀) h2
  let A : Set T := A₁ ∩ A₂
  let B : Set X := (B₁ ∩ τ ⁻¹' B₂) ∪ (B₂ ∩ τ ⁻¹' B₁)
  have hA_open : IsOpen A := hA₁.inter hA₂
  have hB_open : IsOpen B :=
    (hB₁.inter (hB₂.preimage τ.continuous)).union (hB₂.inter (hB₁.preimage τ.continuous))
  have hB_inv : ∀ x, x ∈ B ↔ τ x ∈ B := by
    intro x
    simp only [B, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, hτ]
    tauto
  let Bq : Set (Quot (fun a b : X => b = τ a)) := (Quot.mk _) '' B
  have hBq_open : IsOpen Bq := by
    rw [isOpen_coinduced]
    have hpre : (Quot.mk (fun a b : X => b = τ a)) ⁻¹' Bq = B := by
      ext x
      simp only [Set.mem_preimage, Bq, Set.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        rcases (quot_eq_iff_of_involution τ hτ y x).mp hyx with rfl | rfl
        · exact hy
        · exact (hB_inv x).mpr hy
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [hpre]
    exact hB_open
  refine ⟨A ×ˢ Bq, ?_, hA_open.prod hBq_open, ⟨⟨ht₁, ht₂⟩, ⟨x₀, Or.inl ⟨hx₁, hx₂⟩, rfl⟩⟩⟩
  rintro ⟨t, b⟩ ⟨⟨htA₁, htA₂⟩, ⟨x, hxB, rfl⟩⟩
  change F (t, x) ∈ O
  rcases hxB with ⟨hxB₁, _⟩ | ⟨hxB₂, _⟩
  · exact hsub₁ ⟨htA₁, hxB₁⟩
  · exact hsub₂ ⟨htA₂, hxB₂⟩

lemma isZero_singHom_X_ce_locus {k : ℕ} (hk : k ≠ 0) : IsZero (singHom X_ce.locus k) := by
  have hneg_inv : ∀ q : Q, negQ (negQ q) = q := fun q => by apply Subtype.ext; ext <;> simp [negQ]
  let fMod : C(RP2, QMod2) :=
    ⟨Quot.lift (fun p => Quot.mk _ (inclS2Q p)) (fun a b hab => by
        subst hab; rw [inclS2Q_antipodal]; exact Quot.sound (r := fun x y : Q => y = negQ x) rfl),
     continuous_quot_lift _ (continuous_quot_mk.comp inclS2Q.continuous)⟩
  let gMod : C(QMod2, RP2) :=
    ⟨Quot.lift (fun q => Quot.mk _ (retrQS2 q)) (fun a b hab => by
        subst hab; rw [retrQS2_negQ]; exact Quot.sound (r :=
          fun x y : S2 => y = antipodalS2 x) rfl),
     continuous_quot_lift _ (continuous_quot_mk.comp retrQS2.continuous)⟩
  have hgf : ContinuousMap.Homotopy (gMod.comp fMod) (ContinuousMap.id RP2) := by
    have heq : gMod.comp fMod = ContinuousMap.id RP2 := by
      ext b; obtain ⟨p, rfl⟩ := Quot.exists_rep b
      change Quot.mk _ (retrQS2 (inclS2Q p)) = Quot.mk _ p
      have := congrFun (congrArg DFunLike.coe retrQS2_comp_inclS2Q) p
      simpa using congrArg (Quot.mk _) this
    rw [heq]; exact ContinuousMap.Homotopy.refl _
  let Fup : C(unitInterval × Q, QMod2) :=
    ⟨fun p => Quot.mk _ (homotopyQ p), continuous_quot_mk.comp homotopyQ.continuous⟩
  have hFup : ∀ t q, Fup (t, negQ q) = Fup (t, q) := fun t q => by
    change Quot.mk _ (homotopyQ (t, negQ q)) = Quot.mk _ (homotopyQ (t, q))
    rw [homotopyQ_equivariant]
    exact (Quot.sound (r := fun x y : Q => y = negQ x) rfl).symm
  let HMod : ContinuousMap.Homotopy (fMod.comp gMod) (ContinuousMap.id QMod2) :=
    { toFun := fun p =>
        Quot.lift (fun q => Fup (p.1, q)) (fun a b hab => by subst hab; exact (hFup p.1 a).symm) p.2
      continuous_toFun := continuous_quot_prod_lift negQ hneg_inv Fup hFup
      map_zero_left := fun b => by
        obtain ⟨q, rfl⟩ := Quot.exists_rep b
        exact congrArg (Quot.mk (fun x y : Q => y = negQ x)) (homotopyQ.map_zero_left q)
      map_one_left := fun b => by
        obtain ⟨q, rfl⟩ := Quot.exists_rep b
        exact congrArg (Quot.mk (fun x y : Q => y = negQ x)) (homotopyQ.map_one_left q) }
  have e1 := homotopyEquiv_singHomIso gMod fMod HMod hgf k
  let eHomeo := QMod2HomeoLocus
  let eH_to : C(QMod2, X_ce.locus) := ⟨eHomeo, eHomeo.continuous⟩
  let eH_inv : C(X_ce.locus, QMod2) := ⟨eHomeo.symm, eHomeo.symm.continuous⟩
  have e2 := homotopyEquiv_singHomIso eH_to eH_inv
    (by
      have : eH_inv.comp eH_to = ContinuousMap.id QMod2 := by
        apply ContinuousMap.ext; intro x; exact eHomeo.left_inv x
      rw [this]; exact ContinuousMap.Homotopy.refl _)
    (by
      have : eH_to.comp eH_inv = ContinuousMap.id X_ce.locus := by
        apply ContinuousMap.ext; intro x; exact eHomeo.right_inv x
      rw [this]; exact ContinuousMap.Homotopy.refl _) k
  exact IsZero.of_iso (isZero_singHom_RP2 k hk) (e2.symm ≪≫ e1)

lemma pathConnectedSpace_X_ce_locus : PathConnectedSpace X_ce.locus := by
  have hS2_pc : PathConnectedSpace S2 := by
    let p_mid : S2 := (inclS1U2V2 ⟨1, norm_one⟩).1
    obtain ⟨pU, ⟨HU⟩⟩ := contractible_U2
    obtain ⟨pV, ⟨HV⟩⟩ := contractible_V2
    have hjoin_U : ∀ p : ↥U2, Joined p.1 pU.1 := fun p =>
      ⟨{ toFun := fun t => (HU (t, p)).1
         continuous_toFun :=
           continuous_subtype_val.comp (HU.continuous.comp (continuous_id.prodMk continuous_const))
         source' := congrArg Subtype.val (HU.map_zero_left p)
         target' := congrArg Subtype.val (HU.map_one_left p) }⟩
    have hjoin_V : ∀ p : ↥V2, Joined p.1 pV.1 := fun p =>
      ⟨{ toFun := fun t => (HV (t, p)).1
         continuous_toFun :=
           continuous_subtype_val.comp (HV.continuous.comp (continuous_id.prodMk continuous_const))
         source' := congrArg Subtype.val (HV.map_zero_left p)
         target' := congrArg Subtype.val (HV.map_one_left p) }⟩
    have hmid_U : p_mid ∈ U2 := (inclS1U2V2 ⟨1, norm_one⟩).2.1
    have hmid_V : p_mid ∈ V2 := (inclS1U2V2 ⟨1, norm_one⟩).2.2
    have hUV : Joined pU.1 pV.1 :=
      (hjoin_U ⟨p_mid, hmid_U⟩).symm.trans (hjoin_V ⟨p_mid, hmid_V⟩)
    have hjoin_all : ∀ p : S2, Joined pU.1 p := fun p => by
      by_cases h : p ∈ U2
      · exact (hjoin_U ⟨p, h⟩).symm
      · have hv : p ∈ V2 := by
          have := U2_union_V2; rw [Set.ext_iff] at this
          exact (this p).mpr trivial |>.resolve_left h
        exact hUV.trans (hjoin_V ⟨p, hv⟩).symm
    exact ⟨⟨pU.1⟩, fun a b => (hjoin_all a).symm.trans (hjoin_all b)⟩
  have hQ_pc : PathConnectedSpace Q := by
    let q0 : Q := inclS2Q ⟨![0, 0, 1], by simp⟩
    have hjoin : ∀ q : Q, Joined q0 q := fun q =>
      ((hS2_pc.joined ⟨![0, 0, 1], by simp⟩ (retrQS2 q)).map inclS2Q.continuous).trans
        ⟨{ toFun := fun t => homotopyQ (t, q)
           continuous_toFun := homotopyQ.continuous.comp (continuous_id.prodMk continuous_const)
           source' := homotopyQ.map_zero_left q
           target' := homotopyQ.map_one_left q }⟩
    exact ⟨⟨q0⟩, fun a b => (hjoin a).symm.trans (hjoin b)⟩
  let piQMap : C(Q, X_ce.locus) :=
    ⟨fun q => ⟨piQFun q.1, piQFun_mem_locus q⟩,
     (piQFun_continuous.comp continuous_subtype_val).subtype_mk (fun q => piQFun_mem_locus q)⟩
  have hsurj : Function.Surjective piQMap := fun x => by
    obtain ⟨q, hq⟩ := (mem_X_ce_locus_iff x.1).mp x.2
    exact ⟨q, Subtype.ext hq⟩
  have hq0 : Q := inclS2Q ⟨![0, 0, 1], by simp⟩
  refine ⟨⟨piQMap hq0⟩, fun x y => ?_⟩
  obtain ⟨qx, rfl⟩ := hsurj x
  obtain ⟨qy, rfl⟩ := hsurj y
  exact (hQ_pc.joined qx qy).map piQMap.continuous

lemma isEquivariantlyFormal_X_ce : IsEquivariantlyFormal X_ce.locus X_ce.act := by
  intro k
  rw [singularCohomology_surjective_iff_homology_injective]
  by_cases hk : k = 0
  · subst hk
    have := pathConnectedSpace_X_ce_locus
    exact singHom_zero_injective_of_pathConnected (fiberIncl X_ce.locus X_ce.act)
  · have hZ : IsZero (singHom X_ce.locus k) := isZero_singHom_X_ce_locus hk
    intro a b _
    have ha : a = 0 := by simpa using congrArg (fun m => m a) (hZ.eq_of_src (𝟙 _) 0)
    have hb : b = 0 := by simpa using congrArg (fun m => m b) (hZ.eq_of_src (𝟙 _) 0)
    rw [ha, hb]

/-! Non-formality of `X_ce^{μ₂}`: `S¹ ↪ X_ce^{μ₂}` is a retract whose Borel image factors
    through `ECStarMod2` -/

lemma fixedLocus_X_ce_two_coords (x : fixedLocus X_ce 2) :
    x.1.1 3 = 0 ∧ x.1.1 4 = 0 ∧
      ((x.1.1 2 = 0 ∧ x.1.1 0 * x.1.1 1 = 1) ∨ (x.1.1 2 = -1 ∧ x.1.1 0 = 0 ∧ x.1.1 1 = 0)) := by
  have hneg := congrFun (congrArg (fun y : X_ce.locus => y.1) (x.2 (-1) (by simp)))
  have hd : x.1.1 3 = 0 := by
    have h3 := hneg 3
    change (evalAct actPoly_ce (-1) x.1.1) 3 = x.1.1 3 at h3
    rw [evalAct_ce_apply] at h3
    simp at h3
    have h2 : (2 : ℂ) * x.1.1 3 = 0 := by linear_combination -h3
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have he : x.1.1 4 = 0 := by
    have h4 := hneg 4
    change (evalAct actPoly_ce (-1) x.1.1) 4 = x.1.1 4 at h4
    rw [evalAct_ce_apply] at h4
    simp at h4
    have h2 : (2 : ℂ) * x.1.1 4 = 0 := by linear_combination -h4
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hf1 : x.1.1 0 * x.1.1 1 - (x.1.1 2 + 1) ^ 2 = 0 := by
    simpa [f1_ce] using x.1.2 f1_ce f1_mem_I_ce
  have hf2 : x.1.1 0 * x.1.1 2 - x.1.1 3 ^ 2 = 0 := by
    simpa [f2_ce] using x.1.2 f2_ce f2_mem_I_ce
  have hf3 : x.1.1 1 * x.1.1 2 - x.1.1 4 ^ 2 = 0 := by
    simpa [f3_ce] using x.1.2 f3_ce f3_mem_I_ce
  have hf6 : x.1.1 3 * x.1.1 4 - x.1.1 2 * (x.1.1 2 + 1) = 0 := by
    simpa [f6_ce] using x.1.2 f6_ce f6_mem_I_ce
  rw [hd] at hf2 hf6
  rw [he] at hf3 hf6
  have hmul0 : x.1.1 2 * (x.1.1 2 + 1) = 0 := by linear_combination -hf6
  refine ⟨hd, he, ?_⟩
  rcases mul_eq_zero.mp hmul0 with hc0 | hc1
  · left; refine ⟨hc0, ?_⟩; rw [hc0] at hf1; linear_combination hf1
  · right
    have hcm1 : x.1.1 2 = -1 := by linear_combination hc1
    rw [hcm1] at hf2 hf3
    exact ⟨hcm1, by linear_combination -hf2, by linear_combination -hf3⟩

lemma not_isEquivariantlyFormal_fixedLocus_X_ce_two :
    ¬ IsEquivariantlyFormal (fixedLocus X_ce 2) (fixedAct X_ce 2) := by
  intro hform
  have hinj1 : Function.Injective (singHomMap (fiberIncl (fixedLocus X_ce 2)
    (fixedAct X_ce 2)) 1) :=
    (singularCohomology_surjective_iff_homology_injective _ 1).mp (hform 1)
  have hj_loc : ∀ z : S1, (![z.1, z.1⁻¹, 0, 0, 0] : Fin 5 → ℂ) ∈ X_ce.locus := by
    intro z
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self z.1
    have hw2 : w ^ 2 = z.1 := by rw [sq]; exact hw.symm
    have hw_ne : w ≠ 0 := by
      intro h; rw [h, zero_pow (by norm_num)] at hw2; exact S1_ne_zero z hw2.symm
    have hq : piQFun (w, w⁻¹, 0) = ![z.1, z.1⁻¹, 0, 0, 0] := by
      funext i; fin_cases i <;> simp [piQFun, hw2, inv_pow]
    rw [← hq]
    exact piQFun_mem_locus ⟨(w, w⁻¹, 0), by simp [mul_inv_cancel₀ hw_ne]⟩
  have hj_fix : ∀ (z : S1) (t : ℂˣ), t ^ 2 = 1 →
      X_ce.act t ⟨![z.1, z.1⁻¹, 0, 0, 0], hj_loc z⟩ = ⟨![z.1, z.1⁻¹, 0, 0, 0], hj_loc z⟩ := by
    intro z t ht
    apply Subtype.ext
    change evalAct actPoly_ce t ![z.1, z.1⁻¹, 0, 0, 0] = ![z.1, z.1⁻¹, 0, 0, 0]
    rw [evalAct_ce_apply]
    have ht2 : (t : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, ht, Units.val_one]
    funext i; fin_cases i <;> simp [ht2]
  let jMap : C(S1, fixedLocus X_ce 2) :=
    { toFun := fun z => ⟨⟨![z.1, z.1⁻¹, 0, 0, 0], hj_loc z⟩, hj_fix z⟩
      continuous_toFun :=
        ((continuous_pi fun i => by
          fin_cases i
          · exact continuous_subtype_val
          · exact continuous_subtype_val.inv₀ S1_ne_zero
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const).subtype_mk hj_loc).subtype_mk hj_fix }
  have ha_ne_of_c0 : ∀ x : fixedLocus X_ce 2, x.1.1 2 = 0 → x.1.1 0 ≠ 0 := by
    intro x hc0 ha0
    rcases (fixedLocus_X_ce_two_coords x).2.2 with ⟨_, hab⟩ | ⟨hcm1, _, _⟩
    · rw [ha0, zero_mul] at hab; norm_num at hab
    · rw [hc0] at hcm1; norm_num at hcm1
  let rFun : fixedLocus X_ce 2 → S1 := fun x =>
    if h : x.1.1 2 = 0 then
      ⟨x.1.1 0 / (‖x.1.1 0‖ : ℂ), by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (ha_ne_of_c0 x h))]⟩
    else ⟨1, norm_one⟩
  have hr_cont : Continuous rFun := by
    classical
    rw [continuous_def]
    intro O hO
    let W0 : Set (fixedLocus X_ce 2) := { x | ‖x.1.1 2‖ < (1 / 2 : ℝ) }
    let W1 : Set (fixedLocus X_ce 2) := { x | (1 / 2 : ℝ) < ‖x.1.1 2‖ }
    have hW0_open : IsOpen W0 :=
      isOpen_lt ((((continuous_apply (2 : Fin 5)).comp continuous_subtype_val).comp
        continuous_subtype_val).norm)
        continuous_const
    have hW1_open : IsOpen W1 :=
      isOpen_lt continuous_const
        ((((continuous_apply (2 : Fin 5)).comp continuous_subtype_val).comp
          continuous_subtype_val).norm)
    have hW0_iff : ∀ x, x ∈ W0 ↔ x.1.1 2 = 0 := by
      intro x
      rcases (fixedLocus_X_ce_two_coords x).2.2 with ⟨hc0, _⟩ | ⟨hcm1, _, _⟩
      · simp [W0, hc0]
      · simp [W0, hcm1]; norm_num
    have hW1_iff : ∀ x, x ∈ W1 ↔ x.1.1 2 ≠ 0 := by
      intro x
      rcases (fixedLocus_X_ce_two_coords x).2.2 with ⟨hc0, _⟩ | ⟨hcm1, _, _⟩
      · simp [W1, hc0]
      · simp [W1, hcm1]; norm_num
    let r0 : C(↥W0, S1) :=
      { toFun := fun x => ⟨x.1.1.1 0 / (‖x.1.1.1 0‖ : ℂ), by
          have ha := ha_ne_of_c0 x.1 ((hW0_iff x.1).mp x.2)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr ha)]⟩
        continuous_toFun := by
          have h0c : Continuous (fun x : ↥W0 => x.1.1.1 0) :=
            (((continuous_apply (0 : Fin 5)).comp continuous_subtype_val).comp
              continuous_subtype_val).comp continuous_subtype_val
          exact (h0c.div (Complex.continuous_ofReal.comp h0c.norm) (fun x =>
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
              (ha_ne_of_c0 x.1 ((hW0_iff x.1).mp x.2))))).subtype_mk (fun x => by
            have ha := ha_ne_of_c0 x.1 ((hW0_iff x.1).mp x.2)
            change ‖x.1.1.1 0 / (‖x.1.1.1 0‖ : ℂ)‖ = 1
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr ha)]) }
    have hpre : rFun ⁻¹' O =
        ((Subtype.val : ↥W0 → fixedLocus X_ce 2) '' (r0 ⁻¹' O)) ∪
          (if (⟨1, norm_one⟩ : S1) ∈ O then W1 else ∅) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
      by_cases hc : x.1.1 2 = 0
      · have hx0 : x ∈ W0 := (hW0_iff x).mpr hc
        have hx1 : x ∉ W1 := fun h => ((hW1_iff x).mp h) hc
        constructor
        · intro hmem; left; refine ⟨x, hx0, ?_, rfl⟩
          dsimp [rFun] at hmem; rw [dif_pos hc] at hmem; exact hmem
        · rintro (⟨y, hy0, hymem, rfl⟩ | h2)
          · dsimp [rFun]; rw [dif_pos hc]; exact hymem
          · split_ifs at h2 with hO1
            · exact absurd h2 hx1
            · exact h2.elim
      · have hx0 : x ∉ W0 := fun h => hc ((hW0_iff x).mp h)
        have hx1 : x ∈ W1 := (hW1_iff x).mpr hc
        dsimp [rFun]; rw [dif_neg hc]
        constructor
        · intro hmem; right; rw [if_pos hmem]; exact hx1
        · rintro (⟨y, hy0, _, rfl⟩ | h2)
          · exact absurd hy0 hx0
          · split_ifs at h2 with hO1
            · exact hO1
            · exact h2.elim
    rw [hpre]
    apply IsOpen.union
    · exact hW0_open.isOpenMap_subtype_val _ (hO.preimage r0.continuous)
    · split_ifs
      · exact hW1_open
      · exact isOpen_empty
  let rMap : C(fixedLocus X_ce 2, S1) := ⟨rFun, hr_cont⟩
  have hrj : rMap.comp jMap = ContinuousMap.id S1 := by
    ext z
    change (rFun (jMap z)).1 = z.1
    dsimp only [rFun]
    have hc0 : (jMap z).1.1 2 = 0 := rfl
    rw [dif_pos hc0]
    change z.1 / (‖z.1‖ : ℂ) = z.1
    simp [z.2]
  have hsqrt_unit : ∀ z : S1, ∃ w : ℂˣ, (w : ℂ) ^ 2 = z.1 := by
    intro z
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self z.1
    have hw2 : w ^ 2 = z.1 := by rw [sq]; exact hw.symm
    have hw_ne : w ≠ 0 := by
      intro h; rw [h, zero_pow (by norm_num)] at hw2; exact S1_ne_zero z hw2.symm
    exact ⟨Units.mk0 w hw_ne, hw2⟩
  let gFun : S1 → ECStarMod2 := fun z =>
    Quot.mk _ (smulECStar (hsqrt_unit z).choose⁻¹ e0ECStar)
  have hg_eq : ∀ (z : S1) (w : ℂˣ), (w : ℂ) ^ 2 = z.1 →
      gFun z = Quot.mk _ (smulECStar w⁻¹ e0ECStar) := by
    intro z w hw
    dsimp only [gFun]
    set w0 := (hsqrt_unit z).choose
    have hw0 : (w0 : ℂ) ^ 2 = z.1 := (hsqrt_unit z).choose_spec
    have hsq : (w0 : ℂ) ^ 2 = (w : ℂ) ^ 2 := hw0.trans hw.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · have : w0 = w := Units.ext h
      rw [this]
    · have hunit : w0⁻¹ = (-1 : ℂˣ) * w⁻¹ := by
        apply Units.ext
        have h1 : (w0 : ℂ) * ((w0⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv w0
        have h2 : (w : ℂ) * ((w⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv w
        change ((w0⁻¹ : ℂˣ) : ℂ) = (-1 : ℂ) * ((w⁻¹ : ℂˣ) : ℂ)
        apply mul_left_cancel₀ w.ne_zero
        calc (w : ℂ) * ((w0⁻¹ : ℂˣ) : ℂ) = -((w0 : ℂ) * ((w0⁻¹ : ℂˣ) : ℂ)) := by rw [h]; ring
          _ = -1 := by rw [h1]
          _ = (w : ℂ) * ((-1 : ℂ) * ((w⁻¹ : ℂˣ) : ℂ)) := by linear_combination h2
      have hsmul : smulECStar w0⁻¹ e0ECStar = smulECStar (-1) (smulECStar w⁻¹ e0ECStar) := by
        apply Subtype.ext
        change ((w0⁻¹ : ℂˣ) : ℂ) • e0ECStar.1 = ((-1 : ℂˣ) : ℂ) • (((w⁻¹ : ℂˣ) : ℂ) • e0ECStar.1)
        rw [hunit, Units.val_mul, mul_smul]
      rw [hsmul]
      exact (Quot.sound (r := fun a c : ECStar => c = smulECStar (-1) a) rfl).symm
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨w₀, hw₀⟩ := hsqrt_unit z₀
    let N : Set S1 := { z | z.1 / z₀.1 ∈ Complex.slitPlane }
    have hN_open : IsOpen N :=
      Complex.isOpen_slitPlane.preimage (continuous_subtype_val.div_const _)
    have hz₀_N : z₀ ∈ N := by
      change z₀.1 / z₀.1 ∈ Complex.slitPlane
      rw [div_self (S1_ne_zero z₀)]
      exact Complex.one_mem_slitPlane
    let locF : S1 → ECStarMod2 := fun z =>
      let c : ℂ := ((w₀⁻¹ : ℂˣ) : ℂ) * Complex.exp (-Complex.log (z.1 / z₀.1) / 2)
      Quot.mk _ ⟨c • e0ECStar.1, fun h => e0ECStar.2 ((smul_eq_zero.mp h).resolve_left
        (mul_ne_zero w₀⁻¹.ne_zero (Complex.exp_ne_zero _)))⟩
    have hloc_eq : ∀ z ∈ N, gFun z = locF z := by
      intro z _
      let w_val : ℂ := (w₀ : ℂ) * Complex.exp (Complex.log (z.1 / z₀.1) / 2)
      have hw_ne : w_val ≠ 0 := mul_ne_zero w₀.ne_zero (Complex.exp_ne_zero _)
      let w : ℂˣ := Units.mk0 w_val hw_ne
      have hw2 : (w : ℂ) ^ 2 = z.1 := by
        change ((w₀ : ℂ) * Complex.exp (Complex.log (z.1 / z₀.1) / 2)) ^ 2 = z.1
        rw [mul_pow, ← Complex.exp_nat_mul]
        have h2 : (2 : ℕ) * (Complex.log (z.1 / z₀.1) / 2) = Complex.log (z.1 / z₀.1) := by
          push_cast; ring
        rw [h2, Complex.exp_log (div_ne_zero (S1_ne_zero z) (S1_ne_zero z₀)), hw₀,
          mul_div_cancel₀ _ (S1_ne_zero z₀)]
      rw [hg_eq z w hw2]
      dsimp only [locF, smulECStar]
      congr 1; apply Subtype.ext
      have hwinv : ((w⁻¹ : ℂˣ) : ℂ) =
        ((w₀⁻¹ : ℂˣ) : ℂ) * Complex.exp (-Complex.log (z.1 / z₀.1) / 2) := by
        apply mul_left_cancel₀ w.ne_zero
        rw [Units.mul_inv]
        symm
        change ((w₀ : ℂ) * Complex.exp (Complex.log (z.1 / z₀.1) / 2)) *
          (((w₀⁻¹ : ℂˣ) : ℂ) * Complex.exp (-Complex.log (z.1 / z₀.1) / 2)) = 1
        have h1 : (w₀ : ℂ) * ((w₀⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv w₀
        have h2 : Complex.exp (Complex.log (z.1 / z₀.1) / 2) *
            Complex.exp (-Complex.log (z.1 / z₀.1) / 2) = 1 := by
          rw [← Complex.exp_add]
          have : Complex.log (z.1 / z₀.1) / 2 + -Complex.log (z.1 / z₀.1) / 2 = 0 := by ring
          rw [this, Complex.exp_zero]
        calc ((w₀ : ℂ) * Complex.exp (Complex.log (z.1 / z₀.1) / 2)) *
              (((w₀⁻¹ : ℂˣ) : ℂ) * Complex.exp (-Complex.log (z.1 / z₀.1) / 2))
            = ((w₀ : ℂ) * ((w₀⁻¹ : ℂˣ) : ℂ)) *
              (Complex.exp (Complex.log (z.1 / z₀.1) / 2) * Complex.exp (-Complex.log
                (z.1 / z₀.1) / 2)) := by ring
          _ = 1 := by rw [h1, h2, mul_one]
      change ((w⁻¹ : ℂˣ) : ℂ) • e0ECStar.1 =
        (((w₀⁻¹ : ℂˣ) : ℂ) * Complex.exp (-Complex.log (z.1 / z₀.1) / 2)) • e0ECStar.1
      rw [hwinv]
    have hloc_ca : ContinuousAt locF z₀ := by
      have hlog_ca : ContinuousAt (fun z : S1 => Complex.log (z.1 / z₀.1)) z₀ :=
        ContinuousAt.comp (f := fun z : S1 => z.1 / z₀.1) (g := Complex.log)
          (Complex.hasDerivAt_log hz₀_N).continuousAt
          (continuous_subtype_val.div_const z₀.1).continuousAt
      have hc_ca : ContinuousAt (fun z : S1 =>
          ((w₀⁻¹ : ℂˣ) : ℂ) * Complex.exp (-Complex.log (z.1 / z₀.1) / 2)) z₀ :=
        continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp (hlog_ca.neg.div_const 2))
      have hsm_ca : ContinuousAt (fun z : S1 =>
          (((w₀⁻¹ : ℂˣ) : ℂ) * Complex.exp (-Complex.log (z.1 / z₀.1) / 2)) • e0ECStar.1) z₀ :=
        hc_ca.smul continuousAt_const
      have hsub_ca : ContinuousAt (fun z : S1 =>
          (⟨(((w₀⁻¹ : ℂˣ) : ℂ) * Complex.exp (-Complex.log (z.1 / z₀.1) / 2)) • e0ECStar.1,
            fun h => e0ECStar.2 ((smul_eq_zero.mp h).resolve_left
              (mul_ne_zero w₀⁻¹.ne_zero (Complex.exp_ne_zero _)))⟩ : ECStar)) z₀ :=
        tendsto_subtype_rng.mpr hsm_ca
      exact (continuous_quot_mk.continuousAt).comp hsub_ca
    exact hloc_ca.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨N, hN_open.mem_nhds hz₀_N, fun z hz => (hloc_eq z hz).symm⟩)
  let gMap : C(S1, ECStarMod2) := ⟨gFun, hg_cont⟩
  let j1 : fixedLocus X_ce 2 := jMap ⟨1, norm_one⟩
  let pMap : C(ECStarMod2, BorelSpace (fixedLocus X_ce 2) (fixedAct X_ce 2)) :=
    { toFun := Quot.lift (fun ξ : ECStar => Quot.mk _ (ξ, j1)) fun ξ₁ ξ₂ h => by
        subst h
        have hfix : fixedAct X_ce 2 (-1) j1 = j1 := Subtype.ext (j1.2 (-1) (by simp))
        exact Quot.sound (r := fun a b => ∃ t : ℂˣ, b = (smulECStar t a.1, fixedAct X_ce 2 t a.2))
          ⟨-1, by rw [hfix]⟩
      continuous_toFun := continuous_quot_lift _
        (continuous_quot_mk.comp (continuous_id.prodMk continuous_const)) }
  have hfactor : (fiberIncl (fixedLocus X_ce 2) (fixedAct X_ce 2)).comp jMap = pMap.comp gMap := by
    ext z
    obtain ⟨w, hw⟩ := hsqrt_unit z
    change Quot.mk _ (e0ECStar, jMap z) = pMap (gFun z)
    rw [hg_eq z w hw]
    change Quot.mk _ (e0ECStar, jMap z) = Quot.mk _ (smulECStar w⁻¹ e0ECStar, j1)
    have hact_j1 : fixedAct X_ce 2 w j1 = jMap z := by
      apply Subtype.ext; apply Subtype.ext
      change evalAct actPoly_ce w ![1, 1⁻¹, 0, 0, 0] = ![z.1, z.1⁻¹, 0, 0, 0]
      rw [evalAct_ce_apply]
      have hwinv2 : ((w⁻¹ : ℂˣ) : ℂ) ^ 2 = z.1⁻¹ := by
        have h1 : (w : ℂ) ^ 2 * ((w⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
          rw [← mul_pow, Units.mul_inv, one_pow]
        rw [hw] at h1
        apply mul_left_cancel₀ (S1_ne_zero z)
        rw [h1, mul_inv_cancel₀ (S1_ne_zero z)]
      funext i; fin_cases i <;> simp [hw]
    have hsmul_e0 : smulECStar w (smulECStar w⁻¹ e0ECStar) = e0ECStar := by
      apply Subtype.ext
      change (w : ℂ) • (((w⁻¹ : ℂˣ) : ℂ) • e0ECStar.1) = e0ECStar.1
      rw [← mul_smul, Units.mul_inv, one_smul]
    exact (Quot.sound (r := fun a b => ∃ t : ℂˣ, b = (smulECStar t a.1, fixedAct X_ce 2 t a.2))
      ⟨w, by rw [hsmul_e0, hact_j1]⟩).symm
  obtain ⟨α, hα⟩ := nontrivial_singHom_S1_one
  have hjα_ne : singHomMap jMap 1 α ≠ 0 := by
    intro h0
    have := congrArg (singHomMap rMap 1) h0
    rw [map_zero, ← ModuleCat.comp_apply, ← singHomMap_comp, hrj, singHomMap_id] at this
    exact hα (by simpa using this)
  have hfib_zero : singHomMap (fiberIncl (fixedLocus X_ce 2) (fixedAct X_ce 2)) 1
      (singHomMap jMap 1 α) = 0 := by
    rw [← ModuleCat.comp_apply, ← singHomMap_comp, hfactor, singHomMap_comp, ModuleCat.comp_apply]
    have hg0 : singHomMap gMap 1 α = 0 := by
      simpa using congrArg (fun m => m (singHomMap gMap 1 α))
        (isZero_singHom_ECStarMod2_one.eq_of_src (𝟙 _) 0)
    rw [hg0, map_zero]
  have hjα_0 : singHomMap jMap 1 α = 0 := hinj1 (hfib_zero.trans (map_zero _).symm)
  exact hjα_ne hjα_0

theorem disproof_body :
    ¬ (∀ (X : AffineCStarVariety) (m : ℕ),
        X.I.IsPrime → X.IsSmooth → 0 < m →
        IsEquivariantlyFormal X.locus X.act →
        IsEquivariantlyFormal (fixedLocus X m) (fixedAct X m)) := fun h =>
  not_isEquivariantlyFormal_fixedLocus_X_ce_two
    (h X_ce 2 isPrime_I_ce isSmooth_X_ce (by norm_num) isEquivariantlyFormal_X_ce)

end OMA.Mo319125Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319125.main) :=
  OMA.Mo319125Proof.disproof_body
