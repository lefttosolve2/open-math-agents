import OMAStatements.S_mo_495171
import Mathlib.Tactic

namespace OMA.P_mo_495171

open CategoryTheory OMA.S_mo_495171

noncomputable section

private def fiberCast (E : VBun) {x y : E.base} (h : x = y) : E.fiber x →ₗ[ℝ] E.fiber y :=
  h ▸ LinearMap.id

private lemma fiberCast_heq (E : VBun) {x y : E.base} (h : x = y) (v : E.fiber x) :
    HEq (fiberCast E h v) v := by
  subst h; rfl

private lemma fiberMap_fiberCast {E₁ E₂ : VBun} (χ : E₁ ⟶ E₂) {x y : E₁.base} (h : x = y)
    (v : E₁.fiber x) : HEq (χ.fiberMap y (fiberCast E₁ h v)) (χ.fiberMap x v) := by
  subst h; rfl

private def pullbackVBun {R : TopCat.{0}} (E : VBun) (f : R ⟶ E.base) : VBun where
  base := R
  rank := E.rank
  fiber := Bundle.Pullback (f : R → E.base) E.fiber
  fiberAdd x := E.fiberAdd (f x)
  fiberMod x := E.fiberMod (f x)
  fiberTop x := E.fiberTop (f x)
  totalTop := pullbackTopology (Fin E.rank → ℝ) E.fiber (f : R → E.base)
  fiberBundle :=
    letI : ∀ b : E.base, Nonempty (E.fiber b) := fun _ => ⟨0⟩
    FiberBundle.pullback (F := Fin E.rank → ℝ) (E := E.fiber) f.hom
  vectorBundle :=
    letI : ∀ b : E.base, Nonempty (E.fiber b) := fun _ => ⟨0⟩
    VectorBundle.pullback ℝ (F := Fin E.rank → ℝ) (E := E.fiber) f.hom

private def pullbackLift {R : TopCat.{0}} (E : VBun) (f : R ⟶ E.base) :
    pullbackVBun E f ⟶ E where
  base := f
  fiberMap _ := LinearMap.id
  continuous_toTotalSpace :=
    Pullback.continuous_lift (F := Fin E.rank → ℝ) (E := E.fiber) (f : R → E.base)

private def pullbackFactor {R : TopCat.{0}} {E' E : VBun} (f : R ⟶ E.base)
    (g : E'.base ⟶ R) (ψ : E' ⟶ E) (h : g ≫ f = ψ.base) :
    E' ⟶ pullbackVBun E f where
  base := g
  fiberMap x :=
    (fiberCast E (congrFun (congrArg (fun k : E'.base ⟶ E.base => (k : E'.base → E.base)) h.symm) x)).comp
      (ψ.fiberMap x)
  continuous_toTotalSpace := by
    have hproj : Continuous (fun p : Bundle.TotalSpace (Fin E'.rank → ℝ) E'.fiber => g p.proj) :=
      g.hom.continuous.comp (FiberBundle.continuous_proj (Fin E'.rank → ℝ) E'.fiber)
    have hlift : Continuous (fun p : Bundle.TotalSpace (Fin E'.rank → ℝ) E'.fiber =>
        Bundle.TotalSpace.mk' (Fin E.rank → ℝ) (f (g p.proj))
          (fiberCast E (congrFun (congrArg (fun k : E'.base ⟶ E.base => (k : E'.base → E.base)) h.symm) p.proj)
            (ψ.fiberMap p.proj p.2))) := by
      have heq : (fun p : Bundle.TotalSpace (Fin E'.rank → ℝ) E'.fiber =>
          Bundle.TotalSpace.mk' (Fin E.rank → ℝ) (f (g p.proj))
            (fiberCast E (congrFun (congrArg (fun k : E'.base ⟶ E.base => (k : E'.base → E.base)) h.symm) p.proj)
              (ψ.fiberMap p.proj p.2))) =
          fun p => Bundle.TotalSpace.mk' (Fin E.rank → ℝ) (ψ.base p.proj) (ψ.fiberMap p.proj p.2) := by
        funext p
        rcases ψ with ⟨b, fm, hc⟩
        dsimp at h ⊢
        subst h
        rfl
      rw [heq]
      exact ψ.continuous_toTotalSpace
    exact (inducing_pullbackTotalSpaceEmbedding (F := Fin E.rank → ℝ) (E := E.fiber) (f : R → E.base)).continuous_iff.mpr
      (hproj.prodMk hlift)

private lemma hom_ext {E₁ E₂ : VBun} {φ ψ : VBun.Hom E₁ E₂}
    (hb : φ.base = ψ.base)
    (hf : ∀ x v, HEq (φ.fiberMap x v) (ψ.fiberMap x v)) : φ = ψ := by
  cases φ with | mk b1 f1 c1 =>
  cases ψ with | mk b2 f2 c2 =>
  dsimp at hb
  subst hb
  congr 1
  funext x
  ext v
  exact eq_of_heq (hf x v)

private lemma pullbackFactor_comp {R : TopCat.{0}} {E' E : VBun} (f : R ⟶ E.base)
    (g : E'.base ⟶ R) (ψ : E' ⟶ E) (h : g ≫ f = ψ.base) :
    pullbackFactor f g ψ h ≫ pullbackLift E f = ψ := by
  apply hom_ext h
  intro x v
  dsimp [CategoryStruct.comp, pullbackLift, pullbackFactor]
  exact fiberCast_heq E _ (ψ.fiberMap x v)

private lemma pullbackFactor_unique {R : TopCat.{0}} {E' E : VBun} (f : R ⟶ E.base)
    (g : E'.base ⟶ R) (ψ : E' ⟶ E) (h : g ≫ f = ψ.base)
    (χ : E' ⟶ pullbackVBun E f) (hbase : χ.base = g) (hcomp : χ ≫ pullbackLift E f = ψ) :
    χ = pullbackFactor f g ψ h := by
  apply hom_ext hbase
  intro x v
  have h1 : HEq ((χ ≫ pullbackLift E f).fiberMap x v) (ψ.fiberMap x v) := by
    rw [hcomp]
  dsimp [CategoryStruct.comp, pullbackLift, pullbackFactor] at h1 ⊢
  exact h1.trans (fiberCast_heq E _ (ψ.fiberMap x v)).symm

private lemma homLift_eq {R S : TopCat.{0}} {a b : VBun} {f : R ⟶ S} {φ : a ⟶ b}
    (h : VBun.U.IsHomLift f φ) :
    ∃ (hR : a.base = R) (hS : b.base = S), eqToHom hR.symm ≫ φ.base ≫ eqToHom hS = f := by
  cases h
  exact ⟨rfl, rfl, by change eqToHom rfl ≫ φ.base ≫ eqToHom rfl = φ.base; simp⟩

private lemma homLift_of_eq {R S : TopCat.{0}} {a b : VBun} {f : R ⟶ S} {φ : a ⟶ b}
    (hR : a.base = R) (hS : b.base = S) (hf : eqToHom hR.symm ≫ φ.base ≫ eqToHom hS = f) :
    VBun.U.IsHomLift f φ := by
  subst hR; subst hS
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  subst hf
  exact Functor.IsHomLift.map φ

private lemma homLift_of_base {a b : VBun} {f : a.base ⟶ b.base} {φ : a ⟶ b}
    (h : φ.base = f) : VBun.U.IsHomLift f φ := by
  subst h
  exact Functor.IsHomLift.map φ

private lemma homLift_base_eq {a b : VBun} {f : a.base ⟶ b.base} {φ : a ⟶ b}
    (h : VBun.U.IsHomLift f φ) : φ.base = f := by
  obtain ⟨h1, h2, hf⟩ := homLift_eq h
  simpa using hf

private lemma pullbackLift_isCartesian {R : TopCat.{0}} (E : VBun) (f : R ⟶ E.base) :
    VBun.U.IsCartesian f (pullbackLift E f) := by
  have : VBun.U.IsHomLift f (pullbackLift E f) := homLift_of_base rfl
  refine ⟨fun {a'} φ' hlift => ?_⟩
  obtain ⟨hR, _, hf⟩ := homLift_eq hlift
  have hfac : eqToHom hR ≫ f = φ'.base := by
    simpa [Category.assoc] using congrArg (fun k => eqToHom hR ≫ k) hf.symm
  refine ⟨pullbackFactor f (eqToHom hR) φ' hfac, ?_, ?_⟩
  · refine ⟨homLift_of_eq hR (rfl : (pullbackVBun E f).base = R) ?_,
      pullbackFactor_comp f (eqToHom hR) φ' hfac⟩
    change eqToHom hR.symm ≫ eqToHom hR ≫ eqToHom rfl = 𝟙 R
    simp
  · rintro χ ⟨hχlift, hχcomp⟩
    obtain ⟨_, hS, hχf⟩ := homLift_eq hχlift
    have hχb : χ.base = eqToHom hR := by
      have h1 : eqToHom hR.symm ≫ χ.base = eqToHom hS.symm := by
        simpa [Category.assoc] using congrArg (fun k => k ≫ eqToHom hS.symm) hχf
      have h2 : χ.base = eqToHom hR ≫ eqToHom hS.symm := by
        simpa [Category.assoc] using congrArg (fun k => eqToHom hR ≫ k) h1
      rw [h2, eqToHom_trans]
      rfl
    exact pullbackFactor_unique f (eqToHom hR) φ' hfac χ hχb hχcomp

private lemma isPreFibered_U : VBun.U.IsPreFibered :=
  ⟨fun f => ⟨pullbackVBun _ f, pullbackLift _ f, pullbackLift_isCartesian _ f⟩⟩

private lemma isFibered_U : VBun.U.IsFibered := by
  have : VBun.U.IsPreFibered := isPreFibered_U
  refine ⟨fun {R S T} f g {a b c} φ ψ hφ hψ => ?_⟩
  obtain ⟨haR, hbS, hφf⟩ := homLift_eq hφ.toIsHomLift
  obtain ⟨hbS', hcT, hψg⟩ := homLift_eq hψ.toIsHomLift
  subst haR; subst hbS; subst hcT
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hφf hψg
  subst hφf; subst hψg
  have : VBun.U.IsHomLift (φ.base ≫ ψ.base) (φ ≫ ψ) := homLift_of_base rfl
  let b₀ := pullbackVBun c ψ.base
  let π := pullbackLift c ψ.base
  have hπ_cart : VBun.U.IsCartesian ψ.base π := pullbackLift_isCartesian c ψ.base
  have : VBun.U.IsHomLift ψ.base ψ := homLift_of_base rfl
  have : VBun.U.IsHomLift ψ.base π := homLift_of_base rfl
  obtain ⟨e_hom, ⟨he_hom_lift, he_hom_comp⟩, _⟩ := hπ_cart.universal_property ψ
  obtain ⟨e_inv, ⟨he_inv_lift, he_inv_comp⟩, _⟩ := hψ.universal_property π
  have he_hom_base : (e_hom.base : b.base ⟶ b.base) = 𝟙 b.base := homLift_base_eq he_hom_lift
  have he_inv_base : (e_inv.base : b.base ⟶ b.base) = 𝟙 b.base := homLift_base_eq he_inv_lift
  have he_hom_inv : e_hom ≫ e_inv = 𝟙 b := by
    have h1 : VBun.U.IsHomLift (𝟙 b.base) (e_hom ≫ e_inv) :=
      homLift_of_base (by
        change (e_hom.base : b.base ⟶ b.base) ≫ (e_inv.base : b.base ⟶ b.base) = 𝟙 b.base
        rw [he_hom_base, he_inv_base]
        exact Category.id_comp (𝟙 b.base))
    have h2 : VBun.U.IsHomLift (𝟙 b.base) (𝟙 b) := homLift_of_base rfl
    exact (hψ.universal_property ψ).unique ⟨h1, by rw [Category.assoc, he_inv_comp, he_hom_comp]⟩
      ⟨h2, Category.id_comp ψ⟩
  refine ⟨fun {a'} φ' hφ'_lift => ?_⟩
  obtain ⟨ha'a, _, hφ'b⟩ := homLift_eq hφ'_lift
  have hfac : (eqToHom ha'a ≫ φ.base) ≫ ψ.base = φ'.base := by
    simpa [Category.assoc] using congrArg (fun k => eqToHom ha'a ≫ k) hφ'b.symm
  let ψ' : a' ⟶ b₀ := pullbackFactor ψ.base (eqToHom ha'a ≫ φ.base) φ' hfac
  have hψ'_comp : ψ' ≫ π = φ' := pullbackFactor_comp ψ.base (eqToHom ha'a ≫ φ.base) φ' hfac
  have hψ'e_lift : VBun.U.IsHomLift φ.base (ψ' ≫ e_inv) :=
    homLift_of_eq ha'a rfl (by
      change eqToHom ha'a.symm ≫ ((eqToHom ha'a ≫ φ.base) ≫ (e_inv.base : b.base ⟶ b.base)) ≫ eqToHom rfl = φ.base
      simp [he_inv_base])
  obtain ⟨χ, ⟨hχ_lift, hχ_comp⟩, hχ_uniq⟩ := @Functor.IsCartesian.universal_property _ _ _ _ _ _ _ _ _ _ _ hφ a' (ψ' ≫ e_inv) hψ'e_lift
  refine ⟨χ, ⟨hχ_lift, ?_⟩, ?_⟩
  · rw [← Category.assoc, hχ_comp, Category.assoc, he_inv_comp, hψ'_comp]
  · rintro χ₁ ⟨hχ₁_lift, hχ₁_comp⟩
    obtain ⟨_, _, hχ₁b⟩ := homLift_eq hχ₁_lift
    have hχ₁_base : χ₁.base = eqToHom ha'a := by
      simpa [Category.assoc] using congrArg (fun k => eqToHom ha'a ≫ k) hχ₁b
    have hbase2 : (χ₁ ≫ φ ≫ e_hom).base = eqToHom ha'a ≫ φ.base := by
      change χ₁.base ≫ φ.base ≫ (e_hom.base : b.base ⟶ b.base) = eqToHom ha'a ≫ φ.base
      rw [hχ₁_base, he_hom_base]
      exact congrArg (fun k => eqToHom ha'a ≫ k) (Category.comp_id φ.base)
    have hcomp2 : (χ₁ ≫ φ ≫ e_hom) ≫ π = φ' := by
      rw [Category.assoc, Category.assoc, he_hom_comp, hχ₁_comp]
    have heq2 : χ₁ ≫ φ ≫ e_hom = ψ' :=
      pullbackFactor_unique ψ.base (eqToHom ha'a ≫ φ.base) φ' hfac (χ₁ ≫ φ ≫ e_hom) hbase2 hcomp2
    have hχ₁_φ : χ₁ ≫ φ = ψ' ≫ e_inv := by
      calc χ₁ ≫ φ = χ₁ ≫ φ ≫ 𝟙 b := by rw [Category.comp_id]
        _ = χ₁ ≫ φ ≫ (e_hom ≫ e_inv) := by rw [he_hom_inv]
        _ = (χ₁ ≫ φ ≫ e_hom) ≫ e_inv := by simp [Category.assoc]
        _ = ψ' ≫ e_inv := by rw [heq2]
    exact hχ_uniq χ₁ ⟨hχ₁_lift, hχ₁_φ⟩

private def trivialVBun (B : TopCat.{0}) (r : ℕ) : VBun where
  base := B
  rank := r
  fiber := Bundle.Trivial B (Fin r → ℝ)
  fiberAdd _ := inferInstanceAs (AddCommGroup (Fin r → ℝ))
  fiberMod _ := inferInstanceAs (Module ℝ (Fin r → ℝ))
  fiberTop _ := inferInstanceAs (TopologicalSpace (Fin r → ℝ))
  totalTop := inferInstanceAs (TopologicalSpace (Bundle.TotalSpace (Fin r → ℝ) (Bundle.Trivial B (Fin r → ℝ))))
  fiberBundle := inferInstance
  vectorBundle := inferInstance

private lemma not_opfibration :
    ¬ ∀ (E : VBun) (B' : TopCat.{0}) (f : VBun.U.obj E ⟶ B'),
      ∃ (E' : VBun) (φ : E ⟶ E'), Functor.IsCocartesian VBun.U f φ := by
  intro hall
  let _ : TopologicalSpace ℕ := ⊥
  have hdisc : DiscreteTopology ℕ := ⟨rfl⟩
  let B : TopCat.{0} := TopCat.of ℕ
  let B' : TopCat.{0} := TopCat.of PUnit.{1}
  let E : VBun := trivialVBun B 1
  let f : B ⟶ B' := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  obtain ⟨E', φ, hcocart⟩ := hall E B' f
  obtain ⟨_, hE'B', _⟩ := homLift_eq hcocart.toIsHomLift
  let pt : E'.base := (eqToHom hE'B'.symm) PUnit.unit
  have hφ_pt : ∀ n : ℕ, φ.base n = pt := by
    intro n
    have h1 : (eqToHom hE'B') (φ.base n) = PUnit.unit := Subsingleton.elim _ _
    have hcomp : eqToHom hE'B' ≫ eqToHom hE'B'.symm = 𝟙 E'.base := by simp
    have h2 : (eqToHom hE'B' ≫ eqToHom hE'B'.symm) (φ.base n) = φ.base n := by
      rw [hcomp]; rfl
    change (eqToHom hE'B'.symm) ((eqToHom hE'B') (φ.base n)) = φ.base n at h2
    rw [h1] at h2
    exact h2.symm
  let r : ℕ := E'.rank
  let F : VBun := trivialVBun E'.base (r + 1)
  let basisMap (n : ℕ) : (Fin 1 → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ) :=
    if h : n < r + 1 then
      { toFun := fun v => Pi.single ⟨n, h⟩ (v 0)
        map_add' := fun v w => by ext j; simp [Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c v => by ext j; simp [Pi.single_apply] }
    else 0
  let ψ : E ⟶ F :=
    { base := φ.base
      fiberMap := fun n => basisMap n
      continuous_toTotalSpace := by
        have hproj : Continuous (fun p : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber => (p.proj : ℕ)) :=
          FiberBundle.continuous_proj (Fin E.rank → ℝ) E.fiber
        have hsnd : Continuous (fun p : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber => (p.2 : Fin 1 → ℝ)) :=
          continuous_snd.comp (Bundle.Trivial.homeomorphProd B (Fin 1 → ℝ)).continuous
        have hbase_c : Continuous (fun p : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber => φ.base p.proj) :=
          φ.base.hom.continuous.comp hproj
        have hfib_c : Continuous (fun p : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber => basisMap p.proj p.2) := by
          refine continuous_iff_continuousAt.mpr fun p₀ => ?_
          have hmem : {q : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber | q.proj = p₀.proj} ∈ nhds p₀ := by
            have hopen : IsOpen ((fun p : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber => (p.proj : ℕ)) ⁻¹' ({(p₀.proj : ℕ)} : Set ℕ)) :=
              (@isOpen_discrete ℕ _ hdisc {(p₀.proj : ℕ)}).preimage hproj
            exact hopen.mem_nhds rfl
          have hloc : Continuous (fun q : Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber => basisMap p₀.proj q.2) :=
            (basisMap p₀.proj).continuous_of_finiteDimensional.comp hsnd
          exact hloc.continuousAt.congr (Filter.mem_of_superset hmem fun q (hq : q.proj = p₀.proj) => by
            change basisMap p₀.proj q.2 = basisMap q.proj q.2
            rw [hq])
        exact (Bundle.Trivial.isInducing_toProd E'.base (Fin (r + 1) → ℝ)).continuous_iff.mpr
          (hbase_c.prodMk hfib_c) }
  have hψ_lift : VBun.U.IsHomLift f ψ := by
    obtain ⟨h1, h2, h3⟩ := homLift_eq hcocart.toIsHomLift
    exact homLift_of_eq h1 h2 h3
  obtain ⟨χ, ⟨_, hχ_comp⟩, _⟩ := @Functor.IsCocartesian.universal_property _ _ _ _ _ _ _ _ _ _ _ hcocart F ψ hψ_lift
  let L : E'.fiber pt →ₗ[ℝ] (Fin (r + 1) → ℝ) := χ.fiberMap pt
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro w _
    have hw : w = ∑ i : Fin (r + 1), w i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine ⟨fiberCast E' (hφ_pt i.val) (φ.fiberMap i.val (fun _ => 1)), ?_⟩
    have h1 := congrArg (fun k : E ⟶ F => k.fiberMap i.val (fun _ => 1)) hχ_comp
    dsimp [CategoryStruct.comp, ψ, basisMap] at h1
    rw [dif_pos i.isLt] at h1
    have h2 : L (fiberCast E' (hφ_pt i.val) (φ.fiberMap i.val (fun _ => 1))) =
        χ.fiberMap (φ.base i.val) (φ.fiberMap i.val (fun _ => 1)) :=
      eq_of_heq (fiberMap_fiberCast χ (hφ_pt i.val) (φ.fiberMap i.val (fun _ => 1)))
    exact h2.trans h1
  let e := (FiberBundle.trivializationAt (Fin r → ℝ) E'.fiber pt).continuousLinearEquivAt
    ℝ pt (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have _ : Module.Finite ℝ (E'.fiber pt) := Module.Finite.equiv e.toLinearEquiv.symm
  have hdim_dom : Module.finrank ℝ (E'.fiber pt) = r := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  have hdim_le : Module.finrank ℝ (Fin (r + 1) → ℝ) ≤ Module.finrank ℝ (E'.fiber pt) := by
    have h1 := LinearMap.finrank_range_le L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
    exact h1
  rw [Module.finrank_fin_fun, hdim_dom] at hdim_le
  omega

lemma main_proof : type_of% @OMA.S_mo_495171.main :=
  ⟨isFibered_U, not_opfibration⟩

end

end OMA.P_mo_495171

theorem OMA.solution : type_of% @OMA.S_mo_495171.main :=
  OMA.P_mo_495171.main_proof
