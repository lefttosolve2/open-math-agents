import OMAStatements.S_mo_331236

namespace OMA.S_mo_331236

section Proof

open scoped Classical

/-! ### Section 0: Basic DGA, Homology, and Chain Homotopy Lemmas -/

lemma DGAHom.ext {k : Type} [Field k] {A B : DGA k} {f g : DGAHom A B}
    (h : f.toAlgHom = g.toAlgHom) : f = g := by
  cases f; cases g; simp only [DGAHom.mk.injEq]; exact h

lemma DGAHom.comp_assoc {k : Type} [Field k] {A B C D : DGA k}
    (h : DGAHom C D) (g : DGAHom B C) (f : DGAHom A B) :
    DGAHom.comp (DGAHom.comp h g) f = DGAHom.comp h (DGAHom.comp g f) := by
  apply DGAHom.ext; rfl

lemma DGAHom.id_comp {k : Type} [Field k] {A B : DGA k} (f : DGAHom A B) :
    DGAHom.comp (DGAHom.id B) f = f := by
  apply DGAHom.ext; exact AlgHom.ext fun _ => rfl

lemma DGAHom.comp_id {k : Type} [Field k] {A B : DGA k} (f : DGAHom A B) :
    DGAHom.comp f (DGAHom.id A) = f := by
  apply DGAHom.ext; exact AlgHom.ext fun _ => rfl

lemma DGA.d_one {k : Type} [Field k] (A : DGA k) : A.d 1 = 0 := by
  have h := A.leibniz (n := 0) (x := 1) (y := 1) A.one_mem
  simp only [one_mul, mul_one, zpow_zero, one_smul] at h
  have h2 : A.d 1 + A.d 1 = A.d 1 + 0 := by rw [← h, add_zero]
  exact add_left_cancel h2

lemma DGA.d_algebraMap {k : Type} [Field k] (A : DGA k) (c : k) :
    A.d (algebraMap k A.carrier c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, A.d_one, smul_zero]

lemma DGA.algebraMap_mem_grade_zero {k : Type} [Field k] (A : DGA k) (c : k) :
    algebraMap k A.carrier c ∈ A.grade 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c A.one_mem

lemma mem_deg0Grade_ne_zero {k U : Type} [Field k] [Ring U] [Algebra k U]
    {n : ℤ} (hn : n ≠ 0) {x : U} (hx : x ∈ (algDGA k U).grade n) : x = 0 := by
  have hx' : x ∈ (⊥ : Submodule k U) := by
    change x ∈ (if n = 0 then (⊤ : Submodule k U) else ⊥) at hx
    rwa [if_neg hn] at hx
  exact (Submodule.mem_bot k).mp hx'

lemma mem_deg0Grade_zero {k U : Type} [Field k] [Ring U] [Algebra k U] (x : U) :
    x ∈ (algDGA k U).grade 0 := by
  change x ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule k U) else ⊥)
  rw [if_pos rfl]
  exact Submodule.mem_top

lemma mapHomology_mk {k : Type} [Field k] {A B : DGA k} (f : DGAHom A B) (n : ℤ)
    (x : cycles A n) :
    mapHomology f n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (mapCycles f n x) := rfl

lemma mapHomology_id {k : Type} [Field k] (A : DGA k) (n : ℤ) :
    mapHomology (DGAHom.id A) n = LinearMap.id := by
  ext x; rfl

lemma mapHomology_comp {k : Type} [Field k] {A B C : DGA k}
    (g : DGAHom B C) (f : DGAHom A B) (n : ℤ) :
    mapHomology (DGAHom.comp g f) n = (mapHomology g n).comp (mapHomology f n) := by
  ext x; rfl

lemma isQuasiIso_id {k : Type} [Field k] (A : DGA k) : IsQuasiIso (DGAHom.id A) := by
  intro n; rw [mapHomology_id]; exact Function.bijective_id

lemma isQuasiIso_comp {k : Type} [Field k] {A B C : DGA k}
    {g : DGAHom B C} {f : DGAHom A B} (hg : IsQuasiIso g) (hf : IsQuasiIso f) :
    IsQuasiIso (DGAHom.comp g f) := by
  intro n; rw [mapHomology_comp]; exact (hg n).comp (hf n)

lemma isQuasiIso_of_comp_left {k : Type} [Field k] {A B C : DGA k}
    {g : DGAHom B C} {f : DGAHom A B} (hg : IsQuasiIso g) (hgf : IsQuasiIso (DGAHom.comp g f)) :
    IsQuasiIso f := by
  intro n
  have h1 := hgf n
  rw [mapHomology_comp] at h1
  exact (Function.Bijective.of_comp_iff' (hg n) (mapHomology f n)).mp h1

lemma quasiEquiv_refl {k : Type} [Field k] (A : DGA k) : QuasiEquiv A A :=
  Relation.EqvGen.refl A

lemma quasiEquiv_symm {k : Type} [Field k] {A B : DGA k} (h : QuasiEquiv A B) :
    QuasiEquiv B A :=
  Relation.EqvGen.symm A B h

lemma quasiEquiv_trans {k : Type} [Field k] {A B C : DGA k}
    (h1 : QuasiEquiv A B) (h2 : QuasiEquiv B C) : QuasiEquiv A C :=
  Relation.EqvGen.trans A B C h1 h2

lemma quasiEquiv_of_isQuasiIso {k : Type} [Field k] {A B : DGA k}
    (f : DGAHom A B) (hf : IsQuasiIso f) : QuasiEquiv A B :=
  Relation.EqvGen.rel A B ⟨f, hf⟩

lemma quasiEquiv_subsingleton_homology {k : Type} [Field k] {A B : DGA k}
    (h : QuasiEquiv A B) (n : ℤ) :
    Subsingleton (Homology A n) ↔ Subsingleton (Homology B n) := by
  induction h with
  | rel X Y hXY =>
    rcases hXY with ⟨f, hf⟩
    exact (Equiv.ofBijective (mapHomology f n) (hf n)).subsingleton_congr
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma mapHomology_eq_of_chainHomotopy {k : Type} [Field k] {A B : DGA k}
    {f g : DGAHom A B} (H : A.carrier →ₗ[k] B.carrier)
    (hH_grade : ∀ {n : ℤ} {x : A.carrier}, x ∈ A.grade n → H x ∈ B.grade (n + 1))
    (hH_eq : ∀ x : A.carrier, B.d (H x) + H (A.d x) = f.toAlgHom x - g.toAlgHom x)
    (n : ℤ) :
    mapHomology f n = mapHomology g n := by
  ext x
  change mapHomology f n (Submodule.Quotient.mk x) = mapHomology g n (Submodule.Quotient.mk x)
  rw [mapHomology_mk, mapHomology_mk, Submodule.Quotient.eq]
  change (mapCycles f n x - mapCycles g n x).1 ∈ boundaries B n
  refine ⟨H x.1, hH_grade x.2.1, ?_⟩
  have hx := hH_eq x.1
  have hdx : A.d x.1 = 0 := x.2.2
  rw [hdx, map_zero, add_zero] at hx
  exact hx

lemma isTrivialFibration_of_to_baseDGA {k : Type} [Field k] {W : DGA k}
    (q : DGAHom W (baseDGA k)) (hq : IsQuasiIso q) : IsTrivialFibration q := by
  refine ⟨hq, fun n y hy => ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨algebraMap k W.carrier y, W.algebraMap_mem_grade_zero y, ?_⟩
    exact q.toAlgHom.commutes y
  · have hy0 : y = 0 := mem_deg0Grade_ne_zero (k := k) (U := k) hn hy
    subst hy0
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩

lemma subsingleton_homology_algDGA_ne_zero {k U : Type} [Field k] [Ring U] [Algebra k U]
    {n : ℤ} (hn : n ≠ 0) : Subsingleton (Homology (algDGA k U) n) := by
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H x =>
    induction b using Submodule.Quotient.induction_on with
    | H y =>
      have hx : x.1 = 0 := mem_deg0Grade_ne_zero hn x.2.1
      have hy : y.1 = 0 := mem_deg0Grade_ne_zero hn y.2.1
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      rw [hxy]

noncomputable def homologyAlgDGAZeroEquiv (k U : Type) [Field k] [Ring U] [Algebra k U] :
    Homology (algDGA k U) 0 ≃ₗ[k] U := by
  let f : cycles (algDGA k U) 0 →ₗ[k] U := (cycles (algDGA k U) 0).subtype
  have hf_ker : boundariesInCycles (algDGA k U) 0 ≤ LinearMap.ker f := by
    intro x hx
    rcases hx with ⟨y, _, hy⟩
    change x.1 = 0
    simpa [algDGA] using hy.symm
  let g : Homology (algDGA k U) 0 →ₗ[k] U :=
    Submodule.liftQ (boundariesInCycles (algDGA k U) 0) f hf_ker
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      have hx0 : x.1 = 0 := hq
      have hx : x = 0 := Subtype.ext hx0
      rw [hx, Submodule.Quotient.mk_zero]
  · intro u
    refine ⟨Submodule.Quotient.mk ⟨u, ⟨mem_deg0Grade_zero u, rfl⟩⟩, rfl⟩

lemma isQuasiIso_algDGAHom_of_bijective {k U V : Type} [Field k] [Ring U] [Algebra k U]
    [Ring V] [Algebra k V] (φ : U →ₐ[k] V) (hφ : Function.Bijective φ) :
    IsQuasiIso (algDGAHom φ) := by
  intro n
  by_cases hn : n = 0
  · subst hn
    have heq : (homologyAlgDGAZeroEquiv k V).toLinearMap.comp (mapHomology (algDGAHom φ) 0) =
        φ.toLinearMap.comp (homologyAlgDGAZeroEquiv k U).toLinearMap := by
      ext x; rfl
    have hcomp : Function.Bijective
        ((homologyAlgDGAZeroEquiv k V).toLinearMap.comp (mapHomology (algDGAHom φ) 0)) := by
      rw [heq]
      exact hφ.comp (homologyAlgDGAZeroEquiv k U).bijective
    exact (Function.Bijective.of_comp_iff'
      (homologyAlgDGAZeroEquiv k V).bijective (mapHomology (algDGAHom φ) 0)).mp hcomp
  · have := subsingleton_homology_algDGA_ne_zero (k := k) (U := U) hn
    have := subsingleton_homology_algDGA_ne_zero (k := k) (U := V) hn
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

lemma isCofibration_of_retract {k : Type} [Field k] {R S F : DGA k}
    {jS : DGAHom R S} {jF : DGAHom R F}
    (σ : DGAHom S F) (ρ : DGAHom F S)
    (hσ : DGAHom.comp σ jS = jF)
    (hρ : DGAHom.comp ρ jF = jS)
    (hret : DGAHom.comp ρ σ = DGAHom.id S)
    (hcof : IsCofibration jF) :
    IsCofibration jS := by
  intro X Y p hp u v hsq
  have hsqF : DGAHom.comp p u = DGAHom.comp (DGAHom.comp v ρ) jF := by
    rw [DGAHom.comp_assoc, hρ, hsq]
  obtain ⟨lF, hlF1, hlF2⟩ := hcof p hp u (DGAHom.comp v ρ) hsqF
  refine ⟨DGAHom.comp lF σ, ?_, ?_⟩
  · rw [DGAHom.comp_assoc, hσ, hlF1]
  · rw [← DGAHom.comp_assoc, hlF2, DGAHom.comp_assoc, hret, DGAHom.comp_id]

/-! ### Section 1: Grading Parity, Product/Sub-DGAs, Path Objects, and Model-Independence -/

noncomputable def dgaDecomp {k : Type} [Field k] (A : DGA k) :
    A.carrier ≃ₗ[k] DirectSum ℤ (fun n => ↥(A.grade n)) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap A.grade) A.isInternal).symm

lemma dgaDecomp_symm_apply {k : Type} [Field k] (A : DGA k)
    (f : DirectSum ℤ (fun n => ↥(A.grade n))) :
    (dgaDecomp A).symm f = DirectSum.coeLinearMap A.grade f := rfl

lemma dgaDecomp_coeAddMonoidHom {k : Type} [Field k] (A : DGA k)
    (f : DirectSum ℤ (fun n => ↥(A.grade n))) :
    dgaDecomp A (DirectSum.coeAddMonoidHom A.grade f) = f :=
  (dgaDecomp A).apply_symm_apply f

lemma dgaDecomp_of_mem {k : Type} [Field k] (A : DGA k) {n : ℤ} {x : A.carrier}
    (hx : x ∈ A.grade n) :
    dgaDecomp A x = DirectSum.of (fun m : ℤ => ↥(A.grade m)) n ⟨x, hx⟩ := by
  apply (dgaDecomp A).symm.injective
  rw [LinearEquiv.symm_apply_apply, dgaDecomp_symm_apply, DirectSum.coeLinearMap_of]

lemma dga_induction_grade {k : Type} [Field k] (A : DGA k) {P : A.carrier → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgrade : ∀ (n : ℤ) (x : A.carrier), x ∈ A.grade n → P x) :
    ∀ x : A.carrier, P x := by
  intro x
  have hx : x = DirectSum.coeLinearMap A.grade (dgaDecomp A x) :=
    ((dgaDecomp A).symm_apply_apply x).symm
  rw [hx]
  generalize dgaDecomp A x = f
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h0
  | of n y => rw [DirectSum.coeLinearMap_of]; exact hgrade n y.1 y.2
  | add f₁ f₂ ih1 ih2 => rw [map_add]; exact hadd _ _ ih1 ih2

/-- A homogeneous `d`-stable subalgebra of a DGA inherits a DGA structure. -/
def subDGAGrade {k : Type} [Field k] (A : DGA k) (S : Subalgebra k A.carrier) (n : ℤ) :
    Submodule k S where
  carrier := { x | x.1 ∈ A.grade n }
  add_mem' := fun h1 h2 => Submodule.add_mem _ h1 h2
  zero_mem' := Submodule.zero_mem _
  smul_mem' := fun c _ h => Submodule.smul_mem _ c h

noncomputable abbrev SubDGA {k : Type} [Field k] (A : DGA k) (S : Subalgebra k A.carrier)
    (hHomog : ∀ (x : A.carrier), x ∈ S → ∀ n : ℤ, (dgaDecomp A x n).1 ∈ S)
    (hD : ∀ (x : A.carrier), x ∈ S → A.d x ∈ S) : DGA k where
  carrier := S
  grade := subDGAGrade A S
  isInternal := by
    let mapIncl : DirectSum ℤ (fun n => ↥(subDGAGrade A S n)) →+
        DirectSum ℤ (fun n => ↥(A.grade n)) :=
      DirectSum.map fun _ =>
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
    have hcoe : ∀ f : DirectSum ℤ (fun n => ↥(subDGAGrade A S n)),
        (DirectSum.coeAddMonoidHom (subDGAGrade A S) f).1 =
          DirectSum.coeAddMonoidHom A.grade (mapIncl f) := by
      intro f
      induction f using DirectSum.induction_on with
      | zero => simp
      | of n x => simp [mapIncl, DirectSum.coeAddMonoidHom_of, DirectSum.map_of]
      | add f₁ f₂ ih1 ih2 =>
        rw [map_add, map_add, map_add, Subalgebra.coe_add, ih1, ih2]
    refine ⟨?_, ?_⟩
    · intro f g hfg
      have h1 := congrArg Subtype.val hfg
      rw [hcoe, hcoe] at h1
      have h2 := A.isInternal.1 h1
      ext n
      exact congrArg (fun u : DirectSum ℤ (fun m => ↥(A.grade m)) => (u n).1) h2
    · intro x
      let f : DirectSum ℤ (fun n => ↥(subDGAGrade A S n)) :=
        DFinsupp.mk (dgaDecomp A x.1).support (fun n =>
          ⟨⟨(dgaDecomp A x.1 n).1, hHomog x.1 x.2 n⟩, (dgaDecomp A x.1 n).2⟩)
      refine ⟨f, Subtype.ext ?_⟩
      rw [hcoe]
      have hmap : mapIncl f = dgaDecomp A x.1 := by
        ext n
        by_cases hn : n ∈ (dgaDecomp A x.1).support
        · simp [mapIncl, f, hn]
        · simp only [DFinsupp.mem_support_toFun, not_not] at hn
          simp only [mapIncl, f, DirectSum.map_apply, DFinsupp.mk_apply]
          split_ifs with h
          · exfalso; simp only [DFinsupp.mem_support_toFun] at h; exact h hn
          · simp [hn]
      rw [hmap]
      exact (dgaDecomp A).symm_apply_apply x.1
  one_mem := A.one_mem
  mul_mem := fun hx hy => A.mul_mem hx hy
  d :=
    { toFun := fun x => ⟨A.d x.1, hD x.1 x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  d_mem := fun hx => A.d_mem hx
  d_comp_d := fun x => Subtype.ext (A.d_comp_d x.1)
  leibniz := fun hx => Subtype.ext (A.leibniz hx)

/-- Product DGA `A × B`. -/
def prodGrade {k : Type} [Field k] (A B : DGA k) (n : ℤ) : Submodule k (A.carrier × B.carrier) where
  carrier := { p | p.1 ∈ A.grade n ∧ p.2 ∈ B.grade n }
  add_mem' := fun h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, Submodule.add_mem _ h1.2 h2.2⟩
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1, Submodule.smul_mem _ c h.2⟩

noncomputable def prodMapFst {k : Type} [Field k] (A B : DGA k) :
    DirectSum ℤ (fun n => ↥(prodGrade A B n)) →+ DirectSum ℤ (fun n => ↥(A.grade n)) :=
  DirectSum.map fun _ =>
    { toFun := fun p => ⟨p.1.1, p.2.1⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }

noncomputable def prodMapSnd {k : Type} [Field k] (A B : DGA k) :
    DirectSum ℤ (fun n => ↥(prodGrade A B n)) →+ DirectSum ℤ (fun n => ↥(B.grade n)) :=
  DirectSum.map fun _ =>
    { toFun := fun p => ⟨p.1.2, p.2.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma prodCoe_eval {k : Type} [Field k] (A B : DGA k)
    (f : DirectSum ℤ (fun n => ↥(prodGrade A B n))) :
    (DirectSum.coeAddMonoidHom (prodGrade A B) f).1 =
      DirectSum.coeAddMonoidHom A.grade (prodMapFst A B f) ∧
    (DirectSum.coeAddMonoidHom (prodGrade A B) f).2 =
      DirectSum.coeAddMonoidHom B.grade (prodMapSnd A B f) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of n p => simp [prodMapFst, prodMapSnd, DirectSum.coeAddMonoidHom_of, DirectSum.map_of]
  | add f₁ f₂ ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · rw [map_add, Prod.fst_add, ih1.1, ih2.1, map_add, map_add]
    · rw [map_add, Prod.snd_add, ih1.2, ih2.2, map_add, map_add]

noncomputable def prodDecompFun {k : Type} [Field k] (A B : DGA k) (p : A.carrier × B.carrier) :
    DirectSum ℤ (fun n => ↥(prodGrade A B n)) :=
  DFinsupp.mk ((dgaDecomp A p.1).support ∪ (dgaDecomp B p.2).support) fun n =>
    ⟨((dgaDecomp A p.1 n).1, (dgaDecomp B p.2 n).1),
      ⟨(dgaDecomp A p.1 n).2, (dgaDecomp B p.2 n).2⟩⟩

lemma prodDecompFun_apply {k : Type} [Field k] (A B : DGA k)
    (p : A.carrier × B.carrier) (n : ℤ) :
    (prodDecompFun A B p n).1 = ((dgaDecomp A p.1 n).1, (dgaDecomp B p.2 n).1) := by
  unfold prodDecompFun
  simp only [DFinsupp.mk_apply]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_union, not_or, DFinsupp.mem_support_toFun, not_not] at h
    rw [h.1, h.2]; rfl

noncomputable abbrev ProdDGA {k : Type} [Field k] (A B : DGA k) : DGA k where
  carrier := A.carrier × B.carrier
  grade := prodGrade A B
  isInternal := by
    refine Function.bijective_iff_has_inverse.mpr ⟨prodDecompFun A B, ?_, ?_⟩
    · intro f
      apply DFinsupp.ext; intro n
      have h1 : dgaDecomp A (DirectSum.coeAddMonoidHom (prodGrade A B) f).1 = prodMapFst A B f := by
        rw [(prodCoe_eval A B f).1, dgaDecomp_coeAddMonoidHom]
      have h2 : dgaDecomp B (DirectSum.coeAddMonoidHom (prodGrade A B) f).2 = prodMapSnd A B f := by
        rw [(prodCoe_eval A B f).2, dgaDecomp_coeAddMonoidHom]
      apply Subtype.ext
      rw [prodDecompFun_apply, h1, h2]
      exact Prod.ext rfl rfl
    · intro p
      have hc := prodCoe_eval A B (prodDecompFun A B p)
      apply Prod.ext
      · rw [hc.1]
        have hm : prodMapFst A B (prodDecompFun A B p) = dgaDecomp A p.1 := by
          ext n; exact congrArg Prod.fst (prodDecompFun_apply A B p n)
        rw [hm]; exact (dgaDecomp A).symm_apply_apply p.1
      · rw [hc.2]
        have hm : prodMapSnd A B (prodDecompFun A B p) = dgaDecomp B p.2 := by
          ext n; exact congrArg Prod.snd (prodDecompFun_apply A B p n)
        rw [hm]; exact (dgaDecomp B).symm_apply_apply p.2
  one_mem := ⟨A.one_mem, B.one_mem⟩
  mul_mem := fun hx hy => ⟨A.mul_mem hx.1 hy.1, B.mul_mem hx.2 hy.2⟩
  d :=
    { toFun := fun p => (A.d p.1, B.d p.2)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  d_mem := fun hx => ⟨A.d_mem hx.1, B.d_mem hx.2⟩
  d_comp_d := fun p => Prod.ext (A.d_comp_d p.1) (B.d_comp_d p.2)
  leibniz := fun hx => Prod.ext (A.leibniz hx.1) (B.leibniz hx.2)

lemma dgaDecomp_prodDGA_apply {k : Type} [Field k] (A B : DGA k)
    (p : A.carrier × B.carrier) (n : ℤ) :
    (dgaDecomp (ProdDGA A B) p n).1 = ((dgaDecomp A p.1 n).1, (dgaDecomp B p.2 n).1) := by
  have h : dgaDecomp (ProdDGA A B) p = prodDecompFun A B p := by
    apply (dgaDecomp (ProdDGA A B)).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change p = DirectSum.coeAddMonoidHom (prodGrade A B) (prodDecompFun A B p)
    have hc := prodCoe_eval A B (prodDecompFun A B p)
    symm
    refine Prod.ext ?_ ?_
    · rw [hc.1]
      have hm : prodMapFst A B (prodDecompFun A B p) = dgaDecomp A p.1 := by
        ext m; exact congrArg Prod.fst (prodDecompFun_apply A B p m)
      rw [hm]; exact (dgaDecomp A).symm_apply_apply p.1
    · rw [hc.2]
      have hm : prodMapSnd A B (prodDecompFun A B p) = dgaDecomp B p.2 := by
        ext m; exact congrArg Prod.snd (prodDecompFun_apply A B p m)
      rw [hm]; exact (dgaDecomp B).symm_apply_apply p.2
  rw [h, prodDecompFun_apply]

noncomputable def prodFstDGAHom {k : Type} [Field k] (A B : DGA k) :
    DGAHom (ProdDGA A B) A where
  toAlgHom := AlgHom.fst k A.carrier B.carrier
  map_grade := fun hx => hx.1
  map_d := fun _ => rfl

/-- The grading parity automorphism `σ(x) = (-1)^n x` for `x ∈ A.grade n`. -/
noncomputable def parityLinear {k : Type} [Field k] (A : DGA k) : A.carrier →ₗ[k] A.carrier :=
  (DirectSum.toModule k ℤ A.carrier (fun n =>
    ((-1 : k) ^ n) • (A.grade n).subtype)).comp (dgaDecomp A).toLinearMap

lemma parityLinear_of_mem {k : Type} [Field k] (A : DGA k) {n : ℤ} {x : A.carrier}
    (hx : x ∈ A.grade n) :
    parityLinear A x = ((-1 : k) ^ n) • x := by
  change (DirectSum.toModule k ℤ A.carrier (fun m => ((-1 : k) ^ m) • (A.grade m).subtype))
    (dgaDecomp A x) = ((-1 : k) ^ n) • x
  rw [dgaDecomp_of_mem A hx]
  change (DirectSum.toModule k ℤ A.carrier (fun m => ((-1 : k) ^ m) • (A.grade m).subtype))
    (DirectSum.lof k ℤ (fun m => ↥(A.grade m)) n ⟨x, hx⟩) = ((-1 : k) ^ n) • x
  rw [DirectSum.toModule_lof]
  rfl

noncomputable def parity {k : Type} [Field k] (A : DGA k) : A.carrier →ₐ[k] A.carrier :=
  AlgHom.ofLinearMap (parityLinear A)
    (by rw [parityLinear_of_mem A A.one_mem, zpow_zero, one_smul])
    (fun x y => by
      induction x using dga_induction_grade A with
      | h0 => simp
      | hadd x₁ x₂ ih1 ih2 => rw [add_mul, map_add, map_add, add_mul, ih1, ih2]
      | hgrade p x hx =>
        induction y using dga_induction_grade A with
        | h0 => simp
        | hadd y₁ y₂ ih1 ih2 => rw [mul_add, map_add, map_add, mul_add, ih1, ih2]
        | hgrade q y hy =>
          rw [parityLinear_of_mem A (A.mul_mem hx hy),
            parityLinear_of_mem A hx, parityLinear_of_mem A hy,
            smul_mul_smul_comm, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)])

lemma parity_of_mem {k : Type} [Field k] (A : DGA k) {n : ℤ} {x : A.carrier}
    (hx : x ∈ A.grade n) : parity A x = ((-1 : k) ^ n) • x :=
  parityLinear_of_mem A hx

lemma parity_mem_grade {k : Type} [Field k] (A : DGA k) {n : ℤ} {x : A.carrier}
    (hx : x ∈ A.grade n) : parity A x ∈ A.grade n := by
  rw [parity_of_mem A hx]; exact Submodule.smul_mem _ _ hx

lemma parity_d {k : Type} [Field k] (A : DGA k) (x : A.carrier) :
    parity A (A.d x) = - A.d (parity A x) := by
  induction x using dga_induction_grade A with
  | h0 => simp
  | hadd x₁ x₂ ih1 ih2 => simp only [map_add, ih1, ih2, neg_add]
  | hgrade n x hx =>
    rw [parity_of_mem A (A.d_mem hx), parity_of_mem A hx, map_smul,
      zpow_sub₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, div_neg, div_one, neg_smul]

lemma d_mul_parity {k : Type} [Field k] (A : DGA k) (x y : A.carrier) :
    A.d (x * y) = A.d x * y + parity A x * A.d y := by
  induction x using dga_induction_grade A with
  | h0 => simp
  | hadd x₁ x₂ ih1 ih2 =>
    rw [add_mul, map_add, map_add, map_add, add_mul, add_mul, ih1, ih2]; abel
  | hgrade n x hx =>
    rw [A.leibniz hx, parity_of_mem A hx, smul_mul_assoc]

/-- Carrier of the characteristic-free path DGA `Path(X)`. -/
structure PathCarrier {k : Type} [Field k] (X : DGA k) where
  fst : X.carrier
  snd : X.carrier
  h : X.carrier

lemma PathCarrier.ext {k : Type} [Field k] {X : DGA k} {p q : PathCarrier X}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) (h3 : p.h = q.h) : p = q := by
  cases p; cases q; simp only [PathCarrier.mk.injEq]; exact ⟨h1, h2, h3⟩

noncomputable instance instRingPathCarrier {k : Type} [Field k] (X : DGA k) :
    Ring (PathCarrier X) where
  add p q := ⟨p.fst + q.fst, p.snd + q.snd, p.h + q.h⟩
  add_assoc _ _ _ := PathCarrier.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0, 0⟩
  zero_add _ := PathCarrier.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := PathCarrier.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul n p := ⟨n • p.fst, n • p.snd, n • p.h⟩
  nsmul_zero _ := PathCarrier.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := PathCarrier.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  neg p := ⟨-p.fst, -p.snd, -p.h⟩
  zsmul n p := ⟨n • p.fst, n • p.snd, n • p.h⟩
  zsmul_zero' _ := PathCarrier.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n p := PathCarrier.ext
    (by change ((n + 1 : ℕ) : ℤ) • p.fst = (n : ℤ) • p.fst + p.fst
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change ((n + 1 : ℕ) : ℤ) • p.snd = (n : ℤ) • p.snd + p.snd
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change ((n + 1 : ℕ) : ℤ) • p.h = (n : ℤ) • p.h + p.h
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n p := PathCarrier.ext
    (by change Int.negSucc n • p.fst = -(((n + 1 : ℕ) : ℤ) • p.fst)
        rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • p.snd = -(((n + 1 : ℕ) : ℤ) • p.snd)
        rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • p.h = -(((n + 1 : ℕ) : ℤ) • p.h)
        rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ :=
    PathCarrier.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := PathCarrier.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul p q := ⟨p.fst * q.fst, p.snd * q.snd, p.h * q.snd + parity X p.fst * q.h⟩
  left_distrib p q r := by
    apply PathCarrier.ext (mul_add _ _ _) (mul_add _ _ _)
    change p.h * (q.snd + r.snd) + parity X p.fst * (q.h + r.h) =
      (p.h * q.snd + parity X p.fst * q.h) + (p.h * r.snd + parity X p.fst * r.h)
    simp only [mul_add]; abel
  right_distrib p q r := by
    apply PathCarrier.ext (add_mul _ _ _) (add_mul _ _ _)
    change (p.h + q.h) * r.snd + parity X (p.fst + q.fst) * r.h =
      (p.h * r.snd + parity X p.fst * r.h) + (q.h * r.snd + parity X q.fst * r.h)
    simp only [add_mul, map_add]; abel
  zero_mul p := by
    apply PathCarrier.ext (zero_mul _) (zero_mul _)
    change 0 * p.snd + parity X 0 * p.h = 0
    simp only [zero_mul, map_zero, add_zero]
  mul_zero p := by
    apply PathCarrier.ext (mul_zero _) (mul_zero _)
    change p.h * 0 + parity X p.fst * 0 = 0
    simp only [mul_zero, add_zero]
  mul_assoc p q r := by
    apply PathCarrier.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
    change (p.h * q.snd + parity X p.fst * q.h) * r.snd + parity X (p.fst * q.fst) * r.h =
      p.h * (q.snd * r.snd) + parity X p.fst * (q.h * r.snd + parity X q.fst * r.h)
    simp only [add_mul, mul_add, mul_assoc, map_mul]; abel
  one := ⟨1, 1, 0⟩
  one_mul p := by
    apply PathCarrier.ext (one_mul _) (one_mul _)
    change 0 * p.snd + parity X 1 * p.h = p.h
    simp only [zero_mul, zero_add, map_one, one_mul]
  mul_one p := by
    apply PathCarrier.ext (mul_one _) (mul_one _)
    change p.h * 1 + parity X p.fst * 0 = p.h
    simp only [mul_one, mul_zero, add_zero]

noncomputable instance instModulePathCarrier {k : Type} [Field k] (X : DGA k) :
    Module k (PathCarrier X) where
  smul c p := ⟨c • p.fst, c • p.snd, c • p.h⟩
  one_smul _ := PathCarrier.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := PathCarrier.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := PathCarrier.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := PathCarrier.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := PathCarrier.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := PathCarrier.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

noncomputable instance instAlgebraPathCarrier {k : Type} [Field k] (X : DGA k) :
    Algebra k (PathCarrier X) where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k X.carrier c, algebraMap k X.carrier c, 0⟩
      map_one' := PathCarrier.ext (map_one _) (map_one _) rfl
      map_mul' := fun _ _ => PathCarrier.ext (map_mul _ _ _) (map_mul _ _ _)
        (by change (0 : X.carrier) = 0 * _ + _ * 0; simp)
      map_zero' := PathCarrier.ext (map_zero _) (map_zero _) rfl
      map_add' := fun _ _ => PathCarrier.ext (map_add _ _ _) (map_add _ _ _) (add_zero 0).symm }
  commutes' c p := by
    apply PathCarrier.ext (Algebra.commutes c p.fst) (Algebra.commutes c p.snd)
    change 0 * p.snd + parity X (algebraMap k X.carrier c) * p.h =
      p.h * algebraMap k X.carrier c + parity X p.fst * 0
    rw [zero_mul, zero_add, mul_zero, add_zero, (parity X).commutes c, Algebra.commutes]
  smul_def' c p := by
    apply PathCarrier.ext (Algebra.smul_def c p.fst) (Algebra.smul_def c p.snd)
    change c • p.h = 0 * p.snd + parity X (algebraMap k X.carrier c) * p.h
    rw [zero_mul, zero_add, (parity X).commutes c, Algebra.smul_def]

def pathGrade {k : Type} [Field k] (X : DGA k) (n : ℤ) : Submodule k (PathCarrier X) where
  carrier := { p | p.fst ∈ X.grade n ∧ p.snd ∈ X.grade n ∧ p.h ∈ X.grade (n + 1) }
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩ =>
    ⟨Submodule.add_mem _ h1 g1, Submodule.add_mem _ h2 g2, Submodule.add_mem _ h3 g3⟩
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
  smul_mem' := fun c _ ⟨h1, h2, h3⟩ =>
    ⟨Submodule.smul_mem _ c h1, Submodule.smul_mem _ c h2, Submodule.smul_mem _ c h3⟩

noncomputable def pathD {k : Type} [Field k] (X : DGA k) :
    PathCarrier X →ₗ[k] PathCarrier X where
  toFun p := ⟨X.d p.fst, X.d p.snd, p.fst - p.snd - X.d p.h⟩
  map_add' p q := by
    apply PathCarrier.ext (map_add _ _ _) (map_add _ _ _)
    change (p.fst + q.fst) - (p.snd + q.snd) - X.d (p.h + q.h) =
      (p.fst - p.snd - X.d p.h) + (q.fst - q.snd - X.d q.h)
    rw [map_add]; abel
  map_smul' c p := by
    apply PathCarrier.ext (map_smul _ _ _) (map_smul _ _ _)
    change c • p.fst - c • p.snd - X.d (c • p.h) = c • (p.fst - p.snd - X.d p.h)
    rw [map_smul, smul_sub, smul_sub]

noncomputable def pathDecompFun {k : Type} [Field k] (X : DGA k) (p : PathCarrier X) :
    DirectSum ℤ (fun n => ↥(pathGrade X n)) :=
  DFinsupp.mk
    ((dgaDecomp X p.fst).support ∪ (dgaDecomp X p.snd).support ∪
      (dgaDecomp X p.h).support.image (fun m => m - 1))
    (fun n => ⟨⟨(dgaDecomp X p.fst n).1, (dgaDecomp X p.snd n).1, (dgaDecomp X p.h (n + 1)).1⟩,
      ⟨(dgaDecomp X p.fst n).2, (dgaDecomp X p.snd n).2, (dgaDecomp X p.h (n + 1)).2⟩⟩)

lemma pathDecompFun_apply {k : Type} [Field k] (X : DGA k) (p : PathCarrier X) (n : ℤ) :
    (pathDecompFun X p n).1 =
      ⟨(dgaDecomp X p.fst n).1, (dgaDecomp X p.snd n).1, (dgaDecomp X p.h (n + 1)).1⟩ := by
  unfold pathDecompFun
  simp only [DFinsupp.mk_apply]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and,
      DFinsupp.mem_support_toFun, not_not] at h
    have h3 : dgaDecomp X p.h (n + 1) = 0 := by
      by_contra hne
      exact h.2 (n + 1) hne (add_sub_cancel_right n 1)
    rw [h.1.1, h.1.2, h3]
    rfl

noncomputable def pathMapFst {k : Type} [Field k] (X : DGA k) :
    DirectSum ℤ (fun n => ↥(pathGrade X n)) →+ DirectSum ℤ (fun n => ↥(X.grade n)) :=
  DirectSum.map fun _ =>
    { toFun := fun p => ⟨p.1.fst, p.2.1⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }

noncomputable def pathMapSnd {k : Type} [Field k] (X : DGA k) :
    DirectSum ℤ (fun n => ↥(pathGrade X n)) →+ DirectSum ℤ (fun n => ↥(X.grade n)) :=
  DirectSum.map fun _ =>
    { toFun := fun p => ⟨p.1.snd, p.2.2.1⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }

noncomputable def pathMapH {k : Type} [Field k] (X : DGA k) :
    DirectSum ℤ (fun n => ↥(pathGrade X n)) →+ X.carrier :=
  DirectSum.toAddMonoid fun _ =>
    { toFun := fun p => p.1.h, map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma pathCoe_eval {k : Type} [Field k] (X : DGA k)
    (f : DirectSum ℤ (fun n => ↥(pathGrade X n))) :
    (DirectSum.coeAddMonoidHom (pathGrade X) f).fst =
      DirectSum.coeAddMonoidHom X.grade (pathMapFst X f) ∧
    (DirectSum.coeAddMonoidHom (pathGrade X) f).snd =
      DirectSum.coeAddMonoidHom X.grade (pathMapSnd X f) ∧
    (DirectSum.coeAddMonoidHom (pathGrade X) f).h = pathMapH X f := by
  induction f using DirectSum.induction_on with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | of n p =>
    simp [pathMapFst, pathMapSnd, pathMapH, DirectSum.coeAddMonoidHom_of, DirectSum.map_of,
      DirectSum.toAddMonoid_of]
  | add f₁ f₂ ih1 ih2 =>
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, show (DirectSum.coeAddMonoidHom (pathGrade X) f₁ +
        DirectSum.coeAddMonoidHom (pathGrade X) f₂).fst =
        (DirectSum.coeAddMonoidHom (pathGrade X) f₁).fst +
        (DirectSum.coeAddMonoidHom (pathGrade X) f₂).fst from rfl, ih1.1, ih2.1, map_add, map_add]
    · rw [map_add, show (DirectSum.coeAddMonoidHom (pathGrade X) f₁ +
        DirectSum.coeAddMonoidHom (pathGrade X) f₂).snd =
        (DirectSum.coeAddMonoidHom (pathGrade X) f₁).snd +
        (DirectSum.coeAddMonoidHom (pathGrade X) f₂).snd from rfl,
        ih1.2.1, ih2.2.1, map_add, map_add]
    · rw [map_add, show (DirectSum.coeAddMonoidHom (pathGrade X) f₁ +
        DirectSum.coeAddMonoidHom (pathGrade X) f₂).h =
        (DirectSum.coeAddMonoidHom (pathGrade X) f₁).h +
        (DirectSum.coeAddMonoidHom (pathGrade X) f₂).h from rfl, ih1.2.2, ih2.2.2, map_add]

lemma pathCoe_h_decomp {k : Type} [Field k] (X : DGA k)
    (f : DirectSum ℤ (fun n => ↥(pathGrade X n))) (m : ℤ) :
    (dgaDecomp X (DirectSum.coeAddMonoidHom (pathGrade X) f).h m).1 = (f (m - 1)).1.h := by
  rw [(pathCoe_eval X f).2.2]
  induction f using DirectSum.induction_on with
  | zero => simp; rfl
  | of n p =>
    simp only [pathMapH, DirectSum.toAddMonoid_of]
    change (dgaDecomp X p.1.h m).1 = _
    rw [dgaDecomp_of_mem X p.2.2.2]
    by_cases hm : m = n + 1
    · subst hm
      rw [DirectSum.of_eq_same, show n + 1 - 1 = n from add_sub_cancel_right n 1,
        DirectSum.of_eq_same]
    · have hm' : m - 1 ≠ n := by omega
      rw [DirectSum.of_eq_of_ne _ _ _ hm, DirectSum.of_eq_of_ne _ _ _ hm']
      rfl
  | add f₁ f₂ ih1 ih2 =>
    simp only [map_add, DirectSum.add_apply, Submodule.coe_add, ih1, ih2]
    rfl

/-- The characteristic-free path DGA `Path(X)`. -/
noncomputable abbrev PathDGA {k : Type} [Field k] (X : DGA k) : DGA k where
  carrier := PathCarrier X
  grade := pathGrade X
  isInternal := by
    refine Function.bijective_iff_has_inverse.mpr ⟨pathDecompFun X, ?_, ?_⟩
    · intro f
      apply DFinsupp.ext; intro n
      have h1 :
          (dgaDecomp X (DirectSum.coeAddMonoidHom (pathGrade X) f).fst n).1 = (f n).1.fst := by
        rw [(pathCoe_eval X f).1, dgaDecomp_coeAddMonoidHom]; rfl
      have h2 :
          (dgaDecomp X (DirectSum.coeAddMonoidHom (pathGrade X) f).snd n).1 = (f n).1.snd := by
        rw [(pathCoe_eval X f).2.1, dgaDecomp_coeAddMonoidHom]; rfl
      have h3 :
          (dgaDecomp X (DirectSum.coeAddMonoidHom (pathGrade X) f).h (n + 1)).1 = (f n).1.h := by
        rw [pathCoe_h_decomp X f (n + 1), add_sub_cancel_right]
      apply Subtype.ext
      rw [pathDecompFun_apply]
      exact PathCarrier.ext h1 h2 h3
    · intro p
      have hc := pathCoe_eval X (pathDecompFun X p)
      apply PathCarrier.ext
      · rw [hc.1]
        have hm : pathMapFst X (pathDecompFun X p) = dgaDecomp X p.fst := by
          ext n; exact congrArg PathCarrier.fst (pathDecompFun_apply X p n)
        rw [hm]; exact (dgaDecomp X).symm_apply_apply p.fst
      · rw [hc.2.1]
        have hm : pathMapSnd X (pathDecompFun X p) = dgaDecomp X p.snd := by
          ext n; exact congrArg PathCarrier.snd (pathDecompFun_apply X p n)
        rw [hm]; exact (dgaDecomp X).symm_apply_apply p.snd
      · apply (dgaDecomp X).injective
        ext m
        rw [pathCoe_h_decomp X (pathDecompFun X p) m]
        have h := congrArg PathCarrier.h (pathDecompFun_apply X p (m - 1))
        rw [sub_add_cancel] at h
        exact h
  one_mem := ⟨X.one_mem, X.one_mem, Submodule.zero_mem _⟩
  mul_mem := fun {p q x y} hx hy =>
    ⟨X.mul_mem hx.1 hy.1, X.mul_mem hx.2.1 hy.2.1,
      Submodule.add_mem _
        (by rw [show p + q + 1 = (p + 1) + q by omega]; exact X.mul_mem hx.2.2 hy.2.1)
        (by rw [show p + q + 1 = p + (q + 1) by omega]
            exact X.mul_mem (parity_mem_grade X hx.1) hy.2.2)⟩
  d := pathD X
  d_mem := fun {n x} hx =>
    ⟨X.d_mem hx.1, X.d_mem hx.2.1,
      Submodule.sub_mem _ (Submodule.sub_mem _
        (by rw [sub_add_cancel]; exact hx.1)
        (by rw [sub_add_cancel]; exact hx.2.1))
        (by rw [show n - 1 + 1 = n + 1 - 1 by omega]; exact X.d_mem hx.2.2)⟩
  d_comp_d := fun p => by
    apply PathCarrier.ext (X.d_comp_d _) (X.d_comp_d _)
    change X.d p.fst - X.d p.snd - X.d (p.fst - p.snd - X.d p.h) = 0
    rw [map_sub, map_sub, X.d_comp_d]; abel
  leibniz := fun {n p q} hp => by
    apply PathCarrier.ext (X.leibniz hp.1) (X.leibniz hp.2.1)
    change (p.fst * q.fst) - (p.snd * q.snd) - X.d (p.h * q.snd + parity X p.fst * q.h) =
      ((p.fst - p.snd - X.d p.h) * q.snd + parity X (X.d p.fst) * q.h) +
      ((-1 : k) ^ n) • (p.h * X.d q.snd + parity X p.fst * (q.fst - q.snd - X.d q.h))
    rw [map_add, X.leibniz hp.2.2, d_mul_parity X (parity X p.fst) q.h,
      parity_d X p.fst, parity_of_mem X hp.1, map_smul, map_smul, parity_of_mem X hp.1]
    have hpow : ((-1 : k) ^ n) * ((-1 : k) ^ n) = 1 := by
      rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← two_mul, zpow_mul, zpow_two]
      simp
    have hpow1 : (-1 : k) ^ (n + 1) = -((-1 : k) ^ n) := by
      rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, mul_neg_one]
    rw [hpow1]
    simp only [sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc, neg_smul,
      smul_smul, hpow, one_smul, neg_mul]
    abel

lemma dgaDecomp_pathDGA_apply {k : Type} [Field k] (X : DGA k) (p : PathCarrier X) (n : ℤ) :
    (dgaDecomp (PathDGA X) p n).1 =
      ⟨(dgaDecomp X p.fst n).1, (dgaDecomp X p.snd n).1, (dgaDecomp X p.h (n + 1)).1⟩ := by
  have h : dgaDecomp (PathDGA X) p = pathDecompFun X p := by
    apply (dgaDecomp (PathDGA X)).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change p = DirectSum.coeAddMonoidHom (pathGrade X) (pathDecompFun X p)
    have hc := pathCoe_eval X (pathDecompFun X p)
    symm
    apply PathCarrier.ext
    · rw [hc.1]
      have hm : pathMapFst X (pathDecompFun X p) = dgaDecomp X p.fst := by
        ext m; exact congrArg PathCarrier.fst (pathDecompFun_apply X p m)
      rw [hm]; exact (dgaDecomp X).symm_apply_apply p.fst
    · rw [hc.2.1]
      have hm : pathMapSnd X (pathDecompFun X p) = dgaDecomp X p.snd := by
        ext m; exact congrArg PathCarrier.snd (pathDecompFun_apply X p m)
      rw [hm]; exact (dgaDecomp X).symm_apply_apply p.snd
    · apply (dgaDecomp X).injective
      ext m
      rw [pathCoe_h_decomp X (pathDecompFun X p) m]
      have hh := congrArg PathCarrier.h (pathDecompFun_apply X p (m - 1))
      rw [sub_add_cancel] at hh
      exact hh
  rw [h, pathDecompFun_apply]

noncomputable def pathEv0 {k : Type} [Field k] (X : DGA k) : DGAHom (PathDGA X) X where
  toAlgHom :=
    { toFun := PathCarrier.fst
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_grade := fun hx => hx.1
  map_d := fun _ => rfl

noncomputable def pathEv1 {k : Type} [Field k] (X : DGA k) : DGAHom (PathDGA X) X where
  toAlgHom :=
    { toFun := PathCarrier.snd
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_grade := fun hx => hx.2.1
  map_d := fun _ => rfl

noncomputable def pathDiag {k : Type} [Field k] (X : DGA k) : DGAHom X (PathDGA X) where
  toAlgHom :=
    { toFun := fun x => ⟨x, x, 0⟩
      map_one' := rfl
      map_mul' := fun _ _ => PathCarrier.ext rfl rfl (by
        change (0 : X.carrier) = 0 * _ + _ * 0; simp)
      map_zero' := rfl
      map_add' := fun _ _ => PathCarrier.ext rfl rfl (add_zero 0).symm
      commutes' := fun _ => rfl }
  map_grade := fun hx => ⟨hx, hx, Submodule.zero_mem _⟩
  map_d := fun x => PathCarrier.ext rfl rfl (by
    change (0 : X.carrier) = x - x - X.d 0; simp)

noncomputable def mapPath {k : Type} [Field k] {X Y : DGA k} (f : DGAHom X Y) :
    DGAHom (PathDGA X) (PathDGA Y) where
  toAlgHom :=
    { toFun := fun p => ⟨f.toAlgHom p.fst, f.toAlgHom p.snd, f.toAlgHom p.h⟩
      map_one' := PathCarrier.ext (map_one _) (map_one _) (map_zero _)
      map_mul' := fun p q => by
        apply PathCarrier.ext (map_mul _ _ _) (map_mul _ _ _)
        change f.toAlgHom (p.h * q.snd + parity X p.fst * q.h) =
          f.toAlgHom p.h * f.toAlgHom q.snd + parity Y (f.toAlgHom p.fst) * f.toAlgHom q.h
        rw [map_add, map_mul, map_mul]
        congr 2
        have hpar : ∀ x : X.carrier, f.toAlgHom (parity X x) = parity Y (f.toAlgHom x) := by
          intro x
          induction x using dga_induction_grade X with
          | h0 => simp
          | hadd x₁ x₂ ih1 ih2 => simp [ih1, ih2]
          | hgrade m x hx =>
            rw [parity_of_mem X hx, map_smul, parity_of_mem Y (f.map_grade hx)]
        exact hpar p.fst
      map_zero' := PathCarrier.ext (map_zero _) (map_zero _) (map_zero _)
      map_add' := fun _ _ => PathCarrier.ext (map_add _ _ _) (map_add _ _ _) (map_add _ _ _)
      commutes' := fun c => PathCarrier.ext (f.toAlgHom.commutes c) (f.toAlgHom.commutes c)
        (map_zero _) }
  map_grade := fun hx => ⟨f.map_grade hx.1, f.map_grade hx.2.1, f.map_grade hx.2.2⟩
  map_d := fun p => by
    apply PathCarrier.ext (f.map_d _) (f.map_d _)
    change f.toAlgHom (p.fst - p.snd - X.d p.h) =
      f.toAlgHom p.fst - f.toAlgHom p.snd - Y.d (f.toAlgHom p.h)
    rw [map_sub, map_sub, f.map_d]

lemma mapHomology_eq_of_pathHomotopy {k : Type} [Field k] {A B : DGA k}
    (H : DGAHom A (PathDGA B)) (n : ℤ) :
    mapHomology (DGAHom.comp (pathEv0 B) H) n = mapHomology (DGAHom.comp (pathEv1 B) H) n := by
  let hMap : A.carrier →ₗ[k] B.carrier :=
    { toFun := fun a => (H.toAlgHom a).h
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  refine mapHomology_eq_of_chainHomotopy hMap (fun ha => (H.map_grade ha).2.2) (fun a => ?_) n
  have hd := congrArg PathCarrier.h (H.map_d a)
  change (H.toAlgHom (A.d a)).h = (H.toAlgHom a).fst - (H.toAlgHom a).snd - B.d (H.toAlgHom a).h
    at hd
  change B.d (H.toAlgHom a).h + (H.toAlgHom (A.d a)).h = (H.toAlgHom a).fst - (H.toAlgHom a).snd
  rw [hd]; abel

lemma baseDGA_hom_grade_eq {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k))
    (n : ℤ) (x y : W.carrier) (hxy : q.toAlgHom x = q.toAlgHom y) :
    q.toAlgHom (dgaDecomp W x n).1 = q.toAlgHom (dgaDecomp W y n).1 := by
  by_cases hn : n = 0
  · subst hn
    have hcomp : ∀ z : W.carrier, q.toAlgHom z = q.toAlgHom (dgaDecomp W z 0).1 := by
      intro z
      have hz : z = DirectSum.coeLinearMap W.grade (dgaDecomp W z) :=
        ((dgaDecomp W).symm_apply_apply z).symm
      conv_lhs => rw [hz]
      generalize dgaDecomp W z = f
      induction f using DirectSum.induction_on with
      | zero => simp
      | of m u =>
        rw [DirectSum.coeLinearMap_of]
        by_cases hm : m = 0
        · subst hm; rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)]
          have hu0 : q.toAlgHom u.1 = 0 :=
            mem_deg0Grade_ne_zero (k := k) (U := k) hm (q.map_grade u.2)
          simpa using hu0
      | add f₁ f₂ ih1 ih2 =>
        simp only [map_add, DirectSum.add_apply, Submodule.coe_add, ih1, ih2]
    rw [← hcomp x, ← hcomp y, hxy]
  · have hx : q.toAlgHom (dgaDecomp W x n).1 = 0 :=
      mem_deg0Grade_ne_zero (k := k) (U := k) hn (q.map_grade (dgaDecomp W x n).2)
    have hy : q.toAlgHom (dgaDecomp W y n).1 = 0 :=
      mem_deg0Grade_ne_zero (k := k) (U := k) hn (q.map_grade (dgaDecomp W y n).2)
    exact hx.trans hy.symm

/-- Fiber product `W ×_k W` as a homogeneous sub-DGA of `ProdDGA W W`. -/
def FiberProdSubalg {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    Subalgebra k (W.carrier × W.carrier) where
  carrier := { p | q.toAlgHom p.1 = q.toAlgHom p.2 }
  mul_mem' := fun {a b} ha hb => by
    change q.toAlgHom (a.1 * b.1) = q.toAlgHom (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := rfl
  add_mem' := fun {a b} ha hb => by
    change q.toAlgHom (a.1 + b.1) = q.toAlgHom (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  zero_mem' := rfl
  algebraMap_mem' := fun _ => rfl

lemma mem_fiberProdSubalg {k : Type} [Field k] {W : DGA k} {q : DGAHom W (baseDGA k)}
    {p : W.carrier × W.carrier} :
    p ∈ FiberProdSubalg q ↔ q.toAlgHom p.1 = q.toAlgHom p.2 := Iff.rfl

noncomputable abbrev FiberProdDGA {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    DGA k :=
  SubDGA (ProdDGA W W) (FiberProdSubalg q)
    (fun p hp n => by
      rw [mem_fiberProdSubalg]
      have hdec := dgaDecomp_prodDGA_apply W W p n
      change q.toAlgHom (dgaDecomp (ProdDGA W W) p n).1.1 =
        q.toAlgHom (dgaDecomp (ProdDGA W W) p n).1.2
      rw [hdec]
      exact baseDGA_hom_grade_eq q n p.1 p.2 (mem_fiberProdSubalg.mp hp))
    (fun p hp => by
      rw [mem_fiberProdSubalg]
      change q.toAlgHom (W.d p.1) = q.toAlgHom (W.d p.2)
      rw [q.map_d, q.map_d, mem_fiberProdSubalg.mp hp])

noncomputable def fiberProdFst {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    DGAHom (FiberProdDGA q) W where
  toAlgHom :=
    { toFun := fun p => p.1.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_grade := fun hx => hx.1
  map_d := fun _ => rfl

noncomputable def fiberProdDiag {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    DGAHom W (FiberProdDGA q) where
  toAlgHom :=
    { toFun := fun x => ⟨(x, x), mem_fiberProdSubalg.mpr rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_grade := fun hx => ⟨hx, hx⟩
  map_d := fun _ => rfl

lemma isQuasiIso_fiberProdFst {k : Type} [Field k] {W : DGA k}
    (q : DGAHom W (baseDGA k)) (hq : IsQuasiIso q) :
    IsQuasiIso (fiberProdFst q) := by
  intro n
  have hcomp : DGAHom.comp (fiberProdFst q) (fiberProdDiag q) = DGAHom.id W := by
    apply DGAHom.ext; exact AlgHom.ext fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    induction c using Submodule.Quotient.induction_on with
    | H p =>
      rw [LinearMap.mem_ker, mapHomology_mk, Submodule.Quotient.mk_eq_zero] at hc
      rcases hc with ⟨x', hx'g, hx'd⟩
      have hdiff_cyc : p.1.1.2 - p.1.1.1 ∈ cycles W n :=
        ⟨Submodule.sub_mem _ p.2.1.2 p.2.1.1, by
          change W.d (p.1.1.2 - p.1.1.1) = 0
          rw [map_sub]
          have h1 : W.d p.1.1.1 = 0 := congrArg (fun z : FiberProdSubalg q => z.1.1) p.2.2
          have h2 : W.d p.1.1.2 = 0 := congrArg (fun z : FiberProdSubalg q => z.1.2) p.2.2
          rw [h1, h2, sub_self]⟩
      have hq_diff :
          mapHomology q n (Submodule.Quotient.mk ⟨p.1.1.2 - p.1.1.1, hdiff_cyc⟩) = 0 := by
        rw [mapHomology_mk]
        have hz : mapCycles q n ⟨p.1.1.2 - p.1.1.1, hdiff_cyc⟩ = 0 := by
          apply Subtype.ext
          change q.toAlgHom (p.1.1.2 - p.1.1.1) = 0
          rw [map_sub, mem_fiberProdSubalg.mp p.1.2, sub_self]
        rw [hz, Submodule.Quotient.mk_zero]
      have hdiff_zero :
          (Submodule.Quotient.mk ⟨p.1.1.2 - p.1.1.1, hdiff_cyc⟩ : Homology W n) = 0 :=
        (hq n).1 (hq_diff.trans (map_zero _).symm)
      rw [Submodule.Quotient.mk_eq_zero] at hdiff_zero
      rcases hdiff_zero with ⟨z, hzg, hzd⟩
      have hzd' : W.d z = p.1.1.2 - p.1.1.1 := hzd
      obtain ⟨z', hz'g, hz'd, hqz'⟩ :
          ∃ z' ∈ W.grade (n + 1), W.d z' = p.1.1.2 - p.1.1.1 ∧ q.toAlgHom z' = 0 := by
        by_cases hn : n + 1 = 0
        · refine ⟨z - algebraMap k W.carrier (q.toAlgHom z),
            Submodule.sub_mem _ hzg (hn.symm ▸ W.algebraMap_mem_grade_zero _), ?_, ?_⟩
          · rw [map_sub, W.d_algebraMap, sub_zero, hzd']
          · rw [map_sub, q.toAlgHom.commutes]
            exact sub_self (q.toAlgHom z)
        · refine ⟨z, hzg, hzd', mem_deg0Grade_ne_zero (k := k) (U := k) hn (q.map_grade hzg)⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨(x', x' + z'), mem_fiberProdSubalg.mpr (by
        change q.toAlgHom x' = q.toAlgHom (x' + z')
        rw [map_add, hqz', add_zero])⟩, ⟨hx'g, Submodule.add_mem _ hx'g hz'g⟩, ?_⟩
      have hx'd' : W.d x' = p.1.1.1 := hx'd
      apply Subtype.ext; apply Prod.ext
      · exact hx'd'
      · change W.d (x' + z') = p.1.1.2
        rw [map_add, hx'd', hz'd]; abel
  · intro y
    refine ⟨mapHomology (fiberProdDiag q) n y, ?_⟩
    have := congrArg (fun f => mapHomology f n y) hcomp
    simpa [mapHomology_comp, mapHomology_id] using this

/-- Relative path DGA `P_k(W)` as a homogeneous sub-DGA of `PathDGA W`. -/
noncomputable def RelPathSubalg {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    Subalgebra k (PathCarrier W) where
  carrier := { p | q.toAlgHom p.fst = q.toAlgHom p.snd ∧ q.toAlgHom p.h = 0 }
  mul_mem' := fun {a b} ha hb => by
    refine ⟨?_, ?_⟩
    · change q.toAlgHom (a.fst * b.fst) = q.toAlgHom (a.snd * b.snd)
      rw [map_mul, map_mul, ha.1, hb.1]
    · change q.toAlgHom (a.h * b.snd + parity W a.fst * b.h) = 0
      rw [map_add, map_mul, map_mul, ha.2, hb.2, zero_mul, mul_zero, add_zero]
  one_mem' := ⟨rfl, map_zero _⟩
  add_mem' := fun {a b} ha hb => by
    refine ⟨?_, ?_⟩
    · change q.toAlgHom (a.fst + b.fst) = q.toAlgHom (a.snd + b.snd)
      rw [map_add, map_add, ha.1, hb.1]
    · change q.toAlgHom (a.h + b.h) = 0
      rw [map_add, ha.2, hb.2, add_zero]
  zero_mem' := ⟨rfl, map_zero _⟩
  algebraMap_mem' := fun _ => ⟨rfl, map_zero _⟩

lemma mem_relPathSubalg {k : Type} [Field k] {W : DGA k} {q : DGAHom W (baseDGA k)}
    {p : PathCarrier W} :
    p ∈ RelPathSubalg q ↔ q.toAlgHom p.fst = q.toAlgHom p.snd ∧ q.toAlgHom p.h = 0 := Iff.rfl

noncomputable abbrev RelPathDGA {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    DGA k :=
  SubDGA (PathDGA W) (RelPathSubalg q)
    (fun p hp n => by
      rw [mem_relPathSubalg, dgaDecomp_pathDGA_apply]
      have hp' := mem_relPathSubalg.mp hp
      refine ⟨baseDGA_hom_grade_eq q n p.fst p.snd hp'.1, ?_⟩
      have := baseDGA_hom_grade_eq q (n + 1) p.h 0 (hp'.2.trans (map_zero _).symm)
      simpa using this)
    (fun p hp => by
      rw [mem_relPathSubalg]
      have hp' := mem_relPathSubalg.mp hp
      refine ⟨?_, ?_⟩
      · change q.toAlgHom (W.d p.fst) = q.toAlgHom (W.d p.snd)
        rw [q.map_d, q.map_d, hp'.1]
      · change q.toAlgHom (p.fst - p.snd - W.d p.h) = 0
        rw [map_sub, map_sub, hp'.1, sub_self, zero_sub, q.map_d, hp'.2, map_zero, neg_zero])

noncomputable def relPathEv {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    DGAHom (RelPathDGA q) (FiberProdDGA q) where
  toAlgHom :=
    { toFun := fun p => ⟨(p.1.fst, p.1.snd), mem_fiberProdSubalg.mpr (mem_relPathSubalg.mp p.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_grade := fun hx => ⟨hx.1, hx.2.1⟩
  map_d := fun _ => rfl

noncomputable def relPathEv0 {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    DGAHom (RelPathDGA q) W :=
  DGAHom.comp (fiberProdFst q) (relPathEv q)

noncomputable def relPathDiag {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    DGAHom W (RelPathDGA q) where
  toAlgHom :=
    { toFun := fun x => ⟨⟨x, x, 0⟩, mem_relPathSubalg.mpr ⟨rfl, map_zero _⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => Subtype.ext (PathCarrier.ext rfl rfl (by
        change (0 : W.carrier) = 0 * _ + _ * 0; simp))
      map_zero' := rfl
      map_add' := fun _ _ => Subtype.ext (PathCarrier.ext rfl rfl (add_zero 0).symm)
      commutes' := fun _ => rfl }
  map_grade := fun hx => ⟨hx, hx, Submodule.zero_mem _⟩
  map_d := fun x => Subtype.ext (PathCarrier.ext rfl rfl (by
    change (0 : W.carrier) = x - x - W.d 0; simp))

noncomputable def relPathIncl {k : Type} [Field k] {W : DGA k} (q : DGAHom W (baseDGA k)) :
    DGAHom (RelPathDGA q) (PathDGA W) where
  toAlgHom := (RelPathSubalg q).val
  map_grade := fun hx => hx
  map_d := fun _ => rfl

lemma isTrivialFibration_relPathEv {k : Type} [Field k] {W : DGA k}
    (q : DGAHom W (baseDGA k)) (hq : IsQuasiIso q) :
    IsTrivialFibration (relPathEv q) := by
  have hev0_qi : IsQuasiIso (relPathEv0 q) := by
    have hcomp1 : DGAHom.comp (relPathEv0 q) (relPathDiag q) = DGAHom.id W := by
      apply DGAHom.ext; exact AlgHom.ext fun _ => rfl
    let K : (RelPathDGA q).carrier →ₗ[k] (RelPathDGA q).carrier :=
      { toFun := fun p => ⟨⟨0, -p.1.h, 0⟩, mem_relPathSubalg.mpr
          ⟨by simp [(mem_relPathSubalg.mp p.2).2], map_zero _⟩⟩
        map_add' := fun a b => Subtype.ext (PathCarrier.ext (add_zero 0).symm
          (neg_add _ _) (add_zero 0).symm)
        map_smul' := fun c a => Subtype.ext (PathCarrier.ext (smul_zero c).symm
          (smul_neg c a.1.h).symm (smul_zero c).symm) }
    have hK_grade : ∀ {n : ℤ} {p : (RelPathDGA q).carrier},
        p ∈ (RelPathDGA q).grade n → K p ∈ (RelPathDGA q).grade (n + 1) := by
      intro n p hp
      exact ⟨Submodule.zero_mem _, Submodule.neg_mem _ hp.2.2, Submodule.zero_mem _⟩
    have hK_eq : ∀ p : (RelPathDGA q).carrier,
        (RelPathDGA q).d (K p) + K ((RelPathDGA q).d p) =
          (DGAHom.id (RelPathDGA q)).toAlgHom p -
            (DGAHom.comp (relPathDiag q) (relPathEv0 q)).toAlgHom p := by
      intro p
      apply Subtype.ext
      simp only [Subalgebra.coe_add, Subalgebra.coe_sub]
      apply PathCarrier.ext
      · change W.d 0 + 0 = p.1.fst + -p.1.fst; simp
      · change W.d (-p.1.h) + -(p.1.fst - p.1.snd - W.d p.1.h) = p.1.snd + -p.1.fst
        rw [map_neg]; abel
      · change (0 - (-p.1.h) - W.d 0) + 0 = p.1.h + -(0 : W.carrier)
        simp
    intro n
    have h1 : (mapHomology (relPathEv0 q) n).comp (mapHomology (relPathDiag q) n) =
        LinearMap.id := by
      rw [← mapHomology_comp, hcomp1, mapHomology_id]
    have h2 : (mapHomology (relPathDiag q) n).comp (mapHomology (relPathEv0 q) n) =
        LinearMap.id := by
      rw [← mapHomology_comp, ← mapHomology_id (RelPathDGA q) n]
      exact (mapHomology_eq_of_chainHomotopy K hK_grade hK_eq n).symm
    exact Function.bijective_iff_has_inverse.mpr
      ⟨mapHomology (relPathDiag q) n,
        fun x => by simpa using LinearMap.congr_fun h2 x,
        fun y => by simpa using LinearMap.congr_fun h1 y⟩
  have hqi : IsQuasiIso (relPathEv q) :=
    isQuasiIso_of_comp_left (isQuasiIso_fiberProdFst q hq) hev0_qi
  refine ⟨hqi, fun n y hy => ?_⟩
  exact ⟨⟨⟨y.1.1, y.1.2, 0⟩, mem_relPathSubalg.mpr ⟨mem_fiberProdSubalg.mp y.2, map_zero _⟩⟩,
    ⟨hy.1, hy.2, Submodule.zero_mem _⟩, rfl⟩

/-- Clause 1 of `main`: any two homotopy quotients of `k[B]` by `k[A]` are quasi-isomorphic. -/
theorem homotopyQuotient_unique {k : Type} [Field k] {A B : Type} [Group A] [Group B]
    (ι : A →* B) {Q₁ Q₂ : DGA k}
    (hQ₁ : IsHomotopyQuotient k ι Q₁) (hQ₂ : IsHomotopyQuotient k ι Q₂) :
    ∃ f : DGAHom Q₁ Q₂, IsQuasiIso f := by
  rcases hQ₁ with ⟨W₁, j₁, q₁, iB₁, iW₁, hj₁, hq₁, hqj₁, hpo₁⟩
  rcases hQ₂ with ⟨W₂, j₂, q₂, iB₂, iW₂, hj₂, hq₂, hqj₂, hpo₂⟩
  have htf₁ : IsTrivialFibration q₁ := isTrivialFibration_of_to_baseDGA q₁ hq₁
  have htf₂ : IsTrivialFibration q₂ := isTrivialFibration_of_to_baseDGA q₂ hq₂
  obtain ⟨φ, hφj, hφq⟩ := hj₁ q₂ htf₂ j₂ q₁ (hqj₂.trans hqj₁.symm)
  obtain ⟨ψ, hψj, hψq⟩ := hj₂ q₁ htf₁ j₁ q₂ (hqj₁.trans hqj₂.symm)
  have hcompatF : DGAHom.comp iB₂ (groupDGAHom k ι) =
      DGAHom.comp (DGAHom.comp iW₂ φ) j₁ := by
    rw [DGAHom.comp_assoc, hφj, hpo₂.1]
  obtain ⟨F, ⟨hFB, hFW⟩, _⟩ := hpo₁.2 iB₂ (DGAHom.comp iW₂ φ) hcompatF
  have hcompatG : DGAHom.comp iB₁ (groupDGAHom k ι) =
      DGAHom.comp (DGAHom.comp iW₁ ψ) j₂ := by
    rw [DGAHom.comp_assoc, hψj, hpo₁.1]
  obtain ⟨G, ⟨hGB, hGW⟩, _⟩ := hpo₂.2 iB₁ (DGAHom.comp iW₁ ψ) hcompatG
  have hGF : ∀ n : ℤ, mapHomology (DGAHom.comp G F) n = LinearMap.id := by
    let pair₁ : DGAHom W₁ (FiberProdDGA q₁) :=
      { toAlgHom :=
          { toFun := fun w => ⟨((DGAHom.comp ψ φ).toAlgHom w, w), mem_fiberProdSubalg.mpr (by
              change q₁.toAlgHom (ψ.toAlgHom (φ.toAlgHom w)) = q₁.toAlgHom w
              have h1 := congrArg (fun f => f.toAlgHom (φ.toAlgHom w)) hψq
              have h2 := congrArg (fun f => f.toAlgHom w) hφq
              exact h1.trans h2)⟩
            map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
            map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) rfl)
            map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
            map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) rfl)
            commutes' := fun c =>
              Subtype.ext (Prod.ext ((DGAHom.comp ψ φ).toAlgHom.commutes c) rfl) }
        map_grade := fun hw => ⟨(DGAHom.comp ψ φ).map_grade hw, hw⟩
        map_d := fun w => Subtype.ext (Prod.ext ((DGAHom.comp ψ φ).map_d w) rfl) }
    have hsq₁ : DGAHom.comp (relPathEv q₁) (DGAHom.comp (relPathDiag q₁) j₁) =
        DGAHom.comp pair₁ j₁ := by
      apply DGAHom.ext; refine AlgHom.ext fun x => ?_
      apply Subtype.ext; apply Prod.ext
      · change j₁.toAlgHom x = ψ.toAlgHom (φ.toAlgHom (j₁.toAlgHom x))
        have h1 : φ.toAlgHom (j₁.toAlgHom x) = j₂.toAlgHom x :=
          congrArg (fun f => f.toAlgHom x) hφj
        have h2 : ψ.toAlgHom (j₂.toAlgHom x) = j₁.toAlgHom x :=
          congrArg (fun f => f.toAlgHom x) hψj
        rw [h1, h2]
      · rfl
    obtain ⟨L₁, hL₁j, hL₁ev⟩ := hj₁ (relPathEv q₁) (isTrivialFibration_relPathEv q₁ hq₁)
      (DGAHom.comp (relPathDiag q₁) j₁) pair₁ hsq₁
    let u₁ : DGAHom (groupDGA k B) (PathDGA Q₁) := DGAHom.comp (pathDiag Q₁) iB₁
    let v₁ : DGAHom W₁ (PathDGA Q₁) := DGAHom.comp (mapPath iW₁) (DGAHom.comp (relPathIncl q₁) L₁)
    have hcompatH₁ : DGAHom.comp u₁ (groupDGAHom k ι) = DGAHom.comp v₁ j₁ := by
      rw [show DGAHom.comp v₁ j₁ =
        DGAHom.comp (mapPath iW₁) (DGAHom.comp (relPathIncl q₁) (DGAHom.comp L₁ j₁)) by
          simp only [v₁, DGAHom.comp_assoc], hL₁j]
      apply DGAHom.ext; refine AlgHom.ext fun x => ?_
      have hpo := congrArg (fun f => f.toAlgHom x) hpo₁.1
      apply PathCarrier.ext hpo hpo
      change (0 : Q₁.carrier) = iW₁.toAlgHom 0
      exact (map_zero _).symm
    obtain ⟨H₁, ⟨hH₁B, hH₁W⟩, _⟩ := hpo₁.2 u₁ v₁ hcompatH₁
    have hev0_eq : DGAHom.comp (pathEv0 Q₁) H₁ = DGAHom.comp G F := by
      have huniq := hpo₁.2 iB₁ (DGAHom.comp iW₁ (DGAHom.comp ψ φ)) (by
        rw [DGAHom.comp_assoc, DGAHom.comp_assoc ψ φ j₁, hφj, hψj, hpo₁.1])
      have hleft : DGAHom.comp (DGAHom.comp (pathEv0 Q₁) H₁) iB₁ = iB₁ ∧
          DGAHom.comp (DGAHom.comp (pathEv0 Q₁) H₁) iW₁ =
            DGAHom.comp iW₁ (DGAHom.comp ψ φ) := by
        refine ⟨?_, ?_⟩
        · rw [DGAHom.comp_assoc, hH₁B]; apply DGAHom.ext; exact AlgHom.ext fun _ => rfl
        · rw [DGAHom.comp_assoc, hH₁W]
          apply DGAHom.ext; refine AlgHom.ext fun w => ?_
          have hev := congrArg (fun f => (f.toAlgHom w).1.1) hL₁ev
          exact congrArg iW₁.toAlgHom hev
      have hright : DGAHom.comp (DGAHom.comp G F) iB₁ = iB₁ ∧
          DGAHom.comp (DGAHom.comp G F) iW₁ = DGAHom.comp iW₁ (DGAHom.comp ψ φ) := by
        refine ⟨?_, ?_⟩
        · rw [DGAHom.comp_assoc, hFB, hGB]
        · rw [DGAHom.comp_assoc, hFW, ← DGAHom.comp_assoc, hGW, DGAHom.comp_assoc]
      exact huniq.unique hleft hright
    have hev1_eq : DGAHom.comp (pathEv1 Q₁) H₁ = DGAHom.id Q₁ := by
      have huniq := hpo₁.2 iB₁ iW₁ hpo₁.1
      have hleft : DGAHom.comp (DGAHom.comp (pathEv1 Q₁) H₁) iB₁ = iB₁ ∧
          DGAHom.comp (DGAHom.comp (pathEv1 Q₁) H₁) iW₁ = iW₁ := by
        refine ⟨?_, ?_⟩
        · rw [DGAHom.comp_assoc, hH₁B]; apply DGAHom.ext; exact AlgHom.ext fun _ => rfl
        · rw [DGAHom.comp_assoc, hH₁W]
          apply DGAHom.ext; refine AlgHom.ext fun w => ?_
          have hev := congrArg (fun f => (f.toAlgHom w).1.2) hL₁ev
          exact congrArg iW₁.toAlgHom hev
      have hright : DGAHom.comp (DGAHom.id Q₁) iB₁ = iB₁ ∧
          DGAHom.comp (DGAHom.id Q₁) iW₁ = iW₁ := ⟨DGAHom.id_comp _, DGAHom.id_comp _⟩
      exact huniq.unique hleft hright
    intro n
    have h := mapHomology_eq_of_pathHomotopy H₁ n
    rw [hev0_eq, hev1_eq, mapHomology_id] at h
    exact h
  have hFG : ∀ n : ℤ, mapHomology (DGAHom.comp F G) n = LinearMap.id := by
    let pair₂ : DGAHom W₂ (FiberProdDGA q₂) :=
      { toAlgHom :=
          { toFun := fun w => ⟨((DGAHom.comp φ ψ).toAlgHom w, w), mem_fiberProdSubalg.mpr (by
              change q₂.toAlgHom (φ.toAlgHom (ψ.toAlgHom w)) = q₂.toAlgHom w
              have h1 := congrArg (fun f => f.toAlgHom (ψ.toAlgHom w)) hφq
              have h2 := congrArg (fun f => f.toAlgHom w) hψq
              exact h1.trans h2)⟩
            map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
            map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) rfl)
            map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
            map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) rfl)
            commutes' := fun c =>
              Subtype.ext (Prod.ext ((DGAHom.comp φ ψ).toAlgHom.commutes c) rfl) }
        map_grade := fun hw => ⟨(DGAHom.comp φ ψ).map_grade hw, hw⟩
        map_d := fun w => Subtype.ext (Prod.ext ((DGAHom.comp φ ψ).map_d w) rfl) }
    have hsq₂ : DGAHom.comp (relPathEv q₂) (DGAHom.comp (relPathDiag q₂) j₂) =
        DGAHom.comp pair₂ j₂ := by
      apply DGAHom.ext; refine AlgHom.ext fun x => ?_
      apply Subtype.ext; apply Prod.ext
      · change j₂.toAlgHom x = φ.toAlgHom (ψ.toAlgHom (j₂.toAlgHom x))
        have h1 : ψ.toAlgHom (j₂.toAlgHom x) = j₁.toAlgHom x :=
          congrArg (fun f => f.toAlgHom x) hψj
        have h2 : φ.toAlgHom (j₁.toAlgHom x) = j₂.toAlgHom x :=
          congrArg (fun f => f.toAlgHom x) hφj
        rw [h1, h2]
      · rfl
    obtain ⟨L₂, hL₂j, hL₂ev⟩ := hj₂ (relPathEv q₂) (isTrivialFibration_relPathEv q₂ hq₂)
      (DGAHom.comp (relPathDiag q₂) j₂) pair₂ hsq₂
    let u₂ : DGAHom (groupDGA k B) (PathDGA Q₂) := DGAHom.comp (pathDiag Q₂) iB₂
    let v₂ : DGAHom W₂ (PathDGA Q₂) := DGAHom.comp (mapPath iW₂) (DGAHom.comp (relPathIncl q₂) L₂)
    have hcompatH₂ : DGAHom.comp u₂ (groupDGAHom k ι) = DGAHom.comp v₂ j₂ := by
      rw [show DGAHom.comp v₂ j₂ =
        DGAHom.comp (mapPath iW₂) (DGAHom.comp (relPathIncl q₂) (DGAHom.comp L₂ j₂)) by
          simp only [v₂, DGAHom.comp_assoc], hL₂j]
      apply DGAHom.ext; refine AlgHom.ext fun x => ?_
      have hpo := congrArg (fun f => f.toAlgHom x) hpo₂.1
      apply PathCarrier.ext hpo hpo
      change (0 : Q₂.carrier) = iW₂.toAlgHom 0
      exact (map_zero _).symm
    obtain ⟨H₂, ⟨hH₂B, hH₂W⟩, _⟩ := hpo₂.2 u₂ v₂ hcompatH₂
    have hev0_eq : DGAHom.comp (pathEv0 Q₂) H₂ = DGAHom.comp F G := by
      have huniq := hpo₂.2 iB₂ (DGAHom.comp iW₂ (DGAHom.comp φ ψ)) (by
        rw [DGAHom.comp_assoc, DGAHom.comp_assoc φ ψ j₂, hψj, hφj, hpo₂.1])
      have hleft : DGAHom.comp (DGAHom.comp (pathEv0 Q₂) H₂) iB₂ = iB₂ ∧
          DGAHom.comp (DGAHom.comp (pathEv0 Q₂) H₂) iW₂ =
            DGAHom.comp iW₂ (DGAHom.comp φ ψ) := by
        refine ⟨?_, ?_⟩
        · rw [DGAHom.comp_assoc, hH₂B]; apply DGAHom.ext; exact AlgHom.ext fun _ => rfl
        · rw [DGAHom.comp_assoc, hH₂W]
          apply DGAHom.ext; refine AlgHom.ext fun w => ?_
          have hev := congrArg (fun f => (f.toAlgHom w).1.1) hL₂ev
          exact congrArg iW₂.toAlgHom hev
      have hright : DGAHom.comp (DGAHom.comp F G) iB₂ = iB₂ ∧
          DGAHom.comp (DGAHom.comp F G) iW₂ = DGAHom.comp iW₂ (DGAHom.comp φ ψ) := by
        refine ⟨?_, ?_⟩
        · rw [DGAHom.comp_assoc, hGB, hFB]
        · rw [DGAHom.comp_assoc, hGW, ← DGAHom.comp_assoc, hFW, DGAHom.comp_assoc]
      exact huniq.unique hleft hright
    have hev1_eq : DGAHom.comp (pathEv1 Q₂) H₂ = DGAHom.id Q₂ := by
      have huniq := hpo₂.2 iB₂ iW₂ hpo₂.1
      have hleft : DGAHom.comp (DGAHom.comp (pathEv1 Q₂) H₂) iB₂ = iB₂ ∧
          DGAHom.comp (DGAHom.comp (pathEv1 Q₂) H₂) iW₂ = iW₂ := by
        refine ⟨?_, ?_⟩
        · rw [DGAHom.comp_assoc, hH₂B]; apply DGAHom.ext; exact AlgHom.ext fun _ => rfl
        · rw [DGAHom.comp_assoc, hH₂W]
          apply DGAHom.ext; refine AlgHom.ext fun w => ?_
          have hev := congrArg (fun f => (f.toAlgHom w).1.2) hL₂ev
          exact congrArg iW₂.toAlgHom hev
      have hright : DGAHom.comp (DGAHom.id Q₂) iB₂ = iB₂ ∧
          DGAHom.comp (DGAHom.id Q₂) iW₂ = iW₂ := ⟨DGAHom.id_comp _, DGAHom.id_comp _⟩
      exact huniq.unique hleft hright
    intro n
    have h := mapHomology_eq_of_pathHomotopy H₂ n
    rw [hev0_eq, hev1_eq, mapHomology_id] at h
    exact h
  refine ⟨F, fun n => ?_⟩
  have h1 := hGF n
  have h2 := hFG n
  rw [mapHomology_comp] at h1 h2
  exact Function.bijective_iff_has_inverse.mpr
    ⟨mapHomology G n,
      fun x => by simpa using LinearMap.congr_fun h1 x,
      fun y => by simpa using LinearMap.congr_fun h2 y⟩

end Proof

end OMA.S_mo_331236

/-! ### Section 2: Unified Semi-Free DGA Construction `SemiFreeDGA k U I δ` -/

namespace OMA.S_mo_331236

section SemiFree

open scoped Classical TensorProduct

lemma directSum_toModule_of {k ι M : Type} [Field k] [DecidableEq ι] {β : ι → Type}
    [∀ i, AddCommMonoid (β i)] [∀ i, Module k (β i)] [AddCommMonoid M] [Module k M]
    (f : ∀ i, β i →ₗ[k] M) (i : ι) (x : β i) :
    DirectSum.toModule k ι M f (DirectSum.of β i x) = f i x := by
  change DirectSum.toModule k ι M f (DirectSum.lof k ι β i x) = f i x
  exact DirectSum.toModule_lof k i x

lemma directSum_of_smul {k ι : Type} [Field k] [DecidableEq ι] {β : ι → Type}
    [∀ i, AddCommMonoid (β i)] [∀ i, Module k (β i)] (i : ι) (c : k) (x : β i) :
    DirectSum.of β i (c • x) = c • DirectSum.of β i x :=
  (DirectSum.lof k ι β i).map_smul c x

/-- Bundled `k`-vector space so recursive tensor products carry their instances automatically. -/
structure Vec (k : Type) [Field k] where
  carrier : Type
  [acg : AddCommGroup carrier]
  [mod : Module k carrier]

instance instACGVec {k : Type} [Field k] (V : Vec k) : AddCommGroup V.carrier := V.acg
instance instModVec {k : Type} [Field k] (V : Vec k) : Module k V.carrier := V.mod

/-- Iterated tensor product `U ⊗_k ... ⊗_k U` with `w.length + 1` copies of `U`. -/
noncomputable abbrev WordVec (k U I : Type) [Field k] [Ring U] [Algebra k U] : List I → Vec k
  | [] => ⟨U⟩
  | _ :: w => ⟨U ⊗[k] (WordVec k U I w).carrier⟩

abbrev WordTensor (k U I : Type) [Field k] [Ring U] [Algebra k U] (w : List I) : Type :=
  (WordVec k U I w).carrier

abbrev SemiFreeCarrier (k U I : Type) [Field k] [Ring U] [Algebra k U] : Type :=
  DirectSum (List I) (WordTensor k U I)

/-- Left multiplication by `u : U` on the leftmost factor of `WordTensor k U I w`. -/
noncomputable def wtMulLeft {k U I : Type} [Field k] [Ring U] [Algebra k U] :
    ∀ (w : List I), U →ₗ[k] WordTensor k U I w →ₗ[k] WordTensor k U I w
  | [] => LinearMap.mul k U
  | _ :: w =>
    { toFun := fun u => TensorProduct.map (LinearMap.mulLeft k u) LinearMap.id
      map_add' := fun u v => by
        apply TensorProduct.ext'
        intro a b
        simp [LinearMap.add_apply, TensorProduct.map_tmul, add_mul, TensorProduct.add_tmul]
      map_smul' := fun c u => by
        apply TensorProduct.ext'
        intro a b
        simp [LinearMap.smul_apply, TensorProduct.map_tmul, TensorProduct.smul_tmul'] }

lemma wtMulLeft_one {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (w : List I) (t : WordTensor k U I w) :
    wtMulLeft w (1 : U) t = t := by
  cases w with
  | nil => exact one_mul t
  | cons i w =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [wtMulLeft, LinearMap.coe_mk, AddHom.coe_mk]
    | add x y ihx ihy => rw [map_add, ihx, ihy]

lemma wtMulLeft_mul {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (w : List I) (u v : U) (t : WordTensor k U I w) :
    wtMulLeft w (u * v) t = wtMulLeft w u (wtMulLeft w v t) := by
  cases w with
  | nil => exact mul_assoc u v t
  | cons i w =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change TensorProduct.map (LinearMap.mulLeft k (u * v)) LinearMap.id (a ⊗ₜ[k] b) =
        TensorProduct.map (LinearMap.mulLeft k u) LinearMap.id
          (TensorProduct.map (LinearMap.mulLeft k v) LinearMap.id (a ⊗ₜ[k] b))
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
      simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]

/-- Left multiplication by `u : U` on `SemiFreeCarrier k U I`. -/
noncomputable def sfMulLeft {k U I : Type} [Field k] [Ring U] [Algebra k U] (u : U) :
    SemiFreeCarrier k U I →ₗ[k] SemiFreeCarrier k U I :=
  DirectSum.toModule k (List I) (SemiFreeCarrier k U I) fun w =>
    (DirectSum.lof k (List I) (WordTensor k U I) w).comp (wtMulLeft w u)

lemma sfMulLeft_of {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (u : U) (w : List I) (t : WordTensor k U I w) :
    sfMulLeft u (DirectSum.of (WordTensor k U I) w t) =
      DirectSum.of (WordTensor k U I) w (wtMulLeft w u t) := by
  unfold sfMulLeft
  rw [directSum_toModule_of]
  rfl

lemma sfMulLeft_one {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (x : SemiFreeCarrier k U I) : sfMulLeft (1 : U) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t => rw [sfMulLeft_of, wtMulLeft_one]
  | add a b iha ihb => rw [map_add, iha, ihb]

lemma sfMulLeft_mul {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (u v : U) (x : SemiFreeCarrier k U I) :
    sfMulLeft (u * v) x = sfMulLeft u (sfMulLeft v x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t => rw [sfMulLeft_of, sfMulLeft_of, sfMulLeft_of, wtMulLeft_mul]
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]

lemma sfMulLeft_add {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (u v : U) (x : SemiFreeCarrier k U I) :
    sfMulLeft (u + v) x = sfMulLeft u x + sfMulLeft v x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t => rw [sfMulLeft_of, sfMulLeft_of, sfMulLeft_of, map_add, LinearMap.add_apply, map_add]
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]; abel

lemma sfMulLeft_zero {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (x : SemiFreeCarrier k U I) : sfMulLeft (0 : U) x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t => rw [sfMulLeft_of, map_zero, LinearMap.zero_apply, map_zero]
  | add a b iha ihb => rw [map_add, iha, ihb, add_zero]

lemma sfMulLeft_smul {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (c : k) (u : U) (x : SemiFreeCarrier k U I) :
    sfMulLeft (c • u) x = c • sfMulLeft u x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t => rw [sfMulLeft_of, sfMulLeft_of, map_smul, LinearMap.smul_apply, directSum_of_smul]
  | add a b iha ihb => rw [map_add, map_add, smul_add, iha, ihb]

/-- Prepending `u · h_i · (-)` to `SemiFreeCarrier k U I`. -/
noncomputable def sfCons {k U I : Type} [Field k] [Ring U] [Algebra k U] (i : I) (u : U) :
    SemiFreeCarrier k U I →ₗ[k] SemiFreeCarrier k U I :=
  DirectSum.toModule k (List I) (SemiFreeCarrier k U I) fun w =>
    (DirectSum.lof k (List I) (WordTensor k U I) (i :: w)).comp
      (TensorProduct.mk k U (WordTensor k U I w) u)

lemma sfCons_of {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (i : I) (u : U) (w : List I) (t : WordTensor k U I w) :
    sfCons i u (DirectSum.of (WordTensor k U I) w t) =
      DirectSum.of (WordTensor k U I) (i :: w) (u ⊗ₜ[k] t) := by
  unfold sfCons
  rw [directSum_toModule_of]
  rfl

lemma sfCons_add {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (i : I) (u v : U) (x : SemiFreeCarrier k U I) :
    sfCons i (u + v) x = sfCons i u x + sfCons i v x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t => rw [sfCons_of, sfCons_of, sfCons_of, TensorProduct.add_tmul, map_add]
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]; abel

lemma sfCons_smul {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (i : I) (c : k) (u : U) (x : SemiFreeCarrier k U I) :
    sfCons i (c • u) x = c • sfCons i u x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t => rw [sfCons_of, sfCons_of, ← TensorProduct.smul_tmul', directSum_of_smul]
  | add a b iha ihb => rw [map_add, map_add, smul_add, iha, ihb]

lemma sfMulLeft_sfCons {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (v : U) (i : I) (u : U) (x : SemiFreeCarrier k U I) :
    sfMulLeft v (sfCons i u x) = sfCons i (v * u) x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    rw [sfCons_of, sfMulLeft_of, sfCons_of]
    change DirectSum.of (WordTensor k U I) (i :: w)
        (TensorProduct.map (LinearMap.mulLeft k v) LinearMap.id (u ⊗ₜ[k] t)) = _
    rw [TensorProduct.map_tmul]
    rfl
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]

/-- Multiplication on `SemiFreeCarrier k U I` defined recursively on the left word. -/
noncomputable def wtMulToSF {k U I : Type} [Field k] [Ring U] [Algebra k U] :
    ∀ (w : List I), WordTensor k U I w →ₗ[k] SemiFreeCarrier k U I →ₗ[k] SemiFreeCarrier k U I
  | [] =>
    { toFun := fun u => sfMulLeft u
      map_add' := fun u v => LinearMap.ext fun x => sfMulLeft_add u v x
      map_smul' := fun c u => LinearMap.ext fun x => sfMulLeft_smul c u x }
  | i :: w =>
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun t => (sfCons i u).comp (wtMulToSF w t)
            map_add' := fun t₁ t₂ => by ext y; simp [map_add]
            map_smul' := fun c t => by ext y; simp [map_smul] }
        map_add' := fun u v => by ext t y; simp [sfCons_add]
        map_smul' := fun c u => by ext t y; simp [sfCons_smul] }

noncomputable def sfMul {k U I : Type} [Field k] [Ring U] [Algebra k U] :
    SemiFreeCarrier k U I →ₗ[k] SemiFreeCarrier k U I →ₗ[k] SemiFreeCarrier k U I :=
  DirectSum.toModule k (List I) _ (wtMulToSF)

lemma sfMul_of_nil {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (u : U) (y : SemiFreeCarrier k U I) :
    sfMul (DirectSum.of (WordTensor k U I) [] u) y = sfMulLeft u y := by
  unfold sfMul
  rw [directSum_toModule_of]
  rfl

lemma sfMul_sfCons {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (i : I) (u : U) (x y : SemiFreeCarrier k U I) :
    sfMul (sfCons i u x) y = sfCons i u (sfMul x y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    rw [sfCons_of]
    unfold sfMul
    rw [directSum_toModule_of, directSum_toModule_of]
    simp [wtMulToSF]; rfl
  | add a b iha ihb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, iha, ihb]

lemma sfMul_sfMulLeft {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (v : U) (x y : SemiFreeCarrier k U I) :
    sfMul (sfMulLeft v x) y = sfMulLeft v (sfMul x y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    induction w with
    | nil =>
      rw [sfMulLeft_of, sfMul_of_nil, sfMul_of_nil]
      exact sfMulLeft_mul v t y
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u s =>
        rw [← sfCons_of, sfMulLeft_sfCons, sfMul_sfCons, sfMul_sfCons, sfMulLeft_sfCons]
      | add a b iha ihb =>
        rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
          map_add, iha, ihb]
  | add a b iha ihb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, iha, ihb]

lemma sfMul_assoc {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (x y z : SemiFreeCarrier k U I) :
    sfMul (sfMul x y) z = sfMul x (sfMul y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    induction w with
    | nil =>
      rw [sfMul_of_nil, sfMul_of_nil, sfMul_sfMulLeft]
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u s =>
        rw [← sfCons_of, sfMul_sfCons, sfMul_sfCons, sfMul_sfCons, ih s]
      | add a b iha ihb =>
        rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
          LinearMap.add_apply, iha, ihb]
  | add a b iha ihb =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
      LinearMap.add_apply, iha, ihb]

lemma sfMul_one {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (x : SemiFreeCarrier k U I) :
    sfMul x (DirectSum.of (WordTensor k U I) [] (1 : U)) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    induction w with
    | nil =>
      rw [sfMul_of_nil, sfMulLeft_of]
      simp [wtMulLeft]
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u s => rw [← sfCons_of, sfMul_sfCons, ih s]
      | add a b iha ihb => rw [map_add, map_add, LinearMap.add_apply, iha, ihb]
  | add a b iha ihb => rw [map_add, LinearMap.add_apply, iha, ihb]

lemma one_sfMul {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (x : SemiFreeCarrier k U I) :
    sfMul (DirectSum.of (WordTensor k U I) [] (1 : U)) x = x := by
  rw [sfMul_of_nil, sfMulLeft_one]

/-- Ring wrapper for `SemiFreeCarrier k U I`. -/
structure SFAlg (k U I : Type) [Field k] [Ring U] [Algebra k U] where
  val : SemiFreeCarrier k U I

lemma SFAlg.ext {k U I : Type} [Field k] [Ring U] [Algebra k U]
    {a b : SFAlg k U I} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg SFAlg.mk h

noncomputable instance instRingSFAlg {k U I : Type} [Field k] [Ring U] [Algebra k U] :
    Ring (SFAlg k U I) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := SFAlg.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add a := SFAlg.ext (zero_add _)
  add_zero a := SFAlg.ext (add_zero _)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := SFAlg.ext (zero_nsmul _)
  nsmul_succ n a := SFAlg.ext (succ_nsmul _ _)
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := SFAlg.ext (sub_eq_add_neg _ _)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := SFAlg.ext (zero_zsmul _)
  zsmul_succ' n a := SFAlg.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := SFAlg.ext (by
    change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := SFAlg.ext (neg_add_cancel _)
  add_comm a b := SFAlg.ext (add_comm _ _)
  mul a b := ⟨sfMul a.val b.val⟩
  left_distrib a b c := SFAlg.ext (map_add _ _ _)
  right_distrib a b c := SFAlg.ext (by change sfMul (a.val + b.val) c.val = _; rw [map_add]; rfl)
  zero_mul a := SFAlg.ext (by change sfMul 0 a.val = 0; simp)
  mul_zero a := SFAlg.ext (map_zero _)
  mul_assoc a b c := SFAlg.ext (sfMul_assoc a.val b.val c.val)
  one := ⟨DirectSum.of (WordTensor k U I) [] 1⟩
  one_mul a := SFAlg.ext (one_sfMul a.val)
  mul_one a := SFAlg.ext (sfMul_one a.val)

noncomputable instance instModuleSFAlg {k U I : Type} [Field k] [Ring U] [Algebra k U] :
    Module k (SFAlg k U I) where
  smul c a := ⟨c • a.val⟩
  one_smul _ := SFAlg.ext (one_smul _ _)
  mul_smul _ _ _ := SFAlg.ext (mul_smul _ _ _)
  smul_zero _ := SFAlg.ext (smul_zero _)
  smul_add _ _ _ := SFAlg.ext (smul_add _ _ _)
  add_smul _ _ _ := SFAlg.ext (add_smul _ _ _)
  zero_smul _ := SFAlg.ext (zero_smul _ _)

noncomputable instance instAlgebraSFAlg {k U I : Type} [Field k] [Ring U] [Algebra k U] :
    Algebra k (SFAlg k U I) where
  algebraMap :=
    { toFun := fun c => ⟨DirectSum.of (WordTensor k U I) [] (algebraMap k U c)⟩
      map_one' := SFAlg.ext (by rw [map_one]; rfl)
      map_mul' := fun c₁ c₂ => SFAlg.ext (by
        change DirectSum.of _ [] (algebraMap k U (c₁ * c₂)) =
          sfMul (DirectSum.of _ [] (algebraMap k U c₁)) (DirectSum.of _ [] (algebraMap k U c₂))
        rw [sfMul_of_nil, sfMulLeft_of, map_mul]; rfl)
      map_zero' := SFAlg.ext (by rw [map_zero, map_zero]; rfl)
      map_add' := fun c₁ c₂ => SFAlg.ext (by rw [map_add, map_add]; rfl) }
  commutes' c a := SFAlg.ext (by
    change sfMul (DirectSum.of _ [] (algebraMap k U c)) a.val =
      sfMul a.val (DirectSum.of _ [] (algebraMap k U c))
    rw [Algebra.algebraMap_eq_smul_one, directSum_of_smul, map_smul, map_smul,
      LinearMap.smul_apply, one_sfMul, sfMul_one])
  smul_def' c a := SFAlg.ext (by
    change c • a.val = sfMul (DirectSum.of _ [] (algebraMap k U c)) a.val
    rw [Algebra.algebraMap_eq_smul_one, directSum_of_smul, map_smul,
      LinearMap.smul_apply, one_sfMul])

lemma sfAlg_mk_sum {k U I α : Type} [Field k] [Ring U] [Algebra k U]
    (s : Finset α) (f : α → SemiFreeCarrier k U I) :
    (⟨∑ a ∈ s, f a⟩ : SFAlg k U I) = ∑ a ∈ s, (⟨f a⟩ : SFAlg k U I) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- Homogeneous grade `n` of `SFAlg k U I`: elements supported on words of length `n`. -/
def sfGrade {k U I : Type} [Field k] [Ring U] [Algebra k U] (n : ℤ) :
    Submodule k (SFAlg k U I) where
  carrier := { a | ∀ w : List I, a.val w ≠ 0 → (w.length : ℤ) = n }
  add_mem' := fun {a b} ha hb w hw => by
    by_cases h1 : a.val w = 0
    · apply hb w
      intro h2
      apply hw
      change a.val w + b.val w = 0
      rw [h1, h2, add_zero]
    · exact ha w h1
  zero_mem' := fun _ hw => absurd rfl hw
  smul_mem' := fun c a ha w hw => by
    apply ha w
    intro h0
    apply hw
    change c • a.val w = 0
    rw [h0, smul_zero]

lemma sfGrade_of {k U I : Type} [Field k] [Ring U] [Algebra k U]
    (w : List I) (t : WordTensor k U I w) :
    (⟨DirectSum.of (WordTensor k U I) w t⟩ : SFAlg k U I) ∈ sfGrade (w.length : ℤ) := by
  intro w' hw'
  by_cases h : w' = w
  · rw [h]
  · exfalso; exact hw' (DirectSum.of_eq_of_ne w w' t h)

lemma sfCons_mem_grade {k U I : Type} [Field k] [Ring U] [Algebra k U]
    {n : ℤ} {x : SemiFreeCarrier k U I} (hx : (⟨x⟩ : SFAlg k U I) ∈ sfGrade n) (i : I) (u : U) :
    (⟨sfCons i u x⟩ : SFAlg k U I) ∈ sfGrade (n + 1) := by
  have hx_eq : x = ∑ w ∈ x.support, DirectSum.of (WordTensor k U I) w (x w) :=
    (DFinsupp.sum_single (f := x)).symm
  rw [hx_eq, map_sum, sfAlg_mk_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  have hlen : (w.length : ℤ) = n := hx w (DFinsupp.mem_support_iff.mp hw)
  rw [sfCons_of]
  have hmem := sfGrade_of (i :: w) (u ⊗ₜ[k] x w)
  rw [List.length_cons, Nat.cast_add, Nat.cast_one, hlen] at hmem
  exact hmem

lemma sfMulLeft_mem_grade {k U I : Type} [Field k] [Ring U] [Algebra k U]
    {n : ℤ} {x : SemiFreeCarrier k U I} (hx : (⟨x⟩ : SFAlg k U I) ∈ sfGrade n) (u : U) :
    (⟨sfMulLeft u x⟩ : SFAlg k U I) ∈ sfGrade n := by
  have hx_eq : x = ∑ w ∈ x.support, DirectSum.of (WordTensor k U I) w (x w) :=
    (DFinsupp.sum_single (f := x)).symm
  rw [hx_eq, map_sum, sfAlg_mk_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  have hlen : (w.length : ℤ) = n := hx w (DFinsupp.mem_support_iff.mp hw)
  rw [sfMulLeft_of, ← hlen]
  exact sfGrade_of w _

/-- Differential on `SemiFreeCarrier k U I` with `d(h_i) = δ i`. -/
noncomputable def wtD {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U) :
    ∀ (w : List I), WordTensor k U I w →ₗ[k] SemiFreeCarrier k U I
  | [] => 0
  | i :: w =>
    TensorProduct.lift
      { toFun := fun u =>
          (sfMulLeft (u * δ i)).comp (DirectSum.lof k (List I) (WordTensor k U I) w) -
            (sfCons i u).comp (wtD δ w)
        map_add' := fun u v => by
          ext t
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, add_mul,
            sfMulLeft_add, sfCons_add]
          abel
        map_smul' := fun c u => by
          ext t
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            RingHom.id_apply, smul_mul_assoc, sfMulLeft_smul, sfCons_smul, smul_sub] }

noncomputable def sfD {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U) :
    SemiFreeCarrier k U I →ₗ[k] SemiFreeCarrier k U I :=
  DirectSum.toModule k (List I) _ (wtD δ)

lemma sfD_of_nil {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U) (u : U) :
    sfD δ (DirectSum.of (WordTensor k U I) [] u) = 0 := by
  unfold sfD; rw [directSum_toModule_of]; rfl

lemma sfD_sfCons {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    (i : I) (u : U) (x : SemiFreeCarrier k U I) :
    sfD δ (sfCons i u x) = sfMulLeft (u * δ i) x - sfCons i u (sfD δ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    rw [sfCons_of]
    unfold sfD
    rw [directSum_toModule_of, directSum_toModule_of]
    simp [wtD]; rfl
  | add a b iha ihb =>
    rw [map_add, map_add, map_add, map_add, map_add, iha, ihb]; abel

lemma sfD_sfMulLeft {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    (v : U) (x : SemiFreeCarrier k U I) :
    sfD δ (sfMulLeft v x) = sfMulLeft v (sfD δ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    induction w with
    | nil => rw [sfMulLeft_of, sfD_of_nil, sfD_of_nil, map_zero]
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u s =>
        rw [← sfCons_of, sfMulLeft_sfCons, sfD_sfCons, sfD_sfCons, map_sub,
          mul_assoc, sfMulLeft_mul, sfMulLeft_sfCons]
      | add a b iha ihb => rw [map_add, map_add, map_add, map_add, map_add, iha, ihb]
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]

lemma sfD_comp_sfD {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    (x : SemiFreeCarrier k U I) : sfD δ (sfD δ x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    induction w with
    | nil => rw [sfD_of_nil, map_zero]
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u s =>
        rw [← sfCons_of, sfD_sfCons, map_sub, sfD_sfMulLeft, sfD_sfCons, ih s, map_zero,
          sub_zero, sub_self]
      | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb, add_zero]
  | add a b iha ihb => rw [map_add, map_add, iha, ihb, add_zero]

lemma sfD_leibniz_of {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    (w : List I) (t : WordTensor k U I w) (y : SemiFreeCarrier k U I) :
    sfD δ (sfMul (DirectSum.of (WordTensor k U I) w t) y) =
      sfMul (sfD δ (DirectSum.of (WordTensor k U I) w t)) y +
        ((-1 : k) ^ (w.length : ℤ)) • sfMul (DirectSum.of (WordTensor k U I) w t) (sfD δ y) := by
  induction w with
  | nil =>
    rw [sfMul_of_nil, sfD_sfMulLeft, sfD_of_nil, map_zero, LinearMap.zero_apply, zero_add,
      List.length_nil, Nat.cast_zero, zpow_zero, one_smul, sfMul_of_nil]
  | cons i w ih =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u s =>
      rw [← sfCons_of, sfMul_sfCons, sfD_sfCons, sfD_sfCons, map_sub, LinearMap.sub_apply,
        sfMul_sfMulLeft, sfMul_sfCons, ih s, map_add, map_smul, sfMul_sfCons]
      have hpow : (-1 : k) ^ ((i :: w).length : ℤ) = -((-1 : k) ^ (w.length : ℤ)) := by
        rw [List.length_cons, Nat.cast_add, Nat.cast_one,
          zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, mul_neg_one]
      rw [hpow, neg_smul]
      abel
    | add a b iha ihb =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply, smul_add, iha, ihb]
      abel

/-- The unified semi-free DGA `U ⨿ T_k(h_i : i ∈ I)` with `|h_i| = 1` and `d(h_i) = δ i`. -/
noncomputable abbrev SemiFreeDGA (k U I : Type) [Field k] [Ring U] [Algebra k U]
    (δ : I → U) : DGA k where
  carrier := SFAlg k U I
  grade := sfGrade
  isInternal := by
    let proj : SFAlg k U I → DirectSum ℤ (fun n => ↥(sfGrade (k := k) (U := U) (I := I) n)) :=
      fun a =>
        DirectSum.toModule k (List I) _
          (fun w =>
            { toFun := fun t => DirectSum.of _ (w.length : ℤ)
                ⟨⟨DirectSum.of (WordTensor k U I) w t⟩, sfGrade_of w t⟩
              map_add' := fun t₁ t₂ => by
                rw [← map_add]; congr 1; apply Subtype.ext; exact SFAlg.ext (map_add _ _ _)
              map_smul' := fun c t => by
                rw [RingHom.id_apply, ← directSum_of_smul]
                congr 1; apply Subtype.ext; exact SFAlg.ext (directSum_of_smul w c t) })
          a.val
    have hright : ∀ a : SFAlg k U I, DirectSum.coeAddMonoidHom sfGrade (proj a) = a := by
      intro ⟨x⟩
      induction x using DirectSum.induction_on with
      | zero => simp [proj]; rfl
      | of w t =>
        simp only [proj]
        rw [directSum_toModule_of]
        exact DirectSum.coeAddMonoidHom_of _ _ _
      | add a b iha ihb =>
        have hlin : proj ⟨a + b⟩ = proj ⟨a⟩ + proj ⟨b⟩ := map_add _ a b
        rw [hlin, map_add, iha, ihb]; rfl
    have hleft : ∀ f : DirectSum ℤ (fun n => ↥(sfGrade (k := k) (U := U) (I := I) n)),
        proj (DirectSum.coeAddMonoidHom sfGrade f) = f := by
      intro f
      induction f using DirectSum.induction_on with
      | zero => simp [proj]; exact map_zero _
      | of n x =>
        rw [DirectSum.coeAddMonoidHom_of]
        have hx_eq : x.1.val = ∑ w ∈ x.1.val.support,
            DirectSum.of (WordTensor k U I) w (x.1.val w) :=
          (DFinsupp.sum_single (f := x.1.val)).symm
        have hproj : proj x.1 = ∑ w ∈ x.1.val.support,
            DirectSum.of (fun m => ↥(sfGrade (k := k) (U := U) (I := I) m)) (w.length : ℤ)
              ⟨⟨DirectSum.of (WordTensor k U I) w (x.1.val w)⟩, sfGrade_of w (x.1.val w)⟩ := by
          change DirectSum.toModule k (List I) _ _ x.1.val = _
          conv_lhs => rw [hx_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [directSum_toModule_of]
          rfl
        rw [hproj]
        have hof_eq : ∀ {m₁ m₂ : ℤ} (hm : m₁ = m₂) (y : SFAlg k U I)
            (h1 : y ∈ sfGrade m₁) (h2 : y ∈ sfGrade m₂),
            DirectSum.of (fun m => ↥(sfGrade (k := k) (U := U) (I := I) m)) m₁ ⟨y, h1⟩ =
              DirectSum.of (fun m => ↥(sfGrade (k := k) (U := U) (I := I) m)) m₂ ⟨y, h2⟩ := by
          rintro m _ rfl y h1 h2; rfl
        have hmem_n : ∀ w : ↥(x.1.val.support),
            (⟨DirectSum.of (WordTensor k U I) w.1 (x.1.val w.1)⟩ : SFAlg k U I) ∈ sfGrade n := by
          intro w
          have h := sfGrade_of w.1 (x.1.val w.1)
          rwa [x.2 w.1 (DFinsupp.mem_support_iff.mp w.2)] at h
        have hsum_eq : ∑ w ∈ x.1.val.support,
            DirectSum.of (fun m => ↥(sfGrade (k := k) (U := U) (I := I) m)) (w.length : ℤ)
              ⟨⟨DirectSum.of (WordTensor k U I) w (x.1.val w)⟩, sfGrade_of w (x.1.val w)⟩ =
            ∑ w ∈ x.1.val.support.attach,
            DirectSum.of (fun m => ↥(sfGrade (k := k) (U := U) (I := I) m)) n
              ⟨⟨DirectSum.of (WordTensor k U I) w.1 (x.1.val w.1)⟩, hmem_n w⟩ := by
          rw [← Finset.sum_attach x.1.val.support]
          refine Finset.sum_congr rfl fun w _ =>
            hof_eq (x.2 w.1 (DFinsupp.mem_support_iff.mp w.2)) _ _ _
        rw [hsum_eq, ← map_sum]
        congr 1
        apply Subtype.ext; apply SFAlg.ext
        rw [AddSubmonoidClass.coe_finsetSum, ← sfAlg_mk_sum]
        change (∑ w ∈ x.1.val.support.attach,
          DirectSum.of (WordTensor k U I) w.1 (x.1.val w.1)) = x.1.val
        rw [Finset.sum_attach x.1.val.support
          (fun w => DirectSum.of (WordTensor k U I) w (x.1.val w))]
        exact hx_eq.symm
      | add f₁ f₂ ih1 ih2 =>
        have hlin : ∀ a b : SFAlg k U I, proj (a + b) = proj a + proj b :=
          fun a b => map_add _ a.val b.val
        rw [map_add, hlin, ih1, ih2]
    exact Function.bijective_iff_has_inverse.mpr ⟨proj, hleft, hright⟩
  one_mem := sfGrade_of [] (1 : U)
  mul_mem := fun {p q a b} ha hb => by
    have ha_eq : a.val = ∑ w ∈ a.val.support, DirectSum.of (WordTensor k U I) w (a.val w) :=
      (DFinsupp.sum_single (f := a.val)).symm
    change (⟨sfMul a.val b.val⟩ : SFAlg k U I) ∈ sfGrade (p + q)
    rw [ha_eq, map_sum, LinearMap.sum_apply]
    have hsum : (⟨∑ w ∈ a.val.support, sfMul (DirectSum.of (WordTensor k U I) w (a.val w)) b.val⟩ :
        SFAlg k U I) = ∑ w ∈ a.val.support,
        (⟨sfMul (DirectSum.of (WordTensor k U I) w (a.val w)) b.val⟩ : SFAlg k U I) := by
      clear ha ha_eq
      induction a.val.support using Finset.induction_on with
      | empty => rfl
      | insert w s hw ih => rw [Finset.sum_insert hw, Finset.sum_insert hw, ← ih]; rfl
    rw [hsum]
    refine Submodule.sum_mem _ fun w hw => ?_
    have hlen : (w.length : ℤ) = p := ha w (DFinsupp.mem_support_iff.mp hw)
    subst hlen
    clear ha ha_eq hsum hw
    generalize a.val w = t
    induction w with
    | nil =>
      rw [sfMul_of_nil, List.length_nil, Nat.cast_zero, zero_add]
      exact sfMulLeft_mem_grade hb t
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero, LinearMap.zero_apply]
        change (0 : SFAlg k U I) ∈ sfGrade _
        exact Submodule.zero_mem _
      | tmul u s =>
        rw [← sfCons_of, sfMul_sfCons]
        have hmem := sfCons_mem_grade (ih s) i u
        rw [List.length_cons, Nat.cast_add, Nat.cast_one]
        simpa [add_assoc, add_comm, add_left_comm] using hmem
      | add x y ihx ihy =>
        rw [map_add, map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ ihx ihy
  d :=
    { toFun := fun a => ⟨sfD δ a.val⟩
      map_add' := fun a b => SFAlg.ext (map_add _ _ _)
      map_smul' := fun c a => SFAlg.ext (map_smul _ _ _) }
  d_mem := fun {n a} ha => by
    have ha_eq : a.val = ∑ w ∈ a.val.support, DirectSum.of (WordTensor k U I) w (a.val w) :=
      (DFinsupp.sum_single (f := a.val)).symm
    change (⟨sfD δ a.val⟩ : SFAlg k U I) ∈ sfGrade (n - 1)
    rw [ha_eq, map_sum]
    have hsum : (⟨∑ w ∈ a.val.support, sfD δ (DirectSum.of (WordTensor k U I) w (a.val w))⟩ :
        SFAlg k U I) = ∑ w ∈ a.val.support,
        (⟨sfD δ (DirectSum.of (WordTensor k U I) w (a.val w))⟩ : SFAlg k U I) := by
      clear ha ha_eq
      induction a.val.support using Finset.induction_on with
      | empty => rfl
      | insert w s hw ih => rw [Finset.sum_insert hw, Finset.sum_insert hw, ← ih]; rfl
    rw [hsum]
    refine Submodule.sum_mem _ fun w hw => ?_
    have hlen : (w.length : ℤ) = n := ha w (DFinsupp.mem_support_iff.mp hw)
    subst hlen
    clear ha ha_eq hsum hw
    generalize a.val w = t
    induction w with
    | nil => rw [sfD_of_nil]; exact Submodule.zero_mem _
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero]
        change (0 : SFAlg k U I) ∈ sfGrade _
        exact Submodule.zero_mem _
      | tmul u s =>
        rw [← sfCons_of, sfD_sfCons]
        have h1 : (⟨sfMulLeft (u * δ i) (DirectSum.of (WordTensor k U I) w s)⟩ : SFAlg k U I) ∈
            sfGrade ((i :: w).length - 1 : ℤ) := by
          rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          exact sfMulLeft_mem_grade (sfGrade_of w s) (u * δ i)
        have h2 : (⟨sfCons i u (sfD δ (DirectSum.of (WordTensor k U I) w s))⟩ : SFAlg k U I) ∈
            sfGrade ((i :: w).length - 1 : ℤ) := by
          have hm := sfCons_mem_grade (ih s) i u
          rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          simpa [sub_add_cancel] using hm
        exact Submodule.sub_mem _ h1 h2
      | add x y ihx ihy =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ ihx ihy
  d_comp_d := fun a => SFAlg.ext (sfD_comp_sfD δ a.val)
  leibniz := fun {n a b} ha => by
    apply SFAlg.ext
    have ha_eq : a.val = ∑ w ∈ a.val.support, DirectSum.of (WordTensor k U I) w (a.val w) :=
      (DFinsupp.sum_single (f := a.val)).symm
    change sfD δ (sfMul a.val b.val) =
      sfMul (sfD δ a.val) b.val + ((-1 : k) ^ n) • sfMul a.val (sfD δ b.val)
    rw [ha_eq, map_sum, LinearMap.sum_apply, map_sum, map_sum, map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hlen : (w.length : ℤ) = n := ha w (DFinsupp.mem_support_iff.mp hw)
    rw [← hlen]
    exact sfD_leibniz_of δ w (a.val w) b.val

/-- Inclusion `U → SemiFreeDGA k U I δ` into degree `0`. -/
noncomputable def inclSemiFree {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U) :
    DGAHom (algDGA k U) (SemiFreeDGA k U I δ) where
  toAlgHom :=
    { toFun := fun u => ⟨DirectSum.of (WordTensor k U I) [] u⟩
      map_one' := rfl
      map_mul' := fun u v => SFAlg.ext (by
        change DirectSum.of _ [] (u * v) = sfMul (DirectSum.of _ [] u) (DirectSum.of _ [] v)
        rw [sfMul_of_nil, sfMulLeft_of]; rfl)
      map_zero' := SFAlg.ext (map_zero _)
      map_add' := fun u v => SFAlg.ext (map_add _ _ _)
      commutes' := fun _ => rfl }
  map_grade := fun {n u} hu => by
    by_cases hn : n = 0
    · subst hn; exact sfGrade_of [] u
    · have hu0 : u = 0 := mem_deg0Grade_ne_zero hn hu
      subst hu0; rw [map_zero]; exact Submodule.zero_mem _
  map_d := fun u => SFAlg.ext (by
    change DirectSum.of _ [] (0 : U) = sfD δ (DirectSum.of _ [] u)
    rw [map_zero, sfD_of_nil])

/-- The degree-1 generator `h_i` in `SemiFreeDGA k U I δ`. -/
noncomputable def genSemiFree {k U I : Type} [Field k] [Ring U] [Algebra k U] (i : I) :
    SFAlg k U I :=
  ⟨DirectSum.of (WordTensor k U I) [i] ((1 : U) ⊗ₜ[k] (1 : U))⟩

lemma genSemiFree_mem_grade {k U I : Type} [Field k] [Ring U] [Algebra k U] (i : I) :
    (genSemiFree i : SFAlg k U I) ∈ sfGrade (1 : ℤ) :=
  sfGrade_of [i] ((1 : U) ⊗ₜ[k] (1 : U))

lemma sfD_genSemiFree {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U) (i : I) :
    (SemiFreeDGA k U I δ).d (genSemiFree i) = (inclSemiFree δ).toAlgHom (δ i) := by
  apply SFAlg.ext
  change sfD δ (DirectSum.of _ [i] ((1 : U) ⊗ₜ[k] (1 : U))) = DirectSum.of _ [] (δ i)
  rw [← sfCons_of, sfD_sfCons, sfD_of_nil, map_zero, sub_zero, sfMulLeft_of]
  simp [wtMulLeft]

lemma sfCons_eq_mul_gen {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    (i : I) (u : U) (x : SemiFreeCarrier k U I) :
    (⟨sfCons i u x⟩ : SFAlg k U I) =
      (inclSemiFree δ).toAlgHom u * genSemiFree i * ⟨x⟩ := by
  apply SFAlg.ext
  change sfCons i u x = sfMul (sfMul (DirectSum.of _ [] u)
    (DirectSum.of _ [i] ((1 : U) ⊗ₜ[k] (1 : U)))) x
  rw [← sfCons_of, sfMul_of_nil, sfMulLeft_sfCons, mul_one, sfMul_sfCons, sfMul_of_nil,
    sfMulLeft_one]

/-- Universal evaluation from `WordTensor k U I w` into a target DGA `T`. -/
noncomputable def evalWord {k U I : Type} [Field k] [Ring U] [Algebra k U] {T : DGA k}
    (α : U →ₐ[k] T.carrier) (β : I → T.carrier) :
    ∀ (w : List I), WordTensor k U I w →ₗ[k] T.carrier
  | [] => α.toLinearMap
  | i :: w =>
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun t => α u * β i * evalWord α β w t
            map_add' := fun t₁ t₂ => by rw [map_add, mul_add]
            map_smul' := fun c t => by rw [map_smul, mul_smul_comm]; rfl }
        map_add' := fun u v => by
          ext t; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
        map_smul' := fun c u => by
          ext t
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul, smul_mul_assoc] }

noncomputable def evalSFLinear {k U I : Type} [Field k] [Ring U] [Algebra k U] {T : DGA k}
    (α : U →ₐ[k] T.carrier) (β : I → T.carrier) :
    SemiFreeCarrier k U I →ₗ[k] T.carrier :=
  DirectSum.toModule k (List I) T.carrier (evalWord α β)

lemma evalSFLinear_of_nil {k U I : Type} [Field k] [Ring U] [Algebra k U] {T : DGA k}
    (α : U →ₐ[k] T.carrier) (β : I → T.carrier) (u : U) :
    evalSFLinear α β (DirectSum.of (WordTensor k U I) [] u) = α u := by
  unfold evalSFLinear; rw [directSum_toModule_of]; rfl

lemma evalSFLinear_sfCons {k U I : Type} [Field k] [Ring U] [Algebra k U] {T : DGA k}
    (α : U →ₐ[k] T.carrier) (β : I → T.carrier) (i : I) (u : U) (x : SemiFreeCarrier k U I) :
    evalSFLinear α β (sfCons i u x) = α u * β i * evalSFLinear α β x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    rw [sfCons_of]
    unfold evalSFLinear
    rw [directSum_toModule_of, directSum_toModule_of]
    simp [evalWord]; rfl
  | add a b iha ihb => rw [map_add, map_add, map_add, mul_add, iha, ihb]

lemma evalSFLinear_sfMulLeft {k U I : Type} [Field k] [Ring U] [Algebra k U] {T : DGA k}
    (α : U →ₐ[k] T.carrier) (β : I → T.carrier) (u : U) (x : SemiFreeCarrier k U I) :
    evalSFLinear α β (sfMulLeft u x) = α u * evalSFLinear α β x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    cases w with
    | nil =>
      rw [sfMulLeft_of, evalSFLinear_of_nil, evalSFLinear_of_nil]
      exact map_mul α u t
    | cons i w =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul v s =>
        rw [← sfCons_of, sfMulLeft_sfCons, evalSFLinear_sfCons, evalSFLinear_sfCons, map_mul]
        simp only [mul_assoc]
      | add a b iha ihb => rw [map_add, map_add, map_add, map_add, mul_add, iha, ihb]
  | add a b iha ihb => rw [map_add, map_add, map_add, mul_add, iha, ihb]

lemma evalSFLinear_sfMul {k U I : Type} [Field k] [Ring U] [Algebra k U] {T : DGA k}
    (α : U →ₐ[k] T.carrier) (β : I → T.carrier) (x y : SemiFreeCarrier k U I) :
    evalSFLinear α β (sfMul x y) = evalSFLinear α β x * evalSFLinear α β y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    induction w with
    | nil => rw [sfMul_of_nil, evalSFLinear_sfMulLeft, evalSFLinear_of_nil]
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u s =>
        rw [← sfCons_of, sfMul_sfCons, evalSFLinear_sfCons, evalSFLinear_sfCons, ih s, ← mul_assoc]
      | add a b iha ihb =>
        rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, add_mul, iha, ihb]
  | add a b iha ihb =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, add_mul, iha, ihb]

/-- Universal property of `SemiFreeDGA`: lifting `(α, β)` to a `DGAHom`. -/
noncomputable def liftSemiFree {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    {T : DGA k} (α : DGAHom (algDGA k U) T) (β : I → T.carrier)
    (hβ_grade : ∀ i, β i ∈ T.grade 1)
    (hβ_d : ∀ i, T.d (β i) = α.toAlgHom (δ i)) :
    DGAHom (SemiFreeDGA k U I δ) T where
  toAlgHom :=
    { toFun := fun a => evalSFLinear α.toAlgHom β a.val
      map_one' := by
        change evalSFLinear α.toAlgHom β (DirectSum.of _ [] 1) = 1
        rw [evalSFLinear_of_nil, map_one]
      map_mul' := fun a b => evalSFLinear_sfMul α.toAlgHom β a.val b.val
      map_zero' := map_zero _
      map_add' := fun a b => map_add _ a.val b.val
      commutes' := fun c => by
        change evalSFLinear α.toAlgHom β
            (DirectSum.of (WordTensor k U I) [] (algebraMap k U c)) =
          algebraMap k T.carrier c
        rw [evalSFLinear_of_nil, α.toAlgHom.commutes] }
  map_grade := fun {n a} ha => by
    have ha_eq : a.val = ∑ w ∈ a.val.support, DirectSum.of (WordTensor k U I) w (a.val w) :=
      (DFinsupp.sum_single (f := a.val)).symm
    change evalSFLinear α.toAlgHom β a.val ∈ T.grade n
    rw [ha_eq, map_sum]
    refine Submodule.sum_mem _ fun w hw => ?_
    have hlen : (w.length : ℤ) = n := ha w (DFinsupp.mem_support_iff.mp hw)
    subst hlen
    clear ha ha_eq hw
    generalize a.val w = t
    induction w with
    | nil =>
      rw [evalSFLinear_of_nil, List.length_nil, Nat.cast_zero]
      exact α.map_grade (mem_deg0Grade_zero _)
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u s =>
        rw [← sfCons_of, evalSFLinear_sfCons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hu : α.toAlgHom u ∈ T.grade 0 := α.map_grade (mem_deg0Grade_zero u)
        have h1 : α.toAlgHom u * β i ∈ T.grade 1 := by
          simpa using T.mul_mem hu (hβ_grade i)
        have h2 := T.mul_mem h1 (ih s)
        simpa [add_comm] using h2
      | add x y ihx ihy =>
        rw [map_add, map_add]; exact Submodule.add_mem _ ihx ihy
  map_d := fun ⟨x⟩ => by
    change evalSFLinear α.toAlgHom β (sfD δ x) = T.d (evalSFLinear α.toAlgHom β x)
    induction x using DirectSum.induction_on with
    | zero => simp
    | of w t =>
      induction w with
      | nil =>
        rw [sfD_of_nil, map_zero, evalSFLinear_of_nil]
        have hd := α.map_d t
        simpa [algDGA] using hd
      | cons i w ih =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u s =>
          rw [← sfCons_of, sfD_sfCons, map_sub, evalSFLinear_sfMulLeft, evalSFLinear_sfCons,
            evalSFLinear_sfCons, ih s]
          have hu : α.toAlgHom u ∈ T.grade 0 := α.map_grade (mem_deg0Grade_zero u)
          have hdu : T.d (α.toAlgHom u) = 0 := by simpa [algDGA] using (α.map_d u).symm
          have h1 : α.toAlgHom u * β i ∈ T.grade 1 := by simpa using T.mul_mem hu (hβ_grade i)
          rw [T.leibniz h1, T.leibniz hu, hdu, zero_mul, zero_add, zpow_zero, one_smul,
            hβ_d i, zpow_one, neg_one_smul, map_mul, mul_assoc]
          abel
        | add a b iha ihb => rw [map_add, map_add, map_add, map_add, map_add, iha, ihb]
    | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]

lemma liftSemiFree_comp_incl {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    {T : DGA k} (α : DGAHom (algDGA k U) T) (β : I → T.carrier)
    (hβ_grade : ∀ i, β i ∈ T.grade 1) (hβ_d : ∀ i, T.d (β i) = α.toAlgHom (δ i)) :
    DGAHom.comp (liftSemiFree δ α β hβ_grade hβ_d) (inclSemiFree δ) = α := by
  apply DGAHom.ext; exact AlgHom.ext fun u => evalSFLinear_of_nil α.toAlgHom β u

lemma liftSemiFree_gen {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    {T : DGA k} (α : DGAHom (algDGA k U) T) (β : I → T.carrier)
    (hβ_grade : ∀ i, β i ∈ T.grade 1) (hβ_d : ∀ i, T.d (β i) = α.toAlgHom (δ i)) (i : I) :
    (liftSemiFree δ α β hβ_grade hβ_d).toAlgHom (genSemiFree i) = β i := by
  change evalSFLinear α.toAlgHom β (DirectSum.of _ [i] ((1 : U) ⊗ₜ[k] (1 : U))) = β i
  rw [← sfCons_of, evalSFLinear_sfCons, evalSFLinear_of_nil, map_one, one_mul, mul_one]

lemma semiFree_hom_ext {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U)
    {T : DGA k} {f g : DGAHom (SemiFreeDGA k U I δ) T}
    (hU : DGAHom.comp f (inclSemiFree δ) = DGAHom.comp g (inclSemiFree δ))
    (hI : ∀ i : I, f.toAlgHom (genSemiFree i) = g.toAlgHom (genSemiFree i)) :
    f = g := by
  apply DGAHom.ext; refine AlgHom.ext fun ⟨x⟩ => ?_
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero f.toAlgHom).trans (map_zero g.toAlgHom).symm
  | of w t =>
    induction w with
    | nil => exact congrArg (fun φ => φ.toAlgHom t) hU
    | cons i w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]; exact (map_zero f.toAlgHom).trans (map_zero g.toAlgHom).symm
      | tmul u s =>
        have hu : f.toAlgHom ((inclSemiFree δ).toAlgHom u) =
            g.toAlgHom ((inclSemiFree δ).toAlgHom u) := congrArg (fun φ => φ.toAlgHom u) hU
        rw [← sfCons_of, sfCons_eq_mul_gen δ i u, map_mul, map_mul, map_mul, map_mul,
          hu, hI i, ih s]
      | add a b iha ihb =>
        have hsum : (⟨DirectSum.of (WordTensor k U I) (i :: w) (a + b)⟩ : SFAlg k U I) =
            ⟨DirectSum.of (WordTensor k U I) (i :: w) a⟩ +
              ⟨DirectSum.of (WordTensor k U I) (i :: w) b⟩ := SFAlg.ext (map_add _ _ _)
        rw [hsum, map_add, map_add, iha, ihb]
  | add a b iha ihb =>
    have hsum : (⟨a + b⟩ : SFAlg k U I) = ⟨a⟩ + ⟨b⟩ := rfl
    rw [hsum, map_add, map_add, iha, ihb]

/-- Every semi-free inclusion `U → SemiFreeDGA k U I δ` is a cofibration in `DGA k`. -/
theorem isCofibration_inclSemiFree {k U I : Type} [Field k] [Ring U] [Algebra k U] (δ : I → U) :
    IsCofibration (inclSemiFree (k := k) (U := U) (I := I) δ) := by
  intro X Y p ⟨hp_qi, hp_surj⟩ u v hsq
  have hlift : ∀ i : I, ∃ h : X.carrier, h ∈ X.grade 1 ∧
      X.d h = u.toAlgHom (δ i) ∧ p.toAlgHom h = v.toAlgHom (genSemiFree i) := by
    intro i
    have hvg : v.toAlgHom (genSemiFree i) ∈ Y.grade 1 := v.map_grade (genSemiFree_mem_grade i)
    obtain ⟨h0, hh0g, hh0p⟩ := hp_surj 1 (v.toAlgHom (genSemiFree i)) hvg
    let defect : X.carrier := u.toAlgHom (δ i) - X.d h0
    have hdu0 : X.d (u.toAlgHom (δ i)) = 0 := by simpa [algDGA] using (u.map_d (δ i)).symm
    have hdef_g : defect ∈ X.grade 0 :=
      Submodule.sub_mem _ (u.map_grade (mem_deg0Grade_zero _))
        (by simpa using X.d_mem hh0g)
    have hdef_d : X.d defect = 0 := by
      simp only [defect, map_sub, hdu0, X.d_comp_d, sub_self]
    have hdef_p : p.toAlgHom defect = 0 := by
      simp only [defect, map_sub, p.map_d, hh0p]
      have hv_d := v.map_d (genSemiFree i)
      rw [sfD_genSemiFree] at hv_d
      have hpu : p.toAlgHom (u.toAlgHom (δ i)) = v.toAlgHom ((inclSemiFree δ).toAlgHom (δ i)) :=
        congrArg (fun φ => φ.toAlgHom (δ i)) hsq
      rw [hpu, ← hv_d, sub_self]
    have hdef_cyc : defect ∈ cycles X 0 := ⟨hdef_g, hdef_d⟩
    have hp_hom0 : mapHomology p 0 (Submodule.Quotient.mk ⟨defect, hdef_cyc⟩) = 0 := by
      rw [mapHomology_mk]
      have hz : mapCycles p 0 ⟨defect, hdef_cyc⟩ = 0 := Subtype.ext hdef_p
      rw [hz, Submodule.Quotient.mk_zero]
    have hdef_zero : (Submodule.Quotient.mk ⟨defect, hdef_cyc⟩ : Homology X 0) = 0 :=
      (hp_qi 0).1 (hp_hom0.trans (map_zero _).symm)
    rw [Submodule.Quotient.mk_eq_zero] at hdef_zero
    rcases hdef_zero with ⟨c, hcg, hcd⟩
    have hcg1 : c ∈ X.grade 1 := by simpa using hcg
    have hcd' : X.d c = defect := hcd
    have hpc_cyc : p.toAlgHom c ∈ cycles Y 1 :=
      ⟨p.map_grade hcg1, by change Y.d (p.toAlgHom c) = 0; rw [← p.map_d, hcd', hdef_p]⟩
    obtain ⟨q1, hq1⟩ := (hp_qi 1).2 (Submodule.Quotient.mk ⟨p.toAlgHom c, hpc_cyc⟩)
    induction q1 using Submodule.Quotient.induction_on with
    | H c' =>
      rw [mapHomology_mk, Submodule.Quotient.eq] at hq1
      rcases hq1 with ⟨y2, hy2g, hy2d⟩
      have hy2g' : y2 ∈ Y.grade 2 := by simpa using hy2g
      obtain ⟨x2, hx2g, hx2p⟩ := hp_surj 2 y2 hy2g'
      refine ⟨h0 + c - c'.1 + X.d x2, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ hh0g hcg1) c'.2.1) ?_
        simpa using X.d_mem hx2g
      · rw [map_add, map_sub, map_add, hcd', c'.2.2, X.d_comp_d]
        simp only [defect]; abel
      · rw [map_add, map_sub, map_add, hh0p, p.map_d, hx2p]
        have hdy2 : Y.d y2 = p.toAlgHom c'.1 - p.toAlgHom c := hy2d
        rw [hdy2]; abel
  choose β hβ_grade hβ_d hβ_p using hlift
  refine ⟨liftSemiFree δ u β hβ_grade hβ_d, liftSemiFree_comp_incl δ u β hβ_grade hβ_d, ?_⟩
  apply semiFree_hom_ext δ
  · rw [DGAHom.comp_assoc, liftSemiFree_comp_incl, hsq]
  · intro i
    change p.toAlgHom ((liftSemiFree δ u β hβ_grade hβ_d).toAlgHom (genSemiFree i)) = _
    rw [liftSemiFree_gen, hβ_p i]

/-- Functorial pushout map `SemiFreeDGA k U I δ → SemiFreeDGA k V I (φ ∘ δ)` for `φ : U →ₐ[k] V`. -/
noncomputable def mapSemiFree {k U V I : Type} [Field k] [Ring U] [Algebra k U]
    [Ring V] [Algebra k V] (φ : U →ₐ[k] V) (δ : I → U) :
    DGAHom (SemiFreeDGA k U I δ) (SemiFreeDGA k V I (φ ∘ δ)) :=
  liftSemiFree δ (DGAHom.comp (inclSemiFree (φ ∘ δ)) (algDGAHom φ))
    (fun i => genSemiFree i)
    (fun i => genSemiFree_mem_grade i)
    (fun i => sfD_genSemiFree (φ ∘ δ) i)

theorem isPushout_semiFree {k U V I : Type} [Field k] [Ring U] [Algebra k U]
    [Ring V] [Algebra k V] (φ : U →ₐ[k] V) (δ : I → U) :
    IsPushout (algDGAHom φ) (inclSemiFree δ)
      (inclSemiFree (φ ∘ δ)) (mapSemiFree φ δ) := by
  refine ⟨(liftSemiFree_comp_incl δ _ _ _ _).symm, fun {T} u v hcompat => ?_⟩
  have hβ_grade : ∀ i, v.toAlgHom (genSemiFree i) ∈ T.grade 1 :=
    fun i => v.map_grade (genSemiFree_mem_grade i)
  have hβ_d : ∀ i, T.d (v.toAlgHom (genSemiFree i)) = u.toAlgHom (φ (δ i)) := by
    intro i
    rw [← v.map_d, sfD_genSemiFree]
    exact (congrArg (fun f => f.toAlgHom (δ i)) hcompat).symm
  let h := liftSemiFree (φ ∘ δ) u (fun i => v.toAlgHom (genSemiFree i)) hβ_grade hβ_d
  refine ⟨h, ⟨liftSemiFree_comp_incl _ _ _ _ _, ?_⟩, fun h' ⟨hh'1, hh'2⟩ => ?_⟩
  · apply semiFree_hom_ext δ
    · have hm : DGAHom.comp (mapSemiFree φ δ) (inclSemiFree δ) =
          DGAHom.comp (inclSemiFree (φ ∘ δ)) (algDGAHom φ) :=
        liftSemiFree_comp_incl _ _ _ _ _
      rw [DGAHom.comp_assoc, hm, ← DGAHom.comp_assoc, liftSemiFree_comp_incl, hcompat]
    · intro i
      change h.toAlgHom ((mapSemiFree φ δ).toAlgHom (genSemiFree i)) = _
      have hg : (mapSemiFree φ δ).toAlgHom (genSemiFree i) = genSemiFree i :=
        liftSemiFree_gen _ _ _ _ _ i
      rw [hg]
      exact liftSemiFree_gen _ _ _ _ _ i
  · apply semiFree_hom_ext (φ ∘ δ)
    · rw [hh'1, liftSemiFree_comp_incl]
    · intro i
      have h1 : h'.toAlgHom ((mapSemiFree φ δ).toAlgHom (genSemiFree i)) =
          v.toAlgHom (genSemiFree i) := congrArg (fun f => f.toAlgHom (genSemiFree i)) hh'2
      have hg : (mapSemiFree φ δ).toAlgHom (genSemiFree i) = genSemiFree i :=
        liftSemiFree_gen _ _ _ _ _ i
      rw [hg] at h1
      rw [h1]
      exact (liftSemiFree_gen (φ ∘ δ) u (fun i => v.toAlgHom (genSemiFree i))
        hβ_grade hβ_d i).symm

end SemiFree

end OMA.S_mo_331236

/-! ### Section 3: Fox Free Differential Calculus and Free Kernel Dichotomy (Clause 2) -/

namespace OMA.S_mo_331236

section FreeKernel

open scoped Classical TensorProduct

/-- Augmentation `ε : k[G] →ₐ[k] k`. -/
noncomputable def groupAug (k G : Type) [Field k] [Group G] : MonoidAlgebra k G →ₐ[k] k :=
  MonoidAlgebra.lift k k G (1 : G →* k)

lemma groupAug_single {k G : Type} [Field k] [Group G] (g : G) (c : k) :
    groupAug k G (MonoidAlgebra.single g c) = c := by
  simp [groupAug, MonoidAlgebra.lift_single]

/-- Linear map out of `MonoidAlgebra k G` specified on basis elements `g : G`. -/
noncomputable def maLinear {k G M : Type} [Field k] [AddCommMonoid M] [Module k M]
    (f : G → M) : MonoidAlgebra k G →ₗ[k] M where
  toFun u := u.coeff.sum fun g c => c • f g
  map_add' u v := by
    rw [MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun g => zero_smul k (f g)) (fun g _ _ => add_smul _ _ (f g))]
  map_smul' r u := by
    rw [MonoidAlgebra.coeff_smul, RingHom.id_apply, Finsupp.smul_sum]
    change (Finsupp.mapRange (fun c => r • c) (smul_zero r) u.coeff).sum _ = _
    rw [Finsupp.sum_mapRange_index (fun g => zero_smul k (f g))]
    exact Finsupp.sum_congr fun _ _ => mul_smul r _ _

lemma maLinear_single {k G M : Type} [Field k] [AddCommMonoid M] [Module k M]
    (f : G → M) (g : G) (c : k) :
    maLinear f (MonoidAlgebra.single g c) = c • f g := by
  change (MonoidAlgebra.single g c).coeff.sum (fun g' c' => c' • f g') = c • f g
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_smul k (f g))]

lemma ma_sum_single {k G : Type} [Field k] (u : MonoidAlgebra k G) :
    u.coeff.sum (fun g c => c • MonoidAlgebra.single g (1 : k)) = u := by
  apply MonoidAlgebra.ext
  have h : (u.coeff.sum (fun g c => c • MonoidAlgebra.single g (1 : k))).coeff =
      u.coeff.sum (fun g c => Finsupp.single g c) := by
    rw [Finsupp.sum, Finsupp.sum]
    generalize u.coeff.support = fin
    induction fin using Finset.induction_on with
    | empty => simp [MonoidAlgebra.coeff_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, ih,
        MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_single,
        smul_eq_mul, mul_one]
  rw [h, Finsupp.sum_single]

/-- Semidirect-product group `(S →₀ k[F(S)]) ⋊ F(S)` used to define Fox free derivatives cleanly. -/
structure FoxGroup (k S : Type) [Field k] where
  deriv : S →₀ MonoidAlgebra k (FreeGroup S)
  elem : FreeGroup S

lemma FoxGroup.ext {k S : Type} [Field k] {a b : FoxGroup k S}
    (h1 : a.deriv = b.deriv) (h2 : a.elem = b.elem) : a = b := by
  cases a; cases b; simp only [FoxGroup.mk.injEq]; exact ⟨h1, h2⟩

noncomputable def foxRightMul {k S : Type} [Field k] (g : FreeGroup S)
    (d : S →₀ MonoidAlgebra k (FreeGroup S)) : S →₀ MonoidAlgebra k (FreeGroup S) :=
  d.mapRange (fun u => u * MonoidAlgebra.single g 1) (zero_mul _)

lemma foxRightMul_apply {k S : Type} [Field k] (g : FreeGroup S)
    (d : S →₀ MonoidAlgebra k (FreeGroup S)) (s : S) :
    foxRightMul g d s = d s * MonoidAlgebra.single g 1 := by
  simp [foxRightMul]

lemma foxRightMul_one {k S : Type} [Field k] (d : S →₀ MonoidAlgebra k (FreeGroup S)) :
    foxRightMul (1 : FreeGroup S) d = d := by
  ext s
  rw [foxRightMul_apply, show MonoidAlgebra.single (1 : FreeGroup S) (1 : k) = 1 from rfl, mul_one]

lemma foxRightMul_mul {k S : Type} [Field k] (g h : FreeGroup S)
    (d : S →₀ MonoidAlgebra k (FreeGroup S)) :
    foxRightMul h (foxRightMul g d) = foxRightMul (g * h) d := by
  ext s
  rw [foxRightMul_apply, foxRightMul_apply, foxRightMul_apply, mul_assoc,
    MonoidAlgebra.single_mul_single, one_mul]

lemma foxRightMul_add {k S : Type} [Field k] (g : FreeGroup S)
    (d₁ d₂ : S →₀ MonoidAlgebra k (FreeGroup S)) :
    foxRightMul g (d₁ + d₂) = foxRightMul g d₁ + foxRightMul g d₂ := by
  ext s
  simp [foxRightMul_apply, add_mul]

lemma foxRightMul_neg {k S : Type} [Field k] (g : FreeGroup S)
    (d : S →₀ MonoidAlgebra k (FreeGroup S)) :
    foxRightMul g (-d) = -foxRightMul g d := by
  ext s
  simp [foxRightMul_apply]

lemma foxRightMul_zero {k S : Type} [Field k] (g : FreeGroup S) :
    foxRightMul (k := k) (S := S) g 0 = 0 := by
  ext s
  simp [foxRightMul_apply]

noncomputable instance instGroupFoxGroup {k S : Type} [Field k] : Group (FoxGroup k S) where
  mul a b := ⟨foxRightMul b.elem a.deriv + b.deriv, a.elem * b.elem⟩
  mul_assoc a b c := by
    apply FoxGroup.ext _ (mul_assoc _ _ _)
    change foxRightMul c.elem (foxRightMul b.elem a.deriv + b.deriv) + c.deriv =
      foxRightMul (b.elem * c.elem) a.deriv + (foxRightMul c.elem b.deriv + c.deriv)
    rw [foxRightMul_add, foxRightMul_mul, add_assoc]
  one := ⟨0, 1⟩
  one_mul a := FoxGroup.ext (by
    change foxRightMul a.elem 0 + a.deriv = a.deriv
    rw [foxRightMul_zero, zero_add]) (one_mul _)
  mul_one a := FoxGroup.ext (by
    change foxRightMul 1 a.deriv + 0 = a.deriv
    rw [foxRightMul_one, add_zero]) (mul_one _)
  inv a := ⟨-foxRightMul a.elem⁻¹ a.deriv, a.elem⁻¹⟩
  inv_mul_cancel a := FoxGroup.ext (by
    change foxRightMul a.elem (-foxRightMul a.elem⁻¹ a.deriv) + a.deriv = 0
    rw [foxRightMul_neg, foxRightMul_mul, inv_mul_cancel, foxRightMul_one, neg_add_cancel])
    (inv_mul_cancel _)

noncomputable def foxHom (k S : Type) [Field k] : FreeGroup S →* FoxGroup k S :=
  FreeGroup.lift fun s => ⟨Finsupp.single s (1 : MonoidAlgebra k (FreeGroup S)), FreeGroup.of s⟩

lemma foxHom_elem {k S : Type} [Field k] (g : FreeGroup S) : (foxHom k S g).elem = g := by
  induction g using FreeGroup.induction_on with
  | C1 => rfl
  | of s => simp [foxHom]
  | inv_of s =>
    rw [map_inv]
    change ((foxHom k S (FreeGroup.of s)).elem)⁻¹ = (FreeGroup.of s)⁻¹
    simp [foxHom]
  | mul x y ihx ihy =>
    rw [map_mul]
    change (foxHom k S x).elem * (foxHom k S y).elem = x * y
    rw [ihx, ihy]

noncomputable def foxSum (k S : Type) [Field k] (g : FreeGroup S) :
    S →₀ MonoidAlgebra k (FreeGroup S) :=
  (foxHom k S g).deriv

lemma foxSum_one {k S : Type} [Field k] : foxSum k S 1 = 0 := rfl

lemma foxSum_of {k S : Type} [Field k] (s : S) :
    foxSum k S (FreeGroup.of s) = Finsupp.single s 1 := by
  simp [foxSum, foxHom]

lemma foxSum_mul {k S : Type} [Field k] (g h : FreeGroup S) :
    foxSum k S (g * h) = foxRightMul h (foxSum k S g) + foxSum k S h := by
  unfold foxSum
  rw [map_mul]
  change foxRightMul (foxHom k S h).elem (foxHom k S g).deriv + (foxHom k S h).deriv = _
  rw [foxHom_elem]

lemma foxSum_inv {k S : Type} [Field k] (g : FreeGroup S) :
    foxSum k S g⁻¹ = -foxRightMul g⁻¹ (foxSum k S g) := by
  unfold foxSum
  rw [map_inv]
  change -foxRightMul (foxHom k S g).elem⁻¹ (foxHom k S g).deriv = _
  rw [foxHom_elem]

/-- Linear extension of Fox derivatives to `k[F(S)] →ₗ[k] (S →₀ k[F(S)])`. -/
noncomputable def foxLinear (k S : Type) [Field k] :
    MonoidAlgebra k (FreeGroup S) →ₗ[k] (S →₀ MonoidAlgebra k (FreeGroup S)) :=
  maLinear (foxSum k S)

lemma foxLinear_single {k S : Type} [Field k] (g : FreeGroup S) (c : k) :
    foxLinear k S (MonoidAlgebra.single g c) = c • foxSum k S g :=
  maLinear_single (foxSum k S) g c

lemma foxLinear_one {k S : Type} [Field k] :
    foxLinear k S (1 : MonoidAlgebra k (FreeGroup S)) = 0 := by
  change foxLinear k S (MonoidAlgebra.single 1 1) = 0
  rw [foxLinear_single, foxSum_one, smul_zero]

lemma foxLinear_gen_sub_one {k S : Type} [Field k] (t : S) :
    foxLinear k S (MonoidAlgebra.single (FreeGroup.of t) 1 - 1) = Finsupp.single t 1 := by
  rw [map_sub, foxLinear_single, one_smul, foxSum_of, foxLinear_one, sub_zero]

lemma foxLinear_mul {k S : Type} [Field k] (u v : MonoidAlgebra k (FreeGroup S)) (s : S) :
    foxLinear k S (u * v) s =
      foxLinear k S u s * v + groupAug k (FreeGroup S) u • foxLinear k S v s := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    induction v using MonoidAlgebra.induction_on with
    | of h =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
        foxLinear_single, one_smul, foxLinear_single, one_smul, foxLinear_single, one_smul,
        groupAug_single, one_smul, foxSum_mul, Finsupp.add_apply, foxRightMul_apply]
    | add x y ihx ihy =>
      rw [mul_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, mul_add, smul_add,
        ihx, ihy]
      abel
    | smul c x ihx =>
      rw [mul_smul_comm, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
        mul_smul_comm, smul_comm, ← smul_add, ihx]
  | add x y ihx ihy =>
    rw [add_mul, map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, add_mul,
      add_smul, ihx, ihy]
    abel
  | smul c x ihx =>
    rw [smul_mul_assoc, map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_mul_assoc, smul_assoc, ← smul_add, ihx]

/-- Fundamental Fox reconstruction identity: `u - ε(u) = ∑_s (s - 1) · ∂_s(u)`. -/
lemma fox_reconstruct {k S : Type} [Field k] (u : MonoidAlgebra k (FreeGroup S)) :
    (foxLinear k S u).sum (fun s q => (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q) =
      u - groupAug k (FreeGroup S) u • 1 := by
  have hsingle : ∀ g : FreeGroup S,
      (foxSum k S g).sum (fun s q => (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q) =
        MonoidAlgebra.single g 1 - 1 := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 =>
      rw [foxSum_one, Finsupp.sum_zero_index]
      change (0 : MonoidAlgebra k (FreeGroup S)) = 1 - 1
      rw [sub_self]
    | of s =>
      rw [foxSum_of, Finsupp.sum_single_index (mul_zero _), mul_one]
    | inv_of s =>
      rw [foxSum_inv, foxSum_of]
      have heq :
          -foxRightMul (FreeGroup.of s)⁻¹
            (Finsupp.single s (1 : MonoidAlgebra k (FreeGroup S))) =
          Finsupp.single s (-MonoidAlgebra.single (FreeGroup.of s)⁻¹ 1) := by
        apply Finsupp.ext; intro t
        by_cases h : t = s
        · subst h; simp [foxRightMul_apply]
        · simp [foxRightMul_apply, h]
      rw [heq, Finsupp.sum_single_index (mul_zero _), mul_neg, sub_mul, one_mul,
        MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]
      change -(1 - MonoidAlgebra.single (FreeGroup.of s)⁻¹ 1) = _
      abel
    | mul x y ihx ihy =>
      rw [foxSum_mul, Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)]
      have hrm : (foxRightMul y (foxSum k S x)).sum
          (fun s q => (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q) =
          ((foxSum k S x).sum (fun s q => (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q)) *
            MonoidAlgebra.single y 1 := by
        rw [foxRightMul, Finsupp.sum_mapRange_index (fun _ => mul_zero _), Finsupp.sum_mul]
        refine Finsupp.sum_congr fun s _ => (mul_assoc _ _ _).symm
      rw [hrm, ihx, ihy, sub_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul]
      abel
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, foxLinear_single, one_smul, groupAug_single, one_smul]
    exact hsingle g
  | add x y ihx ihy =>
    rw [map_add, map_add, Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
      ihx, ihy, add_smul]
    abel
  | smul c x ihx =>
    rw [map_smul, map_smul]
    have hsm : (c • foxLinear k S x).sum
        (fun s q => (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q) =
        c • (foxLinear k S x).sum
          (fun s q => (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q) := by
      rw [Finsupp.smul_sum]
      change (Finsupp.mapRange (fun q => c • q) (smul_zero c) (foxLinear k S x)).sum _ = _
      rw [Finsupp.sum_mapRange_index (fun _ => mul_zero _)]
      refine Finsupp.sum_congr fun s _ => mul_smul_comm c _ _
    rw [hsm, ihx, smul_sub, smul_assoc]

/-- The differential map `s ↦ s - 1` in `k[F(S)]`. -/
noncomputable def freeDelta (k S : Type) [Field k] (s : S) : MonoidAlgebra k (FreeGroup S) :=
  MonoidAlgebra.single (FreeGroup.of s) 1 - 1

/-- Cofibrant semi-free resolution `R_S = k[F(S)] ⨿ T_k(h_s : s ∈ S)` of `k` over `k[F(S)]`. -/
noncomputable abbrev FreeResDGA (k S : Type) [Field k] : DGA k :=
  SemiFreeDGA k (MonoidAlgebra k (FreeGroup S)) S (freeDelta k S)

/-- Augmentation `q_S : R_S → baseDGA k` sending `u ↦ ε(u)` and `h_s ↦ 0`. -/
noncomputable def freeResAug (k S : Type) [Field k] : DGAHom (FreeResDGA k S) (baseDGA k) :=
  liftSemiFree (freeDelta k S) (augDGA k (FreeGroup S)) (fun _ => 0)
    (fun _ => Submodule.zero_mem _)
    (fun s => by
      change (0 : k) = groupAug k (FreeGroup S) (MonoidAlgebra.single (FreeGroup.of s) 1 - 1)
      rw [map_sub, groupAug_single, map_one, sub_self])

/-- Fox contracting homotopy `H : R_S →ₗ[k] R_S` of degree `+1`. -/
noncomputable def wtFoxH (k S : Type) [Field k] :
    ∀ (w : List S),
      WordTensor k (MonoidAlgebra k (FreeGroup S)) S w →ₗ[k]
        SemiFreeCarrier k (MonoidAlgebra k (FreeGroup S)) S
  | [] =>
    { toFun := fun u => (foxLinear k S u).sum fun s q =>
        sfCons s 1 (DirectSum.of (WordTensor k (MonoidAlgebra k (FreeGroup S)) S) [] q)
      map_add' := fun u v => by
        rw [map_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
      map_smul' := fun c u => by
        rw [map_smul, RingHom.id_apply, Finsupp.smul_sum]
        change (Finsupp.mapRange (fun q => c • q) (smul_zero c) (foxLinear k S u)).sum _ = _
        rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
        refine Finsupp.sum_congr fun s _ => by rw [directSum_of_smul, map_smul] }
  | s₁ :: w =>
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun t => (foxLinear k S u).sum fun s q =>
              sfCons s 1 (sfCons s₁ q
                (DirectSum.of (WordTensor k (MonoidAlgebra k (FreeGroup S)) S) w t))
            map_add' := fun t₁ t₂ => by
              simp only [map_add, ← Finsupp.sum_add]
            map_smul' := fun c t => by
              rw [RingHom.id_apply, Finsupp.smul_sum]
              refine Finsupp.sum_congr fun s _ => by rw [directSum_of_smul, map_smul, map_smul] }
        map_add' := fun u v => by
          apply LinearMap.ext; intro t
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          rw [Finsupp.sum_add_index' (fun _ => by simp [sfCons_of])
            (fun _ _ _ => by rw [sfCons_add, map_add])]
        map_smul' := fun c u => by
          apply LinearMap.ext; intro t
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul]
          rw [Finsupp.smul_sum]
          change (Finsupp.mapRange (fun q => c • q) (smul_zero c) (foxLinear k S u)).sum _ = _
          rw [Finsupp.sum_mapRange_index (fun _ => by simp [sfCons_of])]
          refine Finsupp.sum_congr fun s _ => by rw [sfCons_smul, map_smul] }

noncomputable def sfFoxH (k S : Type) [Field k] :
    SemiFreeCarrier k (MonoidAlgebra k (FreeGroup S)) S →ₗ[k]
      SemiFreeCarrier k (MonoidAlgebra k (FreeGroup S)) S :=
  DirectSum.toModule k (List S) _ (wtFoxH k S)

lemma sfFoxH_of_nil {k S : Type} [Field k] (u : MonoidAlgebra k (FreeGroup S)) :
    sfFoxH k S (DirectSum.of (WordTensor k (MonoidAlgebra k (FreeGroup S)) S) [] u) =
      (foxLinear k S u).sum fun s q =>
        sfCons s 1 (DirectSum.of (WordTensor k (MonoidAlgebra k (FreeGroup S)) S) [] q) := by
  unfold sfFoxH; rw [directSum_toModule_of]; rfl

lemma sfFoxH_sfCons {k S : Type} [Field k] (s₁ : S) (u : MonoidAlgebra k (FreeGroup S))
    (x : SemiFreeCarrier k (MonoidAlgebra k (FreeGroup S)) S) :
    sfFoxH k S (sfCons s₁ u x) =
      (foxLinear k S u).sum fun s q => sfCons s 1 (sfCons s₁ q x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    rw [sfCons_of]
    unfold sfFoxH
    rw [directSum_toModule_of]
    simp [wtFoxH]; rfl
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun s _ => by simp [map_add]

lemma sfFoxH_sfMulLeft_delta {k S : Type} [Field k] (s₁ : S) (u : MonoidAlgebra k (FreeGroup S))
    (x : SemiFreeCarrier k (MonoidAlgebra k (FreeGroup S)) S) :
    sfFoxH k S (sfMulLeft (u * freeDelta k S s₁) x) =
      ((foxLinear k S u).sum fun s q => sfCons s 1 (sfMulLeft (q * freeDelta k S s₁) x)) +
        sfCons s₁ (groupAug k (FreeGroup S) u • 1) x := by
  have haug_d : groupAug k (FreeGroup S) (u * freeDelta k S s₁) = 0 := by
    rw [map_mul, freeDelta, map_sub, groupAug_single, map_one, sub_self, mul_zero]
  have hfox_ud : foxLinear k S (u * freeDelta k S s₁) =
      (foxLinear k S u).mapRange (fun q => q * freeDelta k S s₁) (zero_mul _) +
        Finsupp.single s₁ (groupAug k (FreeGroup S) u • 1) := by
    apply Finsupp.ext; intro s
    rw [foxLinear_mul, Finsupp.add_apply, Finsupp.mapRange_apply, freeDelta,
      foxLinear_gen_sub_one]
    by_cases hs : s = s₁
    · subst hs; simp
    · simp [hs]
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    cases w with
    | nil =>
      rw [sfMulLeft_of,
        show wtMulLeft [] (u * freeDelta k S s₁) t = (u * freeDelta k S s₁) * t from rfl,
        sfFoxH_of_nil]
      have hfox_prod : foxLinear k S ((u * freeDelta k S s₁) * t) =
          (foxLinear k S (u * freeDelta k S s₁)).mapRange (fun q => q * t) (zero_mul _) := by
        apply Finsupp.ext; intro s
        rw [foxLinear_mul, haug_d, zero_smul, add_zero, Finsupp.mapRange_apply]
      rw [hfox_prod, hfox_ud]
      have hz0 : (0 : MonoidAlgebra k (FreeGroup S)) * freeDelta k S s₁ * t = 0 := by
        rw [zero_mul, zero_mul]
      have hmap_add : Finsupp.mapRange (fun q => q * t) (zero_mul _)
          ((foxLinear k S u).mapRange (fun q => q * freeDelta k S s₁) (zero_mul _) +
            Finsupp.single s₁ (groupAug k (FreeGroup S) u • 1)) =
          (foxLinear k S u).mapRange (fun q => (q * freeDelta k S s₁) * t) hz0 +
            Finsupp.single s₁ ((groupAug k (FreeGroup S) u • 1) * t) := by
        apply Finsupp.ext; intro s
        simp only [Finsupp.mapRange_apply, Finsupp.add_apply, add_mul]
        congr 1
        by_cases hs : s = s₁
        · subst hs; simp
        · simp [hs]
      rw [hmap_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
        Finsupp.sum_mapRange_index (fun _ => by simp),
        Finsupp.sum_single_index (by simp)]
      congr 1
      · refine Finsupp.sum_congr fun s _ => ?_
        rw [sfMulLeft_of]; rfl
      · rw [sfCons_of, sfCons_of, smul_mul_assoc, one_mul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
    | cons s₂ w =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul v r =>
        rw [← sfCons_of, sfMulLeft_sfCons, sfFoxH_sfCons]
        have hfox_prod : foxLinear k S ((u * freeDelta k S s₁) * v) =
            (foxLinear k S (u * freeDelta k S s₁)).mapRange (fun q => q * v) (zero_mul _) := by
          apply Finsupp.ext; intro s
          rw [foxLinear_mul, haug_d, zero_smul, add_zero, Finsupp.mapRange_apply]
        rw [hfox_prod, hfox_ud]
        have hz0 : (0 : MonoidAlgebra k (FreeGroup S)) * freeDelta k S s₁ * v = 0 := by
          rw [zero_mul, zero_mul]
        have hmap_add : Finsupp.mapRange (fun q => q * v) (zero_mul _)
            ((foxLinear k S u).mapRange (fun q => q * freeDelta k S s₁) (zero_mul _) +
              Finsupp.single s₁ (groupAug k (FreeGroup S) u • 1)) =
            (foxLinear k S u).mapRange (fun q => (q * freeDelta k S s₁) * v) hz0 +
              Finsupp.single s₁ ((groupAug k (FreeGroup S) u • 1) * v) := by
          apply Finsupp.ext; intro s
          simp only [Finsupp.mapRange_apply, Finsupp.add_apply, add_mul]
          congr 1
          by_cases hs : s = s₁
          · subst hs; simp
          · simp [hs]
        rw [hmap_add, Finsupp.sum_add_index' (fun _ => by simp [sfCons_of])
          (fun _ _ _ => by rw [sfCons_add, map_add]),
          Finsupp.sum_mapRange_index (fun _ => by simp [sfCons_of]),
          Finsupp.sum_single_index (by simp [sfCons_of])]
        congr 1
        · refine Finsupp.sum_congr fun s _ => ?_
          rw [sfMulLeft_sfCons]
        · rw [sfCons_of, sfCons_of, sfCons_of, sfCons_of, smul_mul_assoc, one_mul,
            ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
      | add a b iha ihb =>
        have h1 : DirectSum.of (WordTensor k (MonoidAlgebra k (FreeGroup S)) S) (s₂ :: w) (a + b) =
            DirectSum.of _ (s₂ :: w) a + DirectSum.of _ (s₂ :: w) b := map_add _ _ _
        rw [h1, map_add, map_add, iha, ihb, map_add]
        have hcongr : (foxLinear k S u).sum
            (fun s q => sfCons s 1 (sfMulLeft (q * freeDelta k S s₁) (DirectSum.of _ (s₂ :: w) a)) +
              sfCons s 1 (sfMulLeft (q * freeDelta k S s₁) (DirectSum.of _ (s₂ :: w) b))) =
            (foxLinear k S u).sum
              (fun s q => sfCons s 1 (sfMulLeft (q * freeDelta k S s₁)
                (DirectSum.of _ (s₂ :: w) a + DirectSum.of _ (s₂ :: w) b))) :=
          Finsupp.sum_congr fun s _ => by rw [map_add, map_add]
        rw [← hcongr, Finsupp.sum_add]; abel
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb, map_add]
    have hcongr : (foxLinear k S u).sum
        (fun s q => sfCons s 1 (sfMulLeft (q * freeDelta k S s₁) a) +
          sfCons s 1 (sfMulLeft (q * freeDelta k S s₁) b)) =
        (foxLinear k S u).sum
          (fun s q => sfCons s 1 (sfMulLeft (q * freeDelta k S s₁) (a + b))) :=
      Finsupp.sum_congr fun s _ => by rw [map_add, map_add]
    rw [← hcongr, Finsupp.sum_add]; abel

lemma sfFoxH_homotopy {k S : Type} [Field k]
    (x : SemiFreeCarrier k (MonoidAlgebra k (FreeGroup S)) S) :
    sfD (freeDelta k S) (sfFoxH k S x) + sfFoxH k S (sfD (freeDelta k S) x) =
      x - DirectSum.of (WordTensor k (MonoidAlgebra k (FreeGroup S)) S) []
        (algebraMap k (MonoidAlgebra k (FreeGroup S)) ((freeResAug k S).toAlgHom ⟨x⟩)) := by
  induction x using DirectSum.induction_on with
  | zero =>
    have h0 : (⟨0⟩ : SFAlg k (MonoidAlgebra k (FreeGroup S)) S) = 0 := rfl
    rw [map_zero, map_zero, map_zero, add_zero, h0, map_zero, map_zero, map_zero, sub_self]
  | of w t =>
    cases w with
    | nil =>
      rw [sfD_of_nil, map_zero, add_zero, sfFoxH_of_nil]
      have hterm : sfD (freeDelta k S) ((foxLinear k S t).sum (fun s q =>
          sfCons s 1 (DirectSum.of _ [] q))) =
          DirectSum.of (WordTensor k (MonoidAlgebra k (FreeGroup S)) S) []
            ((foxLinear k S t).sum (fun s q => freeDelta k S s * q)) := by
        rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sfD_sfCons, sfD_of_nil, map_zero, sub_zero, one_mul, sfMulLeft_of]
        rfl
      rw [hterm, show (foxLinear k S t).sum (fun s q => freeDelta k S s * q) =
          (foxLinear k S t).sum (fun s q =>
            (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q) from rfl,
        fox_reconstruct]
      have haug : (freeResAug k S).toAlgHom ⟨DirectSum.of _ [] t⟩ = groupAug k (FreeGroup S) t := by
        exact evalSFLinear_of_nil (augDGA k (FreeGroup S)).toAlgHom _ t
      rw [haug, Algebra.algebraMap_eq_smul_one, map_sub]
    | cons s₁ w =>
      induction t using TensorProduct.induction_on with
      | zero =>
        have h0 : (⟨0⟩ : SFAlg k (MonoidAlgebra k (FreeGroup S)) S) = 0 := rfl
        rw [map_zero, map_zero, map_zero, map_zero, add_zero, h0, map_zero, map_zero, map_zero,
          sub_self]
      | tmul u r =>
        rw [← sfCons_of, sfFoxH_sfCons, sfD_sfCons, map_sub, sfFoxH_sfMulLeft_delta]
        have haug0 : (freeResAug k S).toAlgHom ⟨sfCons s₁ u (DirectSum.of _ w r)⟩ = 0 := by
          change evalSFLinear (augDGA k (FreeGroup S)).toAlgHom (fun _ => (0 : k))
            (sfCons s₁ u (DirectSum.of _ w r)) = 0
          rw [evalSFLinear_sfCons, mul_zero, zero_mul]
        rw [haug0, map_zero, map_zero, sub_zero]
        have hsumD : sfD (freeDelta k S) ((foxLinear k S u).sum fun s q =>
            sfCons s 1 (sfCons s₁ q (DirectSum.of _ w r))) =
            ((foxLinear k S u).sum fun s q =>
              sfCons s₁ (freeDelta k S s * q) (DirectSum.of _ w r)) -
            ((foxLinear k S u).sum fun s q =>
              sfCons s 1 (sfMulLeft (q * freeDelta k S s₁) (DirectSum.of _ w r))) +
            sfFoxH k S (sfCons s₁ u (sfD (freeDelta k S) (DirectSum.of _ w r))) := by
          rw [Finsupp.sum, map_sum, sfFoxH_sfCons]
          rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [sfD_sfCons, one_mul, sfMulLeft_sfCons, sfD_sfCons, map_sub]
          abel
        have hrec : ((foxLinear k S u).sum fun s q =>
            sfCons s₁ (freeDelta k S s * q) (DirectSum.of _ w r)) =
            sfCons s₁ (u - groupAug k (FreeGroup S) u • 1) (DirectSum.of _ w r) := by
          rw [← fox_reconstruct u, Finsupp.sum, Finsupp.sum]
          clear hsumD
          generalize (foxLinear k S u).support = fin
          induction fin using Finset.induction_on with
          | empty => simp [sfCons_of]
          | insert s fin hs ih =>
            rw [Finset.sum_insert hs, Finset.sum_insert hs, sfCons_add, ih]
            rfl
        rw [hsumD, hrec]
        have hsub : sfCons s₁ (u - groupAug k (FreeGroup S) u • 1) (DirectSum.of _ w r) +
            sfCons s₁ (groupAug k (FreeGroup S) u • 1) (DirectSum.of _ w r) =
            sfCons s₁ u (DirectSum.of _ w r) := by
          rw [← sfCons_add, sub_add_cancel]
        rw [← hsub]
        abel
      | add a b iha ihb =>
        have h1 : DirectSum.of (WordTensor k (MonoidAlgebra k (FreeGroup S)) S) (s₁ :: w) (a + b) =
            DirectSum.of _ (s₁ :: w) a + DirectSum.of _ (s₁ :: w) b := map_add _ _ _
        rw [h1, map_add, map_add, map_add, map_add]
        have h2 :
            (freeResAug k S).toAlgHom ⟨DirectSum.of _ (s₁ :: w) a + DirectSum.of _ (s₁ :: w) b⟩ =
            (freeResAug k S).toAlgHom ⟨DirectSum.of _ (s₁ :: w) a⟩ +
              (freeResAug k S).toAlgHom ⟨DirectSum.of _ (s₁ :: w) b⟩ := map_add _ _ _
        rw [h2, map_add, map_add]
        calc
          sfD (freeDelta k S) (sfFoxH k S (DirectSum.of _ (s₁ :: w) a)) +
              sfD (freeDelta k S) (sfFoxH k S (DirectSum.of _ (s₁ :: w) b)) +
              (sfFoxH k S (sfD (freeDelta k S) (DirectSum.of _ (s₁ :: w) a)) +
                sfFoxH k S (sfD (freeDelta k S) (DirectSum.of _ (s₁ :: w) b))) =
            (sfD (freeDelta k S) (sfFoxH k S (DirectSum.of _ (s₁ :: w) a)) +
              sfFoxH k S (sfD (freeDelta k S) (DirectSum.of _ (s₁ :: w) a))) +
            (sfD (freeDelta k S) (sfFoxH k S (DirectSum.of _ (s₁ :: w) b)) +
              sfFoxH k S (sfD (freeDelta k S) (DirectSum.of _ (s₁ :: w) b))) := by abel
          _ = _ := by rw [iha, ihb]; abel
  | add a b iha ihb =>
    rw [map_add, map_add, map_add, map_add]
    have h2 : (freeResAug k S).toAlgHom ⟨a + b⟩ =
        (freeResAug k S).toAlgHom ⟨a⟩ + (freeResAug k S).toAlgHom ⟨b⟩ := map_add _ _ _
    rw [h2, map_add, map_add]
    calc
      sfD (freeDelta k S) (sfFoxH k S a) + sfD (freeDelta k S) (sfFoxH k S b) +
          (sfFoxH k S (sfD (freeDelta k S) a) + sfFoxH k S (sfD (freeDelta k S) b)) =
        (sfD (freeDelta k S) (sfFoxH k S a) + sfFoxH k S (sfD (freeDelta k S) a)) +
        (sfD (freeDelta k S) (sfFoxH k S b) + sfFoxH k S (sfD (freeDelta k S) b)) := by abel
      _ = _ := by rw [iha, ihb]; abel

lemma sfFoxH_mem_grade {k S : Type} [Field k] {n : ℤ}
    {x : SemiFreeCarrier k (MonoidAlgebra k (FreeGroup S)) S}
    (hx : (⟨x⟩ : SFAlg k (MonoidAlgebra k (FreeGroup S)) S) ∈ sfGrade n) :
    (⟨sfFoxH k S x⟩ : SFAlg k (MonoidAlgebra k (FreeGroup S)) S) ∈ sfGrade (n + 1) := by
  have hx_eq : x = ∑ w ∈ x.support, DirectSum.of _ w (x w) := (DFinsupp.sum_single (f := x)).symm
  rw [hx_eq, map_sum]
  have hsum : (⟨∑ w ∈ x.support, sfFoxH k S (DirectSum.of _ w (x w))⟩ :
      SFAlg k (MonoidAlgebra k (FreeGroup S)) S) =
      ∑ w ∈ x.support, (⟨sfFoxH k S (DirectSum.of _ w (x w))⟩ :
        SFAlg k (MonoidAlgebra k (FreeGroup S)) S) := by
    clear hx hx_eq
    induction x.support using Finset.induction_on with
    | empty => rfl
    | insert w s hw ih => rw [Finset.sum_insert hw, Finset.sum_insert hw, ← ih]; rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun w hw => ?_
  have hlen : (w.length : ℤ) = n := hx w (DFinsupp.mem_support_iff.mp hw)
  subst hlen
  clear hx hx_eq hsum hw
  generalize x w = t
  cases w with
  | nil =>
    rw [sfFoxH_of_nil, Finsupp.sum]
    have hsum' : (⟨∑ s ∈ (foxLinear k S t).support,
        sfCons s 1 (DirectSum.of _ [] (foxLinear k S t s))⟩ :
        SFAlg k (MonoidAlgebra k (FreeGroup S)) S) =
        ∑ s ∈ (foxLinear k S t).support,
          (⟨sfCons s 1 (DirectSum.of _ [] (foxLinear k S t s))⟩ :
            SFAlg k (MonoidAlgebra k (FreeGroup S)) S) := by
      generalize (foxLinear k S t).support = fin
      induction fin using Finset.induction_on with
      | empty => rfl
      | insert a b ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [hsum']
    refine Submodule.sum_mem _ fun s _ => sfCons_mem_grade (sfGrade_of [] _) s 1
  | cons s₁ w =>
    induction t using TensorProduct.induction_on with
    | zero => simp; exact Submodule.zero_mem _
    | tmul u r =>
      rw [← sfCons_of, sfFoxH_sfCons, Finsupp.sum]
      have hsum' : (⟨∑ s ∈ (foxLinear k S u).support,
          sfCons s 1 (sfCons s₁ (foxLinear k S u s) (DirectSum.of _ w r))⟩ :
          SFAlg k (MonoidAlgebra k (FreeGroup S)) S) =
          ∑ s ∈ (foxLinear k S u).support,
            (⟨sfCons s 1 (sfCons s₁ (foxLinear k S u s) (DirectSum.of _ w r))⟩ :
              SFAlg k (MonoidAlgebra k (FreeGroup S)) S) := by
        generalize (foxLinear k S u).support = fin
        induction fin using Finset.induction_on with
        | empty => rfl
        | insert a b ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hsum']
      refine Submodule.sum_mem _ fun s _ => ?_
      have hm := sfCons_mem_grade (sfCons_mem_grade (sfGrade_of w r) s₁ (foxLinear k S u s)) s 1
      simpa [List.length_cons, add_assoc] using hm
    | add a b iha ihb =>
      rw [map_add, map_add]; exact Submodule.add_mem _ iha ihb

theorem isQuasiIso_freeResAug (k S : Type) [Field k] :
    IsQuasiIso (freeResAug k S) := by
  let unitR : DGAHom (baseDGA k) (FreeResDGA k S) :=
    { toAlgHom := Algebra.ofId k (FreeResDGA k S).carrier
      map_grade := fun {n c} hc => by
        by_cases hn : n = 0
        · subst hn; exact (FreeResDGA k S).algebraMap_mem_grade_zero c
        · have hc0 : c = 0 := mem_deg0Grade_ne_zero (k := k) (U := k) hn hc
          subst hc0; rw [map_zero]; exact Submodule.zero_mem _
      map_d := fun c => by
        change (Algebra.ofId k (FreeResDGA k S).carrier) 0 = _
        rw [map_zero]
        exact ((FreeResDGA k S).d_algebraMap c).symm }
  have hcomp1 : DGAHom.comp (freeResAug k S) unitR = DGAHom.id (baseDGA k) := by
    apply DGAHom.ext; exact AlgHom.ext fun c => (freeResAug k S).toAlgHom.commutes c
  let H : (FreeResDGA k S).carrier →ₗ[k] (FreeResDGA k S).carrier :=
    { toFun := fun a => ⟨sfFoxH k S a.val⟩
      map_add' := fun a b => SFAlg.ext (map_add _ a.val b.val)
      map_smul' := fun c a => SFAlg.ext (map_smul _ c a.val) }
  have hH_eq : ∀ a : (FreeResDGA k S).carrier,
      (FreeResDGA k S).d (H a) + H ((FreeResDGA k S).d a) =
        (DGAHom.id (FreeResDGA k S)).toAlgHom a -
          (DGAHom.comp unitR (freeResAug k S)).toAlgHom a :=
    fun ⟨x⟩ => SFAlg.ext (sfFoxH_homotopy x)
  intro n
  have h1 : (mapHomology (freeResAug k S) n).comp (mapHomology unitR n) = LinearMap.id := by
    rw [← mapHomology_comp, hcomp1, mapHomology_id]
  have h2 : (mapHomology unitR n).comp (mapHomology (freeResAug k S) n) = LinearMap.id := by
    rw [← mapHomology_comp, ← mapHomology_id (FreeResDGA k S) n]
    exact (mapHomology_eq_of_chainHomotopy H (fun ha => sfFoxH_mem_grade ha) hH_eq n).symm
  exact Function.bijective_iff_has_inverse.mpr
    ⟨mapHomology unitR n,
      fun x => by simpa using LinearMap.congr_fun h2 x,
      fun y => by simpa using LinearMap.congr_fun h1 y⟩

/-- Explicit pushout model `P = k[B] ⨿ T_k(h_s : s ∈ S)` with `d(h_s) = ι(s) - 1`. -/
noncomputable def pushoutDelta (k : Type) [Field k] {S B : Type} [Group B]
    (ι : FreeGroup S →* B) (s : S) : MonoidAlgebra k B :=
  MonoidAlgebra.mapDomainAlgHom k k ι (freeDelta k S s)

noncomputable abbrev FreePushoutDGA (k : Type) [Field k] {S B : Type} [Group B]
    (ι : FreeGroup S →* B) : DGA k :=
  SemiFreeDGA k (MonoidAlgebra k B) S (pushoutDelta k ι)

theorem isHomotopyQuotient_freePushout (k : Type) [Field k] {S B : Type} [Group B]
    (ι : FreeGroup S →* B) :
    IsHomotopyQuotient k ι (FreePushoutDGA k ι) := by
  refine ⟨FreeResDGA k S, inclSemiFree (freeDelta k S), freeResAug k S,
    inclSemiFree (pushoutDelta k ι),
    mapSemiFree (MonoidAlgebra.mapDomainAlgHom k k ι) (freeDelta k S),
    isCofibration_inclSemiFree (freeDelta k S),
    isQuasiIso_freeResAug k S,
    liftSemiFree_comp_incl _ _ _ _ _,
    isPushout_semiFree (MonoidAlgebra.mapDomainAlgHom k k ι) (freeDelta k S)⟩

/-- `H_0(P) ≃ₗ[k] k[C]` for any short exact sequence `1 → FreeGroup S →[ι] B →[π] C → 1`. -/
noncomputable def freePushoutH0Equiv (k : Type) [Field k] {S B C : Type} [Group B] [Group C]
    (ι : FreeGroup S →* B) (π : B →* C) (hses : IsShortExact ι π) :
    Homology (FreePushoutDGA k ι) 0 ≃ₗ[k] MonoidAlgebra k C := by
  let πAlg : MonoidAlgebra k B →ₐ[k] MonoidAlgebra k C := MonoidAlgebra.mapDomainAlgHom k k π
  have hπ_delta : ∀ s : S, πAlg (pushoutDelta k ι s) = 0 := by
    intro s
    have hmem : ι (FreeGroup.of s) ∈ MonoidHom.ker π := by
      rw [hses.2.2]; exact ⟨FreeGroup.of s, rfl⟩
    simp only [πAlg, pushoutDelta, freeDelta, map_sub, map_one,
      MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    rw [MonoidHom.mem_ker.mp hmem]
    change MonoidAlgebra.single (1 : C) (1 : k) - 1 = 0
    exact sub_self 1
  -- Extract degree-0 component `a.val [] : MonoidAlgebra k B` and compose with `πAlg`.
  let toC : cycles (FreePushoutDGA k ι) 0 →ₗ[k] MonoidAlgebra k C :=
    { toFun := fun a => πAlg (a.1.val [])
      map_add' := fun a b => by change πAlg (a.1.val [] + b.1.val []) = _; exact map_add _ _ _
      map_smul' := fun c a => by change πAlg (c • a.1.val []) = _; exact map_smul _ _ _ }
  have hker_le : boundariesInCycles (FreePushoutDGA k ι) 0 ≤ LinearMap.ker toC := by
    intro a ha
    rcases ha with ⟨y, hy_g, hy_d⟩
    change πAlg (a.1.val []) = 0
    have ha_eq : a.1.val = sfD (pushoutDelta k ι) y.val := congrArg SFAlg.val hy_d.symm
    rw [ha_eq]
    have hy_eq : y.val = ∑ w ∈ y.val.support, DirectSum.of _ w (y.val w) :=
      (DFinsupp.sum_single (f := y.val)).symm
    rw [hy_eq, map_sum, DFinsupp.finsetSum_apply, map_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hlen : (w.length : ℤ) = 1 := hy_g w (DFinsupp.mem_support_iff.mp hw)
    rcases w with _ | ⟨s, _ | ⟨s', w'⟩⟩
    · simp at hlen
    · generalize y.val [s] = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        rw [← sfCons_of, sfD_sfCons, sfD_of_nil, map_zero, sub_zero, sfMulLeft_of,
          DirectSum.of_eq_same]
        change πAlg ((u * pushoutDelta k ι s) * v) = 0
        rw [map_mul, map_mul, hπ_delta s, mul_zero, zero_mul]
      | add x₁ x₂ ih1 ih2 =>
        rw [map_add, map_add, DirectSum.add_apply, map_add, ih1, ih2, add_zero]
    · simp [List.length_cons] at hlen; omega
  let g : Homology (FreePushoutDGA k ι) 0 →ₗ[k] MonoidAlgebra k C :=
    Submodule.liftQ (boundariesInCycles (FreePushoutDGA k ι) 0) toC hker_le
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H a =>
      have ha_nil : a.1.val = DirectSum.of _ [] (a.1.val []) := by
        apply DFinsupp.ext; intro w
        by_cases hw : w = []
        · subst hw; rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ hw]
          by_contra hne
          have hlen := a.2.1 w hne
          have : w.length = 0 := by omega
          exact hw (List.eq_nil_of_length_eq_zero this)
      have hπa : πAlg (a.1.val []) = 0 := hq
      -- Choose a section `sec : C → B` of `π`.
      let sec : C → B := Function.surjInv hses.2.1
      have hsec : ∀ c : C, π (sec c) = c := Function.surjInv_eq hses.2.1
      have hmem_bd : ∀ b : B,
          (⟨DirectSum.of _ [] (MonoidAlgebra.single b 1 - MonoidAlgebra.single (sec (π b)) 1)⟩ :
            SFAlg k (MonoidAlgebra k B) S) ∈ boundaries (FreePushoutDGA k ι) 0 := by
        intro b
        have hker : b * (sec (π b))⁻¹ ∈ MonoidHom.ker π := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hsec, mul_inv_cancel]
        rw [hses.2.2] at hker
        rcases hker with ⟨r, hr⟩
        let y : SFAlg k (MonoidAlgebra k B) S :=
          ⟨(foxSum k S r).sum fun s q =>
            sfCons s 1 (DirectSum.of _ [] (MonoidAlgebra.mapDomainAlgHom k k ι q *
              MonoidAlgebra.single (sec (π b)) 1))⟩
        refine ⟨y, ?_, ?_⟩
        · change y ∈ sfGrade (1 : ℤ)
          rw [show y = ∑ s ∈ (foxSum k S r).support,
            (⟨sfCons s 1 (DirectSum.of _ [] (MonoidAlgebra.mapDomainAlgHom k k ι (foxSum k S r s) *
              MonoidAlgebra.single (sec (π b)) 1))⟩ : SFAlg k (MonoidAlgebra k B) S) by
            dsimp only [y, Finsupp.sum]
            generalize (foxSum k S r).support = fin
            induction fin using Finset.induction_on with
            | empty => rfl
            | insert s fin hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, ← ih]; rfl]
          exact Submodule.sum_mem _ fun s _ => sfCons_mem_grade (sfGrade_of [] _) s 1
        · apply SFAlg.ext
          change sfD (pushoutDelta k ι) y.val =
            DirectSum.of _ [] (MonoidAlgebra.single b 1 - MonoidAlgebra.single (sec (π b)) 1)
          dsimp only [y]
          rw [Finsupp.sum, map_sum]
          have hterm : ∑ s ∈ (foxSum k S r).support,
              sfD (pushoutDelta k ι) (sfCons s 1
                (DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
                  (MonoidAlgebra.mapDomainAlgHom k k ι (foxSum k S r s) *
                    MonoidAlgebra.single (sec (π b)) 1))) =
              DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
                ((MonoidAlgebra.mapDomainAlgHom k k ι
                  ((foxSum k S r).sum fun s q => freeDelta k S s * q)) *
                  MonoidAlgebra.single (sec (π b)) 1) := by
            rw [Finsupp.sum, map_sum, Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [sfD_sfCons, sfD_of_nil, map_zero, sub_zero, one_mul, sfMulLeft_of]
            change DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
                (pushoutDelta k ι s * (MonoidAlgebra.mapDomainAlgHom k k ι (foxSum k S r s) *
                  MonoidAlgebra.single (sec (π b)) 1)) = _
            rw [pushoutDelta, ← mul_assoc, ← map_mul]
          rw [hterm]
          have hrec := fox_reconstruct (k := k) (S := S) (MonoidAlgebra.single r 1)
          rw [foxLinear_single, one_smul, groupAug_single, one_smul] at hrec
          rw [show (foxSum k S r).sum (fun s q => freeDelta k S s * q) =
              (foxSum k S r).sum (fun s q => (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q)
              from rfl,
            hrec, map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply,
            MonoidAlgebra.mapDomain_single, hr, sub_mul, one_mul, MonoidAlgebra.single_mul_single,
            inv_mul_cancel_right, one_mul]
      rw [Submodule.Quotient.mk_eq_zero]
      change a.1 ∈ boundaries (FreePushoutDGA k ι) 0
      have hdecomp : a.1.val [] =
          (a.1.val []).coeff.sum fun b c => c • (MonoidAlgebra.single b (1 : k) -
            MonoidAlgebra.single (sec (π b)) (1 : k)) := by
        have hsec_zero :
            ((a.1.val []).coeff.sum fun b c =>
              c • MonoidAlgebra.single (sec (π b)) (1 : k)) = 0 := by
          have hmap : MonoidAlgebra.mapDomain sec (πAlg (a.1.val [])) =
              (a.1.val []).coeff.sum fun b c => c • MonoidAlgebra.single (sec (π b)) (1 : k) := by
            apply MonoidAlgebra.ext
            rw [MonoidAlgebra.coeff_mapDomain, MonoidAlgebra.mapDomainAlgHom_apply,
              MonoidAlgebra.coeff_mapDomain, ← Finsupp.mapDomain_comp]
            change ((a.1.val []).coeff.sum fun b c => Finsupp.single ((sec ∘ π) b) c) =
              ((a.1.val []).coeff.sum fun b c => c • MonoidAlgebra.single (sec (π b)) (1 : k)).coeff
            rw [Finsupp.sum, Finsupp.sum]
            generalize (a.1.val []).coeff.support = fin
            induction fin using Finset.induction_on with
            | empty => simp [MonoidAlgebra.coeff_zero]
            | insert b s hb ih =>
              rw [Finset.sum_insert hb, Finset.sum_insert hb, MonoidAlgebra.coeff_add, ih,
                MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_single,
                smul_eq_mul, mul_one, Function.comp_apply]
          rw [← hmap, hπa, MonoidAlgebra.mapDomain_zero]
        have hsum_self :
            (a.1.val []).coeff.sum (fun b c => c • MonoidAlgebra.single b (1 : k)) = a.1.val [] :=
          ma_sum_single (a.1.val [])
        dsimp only [Finsupp.sum]
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib]
        change a.1.val [] =
          ((a.1.val []).coeff.sum fun b c => c • MonoidAlgebra.single b (1 : k)) -
            ((a.1.val []).coeff.sum fun b c => c • MonoidAlgebra.single (sec (π b)) (1 : k))
        rw [hsum_self, hsec_zero, sub_zero]
      have ha_eq : a.1 = ∑ b ∈ (a.1.val []).coeff.support, ((a.1.val []).coeff b) •
          (⟨DirectSum.of _ [] (MonoidAlgebra.single b (1 : k) -
            MonoidAlgebra.single (sec (π b)) (1 : k))⟩ : SFAlg k (MonoidAlgebra k B) S) := by
        apply SFAlg.ext
        conv_lhs => rw [ha_nil, hdecomp, Finsupp.sum, map_sum]
        change (∑ b ∈ (a.1.val []).coeff.support,
            DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
              (((a.1.val []).coeff b) • (MonoidAlgebra.single b (1 : k) -
                MonoidAlgebra.single (sec (π b)) (1 : k)))) =
          (∑ b ∈ (a.1.val []).coeff.support, ((a.1.val []).coeff b) •
            (⟨DirectSum.of _ [] (MonoidAlgebra.single b (1 : k) -
              MonoidAlgebra.single (sec (π b)) (1 : k))⟩ : SFAlg k (MonoidAlgebra k B) S)).val
        generalize (a.1.val []).coeff.support = fin
        induction fin using Finset.induction_on with
        | empty => rfl
        | insert b fin hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, directSum_of_smul, ih]; rfl
      rw [ha_eq]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hmem_bd b)
  · intro u
    have hsurj : Function.Surjective πAlg := by
      intro x
      induction x using MonoidAlgebra.induction_on with
      | of c =>
        obtain ⟨b, rfl⟩ := hses.2.1 c
        exact ⟨MonoidAlgebra.single b 1, by
          simp [πAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]⟩
      | add x₁ x₂ ih1 ih2 =>
        rcases ih1 with ⟨b₁, rfl⟩; rcases ih2 with ⟨b₂, rfl⟩
        exact ⟨b₁ + b₂, map_add _ _ _⟩
      | smul r x ih =>
        rcases ih with ⟨b, rfl⟩
        exact ⟨r • b, map_smul _ _ _⟩
    obtain ⟨v, rfl⟩ := hsurj u
    refine ⟨Submodule.Quotient.mk ⟨⟨DirectSum.of _ [] v⟩,
      ⟨sfGrade_of [] v, SFAlg.ext (sfD_of_nil _ v)⟩⟩, ?_⟩
    change πAlg (DirectSum.of (WordTensor k (MonoidAlgebra k B) S) [] v []) = πAlg v
    rw [DirectSum.of_eq_same]

/-- When `S` is nonempty and `C` is nontrivial, `H_1(P)` is nontrivial! -/
theorem nontrivial_freePushoutH1 (k : Type) [Field k] {S B C : Type} [Group B] [Group C]
    (ι : FreeGroup S →* B) (π : B →* C) (hses : IsShortExact ι π)
    (hS : Nonempty S) (hC : Nontrivial C) :
    Nontrivial (Homology (FreePushoutDGA k ι) 1) := by
  obtain ⟨s₀⟩ := hS
  obtain ⟨c, hc⟩ : ∃ c : C, c ≠ 1 := exists_ne (1 : C)
  obtain ⟨b, hb⟩ := hses.2.1 c
  -- Since `ι(A) = ker π` is normal in `B`, `b * ι(of s₀) * b⁻¹ = ι(r)` for some `r : FreeGroup S`.
  have hconj : b * ι (FreeGroup.of s₀) * b⁻¹ ∈ MonoidHom.ker π := by
    have hs₀ : π (ι (FreeGroup.of s₀)) = 1 := by
      have : ι (FreeGroup.of s₀) ∈ MonoidHom.ker π := by rw [hses.2.2]; exact ⟨FreeGroup.of s₀, rfl⟩
      exact MonoidHom.mem_ker.mp this
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs₀, mul_one, mul_inv_cancel]
  rw [hses.2.2] at hconj
  rcases hconj with ⟨r, hr⟩
  let ιAlg := MonoidAlgebra.mapDomainAlgHom k k ι
  let πAlg := MonoidAlgebra.mapDomainAlgHom k k π
  -- Construct the explicit 1-cycle `z = b · h_{s₀} · 1 - ∑_s 1 · h_s · (ιAlg(∂_s r) * b)`.
  let zVal : SemiFreeCarrier k (MonoidAlgebra k B) S :=
    sfCons s₀ (MonoidAlgebra.single b 1) (DirectSum.of _ [] (1 : MonoidAlgebra k B)) -
      (foxSum k S r).sum fun s q =>
        sfCons s 1 (DirectSum.of _ [] (ιAlg q * MonoidAlgebra.single b 1))
  have hz_grade : (⟨zVal⟩ : SFAlg k (MonoidAlgebra k B) S) ∈ (FreePushoutDGA k ι).grade 1 := by
    have hsub : (⟨zVal⟩ : SFAlg k (MonoidAlgebra k B) S) =
        ⟨sfCons s₀ (MonoidAlgebra.single b 1) (DirectSum.of _ [] (1 : MonoidAlgebra k B))⟩ -
        ⟨(foxSum k S r).sum fun s q =>
          sfCons s 1 (DirectSum.of _ [] (ιAlg q * MonoidAlgebra.single b 1))⟩ := rfl
    rw [hsub]
    refine Submodule.sub_mem _ (sfCons_mem_grade (sfGrade_of [] _) s₀ _) ?_
    rw [Finsupp.sum, sfAlg_mk_sum]
    exact Submodule.sum_mem _ fun s _ => sfCons_mem_grade (sfGrade_of [] _) s 1
  have hz_d : (FreePushoutDGA k ι).d ⟨zVal⟩ = 0 := by
    apply SFAlg.ext
    change sfD (pushoutDelta k ι) zVal = 0
    dsimp only [zVal]
    rw [map_sub, sfD_sfCons, sfD_of_nil, map_zero, sub_zero, sfMulLeft_of, Finsupp.sum, map_sum]
    have hsum : ∑ s ∈ (foxSum k S r).support,
        sfD (pushoutDelta k ι) (sfCons s 1
          (DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
            (ιAlg (foxSum k S r s) * MonoidAlgebra.single b 1))) =
        DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
          (ιAlg ((foxSum k S r).sum fun s q => freeDelta k S s * q) *
            MonoidAlgebra.single b 1) := by
      rw [Finsupp.sum, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sfD_sfCons, sfD_of_nil, map_zero, sub_zero, one_mul, sfMulLeft_of]
      change DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
          (pushoutDelta k ι s * (ιAlg (foxSum k S r s) * MonoidAlgebra.single b 1)) = _
      rw [pushoutDelta, ← mul_assoc, ← map_mul]
    rw [hsum]
    have hrec := fox_reconstruct (k := k) (S := S) (MonoidAlgebra.single r 1)
    rw [foxLinear_single, one_smul, groupAug_single, one_smul] at hrec
    rw [show (foxSum k S r).sum (fun s q => freeDelta k S s * q) =
        (foxSum k S r).sum (fun s q => (MonoidAlgebra.single (FreeGroup.of s) 1 - 1) * q)
        from rfl,
      hrec, map_sub, map_one (f := ιAlg), show ιAlg (MonoidAlgebra.single r 1) =
        MonoidAlgebra.single (ι r) 1 from by
          simp [ιAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single],
      hr, sub_mul, one_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel_right, one_mul]
    change DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
        ((MonoidAlgebra.single b 1 * pushoutDelta k ι s₀) * 1) -
      DirectSum.of (WordTensor k (MonoidAlgebra k B) S) []
        (MonoidAlgebra.single (b * ι (FreeGroup.of s₀)) 1 - MonoidAlgebra.single b 1) = 0
    rw [mul_one, pushoutDelta, freeDelta, map_sub, map_one,
      show ιAlg (MonoidAlgebra.single (FreeGroup.of s₀) 1) =
        MonoidAlgebra.single (ι (FreeGroup.of s₀)) 1 from by
          simp [ιAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single],
      mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, sub_self]
  -- Define the linear functional `ψ : P →ₗ[k] k` extracting the `(c, s₀, 1)` coefficient in deg 1.
  let evalCoord : ∀ (w : List S), WordTensor k (MonoidAlgebra k B) S w →ₗ[k] k
    | [s] =>
      if s = s₀ then
        TensorProduct.lift
          { toFun := fun u₀ =>
              { toFun := fun u₁ => (πAlg u₀).coeff c * (πAlg u₁).coeff 1
                map_add' := fun a b => by
                  rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
                map_smul' := fun r a => by
                  rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, mul_smul_comm]; rfl }
            map_add' := fun a b => by
              ext u₁; simp [map_add, MonoidAlgebra.coeff_add, add_mul]
            map_smul' := fun r a => by
              ext u₁; simp [map_smul, MonoidAlgebra.coeff_smul, mul_assoc] }
      else 0
    | _ => 0
  let ψ : SemiFreeCarrier k (MonoidAlgebra k B) S →ₗ[k] k :=
    DirectSum.toModule k (List S) k evalCoord
  have hψ_cons_nil : ∀ (s : S) (u₀ u₁ : MonoidAlgebra k B),
      ψ (sfCons s u₀ (DirectSum.of _ [] u₁)) =
        if s = s₀ then (πAlg u₀).coeff c * (πAlg u₁).coeff 1 else 0 := by
    intro s u₀ u₁
    rw [sfCons_of]
    unfold ψ
    rw [directSum_toModule_of]
    dsimp only [evalCoord]
    by_cases hs : s = s₀
    · rw [if_pos hs, if_pos hs]; simp; rfl
    · rw [if_neg hs, if_neg hs]; rfl
  have hπ_delta : ∀ s : S, πAlg (pushoutDelta k ι s) = 0 := by
    intro s
    have hmem : ι (FreeGroup.of s) ∈ MonoidHom.ker π := by
      rw [hses.2.2]; exact ⟨FreeGroup.of s, rfl⟩
    simp only [πAlg, pushoutDelta, freeDelta, map_sub, map_one,
      MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    rw [MonoidHom.mem_ker.mp hmem]
    change MonoidAlgebra.single (1 : C) (1 : k) - 1 = 0
    exact sub_self 1
  -- Show `ψ` vanishes on all 1-boundaries.
  have hψ_bd : ∀ y : SFAlg k (MonoidAlgebra k B) S, y ∈ (FreePushoutDGA k ι).grade 2 →
      ψ (sfD (pushoutDelta k ι) y.val) = 0 := by
    intro y hy
    have hy_eq : y.val = ∑ w ∈ y.val.support, DirectSum.of _ w (y.val w) :=
      (DFinsupp.sum_single (f := y.val)).symm
    rw [hy_eq, map_sum, map_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hlen : (w.length : ℤ) = 2 := hy w (DFinsupp.mem_support_iff.mp hw)
    rcases w with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, w'⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · generalize y.val [s₁, s₂] = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u₀ r =>
        induction r using TensorProduct.induction_on with
        | zero => simp
        | tmul u₁ u₂ =>
          rw [← sfCons_of, ← sfCons_of, sfD_sfCons, sfD_sfCons, sfD_of_nil, map_zero, sub_zero,
            sfMulLeft_sfCons, sfMulLeft_of, map_sub, hψ_cons_nil, hψ_cons_nil]
          change (if s₂ = s₀ then
              (πAlg ((u₀ * pushoutDelta k ι s₁) * u₁)).coeff c * (πAlg u₂).coeff 1 else 0) -
            (if s₁ = s₀ then
              (πAlg u₀).coeff c * (πAlg ((u₁ * pushoutDelta k ι s₂) * u₂)).coeff 1 else 0) = 0
          simp [map_mul, hπ_delta, MonoidAlgebra.coeff_zero]
        | add a b iha ihb =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, iha, ihb, add_zero]
      | add a b iha ihb =>
        rw [map_add, map_add, map_add, iha, ihb, add_zero]
    · simp [List.length_cons] at hlen; omega
  -- Compute `ψ zVal = 1 ≠ 0`.
  have hψ_z : ψ zVal = 1 := by
    dsimp only [zVal]
    rw [map_sub, hψ_cons_nil, if_pos rfl, Finsupp.sum, map_sum]
    have hfirst : (πAlg (MonoidAlgebra.single b 1)).coeff c * (πAlg 1).coeff 1 = 1 := by
      have h1 : πAlg (MonoidAlgebra.single b 1) = MonoidAlgebra.single c 1 := by
        simp [πAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, hb]
      rw [h1, map_one (f := πAlg), MonoidAlgebra.coeff_single,
        show (1 : MonoidAlgebra k C) = MonoidAlgebra.single 1 1 from rfl,
        MonoidAlgebra.coeff_single]
      simp
    have hsec : ∑ s ∈ (foxSum k S r).support,
        ψ (sfCons s 1
          (DirectSum.of _ [] (ιAlg (foxSum k S r s) * MonoidAlgebra.single b 1))) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hψ_cons_nil]
      split_ifs
      · rw [map_one]
        have h0 : (1 : MonoidAlgebra k C).coeff c = 0 := by
          rw [show (1 : MonoidAlgebra k C) = MonoidAlgebra.single 1 1 from rfl,
            MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hc]
        rw [h0, zero_mul]
      · rfl
    rw [hfirst, hsec, sub_zero]
  -- Conclude `[z] ≠ 0` in `Homology (FreePushoutDGA k ι) 1`.
  refine ⟨⟨Submodule.Quotient.mk ⟨⟨zVal⟩, ⟨hz_grade, hz_d⟩⟩, 0, fun hzero => ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨y, hy_g, hy_d⟩
  have h0 : ψ zVal = 0 := by
    have : zVal = sfD (pushoutDelta k ι) y.val := congrArg SFAlg.val hy_d.symm
    rw [this]
    exact hψ_bd y (by simpa using hy_g)
  rw [hψ_z] at h0
  exact one_ne_zero h0

/-- Clause 2 of `main`: complete characterization for free kernels `A = FreeGroup S`. -/
theorem free_kernel_dichotomy {k : Type} [Field k] {S B C : Type} [Group B] [Group C]
    (ι : FreeGroup S →* B) (π : B →* C) (hses : IsShortExact ι π) :
    (∃ Q : DGA k, IsHomotopyQuotient k ι Q) ∧
    (∀ Q : DGA k, IsHomotopyQuotient k ι Q →
      Nonempty (Homology Q 0 ≃ₗ[k] MonoidAlgebra k C) ∧
      (Nonempty S → Nontrivial C → Nontrivial (Homology Q 1)) ∧
      (QuasiEquiv Q (groupDGA k C) ↔ IsEmpty S ∨ Subsingleton C)) := by
  have hP := isHomotopyQuotient_freePushout k ι
  refine ⟨⟨FreePushoutDGA k ι, hP⟩, fun Q hQ => ?_⟩
  obtain ⟨f, hf⟩ := homotopyQuotient_unique ι hQ hP
  have hQP : QuasiEquiv Q (FreePushoutDGA k ι) := quasiEquiv_of_isQuasiIso f hf
  have hH0 : Nonempty (Homology Q 0 ≃ₗ[k] MonoidAlgebra k C) :=
    ⟨(LinearEquiv.ofBijective (mapHomology f 0) (hf 0)).trans (freePushoutH0Equiv k ι π hses)⟩
  have hH1 : Nonempty S → Nontrivial C → Nontrivial (Homology Q 1) := by
    intro hS hC
    have hntP := nontrivial_freePushoutH1 k ι π hses hS hC
    exact (Equiv.ofBijective (mapHomology f 1) (hf 1)).nontrivial_congr.mpr hntP
  have hIff : QuasiEquiv Q (groupDGA k C) ↔ IsEmpty S ∨ Subsingleton C := by
    constructor
    · intro hEq
      by_contra hnot
      rw [not_or, not_isEmpty_iff, not_subsingleton_iff_nontrivial] at hnot
      have hnt := hH1 hnot.1 hnot.2
      have hsubC : Subsingleton (Homology (groupDGA k C) 1) :=
        subsingleton_homology_algDGA_ne_zero (by norm_num)
      have hsubQ : Subsingleton (Homology Q 1) :=
        (quasiEquiv_subsingleton_homology hEq 1).mpr hsubC
      exact not_nontrivial_iff_subsingleton.mpr hsubQ hnt
    · intro hcases
      refine quasiEquiv_trans hQP ?_
      rcases hcases with hEmpty | hSubC
      · -- Case `IsEmpty S`: `FreeGroup S` is trivial, so `π : B ≃* C`, and `P ≅ k[B] ≅ k[C]`.
        have hπ_inj : Function.Injective π := by
          rw [← MonoidHom.ker_eq_bot_iff, hses.2.2, Subgroup.eq_bot_iff_forall]
          intro b hb
          rcases hb with ⟨g, rfl⟩
          have hg : g = 1 := by
            induction g using FreeGroup.induction_on with
            | C1 => rfl
            | of s => exact hEmpty.elim s
            | inv_of s => exact hEmpty.elim s
            | mul x y ihx ihy => rw [ihx, ihy, mul_one]
          rw [hg, map_one]
        let πIso : B ≃* C := MulEquiv.ofBijective π ⟨hπ_inj, hses.2.1⟩
        let toC : DGAHom (FreePushoutDGA k ι) (groupDGA k C) :=
          liftSemiFree (pushoutDelta k ι) (groupDGAHom k π) (fun s => hEmpty.elim s)
            (fun s => hEmpty.elim s) (fun s => hEmpty.elim s)
        have hqi : IsQuasiIso toC := by
          intro n
          by_cases hn : n = 0
          · subst hn
            have hπ_bij : Function.Bijective (MonoidAlgebra.mapDomainAlgHom k k π) := by
              refine Function.bijective_iff_has_inverse.mpr
                ⟨MonoidAlgebra.mapDomainAlgHom k k πIso.symm.toMonoidHom, fun x => ?_, fun y => ?_⟩
              · induction x using MonoidAlgebra.induction_on with
                | of b =>
                  rw [MonoidAlgebra.of_apply]
                  simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
                    MulEquiv.coe_toMonoidHom]
                  rw [show πIso.symm (π b) = b from πIso.symm_apply_apply b]
                | add a b iha ihb => rw [map_add, map_add, iha, ihb]
                | smul r a iha => rw [map_smul, map_smul, iha]
              · induction y using MonoidAlgebra.induction_on with
                | of c =>
                  rw [MonoidAlgebra.of_apply]
                  simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
                    MulEquiv.coe_toMonoidHom]
                  rw [show π (πIso.symm c) = c from πIso.apply_symm_apply c]
                | add a b iha ihb => rw [map_add, map_add, iha, ihb]
                | smul r a iha => rw [map_smul, map_smul, iha]
            have hbi : Function.Bijective
                (mapHomology (DGAHom.comp toC (inclSemiFree (pushoutDelta k ι))) 0) := by
              rw [liftSemiFree_comp_incl]
              exact isQuasiIso_algDGAHom_of_bijective (MonoidAlgebra.mapDomainAlgHom k k π)
                hπ_bij 0
            have hincl_bi : Function.Bijective
                (mapHomology (inclSemiFree (k := k) (pushoutDelta k ι)) 0) := by
              -- For `IsEmpty S`, every `w : List S` is `[]`, so `inclSemiFree` is an isomorphism!
              have hinv : DGAHom.comp (liftSemiFree (pushoutDelta k ι) (DGAHom.id (groupDGA k B))
                  (fun s => hEmpty.elim s) (fun s => hEmpty.elim s) (fun s => hEmpty.elim s))
                  (inclSemiFree (pushoutDelta k ι)) = DGAHom.id (groupDGA k B) :=
                liftSemiFree_comp_incl _ _ _ _ _
              have hinv2 : DGAHom.comp (inclSemiFree (pushoutDelta k ι))
                  (liftSemiFree (pushoutDelta k ι) (DGAHom.id (groupDGA k B))
                    (fun s => hEmpty.elim s) (fun s => hEmpty.elim s) (fun s => hEmpty.elim s)) =
                  DGAHom.id (FreePushoutDGA k ι) := by
                apply semiFree_hom_ext (pushoutDelta k ι)
                · rw [DGAHom.comp_assoc, hinv, DGAHom.comp_id, DGAHom.id_comp]
                · intro s; exact hEmpty.elim s
              rw [Function.bijective_iff_has_inverse]
              refine ⟨mapHomology (liftSemiFree (pushoutDelta k ι) (DGAHom.id (groupDGA k B))
                (fun s => hEmpty.elim s) (fun s => hEmpty.elim s) (fun s => hEmpty.elim s)) 0,
                fun x => by
                  have h := congrArg
                    (fun φ : DGAHom (groupDGA k B) (groupDGA k B) => mapHomology φ 0 x) hinv
                  simpa [mapHomology_comp, mapHomology_id] using h,
                fun y => by
                  have h := congrArg
                    (fun φ : DGAHom (FreePushoutDGA k ι) (FreePushoutDGA k ι) => mapHomology φ 0 y)
                    hinv2
                  simpa [mapHomology_comp, mapHomology_id] using h⟩
            rw [mapHomology_comp] at hbi
            exact (Function.Bijective.of_comp_iff (mapHomology toC 0) hincl_bi).mp hbi
          · have hsubP : Subsingleton (Homology (FreePushoutDGA k ι) n) := by
              constructor
              intro a b
              induction a using Submodule.Quotient.induction_on with
              | H x =>
                induction b using Submodule.Quotient.induction_on with
                | H y =>
                  have hx : x.1.val = 0 := by
                    apply DFinsupp.ext; intro w
                    rcases w with _ | ⟨s, _⟩
                    · by_contra hne
                      exact hn (x.2.1 [] hne).symm
                    · exact hEmpty.elim s
                  have hy : y.1.val = 0 := by
                    apply DFinsupp.ext; intro w
                    rcases w with _ | ⟨s, _⟩
                    · by_contra hne
                      exact hn (y.2.1 [] hne).symm
                    · exact hEmpty.elim s
                  have hxy : x = y := Subtype.ext (SFAlg.ext (hx.trans hy.symm))
                  rw [hxy]
            have := subsingleton_homology_algDGA_ne_zero (k := k) (U := MonoidAlgebra k C) hn
            exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
        exact quasiEquiv_of_isQuasiIso toC hqi
      · -- Case `Subsingleton C`: `ι : FreeGroup S ≃* B`, so `P ≅ R_S →[~] k ≅ k[C]`.
        have hι_surj : Function.Surjective ι := by
          intro b
          have : b ∈ MonoidHom.ker π := by
            rw [MonoidHom.mem_ker]; exact Subsingleton.elim _ _
          rw [hses.2.2] at this
          exact this
        let ιIso : FreeGroup S ≃* B := MulEquiv.ofBijective ι ⟨hses.1, hι_surj⟩
        let back : DGAHom (FreePushoutDGA k ι) (FreeResDGA k S) :=
          liftSemiFree (pushoutDelta k ι)
            (DGAHom.comp (inclSemiFree (freeDelta k S))
              (algDGAHom (MonoidAlgebra.mapDomainAlgHom k k ιIso.symm.toMonoidHom)))
            (fun s => genSemiFree s) (fun s => genSemiFree_mem_grade s)
            (fun s => by
              rw [sfD_genSemiFree]
              change (inclSemiFree (freeDelta k S)).toAlgHom (freeDelta k S s) =
                (inclSemiFree (freeDelta k S)).toAlgHom
                  (MonoidAlgebra.mapDomainAlgHom k k ιIso.symm.toMonoidHom
                    (MonoidAlgebra.mapDomainAlgHom k k ι (freeDelta k S s)))
              congr 1
              have hcomp : ∀ x : MonoidAlgebra k (FreeGroup S),
                  MonoidAlgebra.mapDomainAlgHom k k ιIso.symm.toMonoidHom
                    (MonoidAlgebra.mapDomainAlgHom k k ι x) = x := by
                intro x
                induction x using MonoidAlgebra.induction_on with
                | of g =>
                  rw [MonoidAlgebra.of_apply]
                  simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
                    MulEquiv.coe_toMonoidHom]
                  rw [show ιIso.symm (ι g) = g from ιIso.symm_apply_apply g]
                | add a b iha ihb => rw [map_add, map_add, iha, ihb]
                | smul r a iha => rw [map_smul, map_smul, iha]
              exact (hcomp (freeDelta k S s)).symm)
        let fwd : DGAHom (FreeResDGA k S) (FreePushoutDGA k ι) :=
          mapSemiFree (MonoidAlgebra.mapDomainAlgHom k k ι) (freeDelta k S)
        have hbf : DGAHom.comp back fwd = DGAHom.id (FreeResDGA k S) := by
          apply semiFree_hom_ext (freeDelta k S)
          · have h1 : DGAHom.comp fwd (inclSemiFree (freeDelta k S)) =
                DGAHom.comp (inclSemiFree (pushoutDelta k ι)) (groupDGAHom k ι) :=
              liftSemiFree_comp_incl _ _ _ _ _
            rw [DGAHom.comp_assoc, h1, ← DGAHom.comp_assoc, liftSemiFree_comp_incl,
              DGAHom.comp_assoc]
            have hcomp : DGAHom.comp
                (algDGAHom (MonoidAlgebra.mapDomainAlgHom k k ιIso.symm.toMonoidHom))
                (groupDGAHom k ι) = DGAHom.id _ := by
              apply DGAHom.ext; refine AlgHom.ext fun x => ?_
              induction x using MonoidAlgebra.induction_on with
              | of g =>
                rw [MonoidAlgebra.of_apply]
                change MonoidAlgebra.mapDomainAlgHom k k ιIso.symm.toMonoidHom
                    (MonoidAlgebra.mapDomainAlgHom k k ι (MonoidAlgebra.single g 1)) =
                  MonoidAlgebra.single g 1
                simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
                  MulEquiv.coe_toMonoidHom]
                rw [show ιIso.symm (ι g) = g from ιIso.symm_apply_apply g]
              | add a b iha ihb => rw [map_add, map_add, iha, ihb]
              | smul r a iha => rw [map_smul, map_smul, iha]
            rw [hcomp, DGAHom.comp_id, DGAHom.id_comp]
          · intro s
            change back.toAlgHom (fwd.toAlgHom (genSemiFree s)) = genSemiFree s
            have hg : fwd.toAlgHom (genSemiFree s) = genSemiFree s :=
              liftSemiFree_gen _ _ _ _ _ s
            rw [hg]
            exact liftSemiFree_gen (pushoutDelta k ι) _ _ _ _ s
        have hfb : DGAHom.comp fwd back = DGAHom.id (FreePushoutDGA k ι) := by
          apply semiFree_hom_ext (pushoutDelta k ι)
          · rw [DGAHom.comp_assoc, liftSemiFree_comp_incl, ← DGAHom.comp_assoc]
            have h1 : DGAHom.comp fwd (inclSemiFree (freeDelta k S)) =
                DGAHom.comp (inclSemiFree (pushoutDelta k ι)) (groupDGAHom k ι) :=
              liftSemiFree_comp_incl _ _ _ _ _
            rw [h1, DGAHom.comp_assoc]
            have hcomp : DGAHom.comp (groupDGAHom k ι)
                (algDGAHom (MonoidAlgebra.mapDomainAlgHom k k ιIso.symm.toMonoidHom)) =
                DGAHom.id _ := by
              apply DGAHom.ext; refine AlgHom.ext fun x => ?_
              induction x using MonoidAlgebra.induction_on with
              | of b =>
                rw [MonoidAlgebra.of_apply]
                change MonoidAlgebra.mapDomainAlgHom k k ι
                    (MonoidAlgebra.mapDomainAlgHom k k ιIso.symm.toMonoidHom
                      (MonoidAlgebra.single b 1)) =
                  MonoidAlgebra.single b 1
                simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
                  MulEquiv.coe_toMonoidHom]
                rw [show ι (ιIso.symm b) = b from ιIso.apply_symm_apply b]
              | add a b iha ihb => rw [map_add, map_add, iha, ihb]
              | smul r a iha => rw [map_smul, map_smul, iha]
            rw [hcomp, DGAHom.comp_id, DGAHom.id_comp]
          · intro s
            change fwd.toAlgHom (back.toAlgHom (genSemiFree s)) = genSemiFree s
            have hg : back.toAlgHom (genSemiFree s) = genSemiFree s :=
              liftSemiFree_gen (pushoutDelta k ι) _ _ _ _ s
            rw [hg]
            exact liftSemiFree_gen (freeDelta k S) _ _ _ _ s
        have hback_qi : IsQuasiIso back := fun n =>
          Function.bijective_iff_has_inverse.mpr ⟨mapHomology fwd n,
            fun x => by
              have := congrArg (fun φ => mapHomology φ n x) hfb
              simpa [mapHomology_comp, mapHomology_id] using this,
            fun y => by
              have := congrArg (fun φ => mapHomology φ n y) hbf
              simpa [mapHomology_comp, mapHomology_id] using this⟩
        have haugC_qi : IsQuasiIso (augDGA k C) := by
          refine isQuasiIso_algDGAHom_of_bijective (groupAug k C) ⟨?_, ?_⟩
          · intro x y hxy
            apply MonoidAlgebra.ext; apply Finsupp.ext; intro c
            have hc1 : c = 1 := Subsingleton.elim c 1
            subst hc1
            have hcoeff : ∀ z : MonoidAlgebra k C, groupAug k C z = z.coeff 1 := by
              intro z
              conv_lhs => rw [← ma_sum_single z]
              rw [Finsupp.sum, map_sum]
              by_cases h1 : (1 : C) ∈ z.coeff.support
              · rw [Finset.sum_eq_single 1]
                · rw [map_smul, groupAug_single, smul_eq_mul, mul_one]
                · intro d _ hd; exact absurd (Subsingleton.elim d (1 : C)) hd
                · intro h; exact absurd h1 h
              · rw [Finset.sum_eq_zero (fun d hd =>
                  absurd (Subsingleton.elim d (1 : C) ▸ hd) h1)]
                exact (Finsupp.notMem_support_iff.mp h1).symm
            rw [← hcoeff x, ← hcoeff y, hxy]
          · intro r
            exact ⟨MonoidAlgebra.single 1 r, groupAug_single 1 r⟩
        exact quasiEquiv_trans
          (quasiEquiv_of_isQuasiIso (DGAHom.comp (freeResAug k S) back)
            (isQuasiIso_comp (isQuasiIso_freeResAug k S) hback_qi))
          (quasiEquiv_symm (quasiEquiv_of_isQuasiIso (augDGA k C) haugC_qi))
  exact ⟨hH0, hH1, hIff⟩

end FreeKernel

end OMA.S_mo_331236

/-! ### Section 4: Finite Kernel with Invertible Order (Maschke / Drinfeld Case, Clause 3) -/

namespace OMA.S_mo_331236

section MaschkeCase

open scoped Classical TensorProduct

/-- Single-element generator index with no `DecidableEq` instance so `List UnitGen` uses the exact
same classical `DecidableEq` as polymorphic `SemiFreeDGA`. -/
inductive UnitGen : Type
  | mk

/-- Bundled central idempotent `e ∈ U` so `CornerAlg c` carries canonical `Ring`/`Algebra`
instances with no `Module` diamond. -/
structure CentralIdem (k U : Type) [Field k] [Ring U] [Algebra k U] where
  e : U
  idem : e * e = e
  cent : ∀ u : U, e * u = u * e

/-- Corner `k`-algebra `c.e * U` associated to a central idempotent `c`. -/
structure CornerAlg {k U : Type} [Field k] [Ring U] [Algebra k U] (c : CentralIdem k U) where
  val : U
  prop : c.e * val = val

lemma CornerAlg.ext {k U : Type} [Field k] [Ring U] [Algebra k U] {c : CentralIdem k U}
    {a b : CornerAlg c} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

lemma corner_mul_right {k U : Type} [Field k] [Ring U] [Algebra k U] {c : CentralIdem k U}
    (a : CornerAlg c) : a.val * c.e = a.val := by
  rw [← c.cent, a.prop]

instance instRingCornerAlg {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) : Ring (CornerAlg c) where
  add a b := ⟨a.val + b.val, by rw [mul_add, a.prop, b.prop]⟩
  add_assoc _ _ _ := CornerAlg.ext (add_assoc _ _ _)
  zero := ⟨0, mul_zero c.e⟩
  zero_add _ := CornerAlg.ext (zero_add _)
  add_zero _ := CornerAlg.ext (add_zero _)
  nsmul n a := ⟨n • a.val, by rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_comm, mul_assoc, a.prop]⟩
  nsmul_zero _ := CornerAlg.ext (zero_nsmul _)
  nsmul_succ _ _ := CornerAlg.ext (succ_nsmul _ _)
  neg a := ⟨-a.val, by rw [mul_neg, a.prop]⟩
  sub a b := ⟨a.val - b.val, by rw [mul_sub, a.prop, b.prop]⟩
  sub_eq_add_neg _ _ := CornerAlg.ext (sub_eq_add_neg _ _)
  zsmul n a := ⟨n • a.val, by rw [zsmul_eq_mul, ← mul_assoc, ← Int.cast_comm, mul_assoc, a.prop]⟩
  zsmul_zero' _ := CornerAlg.ext (zero_zsmul _)
  zsmul_succ' n a := CornerAlg.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := CornerAlg.ext (by
    change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := CornerAlg.ext (neg_add_cancel _)
  add_comm _ _ := CornerAlg.ext (add_comm _ _)
  mul a b := ⟨a.val * b.val, by rw [← mul_assoc, a.prop]⟩
  left_distrib _ _ _ := CornerAlg.ext (mul_add _ _ _)
  right_distrib _ _ _ := CornerAlg.ext (add_mul _ _ _)
  zero_mul _ := CornerAlg.ext (zero_mul _)
  mul_zero _ := CornerAlg.ext (mul_zero _)
  mul_assoc _ _ _ := CornerAlg.ext (mul_assoc _ _ _)
  one := ⟨c.e, c.idem⟩
  one_mul a := CornerAlg.ext a.prop
  mul_one a := CornerAlg.ext (corner_mul_right a)

instance instAlgebraCornerAlg {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) : Algebra k (CornerAlg c) where
  smul r a := ⟨r • a.val, by rw [mul_smul_comm, a.prop]⟩
  algebraMap :=
    { toFun := fun r => ⟨r • c.e, by rw [mul_smul_comm, c.idem]⟩
      map_one' := CornerAlg.ext (one_smul k c.e)
      map_mul' := fun r₁ r₂ => CornerAlg.ext (by
        change (r₁ * r₂) • c.e = (r₁ • c.e) * (r₂ • c.e)
        rw [smul_mul_smul_comm, c.idem])
      map_zero' := CornerAlg.ext (zero_smul k c.e)
      map_add' := fun r₁ r₂ => CornerAlg.ext (add_smul r₁ r₂ c.e) }
  commutes' := fun r a => CornerAlg.ext (by
    change (r • c.e) * a.val = a.val * (r • c.e)
    rw [smul_mul_assoc, mul_smul_comm, a.prop, corner_mul_right a])
  smul_def' := fun r a => CornerAlg.ext (by
    change r • a.val = (r • c.e) * a.val
    rw [smul_mul_assoc, a.prop])

/-- Corner projection `U →ₐ[k] CornerAlg c`, `u ↦ c.e * u`. -/
def cornerProj {k U : Type} [Field k] [Ring U] [Algebra k U] (c : CentralIdem k U) :
    U →ₐ[k] CornerAlg c where
  toFun u := ⟨c.e * u, by rw [← mul_assoc, c.idem]⟩
  map_one' := CornerAlg.ext (mul_one c.e)
  map_mul' u v := CornerAlg.ext (by
    change c.e * (u * v) = (c.e * u) * (c.e * v)
    rw [mul_assoc, ← mul_assoc u c.e v, ← c.cent u, mul_assoc, ← mul_assoc c.e c.e, c.idem])
  map_zero' := CornerAlg.ext (mul_zero c.e)
  map_add' u v := CornerAlg.ext (mul_add c.e u v)
  commutes' r := CornerAlg.ext (by
    change c.e * algebraMap k U r = r • c.e
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one])

/-- The 1-generator contractible DGA `D(V) = V ⨿ T_k(h)` with `d(h) = 1_V`. -/
noncomputable abbrev ContractDGA (k V : Type) [Field k] [Ring V] [Algebra k V] : DGA k :=
  SemiFreeDGA k V UnitGen (fun _ => (1 : V))

lemma contractDGA_boundary_of_cycle {k V : Type} [Field k] [Ring V] [Algebra k V]
    {n : ℤ} {a : (ContractDGA k V).carrier} (ha : a ∈ cycles (ContractDGA k V) n) :
    a ∈ boundaries (ContractDGA k V) n := by
  refine ⟨⟨sfCons UnitGen.mk (1 : V) a.val⟩, sfCons_mem_grade ha.1 UnitGen.mk 1, ?_⟩
  apply SFAlg.ext
  change sfD (fun _ : UnitGen => (1 : V)) (sfCons UnitGen.mk (1 : V) a.val) = a.val
  rw [sfD_sfCons, one_mul, sfMulLeft_one]
  have hda : sfD (fun _ : UnitGen => (1 : V)) a.val = 0 := congrArg SFAlg.val ha.2
  rw [hda, map_zero, sub_zero]

lemma isQuasiIso_prodFst_contractDGA {k V : Type} [Field k] [Ring V] [Algebra k V] (X : DGA k) :
    IsQuasiIso (prodFstDGAHom X (ContractDGA k V)) := by
  intro n
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      rw [LinearMap.mem_ker, mapHomology_mk, Submodule.Quotient.mk_eq_zero] at hq
      rcases hq with ⟨x', hx'g, hx'd⟩
      have hy_cyc : p.1.2 ∈ cycles (ContractDGA k V) n :=
        ⟨p.2.1.2, congrArg Prod.snd p.2.2⟩
      obtain ⟨y', hy'g, hy'd⟩ := contractDGA_boundary_of_cycle hy_cyc
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨(x', y'), ⟨hx'g, hy'g⟩, Prod.ext hx'd hy'd⟩
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      refine ⟨Submodule.Quotient.mk ⟨(x.1, 0), ⟨⟨x.2.1, Submodule.zero_mem _⟩,
        Prod.ext x.2.2 (map_zero _)⟩⟩, rfl⟩

/-- Non-unital evaluation of `ContractDGA k (CornerAlg c)` into any DGA `T`. -/
noncomputable def evalCornerWord {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier) (hT : T.carrier) :
    ∀ (w : List UnitGen), WordTensor k (CornerAlg c) UnitGen w →ₗ[k] T.carrier
  | [] =>
    { toFun := fun a => α a.val
      map_add' := fun a b => map_add α a.val b.val
      map_smul' := fun r a => by rw [RingHom.id_apply]; exact map_smul α r a.val }
  | _ :: w =>
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun r => α a.val * hT * evalCornerWord c α hT w r
            map_add' := fun r₁ r₂ => by rw [map_add, mul_add]
            map_smul' := fun s r => by rw [RingHom.id_apply, map_smul, mul_smul_comm] }
        map_add' := fun a b => by
          ext r; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          change α (a.val + b.val) * hT * _ = _
          rw [map_add, add_mul, add_mul]
        map_smul' := fun s a => by
          ext r; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          change α (s • a.val) * hT * _ = _
          rw [map_smul, smul_mul_assoc, smul_mul_assoc] }

noncomputable def evalCornerSF {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier) (hT : T.carrier) :
    SemiFreeCarrier k (CornerAlg c) UnitGen →ₗ[k] T.carrier :=
  DirectSum.toModule k (List UnitGen) T.carrier (evalCornerWord c α hT)

lemma evalCornerSF_of_nil {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier) (hT : T.carrier)
    (a : CornerAlg c) :
    evalCornerSF c α hT (DirectSum.of (WordTensor k (CornerAlg c) UnitGen) [] a) = α a.val := by
  unfold evalCornerSF
  rw [directSum_toModule_of]
  rfl

lemma evalCornerSF_sfCons {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier) (hT : T.carrier)
    (a : CornerAlg c) (x : SemiFreeCarrier k (CornerAlg c) UnitGen) :
    evalCornerSF c α hT (sfCons UnitGen.mk a x) = α a.val * hT * evalCornerSF c α hT x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    rw [sfCons_of]
    unfold evalCornerSF
    rw [directSum_toModule_of, directSum_toModule_of]
    simp [evalCornerWord]; rfl
  | add x₁ x₂ ih1 ih2 => rw [map_add, map_add, map_add, mul_add, ih1, ih2]

lemma evalCornerSF_sfMulLeft {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier) (hT : T.carrier)
    (a : CornerAlg c) (x : SemiFreeCarrier k (CornerAlg c) UnitGen) :
    evalCornerSF c α hT (sfMulLeft a x) = α a.val * evalCornerSF c α hT x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    cases w with
    | nil =>
      rw [sfMulLeft_of, evalCornerSF_of_nil, evalCornerSF_of_nil]
      exact map_mul α a.val t.val
    | cons _ w =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b r =>
        rw [← sfCons_of, sfMulLeft_sfCons, evalCornerSF_sfCons, evalCornerSF_sfCons]
        change α (a.val * b.val) * hT * _ = _
        rw [map_mul]; simp only [mul_assoc]
      | add x₁ x₂ ih1 ih2 => rw [map_add, map_add, map_add, map_add, mul_add, ih1, ih2]
  | add x₁ x₂ ih1 ih2 => rw [map_add, map_add, map_add, mul_add, ih1, ih2]

lemma evalCornerSF_sfMul {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier) (hT : T.carrier)
    (x y : SemiFreeCarrier k (CornerAlg c) UnitGen) :
    evalCornerSF c α hT (sfMul x y) = evalCornerSF c α hT x * evalCornerSF c α hT y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    induction w with
    | nil => rw [sfMul_of_nil, evalCornerSF_sfMulLeft, evalCornerSF_of_nil]
    | cons _ w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a r =>
        rw [← sfCons_of, sfMul_sfCons, evalCornerSF_sfCons, evalCornerSF_sfCons, ih r,
          ← mul_assoc]
      | add x₁ x₂ ih1 ih2 =>
        rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, add_mul, ih1, ih2]
  | add x₁ x₂ ih1 ih2 =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, add_mul, ih1, ih2]

lemma evalCornerSF_left_e {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier) (hT : T.carrier)
    (x : SemiFreeCarrier k (CornerAlg c) UnitGen) :
    α c.e * evalCornerSF c α hT x = evalCornerSF c α hT x := by
  have h1 : sfMulLeft (1 : CornerAlg c) x = x := sfMulLeft_one x
  have h2 := evalCornerSF_sfMulLeft c α hT (1 : CornerAlg c) x
  rw [h1] at h2
  exact h2.symm

lemma evalCornerSF_right_e {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier) (hT : T.carrier)
    (x : SemiFreeCarrier k (CornerAlg c) UnitGen) :
    evalCornerSF c α hT x * α c.e = evalCornerSF c α hT x := by
  have h1 : sfMul x (DirectSum.of _ [] (1 : CornerAlg c)) = x := sfMul_one x
  have h2 := evalCornerSF_sfMul c α hT x (DirectSum.of _ [] (1 : CornerAlg c))
  rw [h1, evalCornerSF_of_nil] at h2
  exact h2.symm

lemma evalCornerSF_grade {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier)
    (hα_grade : ∀ u : U, α u ∈ T.grade 0) (hT : T.carrier) (hhT_grade : hT ∈ T.grade 1)
    {n : ℤ} {a : SFAlg k (CornerAlg c) UnitGen} (ha : a ∈ sfGrade n) :
    evalCornerSF c α hT a.val ∈ T.grade n := by
  have ha_eq : a.val = ∑ w ∈ a.val.support, DirectSum.of _ w (a.val w) :=
    (DFinsupp.sum_single (f := a.val)).symm
  rw [ha_eq, map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  have hlen : (w.length : ℤ) = n := ha w (DFinsupp.mem_support_iff.mp hw)
  subst hlen
  clear ha ha_eq hw
  generalize a.val w = t
  induction w with
  | nil =>
    rw [evalCornerSF_of_nil, List.length_nil, Nat.cast_zero]
    exact hα_grade t.val
  | cons _ w ih =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u r =>
      rw [← sfCons_of, evalCornerSF_sfCons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : α u.val * hT ∈ T.grade 1 := by simpa using T.mul_mem (hα_grade u.val) hhT_grade
      simpa [add_comm] using T.mul_mem h1 (ih r)
    | add x₁ x₂ ih1 ih2 => rw [map_add, map_add]; exact Submodule.add_mem _ ih1 ih2

lemma evalCornerSF_d {k U : Type} [Field k] [Ring U] [Algebra k U]
    (c : CentralIdem k U) {T : DGA k} (α : U →ₐ[k] T.carrier)
    (hα_grade : ∀ u : U, α u ∈ T.grade 0) (hα_d : ∀ u : U, T.d (α u) = 0)
    (hT : T.carrier) (hhT_grade : hT ∈ T.grade 1) (hhT_d : T.d hT = α c.e)
    (x : SemiFreeCarrier k (CornerAlg c) UnitGen) :
    evalCornerSF c α hT (sfD (fun _ : UnitGen => (1 : CornerAlg c)) x) =
      T.d (evalCornerSF c α hT x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w t =>
    induction w with
    | nil =>
      rw [sfD_of_nil, map_zero, evalCornerSF_of_nil, hα_d]
    | cons _ w ih =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u r =>
        rw [← sfCons_of, sfD_sfCons, map_sub, evalCornerSF_sfMulLeft, evalCornerSF_sfCons,
          evalCornerSF_sfCons, ih r, mul_one]
        have hu : α u.val ∈ T.grade 0 := hα_grade u.val
        have h1 : α u.val * hT ∈ T.grade 1 := by simpa using T.mul_mem hu hhT_grade
        rw [T.leibniz h1, T.leibniz hu, hα_d u.val, zero_mul, zero_add, zpow_zero, one_smul,
          hhT_d, zpow_one, neg_one_smul, ← map_mul, corner_mul_right u]
        abel
      | add x₁ x₂ ih1 ih2 => rw [map_add, map_add, map_add, map_add, map_add, ih1, ih2]
  | add x₁ x₂ ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]

/-- Drinfeld inclusion `U → baseDGA k × ContractDGA k (CornerAlg c)` for a complementary central
idempotent split `1 = e₁ + c.e` with augmentation `ε : U →ₐ[k] k`. -/
noncomputable def drinfeldIncl {k U : Type} [Field k] [Ring U] [Algebra k U]
    (ε : U →ₐ[k] k) (c : CentralIdem k U) :
    DGAHom (algDGA k U) (ProdDGA (baseDGA k) (ContractDGA k (CornerAlg c))) where
  toAlgHom := ε.prod
    ((inclSemiFree (fun _ : UnitGen => (1 : CornerAlg c))).toAlgHom.comp (cornerProj c))
  map_grade := fun {n u} hu => by
    by_cases hn : n = 0
    · subst hn
      exact ⟨mem_deg0Grade_zero _,
        (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg c))).map_grade (mem_deg0Grade_zero _)⟩
    · have hu0 : u = 0 := mem_deg0Grade_ne_zero hn hu
      subst hu0; rw [map_zero]; exact Submodule.zero_mem _
  map_d := fun u => by
    apply Prod.ext (map_zero ε)
    have hd := (inclSemiFree (k := k) (fun _ : UnitGen => (1 : CornerAlg c))).map_d (cornerProj c u)
    rw [show (algDGA k (CornerAlg c)).d (cornerProj c u) = 0 from rfl, map_zero] at hd
    change
      ((inclSemiFree (fun _ : UnitGen => (1 : CornerAlg c))).toAlgHom.comp (cornerProj c)) 0 = _
    rw [map_zero]
    exact hd

/-- Cofibrancy of `drinfeldIncl` proved by exhibiting `k × D(c.e U)` as a retract of the
1-generator semi-free extension `U ⨿ T_k(h)` with `d(h) = c.e`. -/
lemma isCofibration_drinfeldIncl {k U : Type} [Field k] [Ring U] [Algebra k U]
    (ε : U →ₐ[k] k) (e₁ : U) (c : CentralIdem k U)
    (hsplit : e₁ + c.e = 1) (he₁_idem : e₁ * e₁ = e₁)
    (he₁_e₂ : e₁ * c.e = 0) (he₂_e₁ : c.e * e₁ = 0)
    (hε_e₁ : ε e₁ = 1) (hε_e₂ : ε c.e = 0)
    (he₁_mul : ∀ u : U, e₁ * u = ε u • e₁) :
    IsCofibration (drinfeldIncl ε c) := by
  let R_Dr : DGA k := ProdDGA (baseDGA k) (ContractDGA k (CornerAlg c))
  let j_Dr : DGAHom (algDGA k U) R_Dr := drinfeldIncl ε c
  let F_DGA : DGA k := SemiFreeDGA k U UnitGen (fun _ => c.e)
  let jF : DGAHom (algDGA k U) F_DGA := inclSemiFree (fun _ : UnitGen => c.e)
  let ρ : DGAHom F_DGA R_Dr :=
    liftSemiFree (fun _ : UnitGen => c.e) j_Dr
      (fun _ => (0, genSemiFree UnitGen.mk))
      (fun _ => ⟨Submodule.zero_mem _, genSemiFree_mem_grade UnitGen.mk⟩)
      (fun _ => by
        apply Prod.ext
        · exact hε_e₂.symm
        · change (ContractDGA k (CornerAlg c)).d (genSemiFree UnitGen.mk) =
            (inclSemiFree _).toAlgHom (cornerProj c c.e)
          rw [sfD_genSemiFree]
          congr 1; exact CornerAlg.ext c.idem.symm)
  let hF : F_DGA.carrier := jF.toAlgHom c.e * genSemiFree UnitGen.mk * jF.toAlgHom c.e
  have hhF_grade : hF ∈ F_DGA.grade 1 := by
    have he2g : jF.toAlgHom c.e ∈ F_DGA.grade 0 := jF.map_grade (mem_deg0Grade_zero c.e)
    have h1 : jF.toAlgHom c.e * genSemiFree UnitGen.mk ∈ F_DGA.grade 1 := by
      simpa using F_DGA.mul_mem he2g (genSemiFree_mem_grade UnitGen.mk)
    simpa using F_DGA.mul_mem h1 he2g
  have hhF_d : F_DGA.d hF = jF.toAlgHom c.e := by
    have he2g : jF.toAlgHom c.e ∈ F_DGA.grade 0 := jF.map_grade (mem_deg0Grade_zero c.e)
    have hde2 : F_DGA.d (jF.toAlgHom c.e) = 0 := by simpa [algDGA] using (jF.map_d c.e).symm
    have h1 : jF.toAlgHom c.e * genSemiFree UnitGen.mk ∈ F_DGA.grade 1 := by
      simpa using F_DGA.mul_mem he2g (genSemiFree_mem_grade UnitGen.mk)
    dsimp only [hF]
    rw [F_DGA.leibniz h1, F_DGA.leibniz he2g, hde2, zero_mul, zero_add, zpow_zero, one_smul,
      sfD_genSemiFree, mul_zero, smul_zero, add_zero, ← map_mul, ← map_mul, c.idem, c.idem]
  let σ : DGAHom R_Dr F_DGA :=
    { toAlgHom :=
        { toFun := fun p => p.1 • jF.toAlgHom e₁ + evalCornerSF c jF.toAlgHom hF p.2.val
          map_one' := by
            change (1 : k) • jF.toAlgHom e₁ +
              evalCornerSF c jF.toAlgHom hF (DirectSum.of _ [] 1) = 1
            rw [one_smul, evalCornerSF_of_nil, ← map_add]
            change jF.toAlgHom (e₁ + c.e) = 1
            rw [hsplit, map_one]
          map_mul' := fun p q => by
            change (p.1 * q.1) • jF.toAlgHom e₁ +
                evalCornerSF c jF.toAlgHom hF (sfMul p.2.val q.2.val) =
              (p.1 • jF.toAlgHom e₁ + evalCornerSF c jF.toAlgHom hF p.2.val) *
              (q.1 • jF.toAlgHom e₁ + evalCornerSF c jF.toAlgHom hF q.2.val)
            rw [evalCornerSF_sfMul, mul_add, add_mul, add_mul, smul_mul_smul_comm,
              ← map_mul jF.toAlgHom, he₁_idem]
            have hc1 : (p.1 • jF.toAlgHom e₁) * evalCornerSF c jF.toAlgHom hF q.2.val = 0 := by
              rw [← evalCornerSF_left_e c jF.toAlgHom hF q.2.val, smul_mul_assoc,
                ← mul_assoc, ← map_mul jF.toAlgHom, he₁_e₂, map_zero, zero_mul, smul_zero]
            have hc2 : evalCornerSF c jF.toAlgHom hF p.2.val * (q.1 • jF.toAlgHom e₁) = 0 := by
              rw [← evalCornerSF_right_e c jF.toAlgHom hF p.2.val, mul_smul_comm,
                mul_assoc, ← map_mul jF.toAlgHom, he₂_e₁, map_zero, mul_zero, smul_zero]
            rw [hc1, hc2, add_zero, zero_add]
          map_zero' := by
            change (0 : k) • jF.toAlgHom e₁ + evalCornerSF c jF.toAlgHom hF 0 = 0
            simp
          map_add' := fun p q => by
            change (p.1 + q.1) • jF.toAlgHom e₁ +
                evalCornerSF c jF.toAlgHom hF (p.2.val + q.2.val) = _
            rw [add_smul, map_add]; abel
          commutes' := fun r => by
            change r • jF.toAlgHom e₁ +
                evalCornerSF c jF.toAlgHom hF (DirectSum.of _ [] (algebraMap k _ r)) =
              algebraMap k F_DGA.carrier r
            rw [evalCornerSF_of_nil]
            change r • jF.toAlgHom e₁ + jF.toAlgHom (r • c.e) = _
            rw [map_smul jF.toAlgHom r c.e, ← smul_add, ← map_add, hsplit, map_one,
              Algebra.algebraMap_eq_smul_one] }
      map_grade := fun {n p} hp => by
        refine Submodule.add_mem _ ?_ (evalCornerSF_grade c jF.toAlgHom
          (fun u => jF.map_grade (mem_deg0Grade_zero u)) hF hhF_grade hp.2)
        by_cases hn : n = 0
        · subst hn; exact Submodule.smul_mem _ p.1 (jF.map_grade (mem_deg0Grade_zero e₁))
        · have hp1 : p.1 = 0 := mem_deg0Grade_ne_zero (k := k) (U := k) hn hp.1
          rw [hp1, zero_smul]; exact Submodule.zero_mem _
      map_d := fun p => by
        change (0 : k) • jF.toAlgHom e₁ + evalCornerSF c jF.toAlgHom hF (sfD _ p.2.val) =
          F_DGA.d (p.1 • jF.toAlgHom e₁ + evalCornerSF c jF.toAlgHom hF p.2.val)
        rw [zero_smul, zero_add, map_add, map_smul,
          show F_DGA.d (jF.toAlgHom e₁) = 0 by simpa [algDGA] using (jF.map_d e₁).symm,
          smul_zero, zero_add]
        exact evalCornerSF_d c jF.toAlgHom
          (fun u => jF.map_grade (mem_deg0Grade_zero u))
          (fun u => by simpa [algDGA] using (jF.map_d u).symm) hF hhF_grade hhF_d p.2.val }
  have hσj : DGAHom.comp σ j_Dr = jF := by
    apply DGAHom.ext; refine AlgHom.ext fun u => ?_
    change ε u • jF.toAlgHom e₁ +
        evalCornerSF c jF.toAlgHom hF (DirectSum.of _ [] (cornerProj c u)) = jF.toAlgHom u
    rw [evalCornerSF_of_nil, ← map_smul, ← map_add]
    congr 1
    change ε u • e₁ + c.e * u = u
    rw [← he₁_mul u, ← add_mul, hsplit, one_mul]
  have hρj : DGAHom.comp ρ jF = j_Dr := liftSemiFree_comp_incl _ _ _ _ _
  have hret : DGAHom.comp ρ σ = DGAHom.id R_Dr := by
    apply DGAHom.ext; refine AlgHom.ext fun p => ?_
    have h1 : ∀ r : k, ρ.toAlgHom (r • jF.toAlgHom e₁) = (r, 0) := by
      intro r
      rw [map_smul]
      have hρe₁ : ρ.toAlgHom (jF.toAlgHom e₁) = j_Dr.toAlgHom e₁ :=
        congrArg (fun f => f.toAlgHom e₁) hρj
      rw [hρe₁]
      apply Prod.ext
      · change r * ε e₁ = r; rw [hε_e₁, mul_one]
      · apply SFAlg.ext
        change r • DirectSum.of (WordTensor k (CornerAlg c) UnitGen) [] (cornerProj c e₁) = 0
        have : cornerProj c e₁ = 0 := CornerAlg.ext he₂_e₁
        rw [this, map_zero, smul_zero]
    have h2 : ∀ x : SemiFreeCarrier k (CornerAlg c) UnitGen,
        ρ.toAlgHom (evalCornerSF c jF.toAlgHom hF x) = (0, ⟨x⟩) := by
      intro x
      induction x using DirectSum.induction_on with
      | zero => simp; rfl
      | of w t =>
        induction w with
        | nil =>
          rw [evalCornerSF_of_nil]
          have hρu : ρ.toAlgHom (jF.toAlgHom t.val) = j_Dr.toAlgHom t.val :=
            congrArg (fun f => f.toAlgHom t.val) hρj
          rw [hρu]
          apply Prod.ext
          · change ε t.val = 0
            rw [← t.prop, map_mul, hε_e₂, zero_mul]
          · apply SFAlg.ext
            change DirectSum.of (WordTensor k (CornerAlg c) UnitGen) [] (cornerProj c t.val) =
              DirectSum.of (WordTensor k (CornerAlg c) UnitGen) [] t
            congr 1; exact CornerAlg.ext t.prop
        | cons _ w ih =>
          induction t using TensorProduct.induction_on with
          | zero => simp; rfl
          | tmul a r =>
            rw [← sfCons_of, evalCornerSF_sfCons, map_mul, map_mul, ih r]
            have hρa : ρ.toAlgHom (jF.toAlgHom a.val) = (0, ⟨DirectSum.of _ [] a⟩) := by
              have hρu : ρ.toAlgHom (jF.toAlgHom a.val) = j_Dr.toAlgHom a.val :=
                congrArg (fun f => f.toAlgHom a.val) hρj
              rw [hρu]
              apply Prod.ext
              · change ε a.val = 0
                rw [← a.prop, map_mul, hε_e₂, zero_mul]
              · apply SFAlg.ext
                change DirectSum.of (WordTensor k (CornerAlg c) UnitGen) [] (cornerProj c a.val) =
                  DirectSum.of (WordTensor k (CornerAlg c) UnitGen) [] a
                congr 1; exact CornerAlg.ext a.prop
            have hρhF : ρ.toAlgHom hF = (0, genSemiFree UnitGen.mk) := by
              dsimp only [hF]
              rw [map_mul, map_mul]
              have hρe₂ : ρ.toAlgHom (jF.toAlgHom c.e) = (0, 1) := by
                have hρu : ρ.toAlgHom (jF.toAlgHom c.e) = j_Dr.toAlgHom c.e :=
                  congrArg (fun f => f.toAlgHom c.e) hρj
                rw [hρu]
                apply Prod.ext
                · exact hε_e₂
                · apply SFAlg.ext
                  change DirectSum.of (WordTensor k (CornerAlg c) UnitGen) [] (cornerProj c c.e) =
                    DirectSum.of (WordTensor k (CornerAlg c) UnitGen) [] 1
                  congr 1; exact CornerAlg.ext c.idem
              have hρg : ρ.toAlgHom (genSemiFree UnitGen.mk) = (0, genSemiFree UnitGen.mk) :=
                liftSemiFree_gen _ _ _ _ _ UnitGen.mk
              rw [hρe₂, hρg]
              exact Prod.ext (by change (0 : k) * 0 * 0 = 0; simp)
                (by
                  change (1 : SFAlg k (CornerAlg c) UnitGen) * genSemiFree UnitGen.mk * 1 = _
                  simp)
            rw [hρa, hρhF]
            apply Prod.ext (by change (0 : k) * 0 * 0 = 0; simp)
            exact (sfCons_eq_mul_gen (fun _ : UnitGen => (1 : CornerAlg c))
              UnitGen.mk a (DirectSum.of _ w r)).symm
          | add x₁ x₂ ih1 ih2 =>
            rw [map_add, map_add, map_add, ih1, ih2]; exact Prod.ext (add_zero 0) rfl
      | add x₁ x₂ ih1 ih2 =>
        rw [map_add, map_add, ih1, ih2]; exact Prod.ext (add_zero 0) rfl
    change ρ.toAlgHom (p.1 • jF.toAlgHom e₁ + evalCornerSF c jF.toAlgHom hF p.2.val) = p
    rw [map_add, h1 p.1, h2 p.2.val]
    exact Prod.ext (add_zero p.1) (zero_add p.2)
  intro X Y p hp u v hsq
  exact isCofibration_of_retract σ ρ hσj hρj hret
    (isCofibration_inclSemiFree (k := k) (U := U) (I := UnitGen) (fun _ => c.e)) p hp u v hsq

/-- Functorial corner map `CornerAlg cA →ₐ[k] CornerAlg cB` induced by `φ` with `φ cA.e = cB.e`. -/
def mapCornerAlg {k U V : Type} [Field k] [Ring U] [Algebra k U] [Ring V] [Algebra k V]
    (φ : U →ₐ[k] V) (cA : CentralIdem k U) (cB : CentralIdem k V) (hφ : φ cA.e = cB.e) :
    CornerAlg cA →ₐ[k] CornerAlg cB where
  toFun a := ⟨φ a.val, by rw [← hφ, ← map_mul, a.prop]⟩
  map_one' := CornerAlg.ext hφ
  map_mul' a b := CornerAlg.ext (map_mul φ a.val b.val)
  map_zero' := CornerAlg.ext (map_zero φ)
  map_add' a b := CornerAlg.ext (map_add φ a.val b.val)
  commutes' r := CornerAlg.ext (by
    change φ (r • cA.e) = r • cB.e
    rw [map_smul, hφ])

/-- Pushout map `k[B] → k[C] × D(cB.e k[B])`. -/
noncomputable def drinfeldPushoutB {k B C : Type} [Field k] [Group B] [Group C]
    (π : B →* C) (cB : CentralIdem k (MonoidAlgebra k B)) :
    DGAHom (groupDGA k B) (ProdDGA (groupDGA k C) (ContractDGA k (CornerAlg cB))) where
  toAlgHom := (MonoidAlgebra.mapDomainAlgHom k k π).prod
    ((inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).toAlgHom.comp (cornerProj cB))
  map_grade := fun {n u} hu => by
    by_cases hn : n = 0
    · subst hn
      exact ⟨mem_deg0Grade_zero _,
        (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).map_grade (mem_deg0Grade_zero _)⟩
    · have hu0 : u = 0 := mem_deg0Grade_ne_zero hn hu
      subst hu0; rw [map_zero]; exact Submodule.zero_mem _
  map_d := fun u => by
    apply Prod.ext (map_zero (MonoidAlgebra.mapDomainAlgHom k k π))
    have hd :=
      (inclSemiFree (k := k) (fun _ : UnitGen => (1 : CornerAlg cB))).map_d (cornerProj cB u)
    rw [show (algDGA k (CornerAlg cB)).d (cornerProj cB u) = 0 from rfl, map_zero] at hd
    change
      ((inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).toAlgHom.comp (cornerProj cB)) 0 = _
    rw [map_zero]
    exact hd

/-- Functorial contractible-corner DGA morphism `D(cA.e k[A]) → D(cB.e k[B])`. -/
noncomputable def drinfeldMapCornerSF {k A B : Type} [Field k] [Group A] [Group B]
    (ι : A →* B) (cA : CentralIdem k (MonoidAlgebra k A))
    (cB : CentralIdem k (MonoidAlgebra k B))
    (hι : MonoidAlgebra.mapDomainAlgHom k k ι cA.e = cB.e) :
    DGAHom (ContractDGA k (CornerAlg cA)) (ContractDGA k (CornerAlg cB)) :=
  let ιCorner := mapCornerAlg (MonoidAlgebra.mapDomainAlgHom k k ι) cA cB hι
  liftSemiFree (fun _ : UnitGen => (1 : CornerAlg cA))
    (DGAHom.comp (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))) (algDGAHom ιCorner))
    (fun _ => genSemiFree UnitGen.mk)
    (fun _ => genSemiFree_mem_grade UnitGen.mk)
    (fun _ => by
      rw [sfD_genSemiFree]
      change (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).toAlgHom 1 =
        (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).toAlgHom (ιCorner 1)
      rw [map_one (f := ιCorner)])

lemma drinfeldMapCornerSF_gen {k A B : Type} [Field k] [Group A] [Group B]
    (ι : A →* B) (cA : CentralIdem k (MonoidAlgebra k A))
    (cB : CentralIdem k (MonoidAlgebra k B))
    (hι : MonoidAlgebra.mapDomainAlgHom k k ι cA.e = cB.e) :
    (drinfeldMapCornerSF ι cA cB hι).toAlgHom (genSemiFree UnitGen.mk) =
      genSemiFree UnitGen.mk := by
  unfold drinfeldMapCornerSF
  exact liftSemiFree_gen _ _ _ _ _ UnitGen.mk

/-- Pushout map `k × D(cA.e k[A]) → k[C] × D(cB.e k[B])`. -/
noncomputable def drinfeldPushoutW {k A B C : Type} [Field k] [Group A] [Group B] [Group C]
    (ι : A →* B) (cA : CentralIdem k (MonoidAlgebra k A))
    (cB : CentralIdem k (MonoidAlgebra k B))
    (hι : MonoidAlgebra.mapDomainAlgHom k k ι cA.e = cB.e) :
    DGAHom (ProdDGA (baseDGA k) (ContractDGA k (CornerAlg cA)))
      (ProdDGA (groupDGA k C) (ContractDGA k (CornerAlg cB))) :=
  let mapCornerSF := drinfeldMapCornerSF ι cA cB hι
  { toAlgHom :=
      ((Algebra.ofId k (MonoidAlgebra k C)).comp (AlgHom.fst k k _)).prod
        (mapCornerSF.toAlgHom.comp (AlgHom.snd k k _))
    map_grade := fun {n p} hp => by
      refine ⟨?_, mapCornerSF.map_grade hp.2⟩
      by_cases hn : n = 0
      · subst hn; exact mem_deg0Grade_zero _
      · have hp1 : p.1 = 0 := mem_deg0Grade_ne_zero (k := k) (U := k) hn hp.1
        change algebraMap k (MonoidAlgebra k C) p.1 ∈ _
        rw [hp1, map_zero]; exact Submodule.zero_mem _
    map_d := fun p => by
      apply Prod.ext _ (mapCornerSF.map_d p.2)
      change algebraMap k (MonoidAlgebra k C) 0 = 0
      exact map_zero _ }

/-- Pushout verification for `Q_Dr = k[C] × D(E₂ k[B])`. -/
lemma isPushout_drinfeld {k A B C : Type} [Field k] [Group A] [Group B] [Group C]
    (ι : A →* B) (π : B →* C) (hses : IsShortExact ι π)
    (e₁ : MonoidAlgebra k A) (cA : CentralIdem k (MonoidAlgebra k A))
    (E₁ : MonoidAlgebra k B) (cB : CentralIdem k (MonoidAlgebra k B))
    (hι_e₁ : MonoidAlgebra.mapDomainAlgHom k k ι e₁ = E₁)
    (hι_e₂ : MonoidAlgebra.mapDomainAlgHom k k ι cA.e = cB.e)
    (haug_e₁ : groupAug k A e₁ = 1) (haug_e₂ : groupAug k A cA.e = 0)
    (he₂_e₁ : cA.e * e₁ = 0)
    (hE_split : E₁ + cB.e = 1) (hE₁_idem : E₁ * E₁ = E₁)
    (hE₁_cent : ∀ u : MonoidAlgebra k B, E₁ * u = u * E₁)
    (hE₁_E₂ : E₁ * cB.e = 0) (hE₂_E₁ : cB.e * E₁ = 0)
    (hE₁_mul_ι : ∀ a : A, E₁ * MonoidAlgebra.single (ι a) 1 = E₁) :
    IsPushout (groupDGAHom k ι) (drinfeldIncl (groupAug k A) cA)
      (drinfeldPushoutB π cB) (drinfeldPushoutW ι cA cB hι_e₂) := by
  let ιAlg := MonoidAlgebra.mapDomainAlgHom k k ι
  let πAlg := MonoidAlgebra.mapDomainAlgHom k k π
  let R_Dr := ProdDGA (baseDGA k) (ContractDGA k (CornerAlg cA))
  let Q_Dr := ProdDGA (groupDGA k C) (ContractDGA k (CornerAlg cB))
  let j_Dr := drinfeldIncl (groupAug k A) cA
  let iB_Dr := drinfeldPushoutB π cB
  let iW_Dr := drinfeldPushoutW (C := C) ι cA cB hι_e₂
  let ιCorner := mapCornerAlg ιAlg cA cB hι_e₂
  let mapCornerSF := drinfeldMapCornerSF ι cA cB hι_e₂
  have hmc_incl : ∀ a : CornerAlg cA,
      mapCornerSF.toAlgHom ((inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cA))).toAlgHom a) =
        (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).toAlgHom (ιCorner a) := fun a =>
    evalSFLinear_of_nil _ _ a
  have hmc_gen : mapCornerSF.toAlgHom (genSemiFree UnitGen.mk) = genSemiFree UnitGen.mk :=
    drinfeldMapCornerSF_gen ι cA cB hι_e₂
  have hsq : DGAHom.comp iB_Dr (groupDGAHom k ι) = DGAHom.comp iW_Dr j_Dr := by
    apply DGAHom.ext; refine AlgHom.ext fun x => ?_
    induction x using MonoidAlgebra.induction_on with
    | of a =>
      rw [MonoidAlgebra.of_apply]
      have ha : π (ι a) = 1 := MonoidHom.mem_ker.mp (by rw [hses.2.2]; exact ⟨a, rfl⟩)
      apply Prod.ext
      · change πAlg (ιAlg (MonoidAlgebra.single a 1)) =
          algebraMap k (MonoidAlgebra k C) (groupAug k A (MonoidAlgebra.single a 1))
        simp [πAlg, ιAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, ha,
          groupAug_single]
      · change (inclSemiFree _).toAlgHom (cornerProj cB (ιAlg (MonoidAlgebra.single a 1))) =
          mapCornerSF.toAlgHom
            ((inclSemiFree _).toAlgHom (cornerProj cA (MonoidAlgebra.single a 1)))
        rw [hmc_incl]
        congr 1; apply CornerAlg.ext
        change cB.e * ιAlg (MonoidAlgebra.single a 1) = ιAlg (cA.e * MonoidAlgebra.single a 1)
        rw [map_mul, hι_e₂]
    | add x₁ x₂ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
    | smul r x ih => rw [map_smul, map_smul, ih]
  refine ⟨hsq, fun {T} u v hcompat => ?_⟩
  let sec : C → B := Function.surjInv hses.2.1
  have hsec : ∀ c : C, π (sec c) = c := Function.surjInv_eq hses.2.1
  have hE₁_sec : ∀ b : B,
      E₁ * MonoidAlgebra.single b 1 = E₁ * MonoidAlgebra.single (sec (π b)) 1 := by
    intro b
    have hker : (sec (π b))⁻¹ * b ∈ MonoidHom.ker π := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hsec, inv_mul_cancel]
    rw [hses.2.2] at hker
    rcases hker with ⟨a, ha⟩
    have hb : b = sec (π b) * ι a := by rw [ha, mul_inv_cancel_left]
    calc E₁ * MonoidAlgebra.single b 1
        = E₁ * (MonoidAlgebra.single (sec (π b)) 1 * MonoidAlgebra.single (ι a) 1) := by
            rw [MonoidAlgebra.single_mul_single, one_mul, ← hb]
      _ = MonoidAlgebra.single (sec (π b)) 1 * (E₁ * MonoidAlgebra.single (ι a) 1) := by
            rw [← mul_assoc, hE₁_cent (MonoidAlgebra.single (sec (π b)) 1), mul_assoc]
      _ = E₁ * MonoidAlgebra.single (sec (π b)) 1 := by
            rw [hE₁_mul_ι a, ← hE₁_cent (MonoidAlgebra.single (sec (π b)) 1)]
  let toT₁ : MonoidAlgebra k C →ₗ[k] T.carrier :=
    maLinear fun c => u.toAlgHom (E₁ * MonoidAlgebra.single (sec c) 1)
  have htoT₁_single : ∀ (c : C) (r : k),
      toT₁ (MonoidAlgebra.single c r) = r • u.toAlgHom (E₁ * MonoidAlgebra.single (sec c) 1) :=
    fun c r => maLinear_single _ c r
  have htoT₁_π : ∀ x : MonoidAlgebra k B, toT₁ (πAlg x) = u.toAlgHom (E₁ * x) := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of b =>
      rw [MonoidAlgebra.of_apply,
        show πAlg (MonoidAlgebra.single b 1) = MonoidAlgebra.single (π b) 1 by
          simp [πAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single],
        htoT₁_single, one_smul, ← hE₁_sec b]
    | add x₁ x₂ ih1 ih2 => rw [map_add, map_add, mul_add, map_add, ih1, ih2]
    | smul r x ih => rw [map_smul, map_smul, mul_smul_comm, map_smul, ih]
  have hπ_surj : Function.Surjective πAlg := by
    intro z
    induction z using MonoidAlgebra.induction_on with
    | of c =>
      exact ⟨MonoidAlgebra.single (sec c) 1, by
        simp [πAlg, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, hsec]⟩
    | add a b iha ihb =>
      rcases iha with ⟨a', rfl⟩; rcases ihb with ⟨b', rfl⟩; exact ⟨a' + b', map_add _ _ _⟩
    | smul r a iha =>
      rcases iha with ⟨a', rfl⟩; exact ⟨r • a', map_smul _ _ _⟩
  have htoT₁_mul : ∀ x y : MonoidAlgebra k C, toT₁ (x * y) = toT₁ x * toT₁ y := by
    intro x y
    obtain ⟨x', rfl⟩ := hπ_surj x
    obtain ⟨y', rfl⟩ := hπ_surj y
    rw [← map_mul, htoT₁_π, htoT₁_π, htoT₁_π, ← map_mul]
    congr 1
    rw [mul_assoc, ← mul_assoc x' E₁ y', ← hE₁_cent x', mul_assoc, ← mul_assoc E₁ E₁, hE₁_idem]
  have htoT₁_one : toT₁ 1 = u.toAlgHom E₁ := by
    have := htoT₁_π 1; rw [map_one, mul_one] at this; exact this
  have htoT₁_right_E₁ : ∀ x : MonoidAlgebra k C, toT₁ x * u.toAlgHom E₁ = toT₁ x := by
    intro x; rw [← htoT₁_one, ← htoT₁_mul, mul_one]
  have htoT₁_left_E₁ : ∀ x : MonoidAlgebra k C, u.toAlgHom E₁ * toT₁ x = toT₁ x := by
    intro x; rw [← htoT₁_one, ← htoT₁_mul, one_mul]
  have huE₁_eq : u.toAlgHom E₁ = v.toAlgHom (1, 0) := by
    have h := congrArg (fun f => f.toAlgHom e₁) hcompat
    change u.toAlgHom (ιAlg e₁) = v.toAlgHom (j_Dr.toAlgHom e₁) at h
    rw [hι_e₁] at h
    rw [h]; congr 1
    apply Prod.ext
    · exact haug_e₁
    · apply SFAlg.ext
      change DirectSum.of (WordTensor k (CornerAlg cA) UnitGen) [] (cornerProj cA e₁) = 0
      have : cornerProj cA e₁ = 0 := CornerAlg.ext he₂_e₁
      rw [this, map_zero]
  have huE₂_eq : u.toAlgHom cB.e = v.toAlgHom (0, 1) := by
    have h := congrArg (fun f => f.toAlgHom cA.e) hcompat
    change u.toAlgHom (ιAlg cA.e) = v.toAlgHom (j_Dr.toAlgHom cA.e) at h
    rw [hι_e₂] at h
    rw [h]; congr 1
    apply Prod.ext
    · exact haug_e₂
    · apply SFAlg.ext
      change DirectSum.of (WordTensor k (CornerAlg cA) UnitGen) [] (cornerProj cA cA.e) =
        DirectSum.of (WordTensor k (CornerAlg cA) UnitGen) [] 1
      congr 1; exact CornerAlg.ext cA.idem
  let hT : T.carrier := v.toAlgHom (0, genSemiFree UnitGen.mk)
  have hhT_grade : hT ∈ T.grade 1 :=
    v.map_grade ⟨Submodule.zero_mem _, genSemiFree_mem_grade UnitGen.mk⟩
  have hhT_d : T.d hT = u.toAlgHom cB.e := by
    dsimp only [hT]
    rw [← v.map_d, huE₂_eq]
    congr 1
    exact Prod.ext (rfl : (0 : k) = 0)
      ((sfD_genSemiFree (fun _ : UnitGen => (1 : CornerAlg cA)) UnitGen.mk).trans (map_one _))
  have hhT_left : u.toAlgHom cB.e * hT = hT := by
    dsimp only [hT]; rw [huE₂_eq, ← map_mul]
    congr 1; exact Prod.ext (zero_mul 0) (one_mul _)
  have hhT_right : hT * u.toAlgHom cB.e = hT := by
    dsimp only [hT]; rw [huE₂_eq, ← map_mul]
    congr 1; exact Prod.ext (zero_mul 0) (mul_one _)
  let h : DGAHom Q_Dr T :=
    { toAlgHom :=
        { toFun := fun p => toT₁ p.1 + evalCornerSF cB u.toAlgHom hT p.2.val
          map_one' := by
            change toT₁ 1 + evalCornerSF cB u.toAlgHom hT (DirectSum.of _ [] 1) = 1
            rw [htoT₁_one, evalCornerSF_of_nil, ← map_add]
            change u.toAlgHom (E₁ + cB.e) = 1
            rw [hE_split, map_one]
          map_mul' := fun p q => by
            change toT₁ (p.1 * q.1) + evalCornerSF cB u.toAlgHom hT (sfMul p.2.val q.2.val) =
              (toT₁ p.1 + evalCornerSF cB u.toAlgHom hT p.2.val) *
              (toT₁ q.1 + evalCornerSF cB u.toAlgHom hT q.2.val)
            rw [htoT₁_mul, evalCornerSF_sfMul, mul_add, add_mul, add_mul]
            have hc1 : toT₁ p.1 * evalCornerSF cB u.toAlgHom hT q.2.val = 0 := by
              rw [← htoT₁_right_E₁ p.1, ← evalCornerSF_left_e cB u.toAlgHom hT q.2.val,
                mul_assoc, ← mul_assoc (u.toAlgHom E₁), ← map_mul u.toAlgHom, hE₁_E₂, map_zero,
                zero_mul, mul_zero]
            have hc2 : evalCornerSF cB u.toAlgHom hT p.2.val * toT₁ q.1 = 0 := by
              rw [← evalCornerSF_right_e cB u.toAlgHom hT p.2.val,
                ← htoT₁_left_E₁ q.1, mul_assoc, ← mul_assoc (u.toAlgHom cB.e),
                ← map_mul u.toAlgHom, hE₂_E₁, map_zero, zero_mul, mul_zero]
            rw [hc1, hc2, add_zero, zero_add]
          map_zero' := by
            change toT₁ 0 + evalCornerSF cB u.toAlgHom hT 0 = 0
            simp
          map_add' := fun p q => by
            change toT₁ (p.1 + q.1) + evalCornerSF cB u.toAlgHom hT (p.2.val + q.2.val) = _
            rw [map_add, map_add]; abel
          commutes' := fun r => by
            change toT₁ (algebraMap k _ r) +
                evalCornerSF cB u.toAlgHom hT (DirectSum.of _ [] (algebraMap k _ r)) =
              algebraMap k T.carrier r
            rw [Algebra.algebraMap_eq_smul_one, map_smul, htoT₁_one, evalCornerSF_of_nil]
            change r • u.toAlgHom E₁ + u.toAlgHom (r • cB.e) = _
            rw [map_smul u.toAlgHom r cB.e, ← smul_add, ← map_add, hE_split, map_one,
              Algebra.algebraMap_eq_smul_one] }
      map_grade := fun {n p} hp => by
        refine Submodule.add_mem _ ?_ (evalCornerSF_grade cB u.toAlgHom
          (fun x => u.map_grade (mem_deg0Grade_zero x)) hT hhT_grade hp.2)
        by_cases hn : n = 0
        · subst hn
          obtain ⟨x, hx⟩ := hπ_surj p.1
          rw [← hx, htoT₁_π]
          exact u.map_grade (mem_deg0Grade_zero _)
        · have hp1 : p.1 = 0 := mem_deg0Grade_ne_zero hn hp.1
          rw [hp1, map_zero]; exact Submodule.zero_mem _
      map_d := fun p => by
        change toT₁ 0 + evalCornerSF cB u.toAlgHom hT (sfD _ p.2.val) =
          T.d (toT₁ p.1 + evalCornerSF cB u.toAlgHom hT p.2.val)
        obtain ⟨x, hx⟩ := hπ_surj p.1
        rw [map_zero, zero_add, map_add, ← hx, htoT₁_π,
          show T.d (u.toAlgHom (E₁ * x)) = 0 by simpa [algDGA] using (u.map_d (E₁ * x)).symm,
          zero_add]
        exact evalCornerSF_d cB u.toAlgHom
          (fun z => u.map_grade (mem_deg0Grade_zero z))
          (fun z => by simpa [algDGA] using (u.map_d z).symm) hT hhT_grade hhT_d p.2.val }
  have hhB : DGAHom.comp h iB_Dr = u := by
    apply DGAHom.ext; refine AlgHom.ext fun x => ?_
    change toT₁ (πAlg x) + evalCornerSF cB u.toAlgHom hT (DirectSum.of _ [] (cornerProj cB x)) =
      u.toAlgHom x
    rw [htoT₁_π, evalCornerSF_of_nil, ← map_add]
    congr 1
    change E₁ * x + cB.e * x = x
    rw [← add_mul, hE_split, one_mul]
  have hhW_corner : ∀ a : CornerAlg cA,
      u.toAlgHom (ιAlg a.val) = v.toAlgHom (0, (inclSemiFree _).toAlgHom a) := by
    intro a
    have hc := congrArg (fun f => f.toAlgHom a.val) hcompat
    change u.toAlgHom (ιAlg a.val) = v.toAlgHom (j_Dr.toAlgHom a.val) at hc
    rw [hc]; congr 1
    apply Prod.ext
    · change groupAug k A a.val = 0
      rw [← a.prop, map_mul, haug_e₂, zero_mul]
    · apply SFAlg.ext
      change DirectSum.of (WordTensor k (CornerAlg cA) UnitGen) [] (cornerProj cA a.val) =
        DirectSum.of (WordTensor k (CornerAlg cA) UnitGen) [] a
      congr 1; exact CornerAlg.ext a.prop
  have hhW : DGAHom.comp h iW_Dr = v := by
    apply DGAHom.ext; refine AlgHom.ext fun p => ?_
    have hp_split : p = (p.1, 0) + (0, p.2) := Prod.ext (add_zero p.1).symm (zero_add p.2).symm
    rw [hp_split, map_add, map_add]
    congr 1
    · change toT₁ (algebraMap k (MonoidAlgebra k C) p.1) +
          evalCornerSF cB u.toAlgHom hT (mapCornerSF.toAlgHom 0).val = v.toAlgHom (p.1, 0)
      rw [map_zero, show (0 : SFAlg k (CornerAlg cB) UnitGen).val = 0 from rfl, map_zero, add_zero,
        Algebra.algebraMap_eq_smul_one, map_smul, htoT₁_one, huE₁_eq, ← map_smul]
      congr 1; exact Prod.ext (by show p.1 • (1 : k) = p.1; simp) (smul_zero p.1)
    · change toT₁ (algebraMap k (MonoidAlgebra k C) 0) +
          evalCornerSF cB u.toAlgHom hT (mapCornerSF.toAlgHom p.2).val =
        v.toAlgHom (0, p.2)
      rw [map_zero, map_zero, zero_add]
      rcases p.2 with ⟨x⟩
      induction x using DirectSum.induction_on with
      | zero =>
        change evalCornerSF cB u.toAlgHom hT (mapCornerSF.toAlgHom 0).val = v.toAlgHom 0
        rw [map_zero, show (0 : SFAlg k (CornerAlg cB) UnitGen).val = 0 from rfl, map_zero,
          map_zero]
      | of w t =>
        induction w with
        | nil =>
          have hmc : mapCornerSF.toAlgHom ⟨DirectSum.of _ [] t⟩ = ⟨DirectSum.of _ [] (ιCorner t)⟩ :=
            hmc_incl t
          rw [hmc, evalCornerSF_of_nil]
          exact hhW_corner t
        | cons _ w ih =>
          induction t using TensorProduct.induction_on with
          | zero =>
            rw [map_zero]
            change evalCornerSF cB u.toAlgHom hT (mapCornerSF.toAlgHom 0).val = v.toAlgHom 0
            rw [map_zero, show (0 : SFAlg k (CornerAlg cB) UnitGen).val = 0 from rfl, map_zero,
              map_zero]
          | tmul a r =>
            rw [← sfCons_of, sfCons_eq_mul_gen (fun _ : UnitGen => (1 : CornerAlg cA))
              UnitGen.mk a (DirectSum.of _ w r), map_mul, map_mul, hmc_incl a, hmc_gen]
            change evalCornerSF cB u.toAlgHom hT
                (sfMul (sfMul (DirectSum.of _ [] (ιCorner a))
                  (DirectSum.of _ [UnitGen.mk] ((1 : CornerAlg cB) ⊗ₜ[k] 1)))
                  (mapCornerSF.toAlgHom ⟨DirectSum.of _ w r⟩).val) =
              v.toAlgHom (0, (inclSemiFree _).toAlgHom a * genSemiFree UnitGen.mk *
                ⟨DirectSum.of _ w r⟩)
            have hprod_r :
                ((0 : k), (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cA))).toAlgHom a *
                    genSemiFree UnitGen.mk * ⟨DirectSum.of _ w r⟩) =
                  ((0 : k), (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cA))).toAlgHom a) *
                    ((0 : k), genSemiFree UnitGen.mk) *
                    ((0 : k), ⟨DirectSum.of _ w r⟩) :=
              Prod.ext (by change (0 : k) = 0 * 0 * 0; simp) rfl
            have hmid : evalCornerSF cB u.toAlgHom hT
                (DirectSum.of (WordTensor k (CornerAlg cB) UnitGen) [UnitGen.mk]
                  ((1 : CornerAlg cB) ⊗ₜ[k] 1)) = hT := by
              rw [← sfCons_of, evalCornerSF_sfCons, evalCornerSF_of_nil]
              change u.toAlgHom cB.e * hT * u.toAlgHom cB.e = hT
              rw [hhT_left, hhT_right]
            rw [evalCornerSF_sfMul, evalCornerSF_sfMul, evalCornerSF_of_nil, ih r,
              hprod_r, map_mul, map_mul, show (ιCorner a).val = ιAlg a.val from rfl,
              hhW_corner a, hmid]
          | add x₁ x₂ ih1 ih2 =>
            let s₁ : SFAlg k (CornerAlg cA) UnitGen := ⟨DirectSum.of _ (UnitGen.mk :: w) x₁⟩
            let s₂ : SFAlg k (CornerAlg cA) UnitGen := ⟨DirectSum.of _ (UnitGen.mk :: w) x₂⟩
            have h1 : (⟨DirectSum.of _ (UnitGen.mk :: w) (x₁ + x₂)⟩ :
                SFAlg k (CornerAlg cA) UnitGen) = s₁ + s₂ :=
              SFAlg.ext (map_add _ _ _)
            rw [h1, map_add, show ((0 : k), s₁ + s₂) = (0, s₁) + (0, s₂) from
                Prod.ext (add_zero 0).symm rfl, map_add]
            change evalCornerSF cB u.toAlgHom hT
                ((mapCornerSF.toAlgHom s₁).val + (mapCornerSF.toAlgHom s₂).val) = _
            rw [map_add, ih1, ih2]
      | add x₁ x₂ ih1 ih2 =>
        let s₁ : SFAlg k (CornerAlg cA) UnitGen := ⟨x₁⟩
        let s₂ : SFAlg k (CornerAlg cA) UnitGen := ⟨x₂⟩
        have h1 : (⟨x₁ + x₂⟩ : SFAlg k (CornerAlg cA) UnitGen) = s₁ + s₂ := rfl
        rw [h1, map_add, show ((0 : k), s₁ + s₂) = (0, s₁) + (0, s₂) from
            Prod.ext (add_zero 0).symm rfl, map_add]
        change evalCornerSF cB u.toAlgHom hT
            ((mapCornerSF.toAlgHom s₁).val + (mapCornerSF.toAlgHom s₂).val) = _
        rw [map_add, ih1, ih2]
  refine ⟨h, ⟨hhB, hhW⟩, fun h' ⟨hh'B, hh'W⟩ => ?_⟩
  have hB_eq : ∀ x : MonoidAlgebra k B,
      h'.toAlgHom (iB_Dr.toAlgHom x) = h.toAlgHom (iB_Dr.toAlgHom x) := fun x =>
    (congrArg (fun f => f.toAlgHom x) hh'B).trans (congrArg (fun f => f.toAlgHom x) hhB).symm
  have hW_eq : ∀ p : R_Dr.carrier,
      h'.toAlgHom (iW_Dr.toAlgHom p) = h.toAlgHom (iW_Dr.toAlgHom p) := fun p =>
    (congrArg (fun f => f.toAlgHom p) hh'W).trans (congrArg (fun f => f.toAlgHom p) hhW).symm
  have hprod_corner : ∀ a : CornerAlg cB,
      ((0, (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).toAlgHom a) : Q_Dr.carrier) =
        iB_Dr.toAlgHom a.val * iW_Dr.toAlgHom (0, 1) := by
    intro a
    apply Prod.ext
      (by change (0 : MonoidAlgebra k C) = πAlg a.val * algebraMap k _ 0; rw [map_zero, mul_zero])
    change (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).toAlgHom a =
      (inclSemiFree (fun _ : UnitGen => (1 : CornerAlg cB))).toAlgHom (cornerProj cB a.val) *
        mapCornerSF.toAlgHom 1
    rw [map_one, mul_one]
    congr 1; exact (CornerAlg.ext a.prop).symm
  have hh'_eq_corner : ∀ a : CornerAlg cB,
      h'.toAlgHom (0, (inclSemiFree _).toAlgHom a) =
        h.toAlgHom (0, (inclSemiFree _).toAlgHom a) := by
    intro a
    rw [hprod_corner a, map_mul, map_mul, hB_eq a.val, hW_eq (0, 1)]
  apply DGAHom.ext; refine AlgHom.ext fun p => ?_
  have hp_split : p = (p.1, 0) + (0, p.2) := Prod.ext (add_zero p.1).symm (zero_add p.2).symm
  rw [hp_split, map_add, map_add]
  congr 1
  · obtain ⟨x, hx⟩ := hπ_surj p.1
    rw [← hx]
    have hprod : ((πAlg x, 0) : Q_Dr.carrier) = iB_Dr.toAlgHom x * iW_Dr.toAlgHom (1, 0) :=
      Prod.ext (by change πAlg x = πAlg x * algebraMap k _ 1; rw [map_one, mul_one])
        (by change (0 : SFAlg _ _ _) = _ * mapCornerSF.toAlgHom 0; rw [map_zero, mul_zero])
    rw [hprod, map_mul, map_mul, hB_eq x, hW_eq (1, 0)]
  · rcases p.2 with ⟨x⟩
    induction x using DirectSum.induction_on with
    | zero => exact (map_zero h'.toAlgHom).trans (map_zero h.toAlgHom).symm
    | of w t =>
      induction w with
      | nil => exact hh'_eq_corner t
      | cons _ w ih =>
        induction t using TensorProduct.induction_on with
        | zero =>
          simp only [map_zero]
          exact (map_zero h'.toAlgHom).trans (map_zero h.toAlgHom).symm
        | tmul a r =>
          have hfac : ((0 : MonoidAlgebra k C),
              (⟨sfCons UnitGen.mk a (DirectSum.of _ w r)⟩ : SFAlg _ _ _)) =
              (0, (inclSemiFree _).toAlgHom a) * iW_Dr.toAlgHom (0, genSemiFree UnitGen.mk) *
                (0, ⟨DirectSum.of _ w r⟩) := by
            rw [sfCons_eq_mul_gen (fun _ : UnitGen => (1 : CornerAlg cB)) UnitGen.mk a]
            apply Prod.ext
              (by
                change (0 : MonoidAlgebra k C) = 0 * algebraMap k _ 0 * 0
                simp only [map_zero, mul_zero])
            change _ =
              (inclSemiFree _).toAlgHom a * mapCornerSF.toAlgHom (genSemiFree UnitGen.mk) * _
            rw [hmc_gen]
          rw [← sfCons_of, hfac, map_mul, map_mul, map_mul, map_mul, hh'_eq_corner a, ih r,
            hW_eq (0, genSemiFree UnitGen.mk)]
        | add x₁ x₂ ih1 ih2 =>
          have h1 : ((0 : MonoidAlgebra k C),
              (⟨DirectSum.of _ (UnitGen.mk :: w) (x₁ + x₂)⟩ : SFAlg _ _ _)) =
              (0, ⟨DirectSum.of _ (UnitGen.mk :: w) x₁⟩) +
                (0, ⟨DirectSum.of _ (UnitGen.mk :: w) x₂⟩) :=
            Prod.ext (add_zero 0).symm (SFAlg.ext (map_add _ _ _))
          rw [h1, map_add, map_add, ih1, ih2]
    | add x₁ x₂ ih1 ih2 =>
      have h1 : ((0 : MonoidAlgebra k C), (⟨x₁ + x₂⟩ : SFAlg _ _ _)) =
          (0, ⟨x₁⟩) + (0, ⟨x₂⟩) := Prod.ext (add_zero 0).symm rfl
      rw [h1, map_add, map_add, ih1, ih2]

/-- Clause 3 of `main`: Maschke / Drinfeld case for finite kernel `A` with `(|A| : k) ≠ 0`. -/
theorem finite_maschke_homotopy_quotient {k : Type} [Field k] {A B C : Type}
    [Group A] [Fintype A] [Group B] [Group C]
    (ι : A →* B) (π : B →* C) (hses : IsShortExact ι π) (hcard : (Fintype.card A : k) ≠ 0) :
    (∃ Q : DGA k, IsHomotopyQuotient k ι Q) ∧
    (∀ Q : DGA k, IsHomotopyQuotient k ι Q → QuasiEquiv Q (groupDGA k C)) := by
  let ιAlg : MonoidAlgebra k A →ₐ[k] MonoidAlgebra k B := MonoidAlgebra.mapDomainAlgHom k k ι
  let e₁ : MonoidAlgebra k A := (Fintype.card A : k)⁻¹ • ∑ a : A, MonoidAlgebra.single a 1
  let e₂ : MonoidAlgebra k A := 1 - e₁
  have ha_mul_e₁ : ∀ a : A, MonoidAlgebra.single a 1 * e₁ = e₁ := by
    intro a; dsimp only [e₁]; rw [mul_smul_comm, Finset.mul_sum]; congr 1
    have hsum : ∑ x : A, MonoidAlgebra.single a (1 : k) * MonoidAlgebra.single x 1 =
        ∑ x : A, MonoidAlgebra.single (a * x) (1 : k) :=
      Finset.sum_congr rfl fun x _ => by rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hsum]; exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  have he₁_mul_a : ∀ a : A, e₁ * MonoidAlgebra.single a 1 = e₁ := by
    intro a; dsimp only [e₁]; rw [smul_mul_assoc, Finset.sum_mul]; congr 1
    have hsum : ∑ x : A, MonoidAlgebra.single x (1 : k) * MonoidAlgebra.single a 1 =
        ∑ x : A, MonoidAlgebra.single (x * a) (1 : k) :=
      Finset.sum_congr rfl fun x _ => by rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hsum]; exact Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun _ => rfl)
  have hu_mul_e₁ : ∀ u : MonoidAlgebra k A, u * e₁ = groupAug k A u • e₁ := by
    intro u
    induction u using MonoidAlgebra.induction_on with
    | of a => rw [MonoidAlgebra.of_apply, ha_mul_e₁, groupAug_single, one_smul]
    | add x y ihx ihy => rw [add_mul, map_add, add_smul, ihx, ihy]
    | smul r x ihx => rw [smul_mul_assoc, map_smul, smul_assoc, ihx]
  have he₁_mul_u : ∀ u : MonoidAlgebra k A, e₁ * u = groupAug k A u • e₁ := by
    intro u
    induction u using MonoidAlgebra.induction_on with
    | of a => rw [MonoidAlgebra.of_apply, he₁_mul_a, groupAug_single, one_smul]
    | add x y ihx ihy => rw [mul_add, map_add, add_smul, ihx, ihy]
    | smul r x ihx => rw [mul_smul_comm, map_smul, smul_assoc, ihx]
  have haug_e₁ : groupAug k A e₁ = 1 := by
    dsimp only [e₁]; rw [map_smul, map_sum]
    simp only [groupAug_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      smul_eq_mul, inv_mul_cancel₀ hcard]
  have haug_e₂ : groupAug k A e₂ = 0 := by
    dsimp only [e₂]; rw [map_sub, map_one, haug_e₁, sub_self]
  have he₁_idem : e₁ * e₁ = e₁ := by rw [hu_mul_e₁, haug_e₁, one_smul]
  have he₂_idem : e₂ * e₂ = e₂ := by
    dsimp only [e₂]; rw [sub_mul, one_mul, mul_sub, mul_one, he₁_idem]; abel
  have he₁_cent : ∀ u : MonoidAlgebra k A, e₁ * u = u * e₁ := fun u => by
    rw [he₁_mul_u, hu_mul_e₁]
  have he₂_cent : ∀ u : MonoidAlgebra k A, e₂ * u = u * e₂ := fun u => by
    dsimp only [e₂]; rw [sub_mul, mul_sub, one_mul, mul_one, he₁_cent]
  have he₁_e₂ : e₁ * e₂ = 0 := by
    dsimp only [e₂]; rw [mul_sub, mul_one, he₁_idem, sub_self]
  have he₂_e₁ : e₂ * e₁ = 0 := by rw [← he₁_cent, he₁_e₂]
  have he_split : e₁ + e₂ = 1 := by dsimp only [e₂]; abel
  let E₁ : MonoidAlgebra k B := ιAlg e₁
  let E₂ : MonoidAlgebra k B := ιAlg e₂
  have hE₁_eq : E₁ = (Fintype.card A : k)⁻¹ • ∑ a : A, MonoidAlgebra.single (ι a) 1 := by
    dsimp only [E₁, e₁, ιAlg]; rw [map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  have hE₂_eq : E₂ = 1 - E₁ := by dsimp only [E₂, e₂]; rw [map_sub, map_one]
  have hE_split : E₁ + E₂ = 1 := by rw [hE₂_eq]; abel
  have hE₁_idem : E₁ * E₁ = E₁ := by dsimp only [E₁]; rw [← map_mul, he₁_idem]
  have hE₂_idem : E₂ * E₂ = E₂ := by dsimp only [E₂]; rw [← map_mul, he₂_idem]
  have hE₁_E₂ : E₁ * E₂ = 0 := by dsimp only [E₁, E₂]; rw [← map_mul, he₁_e₂, map_zero]
  have hE₂_E₁ : E₂ * E₁ = 0 := by dsimp only [E₁, E₂]; rw [← map_mul, he₂_e₁, map_zero]
  have hE₁_mul_ι : ∀ a : A, E₁ * MonoidAlgebra.single (ι a) 1 = E₁ := by
    intro a
    have : ιAlg (e₁ * MonoidAlgebra.single a 1) = ιAlg e₁ := congrArg ιAlg (he₁_mul_a a)
    simpa [E₁, ιAlg, map_mul, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single] using this
  have hE₁_cent_b : ∀ b : B, E₁ * MonoidAlgebra.single b 1 = MonoidAlgebra.single b 1 * E₁ := by
    intro b
    have hconj : ∀ a : A, ∃ a' : A, b * ι a * b⁻¹ = ι a' := by
      intro a
      have hmem : b * ι a * b⁻¹ ∈ MonoidHom.ker π := by
        have ha : π (ι a) = 1 := MonoidHom.mem_ker.mp (by rw [hses.2.2]; exact ⟨a, rfl⟩)
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, ha, mul_one, mul_inv_cancel]
      rw [hses.2.2] at hmem
      rcases hmem with ⟨a', ha'⟩; exact ⟨a', ha'.symm⟩
    choose conjFn hconjFn using hconj
    have hconj_inj : Function.Injective conjFn := by
      intro a₁ a₂ h
      have h1 : b * ι a₁ * b⁻¹ = b * ι a₂ * b⁻¹ := by rw [hconjFn a₁, hconjFn a₂, h]
      exact hses.1 (mul_left_cancel (mul_right_cancel h1))
    have hconj_bij : Function.Bijective conjFn := Finite.injective_iff_bijective.mp hconj_inj
    rw [hE₁_eq, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]; congr 1
    have h1 : ∑ a : A, MonoidAlgebra.single (ι a) (1 : k) * MonoidAlgebra.single b 1 =
        ∑ a : A, MonoidAlgebra.single (ι (conjFn a)) (1 : k) * MonoidAlgebra.single b 1 :=
      (Fintype.sum_equiv (Equiv.ofBijective conjFn hconj_bij) _ _ (fun _ => rfl)).symm
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
      ← hconjFn a, inv_mul_cancel_right]
  have hE₁_cent : ∀ u : MonoidAlgebra k B, E₁ * u = u * E₁ := by
    intro u
    induction u using MonoidAlgebra.induction_on with
    | of b => rw [MonoidAlgebra.of_apply]; exact hE₁_cent_b b
    | add x y ihx ihy => rw [mul_add, add_mul, ihx, ihy]
    | smul r x ihx => rw [mul_smul_comm, smul_mul_assoc, ihx]
  have hE₂_cent : ∀ u : MonoidAlgebra k B, E₂ * u = u * E₂ := fun u => by
    rw [hE₂_eq, sub_mul, mul_sub, one_mul, mul_one, hE₁_cent]
  let cA : CentralIdem k (MonoidAlgebra k A) := ⟨e₂, he₂_idem, he₂_cent⟩
  let cB : CentralIdem k (MonoidAlgebra k B) := ⟨E₂, hE₂_idem, hE₂_cent⟩
  let Q_Dr : DGA k := ProdDGA (groupDGA k C) (ContractDGA k (CornerAlg cB))
  have hj_Dr_cof : IsCofibration (drinfeldIncl (groupAug k A) cA) :=
    isCofibration_drinfeldIncl (groupAug k A) e₁ cA he_split he₁_idem he₁_e₂ he₂_e₁
      haug_e₁ haug_e₂ he₁_mul_u
  have hq_Dr_qi : IsQuasiIso (prodFstDGAHom (baseDGA k) (ContractDGA k (CornerAlg cA))) :=
    isQuasiIso_prodFst_contractDGA (baseDGA k)
  have hqj_Dr : DGAHom.comp (prodFstDGAHom (baseDGA k) (ContractDGA k (CornerAlg cA)))
      (drinfeldIncl (groupAug k A) cA) = augDGA k A := by
    apply DGAHom.ext; exact AlgHom.ext fun _ => rfl
  have hpo_Dr : IsPushout (groupDGAHom k ι) (drinfeldIncl (groupAug k A) cA)
      (drinfeldPushoutB π cB) (drinfeldPushoutW ι cA cB rfl) :=
    isPushout_drinfeld ι π hses e₁ cA E₁ cB rfl rfl haug_e₁ haug_e₂ he₂_e₁
      hE_split hE₁_idem hE₁_cent hE₁_E₂ hE₂_E₁ hE₁_mul_ι
  have hQ_Dr_hq : IsHomotopyQuotient k ι Q_Dr :=
    ⟨ProdDGA (baseDGA k) (ContractDGA k (CornerAlg cA)), drinfeldIncl (groupAug k A) cA,
      prodFstDGAHom (baseDGA k) (ContractDGA k (CornerAlg cA)),
      drinfeldPushoutB π cB, drinfeldPushoutW ι cA cB rfl,
      hj_Dr_cof, hq_Dr_qi, hqj_Dr, hpo_Dr⟩
  have hQ_Dr_qi : IsQuasiIso (prodFstDGAHom (groupDGA k C) (ContractDGA k (CornerAlg cB))) :=
    isQuasiIso_prodFst_contractDGA (groupDGA k C)
  refine ⟨⟨Q_Dr, hQ_Dr_hq⟩, fun Q hQ => ?_⟩
  obtain ⟨f, hf⟩ := homotopyQuotient_unique ι hQ hQ_Dr_hq
  exact quasiEquiv_trans (quasiEquiv_of_isQuasiIso f hf) (quasiEquiv_of_isQuasiIso _ hQ_Dr_qi)

end MaschkeCase

end OMA.S_mo_331236

theorem OMA.solution : type_of% @OMA.S_mo_331236.main :=
  ⟨OMA.S_mo_331236.homotopyQuotient_unique,
   OMA.S_mo_331236.free_kernel_dichotomy,
   OMA.S_mo_331236.finite_maschke_homotopy_quotient⟩
