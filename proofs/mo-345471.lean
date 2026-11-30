import OMAStatements.S_mo_345471
import Mathlib

namespace OMA.P_mo_345471

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory OMA.S_mo_345471

private abbrev k : Type := ZMod 2

private abbrev Vec : Type 1 := FGModuleCat.{0} k

private abbrev FamCat (I : Type) : Type 1 := Discrete I ⥤ Vec

private abbrev zeroVec : Vec := FGModuleCat.of k PUnit

private abbrev oneVec : Vec := FGModuleCat.of k k

private lemma subsingleton_zeroVec : Subsingleton zeroVec :=
  inferInstanceAs (Subsingleton PUnit)

private def simpleObj (I : Type) [DecidableEq I] (i : I) : FamCat I :=
  Discrete.functor fun j => if j = i then oneVec else zeroVec

private abbrev IdxFam {I : Type} (X : FamCat I) : Type :=
  Σ i : I, Fin (Module.finrank k (X.obj ⟨i⟩))

private abbrev pairHom {X₁ X₂ Y₁ Y₂ : FamCat Bool} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (X₁, Y₁) ⟶ (X₂, Y₂) :=
  (f, g)

private def inclFam {I : Type} [DecidableEq I] (X : FamCat I) (q : IdxFam X) :
    simpleObj I q.1 ⟶ X :=
  Discrete.natTrans fun j =>
    if h : j.as = q.1 then
      (eqToIso (by dsimp [simpleObj]; rw [if_pos h])).hom ≫
        FGModuleCat.ofHom
          (LinearMap.toSpanSingleton k (X.obj j)
            (Module.finBasis k (X.obj j)
              (cast (congrArg (fun x : Discrete I => Fin (Module.finrank k (X.obj x)))
                (Discrete.ext h).symm) q.2)))
    else 0

private def projFam {I : Type} [DecidableEq I] (X : FamCat I) (q : IdxFam X) :
    X ⟶ simpleObj I q.1 :=
  Discrete.natTrans fun j =>
    if h : j.as = q.1 then
      FGModuleCat.ofHom
        ((Finsupp.lapply
          (cast (congrArg (fun x : Discrete I => Fin (Module.finrank k (X.obj x)))
            (Discrete.ext h).symm) q.2)).comp
          (Module.finBasis k (X.obj j)).repr.toLinearMap) ≫
        (eqToIso (by dsimp [simpleObj]; rw [if_pos h])).inv
    else 0

private lemma inclFam_comp_projFam_self {I : Type} [DecidableEq I]
    (X : FamCat I) (q : IdxFam X) :
    inclFam X q ≫ projFam X q = 𝟙 (simpleObj I q.1) := by
  apply NatTrans.ext
  funext ⟨j⟩
  rcases q with ⟨qi, qr⟩
  by_cases h : j = qi
  · subst h
    change (inclFam X ⟨j, qr⟩).app ⟨j⟩ ≫ (projFam X ⟨j, qr⟩).app ⟨j⟩ = 𝟙 _
    dsimp [inclFam, projFam]
    rw [dif_pos rfl, dif_pos rfl]
    have hmid :
        FGModuleCat.ofHom (LinearMap.toSpanSingleton k (X.obj ⟨j⟩)
            (Module.finBasis k (X.obj ⟨j⟩) qr)) ≫
          FGModuleCat.ofHom ((Finsupp.lapply qr).comp
            (Module.finBasis k (X.obj ⟨j⟩)).repr.toLinearMap) = 𝟙 oneVec := by
      apply FGModuleCat.hom_ext
      exact LinearMap.ext fun c => by
        change ((Module.finBasis k (X.obj ⟨j⟩)).repr (c • Module.finBasis k (X.obj ⟨j⟩) qr)) qr = c
        simp
    have hwrap := congrArg (fun u : oneVec ⟶ oneVec =>
      (eqToIso (by dsimp [simpleObj]; rw [if_pos rfl] : (simpleObj I j).obj ⟨j⟩ = oneVec)).hom ≫
        u ≫ (eqToIso (by dsimp [simpleObj]; rw [if_pos rfl] : (simpleObj I j).obj ⟨j⟩ = oneVec)).inv)
      hmid
    simpa [Category.assoc] using hwrap
  · apply FGModuleCat.hom_ext
    ext x
    have : Subsingleton ((simpleObj I qi).obj ⟨j⟩) := by
      dsimp [simpleObj]
      rw [if_neg h]
      exact subsingleton_zeroVec
    exact Subsingleton.elim _ _

private lemma inclFam_comp_projFam_ne {I : Type} [DecidableEq I]
    (X : FamCat I) {q q' : IdxFam X} (hne : q ≠ q') :
    inclFam X q ≫ projFam X q' = 0 := by
  apply NatTrans.ext
  funext ⟨j⟩
  rcases q with ⟨qi, qr⟩
  rcases q' with ⟨qi', qr'⟩
  by_cases h1 : j = qi
  · subst h1
    by_cases h2 : j = qi'
    · subst h2
      have hqr : qr ≠ qr' := fun h => hne (by subst h; rfl)
      change (inclFam X ⟨j, qr⟩).app ⟨j⟩ ≫ (projFam X ⟨j, qr'⟩).app ⟨j⟩ = 0
      dsimp [inclFam, projFam]
      rw [dif_pos rfl, dif_pos rfl]
      have hmid :
          FGModuleCat.ofHom (LinearMap.toSpanSingleton k (X.obj ⟨j⟩)
              (Module.finBasis k (X.obj ⟨j⟩) qr)) ≫
            FGModuleCat.ofHom ((Finsupp.lapply qr').comp
              (Module.finBasis k (X.obj ⟨j⟩)).repr.toLinearMap) = 0 := by
        apply FGModuleCat.hom_ext
        exact LinearMap.ext fun c => by
          change ((Module.finBasis k (X.obj ⟨j⟩)).repr (c • Module.finBasis k (X.obj ⟨j⟩) qr)) qr' = 0
          simp [hqr]
      have hwrap := congrArg (fun u : oneVec ⟶ oneVec =>
        (eqToIso (by dsimp [simpleObj]; rw [if_pos rfl] : (simpleObj I j).obj ⟨j⟩ = oneVec)).hom ≫
          u ≫ (eqToIso (by dsimp [simpleObj]; rw [if_pos rfl] : (simpleObj I j).obj ⟨j⟩ = oneVec)).inv)
        hmid
      simpa [Category.assoc] using hwrap
    · apply FGModuleCat.hom_ext
      ext x
      have : Subsingleton ((simpleObj I qi').obj ⟨j⟩) := by
        dsimp [simpleObj]
        rw [if_neg h2]
        exact subsingleton_zeroVec
      exact Subsingleton.elim _ _
  · apply FGModuleCat.hom_ext
    ext x
    have : Subsingleton ((simpleObj I qi).obj ⟨j⟩) := by
      dsimp [simpleObj]
      rw [if_neg h1]
      exact subsingleton_zeroVec
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, map_zero, map_zero]

private lemma sum_projFam_comp_inclFam {I : Type} [Fintype I] [DecidableEq I] (X : FamCat I) :
    ∑ q : IdxFam X, projFam X q ≫ inclFam X q = 𝟙 X := by
  apply NatTrans.ext
  funext ⟨j⟩
  rw [NatTrans.app_sum]
  apply FGModuleCat.hom_ext
  ext v
  have happ : ∀ (s : Finset (IdxFam X)),
      ((∑ q ∈ s, (projFam X q ≫ inclFam X q).app ⟨j⟩).hom.hom) v =
        ∑ q ∈ s, ((projFam X q ≫ inclFam X q).app ⟨j⟩).hom.hom v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change ((projFam X a ≫ inclFam X a).app ⟨j⟩).hom.hom v +
        ((∑ q ∈ s, (projFam X q ≫ inclFam X q).app ⟨j⟩).hom.hom) v = _
      rw [ih]
  change ((∑ q ∈ (Finset.univ : Finset (IdxFam X)),
    (projFam X q ≫ inclFam X q).app ⟨j⟩).hom.hom) v = v
  rw [happ, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · have hterm : ∀ r : Fin (Module.finrank k (X.obj ⟨j⟩)),
        ((projFam X ⟨j, r⟩ ≫ inclFam X ⟨j, r⟩).app ⟨j⟩).hom.hom v =
          ((Module.finBasis k (X.obj ⟨j⟩)).repr v r) • (Module.finBasis k (X.obj ⟨j⟩) r) := by
      intro r
      have hcomp : (projFam X ⟨j, r⟩ ≫ inclFam X ⟨j, r⟩).app ⟨j⟩ =
          FGModuleCat.ofHom ((Finsupp.lapply r).comp (Module.finBasis k (X.obj ⟨j⟩)).repr.toLinearMap) ≫
            FGModuleCat.ofHom (LinearMap.toSpanSingleton k (X.obj ⟨j⟩)
              (Module.finBasis k (X.obj ⟨j⟩) r)) := by
        change (projFam X ⟨j, r⟩).app ⟨j⟩ ≫ (inclFam X ⟨j, r⟩).app ⟨j⟩ = _
        dsimp [projFam, inclFam]
        rw [dif_pos rfl, dif_pos rfl]
        simp only [Category.assoc]
        rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
      rw [hcomp]
      rfl
    simp_rw [hterm]
    exact (Module.finBasis k (X.obj ⟨j⟩)).sum_repr v
  · intro i _ hij
    refine Finset.sum_eq_zero fun r _ => ?_
    have h0 : (projFam X ⟨i, r⟩).app ⟨j⟩ = 0 := by
      dsimp [projFam]
      exact dif_neg (Ne.symm hij)
    change ((projFam X ⟨i, r⟩).app ⟨j⟩ ≫ (inclFam X ⟨i, r⟩).app ⟨j⟩).hom.hom v = 0
    rw [h0, zero_comp]
    rfl
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma hom_simpleObj_eq_zero_of_ne {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j)
    (f : simpleObj I i ⟶ simpleObj I j) : f = 0 := by
  apply NatTrans.ext
  funext ⟨l⟩
  apply FGModuleCat.hom_ext
  ext x
  by_cases h1 : l = j
  · subst h1
    have h2 : l ≠ i := Ne.symm hij
    have : Subsingleton ((simpleObj I i).obj ⟨l⟩) := by
      dsimp [simpleObj]
      rw [if_neg h2]
      exact subsingleton_zeroVec
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, map_zero, map_zero]
  · have : Subsingleton ((simpleObj I j).obj ⟨l⟩) := by
      dsimp [simpleObj]
      rw [if_neg h1]
      exact subsingleton_zeroVec
    exact Subsingleton.elim _ _

private lemma zmod2_eq_zero_or_one (c : k) : c = 0 ∨ c = 1 := by
  revert c; decide

private lemma end_simpleObj_eq_zero_or_id {I : Type} [DecidableEq I] (i : I)
    (f : simpleObj I i ⟶ simpleObj I i) : f = 0 ∨ f = 𝟙 (simpleObj I i) := by
  have heq : (simpleObj I i).obj ⟨i⟩ = oneVec := by dsimp [simpleObj]; rw [if_pos rfl]
  let fii : oneVec ⟶ oneVec := (eqToIso heq).inv ≫ f.app ⟨i⟩ ≫ (eqToIso heq).hom
  let c : k := fii.hom.hom (1 : k)
  rcases zmod2_eq_zero_or_one c with hc0 | hc1
  · left
    apply NatTrans.ext
    funext ⟨j⟩
    by_cases h : j = i
    · subst h
      have hfx : f.app ⟨j⟩ = (eqToIso heq).hom ≫ fii ≫ (eqToIso heq).inv := by
        simp [fii]
      have hfii : fii = 0 := by
        apply FGModuleCat.hom_ext
        exact LinearMap.ext fun y => by
          change fii.hom.hom y = 0
          have hy : y = y • (1 : k) := by simp
          rw [hy, map_smul]
          change y • c = 0
          rw [hc0, smul_zero]
      rw [hfx, hfii, zero_comp, comp_zero]
      rfl
    · apply FGModuleCat.hom_ext
      ext x
      have : Subsingleton ((simpleObj I i).obj ⟨j⟩) := by
        dsimp [simpleObj]
        rw [if_neg h]
        exact subsingleton_zeroVec
      exact Subsingleton.elim _ _
  · right
    apply NatTrans.ext
    funext ⟨j⟩
    by_cases h : j = i
    · subst h
      have hfx : f.app ⟨j⟩ = (eqToIso heq).hom ≫ fii ≫ (eqToIso heq).inv := by
        simp [fii]
      have hfii : fii = 𝟙 oneVec := by
        apply FGModuleCat.hom_ext
        exact LinearMap.ext fun y => by
          change fii.hom.hom y = y
          have hy : y = y • (1 : k) := by simp
          rw [hy, map_smul]
          change y • c = y • (1 : k)
          rw [hc1]
      rw [hfx, hfii, Category.id_comp, Iso.hom_inv_id]
      rfl
    · apply FGModuleCat.hom_ext
      ext x
      have : Subsingleton ((simpleObj I i).obj ⟨j⟩) := by
        dsimp [simpleObj]
        rw [if_neg h]
        exact subsingleton_zeroVec
      exact Subsingleton.elim _ _

private lemma id_add_id_fam {I : Type} (X : FamCat I) : 𝟙 X + 𝟙 X = 0 := by
  apply NatTrans.ext
  funext ⟨i⟩
  apply FGModuleCat.hom_ext
  ext x
  change x + x = 0
  have h2 : (2 : k) = 0 := by decide
  calc x + x = (1 : k) • x + (1 : k) • x := by simp
    _ = ((1 : k) + 1) • x := (add_smul 1 1 x).symm
    _ = (2 : k) • x := by norm_num
    _ = 0 := by rw [h2, zero_smul]

private lemma exists_split_cokernel_vec {V W : Vec} (f : V ⟶ W) :
    ∃ (C : Vec) (π : W ⟶ C) (s : C ⟶ W) (r : W ⟶ V),
      f ≫ π = 0 ∧ s ≫ π = 𝟙 C ∧ r ≫ f + π ≫ s = 𝟙 W := by
  let fl : V →ₗ[k] W := f.hom.hom
  let R : Submodule k W := LinearMap.range fl
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl R
  let C : Vec := FGModuleCat.of k (W ⧸ R)
  let πl : W →ₗ[k] (W ⧸ R) := Submodule.mkQ R
  let eQ : (W ⧸ R) ≃ₗ[k] Q := Submodule.quotientEquivOfIsCompl R Q hQ
  let sl : (W ⧸ R) →ₗ[k] W := Q.subtype.comp eQ.toLinearMap
  have hπs : πl.comp sl = LinearMap.id := LinearMap.ext fun q => by
    obtain ⟨⟨w, hw⟩, rfl⟩ := eQ.symm.surjective q
    change Submodule.mkQ R (Q.subtype (eQ (eQ.symm ⟨w, hw⟩))) = eQ.symm ⟨w, hw⟩
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hsurj : Function.Surjective fl.rangeRestrict :=
    fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩
  obtain ⟨tl, htl⟩ := LinearMap.exists_rightInverse_of_surjective fl.rangeRestrict
    (LinearMap.range_eq_top.mpr hsurj)
  have hmem : ∀ w : W, w - sl (πl w) ∈ R := by
    intro w
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    change πl (w - sl (πl w)) = 0
    rw [map_sub]
    have h1 := LinearMap.congr_fun hπs (πl w)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1, sub_self]
  let subl : W →ₗ[k] R :=
    { toFun := fun w => ⟨w - sl (πl w), hmem w⟩
      map_add' := fun x y => by ext; simp; abel
      map_smul' := fun c x => by ext; simp [smul_sub] }
  let rl : W →ₗ[k] V := tl.comp subl
  refine ⟨C, FGModuleCat.ofHom πl, FGModuleCat.ofHom sl, FGModuleCat.ofHom rl, ?_, ?_, ?_⟩
  · apply FGModuleCat.hom_ext
    ext v
    change Submodule.mkQ R (fl v) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v, rfl⟩
  · apply FGModuleCat.hom_ext
    exact hπs
  · apply FGModuleCat.hom_ext
    ext w
    change fl (tl (subl w)) + sl (πl w) = w
    have hft : fl (tl (subl w)) = (subl w : W) := by
      have h1 := LinearMap.congr_fun htl (subl w)
      exact congrArg Subtype.val h1
    rw [hft]
    change (w - sl (πl w)) + sl (πl w) = w
    exact sub_add_cancel w (sl (πl w))

private lemma exists_split_cokernel_fam {I : Type} {X Y : FamCat I} (f : X ⟶ Y) :
    ∃ (C : FamCat I) (π : Y ⟶ C) (s : C ⟶ Y) (r : Y ⟶ X),
      f ≫ π = 0 ∧ s ≫ π = 𝟙 C ∧ r ≫ f + π ≫ s = 𝟙 Y := by
  have hpt : ∀ i : I, ∃ (C : Vec) (π : Y.obj ⟨i⟩ ⟶ C) (s : C ⟶ Y.obj ⟨i⟩) (r : Y.obj ⟨i⟩ ⟶ X.obj ⟨i⟩),
      f.app ⟨i⟩ ≫ π = 0 ∧ s ≫ π = 𝟙 C ∧ r ≫ f.app ⟨i⟩ + π ≫ s = 𝟙 (Y.obj ⟨i⟩) :=
    fun i => exists_split_cokernel_vec (f.app ⟨i⟩)
  choose C π s r h1 h2 h3 using hpt
  refine ⟨Discrete.functor C, Discrete.natTrans (fun i => π i.as),
    Discrete.natTrans (fun i => s i.as), Discrete.natTrans (fun i => r i.as), ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext ⟨i⟩; exact h1 i
  · apply NatTrans.ext; funext ⟨i⟩; exact h2 i
  · apply NatTrans.ext; funext ⟨i⟩; exact h3 i

private def isColimitOfSplitCokernel {E : Type 1} [LargeCategory E] [Preadditive E]
    {X Y C : E} {f : X ⟶ Y} {π : Y ⟶ C} {s : C ⟶ Y} {r : Y ⟶ X}
    (hfπ : f ≫ π = 0) (hsπ : s ≫ π = 𝟙 C) (hsplit : r ≫ f + π ≫ s = 𝟙 Y) :
    IsColimit (CokernelCofork.ofπ π hfπ) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} g hg => s ≫ g)
    (fun {Z} g hg => by
      have h1 : π ≫ s = 𝟙 Y - r ≫ f := eq_sub_of_add_eq' hsplit
      rw [← Category.assoc, h1, Preadditive.sub_comp, Category.id_comp, Category.assoc, hg,
        comp_zero, sub_zero])
    (fun {Z} g hg m hm => by
      rw [← Category.id_comp m, ← hsπ, Category.assoc, hm])

private lemma preservesFiniteColimits_of_additive {I : Type} {E : Type 1}
    [LargeCategory E] [Abelian E]
    (G : FamCat I ⥤ E) [G.Additive] : PreservesFiniteColimits G := by
  have : ∀ {X Y : FamCat I} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) G := by
    intro X Y f
    obtain ⟨C, π, s, r, h1, h2, h3⟩ := exists_split_cokernel_fam f
    have hc : IsColimit (CokernelCofork.ofπ π h1) := isColimitOfSplitCokernel h1 h2 h3
    refine preservesColimit_of_preserves_colimit_cocone hc ?_
    refine
      { desc := fun t => G.map s ≫ t.ι.app WalkingParallelPair.one
        fac := fun t j => by
          have ht0 : t.ι.app WalkingParallelPair.zero = 0 := by
            have hw := t.w WalkingParallelPairHom.right
            simp at hw
            exact hw.symm
          have htf : G.map f ≫ t.ι.app WalkingParallelPair.one = 0 := by
            have hw := t.w WalkingParallelPairHom.left
            simp [ht0] at hw
            exact hw
          cases j
          · change G.map (f ≫ π) ≫ G.map s ≫ t.ι.app WalkingParallelPair.one =
              t.ι.app WalkingParallelPair.zero
            rw [ht0, h1, G.map_zero, zero_comp]
          · change G.map π ≫ G.map s ≫ t.ι.app WalkingParallelPair.one =
              t.ι.app WalkingParallelPair.one
            have hsplit : G.map π ≫ G.map s = 𝟙 (G.obj Y) - G.map r ≫ G.map f := by
              apply eq_sub_of_add_eq'
              rw [← G.map_comp, ← G.map_comp, ← G.map_add, h3, G.map_id]
            rw [← Category.assoc, hsplit, Preadditive.sub_comp, Category.id_comp,
              Category.assoc, htf, comp_zero, sub_zero]
        uniq := fun t m hm => by
          have h1m := hm WalkingParallelPair.one
          change G.map π ≫ m = t.ι.app WalkingParallelPair.one at h1m
          let m' : G.obj C ⟶ t.pt := m
          change m' = G.map s ≫ t.ι.app WalkingParallelPair.one
          rw [← Category.id_comp m', ← G.map_id, ← h2, G.map_comp, Category.assoc, h1m] }
  exact Functor.preservesFiniteColimits_of_preservesCokernels G

private def tensorFunctor : FamCat Bool × FamCat Bool ⥤ FamCat (Bool × Bool) where
  obj p := Discrete.functor fun ij => p.1.obj ⟨ij.1⟩ ⊗ p.2.obj ⟨ij.2⟩
  map {p q} fg := Discrete.natTrans fun ij => fg.1.app ⟨ij.as.1⟩ ⊗ₘ fg.2.app ⟨ij.as.2⟩
  map_id p := by
    apply NatTrans.ext
    funext ⟨ij⟩
    change 𝟙 (p.1.obj ⟨ij.1⟩) ⊗ₘ 𝟙 (p.2.obj ⟨ij.2⟩) = 𝟙 _
    simp
  map_comp fg₁ fg₂ := by
    apply NatTrans.ext
    funext ⟨ij⟩
    change (fg₁.1.app ⟨ij.1⟩ ≫ fg₂.1.app ⟨ij.1⟩) ⊗ₘ (fg₁.2.app ⟨ij.2⟩ ≫ fg₂.2.app ⟨ij.2⟩) =
      (fg₁.1.app ⟨ij.1⟩ ⊗ₘ fg₁.2.app ⟨ij.2⟩) ≫ (fg₂.1.app ⟨ij.1⟩ ⊗ₘ fg₂.2.app ⟨ij.2⟩)
    rw [tensorHom_comp_tensorHom]

private lemma tensorFunctor_biAdditiveRightExact : IsBiAdditiveRightExact tensorFunctor := by
  constructor
  · intro X
    have hadd : (fixLeft tensorFunctor X).Additive :=
      { map_add := fun {Y₁ Y₂} {g₁ g₂} => by
          apply NatTrans.ext
          funext ⟨ij⟩
          change 𝟙 (X.obj ⟨ij.1⟩) ⊗ₘ (g₁.app ⟨ij.2⟩ + g₂.app ⟨ij.2⟩) =
            (𝟙 (X.obj ⟨ij.1⟩) ⊗ₘ g₁.app ⟨ij.2⟩) + (𝟙 (X.obj ⟨ij.1⟩) ⊗ₘ g₂.app ⟨ij.2⟩)
          simp [MonoidalPreadditive.whiskerLeft_add] }
    exact ⟨hadd, preservesFiniteColimits_of_additive (fixLeft tensorFunctor X)⟩
  · intro Y
    have hadd : (fixRight tensorFunctor Y).Additive :=
      { map_add := fun {X₁ X₂} {f₁ f₂} => by
          apply NatTrans.ext
          funext ⟨ij⟩
          change (f₁.app ⟨ij.1⟩ + f₂.app ⟨ij.1⟩) ⊗ₘ 𝟙 (Y.obj ⟨ij.2⟩) =
            (f₁.app ⟨ij.1⟩ ⊗ₘ 𝟙 (Y.obj ⟨ij.2⟩)) + (f₂.app ⟨ij.1⟩ ⊗ₘ 𝟙 (Y.obj ⟨ij.2⟩))
          simp [MonoidalPreadditive.add_whiskerRight] }
    exact ⟨hadd, preservesFiniteColimits_of_additive (fixRight tensorFunctor Y)⟩

private lemma tensor_subsingleton_of_left {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Subsingleton M] :
    Subsingleton (TensorProduct k M N) :=
  subsingleton_of_forall_eq 0 fun t =>
    TensorProduct.induction_on t rfl
      (fun x y => by rw [Subsingleton.elim x 0, TensorProduct.zero_tmul])
      (fun _ _ ha hb => by rw [ha, hb, add_zero])

private lemma tensor_subsingleton_of_right {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Subsingleton N] :
    Subsingleton (TensorProduct k M N) :=
  subsingleton_of_forall_eq 0 fun t =>
    TensorProduct.induction_on t rfl
      (fun x y => by rw [Subsingleton.elim y 0, TensorProduct.tmul_zero])
      (fun _ _ ha hb => by rw [ha, hb, add_zero])

private def simpleTensorIso (p : Bool × Bool) :
    tensorFunctor.obj (simpleObj Bool p.1, simpleObj Bool p.2) ≅ simpleObj (Bool × Bool) p :=
  Discrete.natIso fun ⟨q⟩ => by
    dsimp [tensorFunctor, simpleObj]
    by_cases h : q = p
    · subst h
      simp only [↓reduceIte]
      exact (TensorProduct.lid k k).toFGModuleCatIso
    · rw [if_neg h]
      have hor : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
        by_contra hboth
        push Not at hboth
        exact h (Prod.ext hboth.1 hboth.2)
      have hsub : Subsingleton (((if q.1 = p.1 then oneVec else zeroVec) ⊗
          (if q.2 = p.2 then oneVec else zeroVec) : Vec)) := by
        rcases hor with h1 | h2
        · rw [if_neg h1]
          have : Subsingleton zeroVec := subsingleton_zeroVec
          exact tensor_subsingleton_of_left
        · rw [if_neg h2]
          have : Subsingleton zeroVec := subsingleton_zeroVec
          exact tensor_subsingleton_of_right
      exact (LinearEquiv.ofSubsingleton
        (((if q.1 = p.1 then oneVec else zeroVec) ⊗ (if q.2 = p.2 then oneVec else zeroVec) : Vec))
        PUnit).toFGModuleCatIso

private def scaleEnd {E : Type 1} [LargeCategory E] [Preadditive E]
    (X : E) (c : k) : X ⟶ X :=
  if c = 0 then 0 else 𝟙 X

private lemma scaleEnd_add {E : Type 1} [LargeCategory E] [Preadditive E]
    (X : E) (h2 : 𝟙 X + 𝟙 X = 0) (c₁ c₂ : k) :
    scaleEnd X (c₁ + c₂) = scaleEnd X c₁ + scaleEnd X c₂ := by
  have h11 : (1 : k) + 1 = 0 := by decide
  have h10 : (1 : k) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;>
  simp [scaleEnd, h11, h10, h2]

private lemma scaleEnd_mul {E : Type 1} [LargeCategory E] [Preadditive E]
    (X : E) (c₁ c₂ : k) :
    scaleEnd X (c₁ * c₂) = scaleEnd X c₁ ≫ scaleEnd X c₂ := by
  have h10 : (1 : k) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;>
  simp [scaleEnd, h10]

private def famMatrix {I : Type} [DecidableEq I] {Z W : FamCat I} (f : Z ⟶ W)
    (q : IdxFam Z) (q' : IdxFam W) : k :=
  if h : q.1 = q'.1 then
    ((Module.finBasis k (W.obj ⟨q'.1⟩)).repr
      ((f.app ⟨q'.1⟩).hom.hom (cast (by rw [h]) (Module.finBasis k (Z.obj ⟨q.1⟩) q.2)))) q'.2
  else 0

private lemma famMatrix_id {I : Type} [DecidableEq I] (Z : FamCat I)
    (q q' : IdxFam Z) :
    famMatrix (𝟙 Z) q q' = if q = q' then 1 else 0 := by
  dsimp [famMatrix]
  split_ifs with h1 h2 h2
  · rcases q with ⟨i, r⟩; rcases q' with ⟨i', r'⟩
    dsimp at h1 h2
    subst h1
    cases h2
    simp
  · rcases q with ⟨i, r⟩; rcases q' with ⟨i', r'⟩
    dsimp at h1
    subst h1
    have hr : r ≠ r' := fun h => h2 (by subst h; rfl)
    simp [hr]
  · exfalso; exact h1 (congrArg Sigma.fst h2)
  · rfl

private lemma famMatrix_add {I : Type} [DecidableEq I] {Z W : FamCat I} (f g : Z ⟶ W)
    (q : IdxFam Z) (q' : IdxFam W) :
    famMatrix (f + g) q q' = famMatrix f q q' + famMatrix g q q' := by
  dsimp [famMatrix]
  split_ifs with h
  · change ((Module.finBasis k (W.obj ⟨q'.1⟩)).repr
      ((f.app ⟨q'.1⟩).hom.hom _ + (g.app ⟨q'.1⟩).hom.hom _)) q'.2 = _
    rw [map_add, Finsupp.add_apply]
  · simp

private lemma famMatrix_comp {I : Type} [Fintype I] [DecidableEq I]
    {Z W U : FamCat I} (f : Z ⟶ W) (g : W ⟶ U)
    (q : IdxFam Z) (q'' : IdxFam U) :
    famMatrix (f ≫ g) q q'' = ∑ q' : IdxFam W, famMatrix f q q' * famMatrix g q' q'' := by
  rcases q with ⟨qi, qr⟩
  rcases q'' with ⟨q''i, q''r⟩
  rw [Fintype.sum_sigma]
  dsimp [famMatrix]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single qi]
    · set v := (f.app ⟨qi⟩).hom.hom (Module.finBasis k (Z.obj ⟨qi⟩) qr)
      have hv : v = ∑ r, ((Module.finBasis k (W.obj ⟨qi⟩)).repr v r) •
          Module.finBasis k (W.obj ⟨qi⟩) r :=
        ((Module.finBasis k (W.obj ⟨qi⟩)).sum_repr v).symm
      trans (∑ r : Fin (Module.finrank k (W.obj ⟨qi⟩)),
          (((Module.finBasis k (W.obj ⟨qi⟩)).repr v) r) *
            (((Module.finBasis k (U.obj ⟨qi⟩)).repr
              ((g.app ⟨qi⟩).hom.hom (Module.finBasis k (W.obj ⟨qi⟩) r))) q''r))
      · change ((Module.finBasis k (U.obj ⟨qi⟩)).repr ((g.app ⟨qi⟩).hom.hom v)) q''r = _
        conv_lhs => rw [hv, map_sum, map_sum]
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [dif_pos rfl, dif_pos rfl, cast_eq, cast_eq]
    · intro i _ hi
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [dif_neg hi, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : qi = i
    · have h2 : i ≠ q''i := by intro heq; exact h (h1.trans heq)
      rw [dif_neg h2, mul_zero]
    · rw [dif_neg h1, zero_mul]

private def liftMap {E : Type 1} [LargeCategory E] [Abelian E] [HasFiniteBiproducts E]
    (F : FamCat Bool × FamCat Bool ⥤ E) {Z W : FamCat (Bool × Bool)} (f : Z ⟶ W) :
    (⨁ (fun q : IdxFam Z => F.obj (simpleObj Bool q.1.1, simpleObj Bool q.1.2))) ⟶
      (⨁ (fun q : IdxFam W => F.obj (simpleObj Bool q.1.1, simpleObj Bool q.1.2))) :=
  biproduct.matrix fun q q' =>
    if h : q.1 = q'.1 then
      scaleEnd (F.obj (simpleObj Bool q.1.1, simpleObj Bool q.1.2)) (famMatrix f q q') ≫
        eqToHom (congrArg (fun p : Bool × Bool => F.obj (simpleObj Bool p.1, simpleObj Bool p.2)) h)
    else 0

private lemma liftMap_add {E : Type 1} [LargeCategory E] [Abelian E] [HasFiniteBiproducts E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F)
    {Z W : FamCat (Bool × Bool)} (f g : Z ⟶ W) :
    liftMap F (f + g) = liftMap F f + liftMap F g := by
  let Eobj : Bool × Bool → E := fun p => F.obj (simpleObj Bool p.1, simpleObj Bool p.2)
  have hE2 : ∀ p : Bool × Bool, 𝟙 (Eobj p) + 𝟙 (Eobj p) = 0 := by
    intro p
    have := (hF.2 (simpleObj Bool p.2)).1
    have h1 : (fixRight F (simpleObj Bool p.2)).map
        (𝟙 (simpleObj Bool p.1) + 𝟙 (simpleObj Bool p.1)) =
        (fixRight F (simpleObj Bool p.2)).map (𝟙 (simpleObj Bool p.1)) +
        (fixRight F (simpleObj Bool p.2)).map (𝟙 (simpleObj Bool p.1)) :=
      Functor.map_add (fixRight F (simpleObj Bool p.2))
    rw [id_add_id_fam, (fixRight F (simpleObj Bool p.2)).map_zero,
      (fixRight F (simpleObj Bool p.2)).map_id] at h1
    exact h1.symm
  dsimp only [liftMap]
  apply biproduct.hom_ext
  intro q'
  apply biproduct.hom_ext'
  intro q
  rw [Preadditive.add_comp, Preadditive.comp_add, biproduct.matrix_π, biproduct.matrix_π,
    biproduct.matrix_π, biproduct.ι_desc, biproduct.ι_desc, biproduct.ι_desc]
  rw [famMatrix_add]
  split_ifs with h
  · rw [scaleEnd_add _ (hE2 q.1), Preadditive.add_comp]
  · simp

private def liftFunctor {E : Type 1} [LargeCategory E] [Abelian E] [HasFiniteBiproducts E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F) :
    FamCat (Bool × Bool) ⥤ E := by
  let Eobj : Bool × Bool → E := fun p => F.obj (simpleObj Bool p.1, simpleObj Bool p.2)
  have hE2 : ∀ p : Bool × Bool, 𝟙 (Eobj p) + 𝟙 (Eobj p) = 0 := by
    intro p
    have := (hF.2 (simpleObj Bool p.2)).1
    have h1 : (fixRight F (simpleObj Bool p.2)).map
        (𝟙 (simpleObj Bool p.1) + 𝟙 (simpleObj Bool p.1)) =
        (fixRight F (simpleObj Bool p.2)).map (𝟙 (simpleObj Bool p.1)) +
        (fixRight F (simpleObj Bool p.2)).map (𝟙 (simpleObj Bool p.1)) :=
      Functor.map_add (fixRight F (simpleObj Bool p.2))
    rw [id_add_id_fam, (fixRight F (simpleObj Bool p.2)).map_zero,
      (fixRight F (simpleObj Bool p.2)).map_id] at h1
    exact h1.symm
  refine
    { obj := fun Z => ⨁ (fun q : IdxFam Z => Eobj q.1)
      map := fun f => liftMap F f
      map_id := fun Z => by
        dsimp only [liftMap]
        apply biproduct.hom_ext
        intro q'
        apply biproduct.hom_ext'
        intro q
        simp only [biproduct.matrix_π, biproduct.ι_desc]
        rw [famMatrix_id]
        by_cases h : q = q'
        · subst h
          have h10 : (1 : k) ≠ 0 := by decide
          dsimp only [Eobj]
          simp [scaleEnd, h10]
        · split_ifs with h1
          · rw [scaleEnd, if_pos rfl, zero_comp, Category.id_comp, biproduct.ι_π_ne _ h]
          · rw [Category.id_comp, biproduct.ι_π_ne _ h]
      map_comp := fun {Z W U} f g => by
        dsimp only [liftMap]
        apply biproduct.hom_ext
        intro q''
        apply biproduct.hom_ext'
        intro q
        rw [biproduct.matrix_π, biproduct.ι_desc,
          Category.assoc, biproduct.matrix_π, ← Category.assoc, biproduct.ι_matrix,
          biproduct.lift_desc]
        rw [famMatrix_comp]
        split_ifs with h
        · have hsum : ∀ s : Finset (IdxFam W),
              scaleEnd (Eobj q.1) (∑ q' ∈ s, famMatrix f q q' * famMatrix g q' q'') =
                ∑ q' ∈ s, scaleEnd (Eobj q.1) (famMatrix f q q' * famMatrix g q' q'') := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [scaleEnd]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, scaleEnd_add _ (hE2 q.1), ih]
          rw [hsum Finset.univ, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun q' _ => ?_
          by_cases h1 : q.1 = q'.1
          · have h2 : q'.1 = q''.1 := h1.symm.trans h
            rw [dif_pos h1, dif_pos h2]
            rcases q with ⟨p, r⟩; rcases q' with ⟨p', r'⟩; rcases q'' with ⟨p'', r''⟩
            dsimp at h h1 h2
            subst h1; subst h2
            dsimp only [Eobj]
            simp [scaleEnd_mul]
          · have hzero : famMatrix f q q' = 0 := by simp [famMatrix, h1]
            rw [dif_neg h1, zero_comp, hzero, zero_mul, scaleEnd, if_pos rfl, zero_comp]
        · symm
          refine Finset.sum_eq_zero fun q' _ => ?_
          by_cases h1 : q.1 = q'.1
          · have h2 : q'.1 ≠ q''.1 := fun heq => h (h1.trans heq)
            rw [dif_neg h2, comp_zero]
          · rw [dif_neg h1, zero_comp] }

private lemma liftFunctor_additive {E : Type 1} [LargeCategory E] [Abelian E]
    [HasFiniteBiproducts E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F) :
    (liftFunctor F hF).Additive :=
  ⟨fun {_ _} {f g} => liftMap_add F hF f g⟩

private def biproduct_eq_one_iso {E : Type 1} [LargeCategory E] [Abelian E]
    [HasFiniteBiproducts E]
    {α : Type} [Fintype α] [DecidableEq α] (f : α → E) (a₀ : α) (hu : ∀ a : α, a = a₀) :
    (⨁ f) ≅ f a₀ where
  hom := biproduct.π f a₀
  inv := biproduct.ι f a₀
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro a
    rw [hu a, Category.comp_id, ← Category.assoc, biproduct.ι_π_self, Category.id_comp]
  inv_hom_id := biproduct.ι_π_self f a₀

private lemma finrank_simpleObj_self {I : Type} [DecidableEq I] (p : I) :
    Module.finrank k ((simpleObj I p).obj ⟨p⟩) = 1 := by
  have heq : (simpleObj I p).obj ⟨p⟩ = oneVec := by dsimp [simpleObj]; rw [if_pos rfl]
  rw [(FGModuleCat.isoToLinearEquiv (eqToIso heq)).finrank_eq]
  exact Module.finrank_self k

private lemma finrank_simpleObj_ne {I : Type} [DecidableEq I] {p q : I} (hqp : q ≠ p) :
    Module.finrank k ((simpleObj I p).obj ⟨q⟩) = 0 := by
  have heq : (simpleObj I p).obj ⟨q⟩ = zeroVec := by dsimp [simpleObj]; rw [if_neg hqp]
  rw [(FGModuleCat.isoToLinearEquiv (eqToIso heq)).finrank_eq]
  have : Subsingleton zeroVec := subsingleton_zeroVec
  exact Module.finrank_zero_of_subsingleton

private def liftFunctor_on_simple_iso {E : Type 1} [LargeCategory E] [Abelian E]
    [HasFiniteBiproducts E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F) (p : Bool × Bool) :
    (liftFunctor F hF).obj (tensorFunctor.obj (simpleObj Bool p.1, simpleObj Bool p.2)) ≅
      F.obj (simpleObj Bool p.1, simpleObj Bool p.2) := by
  have h1 : (liftFunctor F hF).obj (tensorFunctor.obj (simpleObj Bool p.1, simpleObj Bool p.2)) ≅
      (liftFunctor F hF).obj (simpleObj (Bool × Bool) p) :=
    (liftFunctor F hF).mapIso (simpleTensorIso p)
  have hcard : Module.finrank k ((simpleObj (Bool × Bool) p).obj ⟨p⟩) = 1 :=
    finrank_simpleObj_self p
  let a₀ : IdxFam (simpleObj (Bool × Bool) p) := ⟨p, ⟨0, by omega⟩⟩
  have hu : ∀ a : IdxFam (simpleObj (Bool × Bool) p), a = a₀ := by
    rintro ⟨q, r⟩
    by_cases hqp : q = p
    · subst hqp
      have hr : r = ⟨0, by omega⟩ := by
        ext; have := r.isLt; omega
      subst hr; rfl
    · exfalso
      have h0 : Module.finrank k ((simpleObj (Bool × Bool) p).obj ⟨q⟩) = 0 :=
        finrank_simpleObj_ne hqp
      have := r.isLt
      omega
  exact h1.trans (biproduct_eq_one_iso
    (fun q : IdxFam (simpleObj (Bool × Bool) p) => F.obj (simpleObj Bool q.1.1, simpleObj Bool q.1.2))
    a₀ hu)

private lemma biAdditive_map_sum_left {E : Type 1} [LargeCategory E] [Abelian E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F)
    {X₁ X₂ Y : FamCat Bool} {ι : Type} [Fintype ι] (f : ι → (X₁ ⟶ X₂)) :
    F.map (pairHom (∑ i : ι, f i) (𝟙 Y)) = ∑ i : ι, F.map (pairHom (f i) (𝟙 Y)) := by
  have := (hF.2 Y).1
  exact (fixRight F Y).map_sum f Finset.univ

private lemma biAdditive_map_sum_right {E : Type 1} [LargeCategory E] [Abelian E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F)
    {X Y₁ Y₂ : FamCat Bool} {ι : Type} [Fintype ι] (g : ι → (Y₁ ⟶ Y₂)) :
    F.map (pairHom (𝟙 X) (∑ i : ι, g i)) = ∑ i : ι, F.map (pairHom (𝟙 X) (g i)) := by
  have := (hF.1 X).1
  exact (fixLeft F X).map_sum g Finset.univ

private lemma biAdditive_map_zero_left {E : Type 1} [LargeCategory E] [Abelian E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F)
    {X₁ X₂ Y₁ Y₂ : FamCat Bool} (g : Y₁ ⟶ Y₂) :
    F.map (pairHom (0 : X₁ ⟶ X₂) g) = 0 := by
  have := (hF.2 Y₁).1
  have hcomp : pairHom (0 : X₁ ⟶ X₂) g =
      pairHom (0 : X₁ ⟶ X₂) (𝟙 Y₁) ≫ pairHom (𝟙 X₂) g :=
    Prod.ext (by simp) (by simp)
  rw [hcomp, F.map_comp]
  have h0 : F.map (pairHom (0 : X₁ ⟶ X₂) (𝟙 Y₁)) = 0 := (fixRight F Y₁).map_zero X₁ X₂
  rw [h0, zero_comp]

private lemma biAdditive_map_zero_right {E : Type 1} [LargeCategory E] [Abelian E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F)
    {X₁ X₂ Y₁ Y₂ : FamCat Bool} (f : X₁ ⟶ X₂) :
    F.map (pairHom f (0 : Y₁ ⟶ Y₂)) = 0 := by
  have := (hF.1 X₁).1
  have hcomp : pairHom f (0 : Y₁ ⟶ Y₂) =
      pairHom (𝟙 X₁) (0 : Y₁ ⟶ Y₂) ≫ pairHom f (𝟙 Y₂) :=
    Prod.ext (by simp) (by simp)
  rw [hcomp, F.map_comp]
  have h0 : F.map (pairHom (𝟙 X₁) (0 : Y₁ ⟶ Y₂)) = 0 := (fixLeft F X₁).map_zero Y₁ Y₂
  rw [h0, zero_comp]

private lemma biAdditive_sum_proj_incl {E : Type 1} [LargeCategory E] [Abelian E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (hF : IsBiAdditiveRightExact F)
    (X Y : FamCat Bool) :
    ∑ r : IdxFam X, ∑ s : IdxFam Y,
      F.map (pairHom (projFam X r) (projFam Y s)) ≫
        F.map (pairHom (inclFam X r) (inclFam Y s)) =
      𝟙 (F.obj (X, Y)) := by
  have h1 : ∀ r : IdxFam X,
      ∑ s : IdxFam Y,
        F.map (pairHom (projFam X r) (projFam Y s)) ≫
          F.map (pairHom (inclFam X r) (inclFam Y s)) =
        F.map (pairHom (projFam X r ≫ inclFam X r) (𝟙 Y)) := by
    intro r
    have hterm : ∀ s : IdxFam Y,
        F.map (pairHom (projFam X r) (projFam Y s)) ≫
          F.map (pairHom (inclFam X r) (inclFam Y s)) =
          F.map (pairHom (projFam X r ≫ inclFam X r) (𝟙 Y)) ≫
            F.map (pairHom (𝟙 X) (projFam Y s ≫ inclFam Y s)) := by
      intro s
      have heq : pairHom (projFam X r) (projFam Y s) ≫ pairHom (inclFam X r) (inclFam Y s) =
          pairHom (projFam X r ≫ inclFam X r) (𝟙 Y) ≫
            pairHom (𝟙 X) (projFam Y s ≫ inclFam Y s) :=
        Prod.ext (by simp) (by simp)
      rw [← F.map_comp, ← F.map_comp, heq]
    simp_rw [hterm, ← Preadditive.comp_sum, ← biAdditive_map_sum_right F hF,
      sum_projFam_comp_inclFam, ← F.map_comp]
    have heq2 : pairHom (projFam X r ≫ inclFam X r) (𝟙 Y) ≫ pairHom (𝟙 X) (𝟙 Y) =
        pairHom (projFam X r ≫ inclFam X r) (𝟙 Y) :=
      Prod.ext (Category.comp_id _) (Category.id_comp _)
    rw [heq2]
  simp_rw [h1, ← biAdditive_map_sum_left F hF, sum_projFam_comp_inclFam]
  exact F.map_id (X, Y)

private def biAdditiveNatIsoOfSimple {E : Type 1} [LargeCategory E] [Abelian E]
    (F₁ F₂ : FamCat Bool × FamCat Bool ⥤ E)
    (hF₁ : IsBiAdditiveRightExact F₁) (hF₂ : IsBiAdditiveRightExact F₂)
    (α : ∀ p : Bool × Bool,
      F₁.obj (simpleObj Bool p.1, simpleObj Bool p.2) ≅
        F₂.obj (simpleObj Bool p.1, simpleObj Bool p.2)) :
    F₁ ≅ F₂ := by
  let homApp : ∀ XY : FamCat Bool × FamCat Bool, F₁.obj XY ⟶ F₂.obj XY := fun ⟨X, Y⟩ =>
    ∑ r : IdxFam X, ∑ s : IdxFam Y,
      F₁.map (pairHom (projFam X r) (projFam Y s)) ≫ (α (r.1, s.1)).hom ≫
        F₂.map (pairHom (inclFam X r) (inclFam Y s))
  let invApp : ∀ XY : FamCat Bool × FamCat Bool, F₂.obj XY ⟶ F₁.obj XY := fun ⟨X, Y⟩ =>
    ∑ r : IdxFam X, ∑ s : IdxFam Y,
      F₂.map (pairHom (projFam X r) (projFam Y s)) ≫ (α (r.1, s.1)).inv ≫
        F₁.map (pairHom (inclFam X r) (inclFam Y s))
  have hnat_pair : ∀ {X₁ X₂ Y₁ Y₂ : FamCat Bool} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
      ∀ (r : IdxFam X₁) (s : IdxFam Y₁) (r' : IdxFam X₂) (s' : IdxFam Y₂),
        (α (r.1, s.1)).hom ≫ F₂.map (pairHom (inclFam X₁ r ≫ f ≫ projFam X₂ r')
            (inclFam Y₁ s ≫ g ≫ projFam Y₂ s')) =
          F₁.map (pairHom (inclFam X₁ r ≫ f ≫ projFam X₂ r')
            (inclFam Y₁ s ≫ g ≫ projFam Y₂ s')) ≫ (α (r'.1, s'.1)).hom := by
    intro X₁ X₂ Y₁ Y₂ f g r s r' s'
    by_cases hr : r.1 = r'.1
    · by_cases hs : s.1 = s'.1
      · rcases r with ⟨i, a⟩; rcases r' with ⟨i', a'⟩
        rcases s with ⟨j, b⟩; rcases s' with ⟨j', b'⟩
        dsimp at hr hs; subst hr; subst hs
        rcases end_simpleObj_eq_zero_or_id i (inclFam X₁ ⟨i, a⟩ ≫ f ≫ projFam X₂ ⟨i, a'⟩) with
          hf0 | hf1
        · rw [hf0, biAdditive_map_zero_left F₁ hF₁, biAdditive_map_zero_left F₂ hF₂,
            comp_zero, zero_comp]
        · rw [hf1]
          rcases end_simpleObj_eq_zero_or_id j (inclFam Y₁ ⟨j, b⟩ ≫ g ≫ projFam Y₂ ⟨j, b'⟩) with
            hg0 | hg1
          · rw [hg0, biAdditive_map_zero_right F₁ hF₁, biAdditive_map_zero_right F₂ hF₂,
              comp_zero, zero_comp]
          · rw [hg1]
            change (α (i, j)).hom ≫ F₂.map (𝟙 _) = F₁.map (𝟙 _) ≫ (α (i, j)).hom
            rw [F₁.map_id, F₂.map_id, Category.comp_id, Category.id_comp]
      · rw [hom_simpleObj_eq_zero_of_ne hs (inclFam Y₁ s ≫ g ≫ projFam Y₂ s'),
          biAdditive_map_zero_right F₁ hF₁, biAdditive_map_zero_right F₂ hF₂,
          comp_zero, zero_comp]
    · rw [hom_simpleObj_eq_zero_of_ne hr (inclFam X₁ r ≫ f ≫ projFam X₂ r'),
        biAdditive_map_zero_left F₁ hF₁, biAdditive_map_zero_left F₂ hF₂,
        comp_zero, zero_comp]
  refine NatIso.ofComponents
    (fun ⟨X, Y⟩ =>
      { hom := homApp (X, Y)
        inv := invApp (X, Y)
        hom_inv_id := by
          dsimp [homApp, invApp]
          rw [Preadditive.sum_comp]
          have hinner : ∀ r : IdxFam X,
              (∑ s : IdxFam Y, F₁.map (pairHom (projFam X r) (projFam Y s)) ≫ (α (r.1, s.1)).hom ≫
                F₂.map (pairHom (inclFam X r) (inclFam Y s))) ≫
              (∑ r' : IdxFam X, ∑ s' : IdxFam Y, F₂.map (pairHom (projFam X r') (projFam Y s')) ≫
                (α (r'.1, s'.1)).inv ≫ F₁.map (pairHom (inclFam X r') (inclFam Y s'))) =
              ∑ s : IdxFam Y, F₁.map (pairHom (projFam X r) (projFam Y s)) ≫
                F₁.map (pairHom (inclFam X r) (inclFam Y s)) := by
            intro r
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Preadditive.comp_sum, Finset.sum_eq_single r]
            · rw [Preadditive.comp_sum, Finset.sum_eq_single s]
              · simp only [Category.assoc]
                rw [← Category.assoc (F₂.map (pairHom (inclFam X r) (inclFam Y s))), ← F₂.map_comp]
                have hself : pairHom (inclFam X r) (inclFam Y s) ≫
                    pairHom (projFam X r) (projFam Y s) = 𝟙 _ :=
                  Prod.ext (inclFam_comp_projFam_self X r) (inclFam_comp_projFam_self Y s)
                rw [hself, F₂.map_id, Category.id_comp, ← Category.assoc (α (r.1, s.1)).hom,
                  Iso.hom_inv_id, Category.id_comp]
              · intro s' _ hs'
                simp only [Category.assoc]
                rw [← Category.assoc (F₂.map (pairHom (inclFam X r) (inclFam Y s))), ← F₂.map_comp]
                have hne : pairHom (inclFam X r) (inclFam Y s) ≫
                    pairHom (projFam X r) (projFam Y s') =
                    pairHom (inclFam X r ≫ projFam X r) (0 : simpleObj Bool s.1 ⟶ simpleObj Bool s'.1) :=
                  Prod.ext rfl (inclFam_comp_projFam_ne Y (Ne.symm hs'))
                rw [hne, biAdditive_map_zero_right F₂ hF₂, zero_comp, comp_zero, comp_zero]
              · intro hmem; exact absurd (Finset.mem_univ s) hmem
            · intro r' _ hr'
              rw [Preadditive.comp_sum]
              refine Finset.sum_eq_zero fun s' _ => ?_
              simp only [Category.assoc]
              rw [← Category.assoc (F₂.map (pairHom (inclFam X r) (inclFam Y s))), ← F₂.map_comp]
              have hne : pairHom (inclFam X r) (inclFam Y s) ≫
                  pairHom (projFam X r') (projFam Y s') =
                  pairHom (0 : simpleObj Bool r.1 ⟶ simpleObj Bool r'.1) (inclFam Y s ≫ projFam Y s') :=
                Prod.ext (inclFam_comp_projFam_ne X (Ne.symm hr')) rfl
              rw [hne, biAdditive_map_zero_left F₂ hF₂, zero_comp, comp_zero, comp_zero]
            · intro hmem; exact absurd (Finset.mem_univ r) hmem
          simp_rw [hinner]
          exact biAdditive_sum_proj_incl F₁ hF₁ X Y
        inv_hom_id := by
          dsimp [homApp, invApp]
          rw [Preadditive.sum_comp]
          have hinner : ∀ r : IdxFam X,
              (∑ s : IdxFam Y, F₂.map (pairHom (projFam X r) (projFam Y s)) ≫ (α (r.1, s.1)).inv ≫
                F₁.map (pairHom (inclFam X r) (inclFam Y s))) ≫
              (∑ r' : IdxFam X, ∑ s' : IdxFam Y, F₁.map (pairHom (projFam X r') (projFam Y s')) ≫
                (α (r'.1, s'.1)).hom ≫ F₂.map (pairHom (inclFam X r') (inclFam Y s'))) =
              ∑ s : IdxFam Y, F₂.map (pairHom (projFam X r) (projFam Y s)) ≫
                F₂.map (pairHom (inclFam X r) (inclFam Y s)) := by
            intro r
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Preadditive.comp_sum, Finset.sum_eq_single r]
            · rw [Preadditive.comp_sum, Finset.sum_eq_single s]
              · simp only [Category.assoc]
                rw [← Category.assoc (F₁.map (pairHom (inclFam X r) (inclFam Y s))), ← F₁.map_comp]
                have hself : pairHom (inclFam X r) (inclFam Y s) ≫
                    pairHom (projFam X r) (projFam Y s) = 𝟙 _ :=
                  Prod.ext (inclFam_comp_projFam_self X r) (inclFam_comp_projFam_self Y s)
                rw [hself, F₁.map_id, Category.id_comp, ← Category.assoc (α (r.1, s.1)).inv,
                  Iso.inv_hom_id, Category.id_comp]
              · intro s' _ hs'
                simp only [Category.assoc]
                rw [← Category.assoc (F₁.map (pairHom (inclFam X r) (inclFam Y s))), ← F₁.map_comp]
                have hne : pairHom (inclFam X r) (inclFam Y s) ≫
                    pairHom (projFam X r) (projFam Y s') =
                    pairHom (inclFam X r ≫ projFam X r) (0 : simpleObj Bool s.1 ⟶ simpleObj Bool s'.1) :=
                  Prod.ext rfl (inclFam_comp_projFam_ne Y (Ne.symm hs'))
                rw [hne, biAdditive_map_zero_right F₁ hF₁, zero_comp, comp_zero, comp_zero]
              · intro hmem; exact absurd (Finset.mem_univ s) hmem
            · intro r' _ hr'
              rw [Preadditive.comp_sum]
              refine Finset.sum_eq_zero fun s' _ => ?_
              simp only [Category.assoc]
              rw [← Category.assoc (F₁.map (pairHom (inclFam X r) (inclFam Y s))), ← F₁.map_comp]
              have hne : pairHom (inclFam X r) (inclFam Y s) ≫
                  pairHom (projFam X r') (projFam Y s') =
                  pairHom (0 : simpleObj Bool r.1 ⟶ simpleObj Bool r'.1) (inclFam Y s ≫ projFam Y s') :=
                Prod.ext (inclFam_comp_projFam_ne X (Ne.symm hr')) rfl
              rw [hne, biAdditive_map_zero_left F₁ hF₁, zero_comp, comp_zero, comp_zero]
            · intro hmem; exact absurd (Finset.mem_univ r) hmem
          simp_rw [hinner]
          exact biAdditive_sum_proj_incl F₂ hF₂ X Y })
    (fun {XY₁ XY₂} fg => by
      rcases XY₁ with ⟨X₁, Y₁⟩; rcases XY₂ with ⟨X₂, Y₂⟩; rcases fg with ⟨f, g⟩
      dsimp [homApp]
      have hL : F₁.map (pairHom f g) ≫
            (∑ r' : IdxFam X₂, ∑ s' : IdxFam Y₂,
              F₁.map (pairHom (projFam X₂ r') (projFam Y₂ s')) ≫ (α (r'.1, s'.1)).hom ≫
                F₂.map (pairHom (inclFam X₂ r') (inclFam Y₂ s'))) =
          ∑ r : IdxFam X₁, ∑ s : IdxFam Y₁, ∑ r' : IdxFam X₂, ∑ s' : IdxFam Y₂,
            F₁.map (pairHom (projFam X₁ r) (projFam Y₁ s)) ≫
              (F₁.map (pairHom (inclFam X₁ r ≫ f ≫ projFam X₂ r')
                (inclFam Y₁ s ≫ g ≫ projFam Y₂ s')) ≫ (α (r'.1, s'.1)).hom) ≫
              F₂.map (pairHom (inclFam X₂ r') (inclFam Y₂ s')) := by
        rw [← Category.id_comp (F₁.map (pairHom f g)), ← biAdditive_sum_proj_incl F₁ hF₁ X₁ Y₁]
        rw [Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Category.assoc, Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        simp only [Category.assoc]
        have hcomp : pairHom (inclFam X₁ r ≫ f ≫ projFam X₂ r')
            (inclFam Y₁ s ≫ g ≫ projFam Y₂ s') =
            pairHom (inclFam X₁ r) (inclFam Y₁ s) ≫ pairHom f g ≫
              pairHom (projFam X₂ r') (projFam Y₂ s') := rfl
        rw [hcomp, F₁.map_comp, F₁.map_comp, Category.assoc, Category.assoc]
      have hR : (∑ r : IdxFam X₁, ∑ s : IdxFam Y₁,
              F₁.map (pairHom (projFam X₁ r) (projFam Y₁ s)) ≫ (α (r.1, s.1)).hom ≫
                F₂.map (pairHom (inclFam X₁ r) (inclFam Y₁ s))) ≫ F₂.map (pairHom f g) =
          ∑ r : IdxFam X₁, ∑ s : IdxFam Y₁, ∑ r' : IdxFam X₂, ∑ s' : IdxFam Y₂,
            F₁.map (pairHom (projFam X₁ r) (projFam Y₁ s)) ≫
              ((α (r.1, s.1)).hom ≫ F₂.map (pairHom (inclFam X₁ r ≫ f ≫ projFam X₂ r')
                (inclFam Y₁ s ≫ g ≫ projFam Y₂ s'))) ≫
              F₂.map (pairHom (inclFam X₂ r') (inclFam Y₂ s')) := by
        rw [← Category.comp_id (F₂.map (pairHom f g)), ← biAdditive_sum_proj_incl F₂ hF₂ X₂ Y₂]
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Category.assoc, Category.assoc, Preadditive.comp_sum, Preadditive.comp_sum,
          Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        simp only [Category.assoc]
        have hcomp : pairHom (inclFam X₁ r ≫ f ≫ projFam X₂ r')
            (inclFam Y₁ s ≫ g ≫ projFam Y₂ s') =
            pairHom (inclFam X₁ r) (inclFam Y₁ s) ≫ pairHom f g ≫
              pairHom (projFam X₂ r') (projFam Y₂ s') := rfl
        rw [hcomp, F₂.map_comp, F₂.map_comp, Category.assoc, Category.assoc]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => ?_
      rw [hnat_pair f g r s r' s'])

private lemma comp_biAdditiveRightExact {E : Type 1} [LargeCategory E] [Abelian E]
    (G : FamCat (Bool × Bool) ⥤ E) [G.Additive] [PreservesFiniteColimits G] :
    IsBiAdditiveRightExact (tensorFunctor ⋙ G) := by
  have hT := tensorFunctor_biAdditiveRightExact
  constructor
  · intro X
    have := (hT.1 X).1
    have hadd : (fixLeft (tensorFunctor ⋙ G) X).Additive :=
      { map_add := fun {Y₁ Y₂} {g₁ g₂} => by
          change G.map ((fixLeft tensorFunctor X).map (g₁ + g₂)) =
            G.map ((fixLeft tensorFunctor X).map g₁) + G.map ((fixLeft tensorFunctor X).map g₂)
          rw [Functor.map_add, Functor.map_add] }
    exact ⟨hadd, preservesFiniteColimits_of_additive (fixLeft (tensorFunctor ⋙ G) X)⟩
  · intro Y
    have := (hT.2 Y).1
    have hadd : (fixRight (tensorFunctor ⋙ G) Y).Additive :=
      { map_add := fun {X₁ X₂} {f₁ f₂} => by
          change G.map ((fixRight tensorFunctor Y).map (f₁ + f₂)) =
            G.map ((fixRight tensorFunctor Y).map f₁) + G.map ((fixRight tensorFunctor Y).map f₂)
          rw [Functor.map_add, Functor.map_add] }
    exact ⟨hadd, preservesFiniteColimits_of_additive (fixRight (tensorFunctor ⋙ G) Y)⟩

private lemma unique_lift_iso {E : Type 1} [LargeCategory E] [Abelian E]
    (F : FamCat Bool × FamCat Bool ⥤ E) (_hF : IsBiAdditiveRightExact F)
    (G₁ G₂ : FamCat (Bool × Bool) ⥤ E) [G₁.Additive] [G₂.Additive]
    [PreservesFiniteColimits G₁] [PreservesFiniteColimits G₂]
    (e₁ : tensorFunctor ⋙ G₁ ≅ F) (e₂ : tensorFunctor ⋙ G₂ ≅ F) :
    ∃! (η : G₁ ≅ G₂), Functor.whiskerLeft tensorFunctor η.hom ≫ e₂.hom = e₁.hom := by
  let α : ∀ p : Bool × Bool, G₁.obj (simpleObj (Bool × Bool) p) ≅ G₂.obj (simpleObj (Bool × Bool) p) :=
    fun p =>
      (G₁.mapIso (simpleTensorIso p)).symm ≪≫
        (e₁.app (simpleObj Bool p.1, simpleObj Bool p.2)) ≪≫
        (e₂.app (simpleObj Bool p.1, simpleObj Bool p.2)).symm ≪≫
        (G₂.mapIso (simpleTensorIso p))
  let homApp : ∀ Z : FamCat (Bool × Bool), G₁.obj Z ⟶ G₂.obj Z := fun Z =>
    ∑ q : IdxFam Z, G₁.map (projFam Z q) ≫ (α q.1).hom ≫ G₂.map (inclFam Z q)
  let invApp : ∀ Z : FamCat (Bool × Bool), G₂.obj Z ⟶ G₁.obj Z := fun Z =>
    ∑ q : IdxFam Z, G₂.map (projFam Z q) ≫ (α q.1).inv ≫ G₁.map (inclFam Z q)
  have hsumG₁ : ∀ Z : FamCat (Bool × Bool),
      ∑ q : IdxFam Z, G₁.map (projFam Z q) ≫ G₁.map (inclFam Z q) = 𝟙 (G₁.obj Z) := by
    intro Z
    simp_rw [← G₁.map_comp, ← G₁.map_sum, sum_projFam_comp_inclFam, G₁.map_id]
  have hsumG₂ : ∀ Z : FamCat (Bool × Bool),
      ∑ q : IdxFam Z, G₂.map (projFam Z q) ≫ G₂.map (inclFam Z q) = 𝟙 (G₂.obj Z) := by
    intro Z
    simp_rw [← G₂.map_comp, ← G₂.map_sum, sum_projFam_comp_inclFam, G₂.map_id]
  have hnat_simple : ∀ {Z W : FamCat (Bool × Bool)} (f : Z ⟶ W)
      (q : IdxFam Z) (q' : IdxFam W),
      (α q.1).hom ≫ G₂.map (inclFam Z q ≫ f ≫ projFam W q') =
        G₁.map (inclFam Z q ≫ f ≫ projFam W q') ≫ (α q'.1).hom := by
    intro Z W f q q'
    by_cases hp : q.1 = q'.1
    · rcases q with ⟨p, r⟩; rcases q' with ⟨p', r'⟩
      dsimp at hp; subst hp
      rcases end_simpleObj_eq_zero_or_id p (inclFam Z ⟨p, r⟩ ≫ f ≫ projFam W ⟨p, r'⟩) with
        h0 | h1
      · rw [h0, G₁.map_zero, G₂.map_zero, comp_zero, zero_comp]
      · rw [h1, G₁.map_id, G₂.map_id, Category.comp_id, Category.id_comp]
    · rw [hom_simpleObj_eq_zero_of_ne hp (inclFam Z q ≫ f ≫ projFam W q'),
        G₁.map_zero, G₂.map_zero, comp_zero, zero_comp]
  let η : G₁ ≅ G₂ := NatIso.ofComponents
    (fun Z =>
      { hom := homApp Z
        inv := invApp Z
        hom_inv_id := by
          dsimp [homApp, invApp]
          rw [Preadditive.sum_comp]
          have hterm : ∀ q : IdxFam Z,
              (G₁.map (projFam Z q) ≫ (α q.1).hom ≫ G₂.map (inclFam Z q)) ≫
                (∑ q' : IdxFam Z, G₂.map (projFam Z q') ≫ (α q'.1).inv ≫ G₁.map (inclFam Z q')) =
              G₁.map (projFam Z q) ≫ G₁.map (inclFam Z q) := by
            intro q
            rw [Preadditive.comp_sum, Finset.sum_eq_single q]
            · simp only [Category.assoc]
              rw [← Category.assoc (G₂.map (inclFam Z q)), ← G₂.map_comp,
                inclFam_comp_projFam_self, G₂.map_id, Category.id_comp,
                ← Category.assoc (α q.1).hom, Iso.hom_inv_id, Category.id_comp]
            · intro q' _ hq'
              simp only [Category.assoc]
              rw [← Category.assoc (G₂.map (inclFam Z q)), ← G₂.map_comp,
                inclFam_comp_projFam_ne Z (Ne.symm hq'), G₂.map_zero, zero_comp,
                comp_zero, comp_zero]
            · intro hmem; exact absurd (Finset.mem_univ q) hmem
          simp_rw [hterm]
          exact hsumG₁ Z
        inv_hom_id := by
          dsimp [homApp, invApp]
          rw [Preadditive.sum_comp]
          have hterm : ∀ q : IdxFam Z,
              (G₂.map (projFam Z q) ≫ (α q.1).inv ≫ G₁.map (inclFam Z q)) ≫
                (∑ q' : IdxFam Z, G₁.map (projFam Z q') ≫ (α q'.1).hom ≫ G₂.map (inclFam Z q')) =
              G₂.map (projFam Z q) ≫ G₂.map (inclFam Z q) := by
            intro q
            rw [Preadditive.comp_sum, Finset.sum_eq_single q]
            · simp only [Category.assoc]
              rw [← Category.assoc (G₁.map (inclFam Z q)), ← G₁.map_comp,
                inclFam_comp_projFam_self, G₁.map_id, Category.id_comp,
                ← Category.assoc (α q.1).inv, Iso.inv_hom_id, Category.id_comp]
            · intro q' _ hq'
              simp only [Category.assoc]
              rw [← Category.assoc (G₁.map (inclFam Z q)), ← G₁.map_comp,
                inclFam_comp_projFam_ne Z (Ne.symm hq'), G₁.map_zero, zero_comp,
                comp_zero, comp_zero]
            · intro hmem; exact absurd (Finset.mem_univ q) hmem
          simp_rw [hterm]
          exact hsumG₂ Z })
    (fun {Z W} f => by
      dsimp [homApp]
      have hL : G₁.map f ≫
            (∑ q' : IdxFam W, G₁.map (projFam W q') ≫ (α q'.1).hom ≫ G₂.map (inclFam W q')) =
          ∑ q : IdxFam Z, ∑ q' : IdxFam W,
            G₁.map (projFam Z q) ≫ (G₁.map (inclFam Z q ≫ f ≫ projFam W q') ≫ (α q'.1).hom) ≫
              G₂.map (inclFam W q') := by
        rw [← Category.id_comp (G₁.map f), ← hsumG₁ Z, Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Category.assoc, Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        simp only [Category.assoc]
        rw [G₁.map_comp, G₁.map_comp, Category.assoc, Category.assoc]
      have hR : (∑ q : IdxFam Z, G₁.map (projFam Z q) ≫ (α q.1).hom ≫ G₂.map (inclFam Z q)) ≫
            G₂.map f =
          ∑ q : IdxFam Z, ∑ q' : IdxFam W,
            G₁.map (projFam Z q) ≫ ((α q.1).hom ≫ G₂.map (inclFam Z q ≫ f ≫ projFam W q')) ≫
              G₂.map (inclFam W q') := by
        rw [← Category.comp_id (G₂.map f), ← hsumG₂ W, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Category.assoc, Category.assoc, Preadditive.comp_sum, Preadditive.comp_sum,
          Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        simp only [Category.assoc]
        rw [G₂.map_comp, G₂.map_comp, Category.assoc, Category.assoc]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
      rw [hnat_simple f q q'])
  have hη_simple : ∀ p : Bool × Bool,
      η.hom.app (simpleObj (Bool × Bool) p) = (α p).hom := by
    intro p
    have h1 := hsumG₁ (simpleObj (Bool × Bool) p)
    have hnat : ∀ q : IdxFam (simpleObj (Bool × Bool) p),
        G₁.map (projFam _ q) ≫ (α q.1).hom ≫ G₂.map (inclFam _ q) =
          G₁.map (projFam _ q) ≫ G₁.map (inclFam _ q) ≫ (α p).hom := by
      intro q
      have hqp : q.1 = p := by
        by_contra hne
        have h0 : Module.finrank k ((simpleObj (Bool × Bool) p).obj ⟨q.1⟩) = 0 :=
          finrank_simpleObj_ne hne
        have := q.2.isLt; omega
      rcases q with ⟨q1, q2⟩
      dsimp at hqp; subst hqp
      have hcomm : (α q1).hom ≫ G₂.map (inclFam (simpleObj (Bool × Bool) q1) ⟨q1, q2⟩) =
          G₁.map (inclFam (simpleObj (Bool × Bool) q1) ⟨q1, q2⟩) ≫ (α q1).hom := by
        rcases end_simpleObj_eq_zero_or_id q1 (inclFam (simpleObj (Bool × Bool) q1) ⟨q1, q2⟩) with
          h0 | h1'
        · rw [h0, G₁.map_zero, G₂.map_zero, comp_zero, zero_comp]
        · rw [h1', G₁.map_id, G₂.map_id, Category.comp_id, Category.id_comp]
      rw [hcomm]
    change ∑ q : IdxFam (simpleObj (Bool × Bool) p),
      G₁.map (projFam _ q) ≫ (α q.1).hom ≫ G₂.map (inclFam _ q) = (α p).hom
    simp_rw [hnat, ← Category.assoc, ← Preadditive.sum_comp, h1, Category.id_comp]
  have hη_compat : Functor.whiskerLeft tensorFunctor η.hom ≫ e₂.hom = e₁.hom := by
    ext ⟨X, Y⟩
    have hcompG₁ := comp_biAdditiveRightExact G₁
    have h1 := biAdditive_sum_proj_incl (tensorFunctor ⋙ G₁) hcompG₁ X Y
    calc (Functor.whiskerLeft tensorFunctor η.hom ≫ e₂.hom).app (X, Y)
        = 𝟙 ((tensorFunctor ⋙ G₁).obj (X, Y)) ≫
            (η.hom.app (tensorFunctor.obj (X, Y)) ≫ e₂.hom.app (X, Y)) := by
            simp
      _ = (∑ r : IdxFam X, ∑ s : IdxFam Y,
            (tensorFunctor ⋙ G₁).map (pairHom (projFam X r) (projFam Y s)) ≫
              (tensorFunctor ⋙ G₁).map (pairHom (inclFam X r) (inclFam Y s))) ≫
            (η.hom.app (tensorFunctor.obj (X, Y)) ≫ e₂.hom.app (X, Y)) := by
            rw [h1]
      _ = ∑ r : IdxFam X, ∑ s : IdxFam Y,
            (tensorFunctor ⋙ G₁).map (pairHom (projFam X r) (projFam Y s)) ≫
              (η.hom.app (tensorFunctor.obj (simpleObj Bool r.1, simpleObj Bool s.1)) ≫
                e₂.hom.app (simpleObj Bool r.1, simpleObj Bool s.1)) ≫
              F.map (pairHom (inclFam X r) (inclFam Y s)) := by
            simp only [Preadditive.sum_comp, Category.assoc]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            congr 1
            have hnat1 : G₁.map (tensorFunctor.map (pairHom (inclFam X r) (inclFam Y s))) ≫
                η.hom.app (tensorFunctor.obj (X, Y)) =
                η.hom.app (tensorFunctor.obj (simpleObj Bool r.1, simpleObj Bool s.1)) ≫
                  G₂.map (tensorFunctor.map (pairHom (inclFam X r) (inclFam Y s))) :=
              η.hom.naturality (tensorFunctor.map (pairHom (inclFam X r) (inclFam Y s)))
            change G₁.map (tensorFunctor.map (pairHom (inclFam X r) (inclFam Y s))) ≫
              η.hom.app (tensorFunctor.obj (X, Y)) ≫ e₂.hom.app (X, Y) = _
            rw [← Category.assoc, hnat1, Category.assoc]
            congr 1
            exact e₂.hom.naturality (pairHom (inclFam X r) (inclFam Y s))
      _ = ∑ r : IdxFam X, ∑ s : IdxFam Y,
            (tensorFunctor ⋙ G₁).map (pairHom (projFam X r) (projFam Y s)) ≫
              e₁.hom.app (simpleObj Bool r.1, simpleObj Bool s.1) ≫
              F.map (pairHom (inclFam X r) (inclFam Y s)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            congr 2
            have hnatS := η.hom.naturality (simpleTensorIso (r.1, s.1)).hom
            have hηS : η.hom.app (tensorFunctor.obj (simpleObj Bool r.1, simpleObj Bool s.1)) =
                G₁.map (simpleTensorIso (r.1, s.1)).hom ≫ (α (r.1, s.1)).hom ≫
                  G₂.map (simpleTensorIso (r.1, s.1)).inv := by
              rw [← hη_simple (r.1, s.1), ← Category.assoc, hnatS, Category.assoc,
                ← G₂.map_comp, Iso.hom_inv_id, G₂.map_id, Category.comp_id]
            rw [hηS]
            dsimp [α]
            have hG1 : G₁.map (simpleTensorIso (r.1, s.1)).hom ≫
                G₁.map (simpleTensorIso (r.1, s.1)).inv = 𝟙 _ := by
              rw [← G₁.map_comp, Iso.hom_inv_id, G₁.map_id]
            have hG2 : G₂.map (simpleTensorIso (r.1, s.1)).hom ≫
                G₂.map (simpleTensorIso (r.1, s.1)).inv = 𝟙 _ := by
              rw [← G₂.map_comp, Iso.hom_inv_id, G₂.map_id]
            have he2 : e₂.inv.app (simpleObj Bool r.1, simpleObj Bool s.1) ≫
                e₂.hom.app (simpleObj Bool r.1, simpleObj Bool s.1) = 𝟙 _ :=
              Iso.inv_hom_id_app e₂ _
            simp only [Category.assoc]
            rw [← Category.assoc (G₁.map _), hG1, Category.id_comp,
              ← Category.assoc (G₂.map _), hG2, Category.id_comp,
              he2, Category.comp_id]
      _ = (∑ r : IdxFam X, ∑ s : IdxFam Y,
            (tensorFunctor ⋙ G₁).map (pairHom (projFam X r) (projFam Y s)) ≫
              (tensorFunctor ⋙ G₁).map (pairHom (inclFam X r) (inclFam Y s))) ≫ e₁.hom.app (X, Y) := by
            simp only [Preadditive.sum_comp, Category.assoc]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            congr 1
            rw [← e₁.hom.naturality (pairHom (inclFam X r) (inclFam Y s))]
      _ = e₁.hom.app (X, Y) := by rw [h1, Category.id_comp]
  refine ⟨η, hη_compat, ?_⟩
  intro η' hη'
  ext Z
  have hη'_simple : ∀ p : Bool × Bool, η'.hom.app (simpleObj (Bool × Bool) p) = (α p).hom := by
    intro p
    have happ := NatTrans.congr_app hη' (simpleObj Bool p.1, simpleObj Bool p.2)
    have hnat := η'.hom.naturality (simpleTensorIso p).inv
    dsimp [Functor.whiskerLeft] at happ
    have hT : η'.hom.app (tensorFunctor.obj (simpleObj Bool p.1, simpleObj Bool p.2)) =
        e₁.hom.app (simpleObj Bool p.1, simpleObj Bool p.2) ≫
          e₂.inv.app (simpleObj Bool p.1, simpleObj Bool p.2) := by
      have h2 := congrArg (· ≫ e₂.inv.app (simpleObj Bool p.1, simpleObj Bool p.2)) happ
      dsimp at h2
      rw [Category.assoc, Iso.hom_inv_id_app] at h2
      change η'.hom.app _ ≫ 𝟙 (G₂.obj _) = _ at h2
      rw [Category.comp_id] at h2
      exact h2
    dsimp [α]
    rw [← Category.comp_id (η'.hom.app (simpleObj (Bool × Bool) p)),
      ← G₂.map_id, ← Iso.inv_hom_id (simpleTensorIso p), G₂.map_comp,
      ← Category.assoc, ← hnat, Category.assoc, hT]
    simp only [Category.assoc]
  calc η'.hom.app Z
      = 𝟙 (G₁.obj Z) ≫ η'.hom.app Z := (Category.id_comp _).symm
    _ = (∑ q : IdxFam Z, G₁.map (projFam Z q) ≫ G₁.map (inclFam Z q)) ≫ η'.hom.app Z := by
          rw [hsumG₁]
    _ = ∑ q : IdxFam Z, G₁.map (projFam Z q) ≫ η'.hom.app (simpleObj (Bool × Bool) q.1) ≫
          G₂.map (inclFam Z q) := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Category.assoc, η'.hom.naturality (inclFam Z q)]
    _ = ∑ q : IdxFam Z, G₁.map (projFam Z q) ≫ (α q.1).hom ≫ G₂.map (inclFam Z q) := by
          simp_rw [hη'_simple]
    _ = η.hom.app Z := rfl

private lemma isDeligneTensorProduct_tensorFunctor : IsDeligneTensorProduct tensorFunctor := by
  refine ⟨tensorFunctor_biAdditiveRightExact, ?_⟩
  intro E _ _ F hF
  have : HasFiniteBiproducts E := HasFiniteBiproducts.of_hasFiniteProducts
  refine ⟨?_, ?_⟩
  · let G := liftFunctor F hF
    have hGadd : G.Additive := liftFunctor_additive F hF
    have hGcolim : PreservesFiniteColimits G := preservesFiniteColimits_of_additive G
    have hcomp : IsBiAdditiveRightExact (tensorFunctor ⋙ G) := comp_biAdditiveRightExact G
    exact ⟨G, hGadd, hGcolim, ⟨biAdditiveNatIsoOfSimple (tensorFunctor ⋙ G) F hcomp hF
      (liftFunctor_on_simple_iso F hF)⟩⟩
  · intro G₁ G₂ _ _ _ _ e₁ e₂
    exact unique_lift_iso F hF G₁ G₂ e₁ e₂

private def badObj : FamCat (Bool × Bool) :=
  Discrete.functor fun p => if p.1 = p.2 then oneVec else zeroVec

private lemma not_essSurj_tensorFunctor : ¬ tensorFunctor.EssSurj := by
  intro hsurj
  obtain ⟨⟨X, Y⟩, ⟨e⟩⟩ := hsurj.mem_essImage badObj
  have hdim : ∀ i j : Bool,
      Module.finrank k (X.obj ⟨i⟩) * Module.finrank k (Y.obj ⟨j⟩) =
        if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · have hbad : badObj.obj ⟨(i, j)⟩ = oneVec := by dsimp [badObj]; rw [if_pos hij]
      have heij : (X.obj ⟨i⟩ ⊗ Y.obj ⟨j⟩ : Vec) ≅ oneVec :=
        (e.app ⟨(i, j)⟩).trans (eqToIso hbad)
      have hfr := (FGModuleCat.isoToLinearEquiv heij).finrank_eq
      change Module.finrank k (TensorProduct k (X.obj ⟨i⟩) (Y.obj ⟨j⟩)) = Module.finrank k k at hfr
      rw [Module.finrank_tensorProduct, Module.finrank_self] at hfr
      rw [if_pos hij, hfr]
    · have hbad : badObj.obj ⟨(i, j)⟩ = zeroVec := by dsimp [badObj]; rw [if_neg hij]
      have heij : (X.obj ⟨i⟩ ⊗ Y.obj ⟨j⟩ : Vec) ≅ zeroVec :=
        (e.app ⟨(i, j)⟩).trans (eqToIso hbad)
      have hfr := (FGModuleCat.isoToLinearEquiv heij).finrank_eq
      change Module.finrank k (TensorProduct k (X.obj ⟨i⟩) (Y.obj ⟨j⟩)) =
        Module.finrank k PUnit at hfr
      rw [Module.finrank_tensorProduct, Module.finrank_zero_of_subsingleton (M := PUnit)] at hfr
      rw [if_neg hij, hfr]
  have hff := hdim false false
  have htt := hdim true true
  have hft := hdim false true
  simp at hff htt hft
  rcases hft with hX0 | hY0 <;> omega

end

end OMA.P_mo_345471

theorem OMA.solution : type_of% @OMA.S_mo_345471.main :=
  ⟨OMA.P_mo_345471.FamCat Bool, OMA.P_mo_345471.FamCat Bool,
    OMA.P_mo_345471.FamCat (Bool × Bool),
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    OMA.P_mo_345471.tensorFunctor,
    OMA.P_mo_345471.isDeligneTensorProduct_tensorFunctor,
    OMA.P_mo_345471.not_essSurj_tensorFunctor⟩
