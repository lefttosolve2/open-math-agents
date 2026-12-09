import OMAStatements.S_mo_207014

/-!
# Disproof of MathOverflow 207014

Neither the full subcategory of `Cat_E` spanned by Frobenius endofunctors (`F ⊣ S ⊣ F`) nor the
full subcategory spanned by endofunctors admitting both a left and a right adjoint (`F ⊣ S ⊣ G`)
is reflective in `Cat_E` (either 1-categorically or 2-categorically / bireflectively), in any
universe `u`.

Every reflective full subcategory of `Cat_E` is closed under equalizers and isomorphisms. Let
`Rel` be the monoid of binary relations on `ℕ`, with duplication endomorphism `sRel` copying a
relation across the two halves of a fixed bijection `phi : Bool × ℕ ≃ ℕ`, and induced permutation
endomorphism `sPerm : Equiv.Perm ℕ → Equiv.Perm ℕ`. Currying across `phi` makes `sRel`
self-adjoint (`S ⊣ S ⊣ S`), so both:
* `objA`, with objects `Equiv.Perm ℕ`, hom-sets equal to `Rel`, and endofunctor `(sPerm, sRel)`,
* `objB`, with one object, endomorphism monoid `Rel × Rel`, and endofunctor `sRel × sRel`,
lie in `isFrobenius` (and hence in `hasBothAdjoints`). The equalizer in `Cat_E` of the twisted
diagonal `r ↦ (r, (x⁻¹, y⁻¹)^* r)` and the constant-identity functor `objA ⇉ objB` is the discrete
category `objE` on `Equiv.Perm ℕ` equipped with `sPerm`. Since `Equiv.swap 1 2` is not in the image
of `sPerm`, the endofunctor of `objE` has no left adjoint (and no right adjoint), so `objE` lies
outside `hasBothAdjoints` and `isFrobenius`.
-/

namespace Mo207014

open CategoryTheory OMA.S_mo_207014

universe u

/-! ### Closure of reflective full subcategories under equalizers -/

private lemma hasBothAdjoints_of_iso {E R : CatE.{u}} (e : E ≅ R)
    (hR : hasBothAdjoints R) : hasBothAdjoints E := by
  rcases hR with ⟨F, G, ⟨adjL⟩, ⟨adjR⟩⟩
  let H : E.cat ⥤ R.cat := e.hom.1
  let K : R.cat ⥤ E.cat := e.inv.1
  have hHK : H ⋙ K = 𝟭 E.cat := congrArg Subtype.val e.hom_inv_id
  have hKH : K ⋙ H = 𝟭 R.cat := congrArg Subtype.val e.inv_hom_id
  let eqvHK : E.cat ≌ R.cat := CategoryTheory.Equivalence.mk H K (eqToIso hHK.symm) (eqToIso hKH)
  have adjHK : H ⊣ K := eqvHK.toAdjunction
  have adjKH : K ⊣ H := eqvHK.symm.toAdjunction
  have hSE : E.endo = H ⋙ R.endo ⋙ K := by
    calc E.endo = E.endo ⋙ 𝟭 E.cat := (Functor.comp_id _).symm
      _ = E.endo ⋙ (H ⋙ K) := by rw [hHK]
      _ = (E.endo ⋙ H) ⋙ K := (Functor.assoc _ _ _).symm
      _ = (H ⋙ R.endo) ⋙ K := by rw [e.hom.2]
      _ = H ⋙ R.endo ⋙ K := Functor.assoc _ _ _
  have adjL' : (H ⋙ F ⋙ K) ⊣ E.endo := by
    rw [hSE]; exact adjHK.comp (adjL.comp adjKH)
  have adjR' : E.endo ⊣ (H ⋙ G ⋙ K) := by
    rw [hSE]; exact adjHK.comp (adjR.comp adjKH)
  exact ⟨H ⋙ F ⋙ K, H ⋙ G ⋙ K, ⟨adjL'⟩, ⟨adjR'⟩⟩

private lemma reflective_equalizer_iso (P : ObjectProperty CatE.{u}) [Reflective P.ι]
    {E A B : CatE.{u}} (hA : P A) (hB : P B)
    (i : E ⟶ A) (h1 h2 : A ⟶ B) (heq : i ≫ h1 = i ≫ h2)
    (hmono : ∀ {Z : CatE.{u}} (f g : Z ⟶ E), f ≫ i = g ≫ i → f = g)
    (hlift : ∀ {Z : CatE.{u}} (f : Z ⟶ A), f ≫ h1 = f ≫ h2 → ∃ g : Z ⟶ E, g ≫ i = f) :
    ∃ R : CatE.{u}, P R ∧ Nonempty (E ≅ R) := by
  let adj := reflectorAdjunction P.ι
  let RE : P.FullSubcategory := (reflector P.ι).obj E
  let η : E ⟶ P.ι.obj RE := adj.unit.app E
  let A' : P.FullSubcategory := ⟨A, hA⟩
  let B' : P.FullSubcategory := ⟨B, hB⟩
  let r : RE ⟶ A' := (adj.homEquiv E A').symm i
  have hr : η ≫ P.ι.map r = i :=
    (adj.homEquiv_unit E A' r).symm.trans ((adj.homEquiv E A').apply_symm_apply i)
  let h1' : A' ⟶ B' := ObjectProperty.homMk h1
  let h2' : A' ⟶ B' := ObjectProperty.homMk h2
  have hrh : r ≫ h1' = r ≫ h2' := by
    apply (adj.homEquiv E B').injective
    have hL : adj.homEquiv E B' (r ≫ h1') = i ≫ h1 := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, hr]; rfl
    have hR : adj.homEquiv E B' (r ≫ h2') = i ≫ h2 := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, hr]; rfl
    exact hL.trans (heq.trans hR.symm)
  have hrh' : P.ι.map r ≫ h1 = P.ι.map r ≫ h2 := congrArg InducedCategory.Hom.hom hrh
  obtain ⟨q, hq⟩ := hlift (P.ι.map r) hrh'
  have hηq : η ≫ q = 𝟙 E :=
    hmono (η ≫ q) (𝟙 E) (by rw [Category.assoc, hq, hr, Category.id_comp])
  let qη : RE ⟶ RE := ObjectProperty.homMk (q ≫ η)
  have hqη_sub : qη = 𝟙 RE := by
    apply (adj.homEquiv E RE).injective
    have hL : adj.homEquiv E RE qη = η := by
      rw [Adjunction.homEquiv_unit]
      change η ≫ q ≫ η = η
      rw [← Category.assoc, hηq, Category.id_comp]
    have hR : adj.homEquiv E RE (𝟙 RE) = η := by
      rw [Adjunction.homEquiv_unit, Functor.map_id]; exact Category.comp_id η
    exact hL.trans hR.symm
  exact ⟨RE.obj, RE.property, ⟨{
    hom := η
    inv := q
    hom_inv_id := hηq
    inv_hom_id := congrArg InducedCategory.Hom.hom hqη_sub }⟩⟩

/-! ### Self-adjoint relation duplication on `ℕ` and the equalizer `objE ⟶ objA ⇉ objB` -/

private def phi : Bool × ℕ ≃ ℕ where
  toFun p := 2 * p.2 + cond p.1 1 0
  invFun m := (m % 2 == 1, m / 2)
  left_inv := fun ⟨b, n⟩ => by
    cases b <;> apply Prod.ext <;> dsimp
    · exact beq_false_of_ne (by omega)
    · omega
    · exact beq_iff_eq.mpr (by omega)
    · omega
  right_inv m := by
    dsimp only
    by_cases h : m % 2 = 1
    · rw [beq_iff_eq.mpr h]; dsimp; omega
    · rw [beq_false_of_ne h]; dsimp; omega

private abbrev Rel : Type := ℕ → ℕ → Prop

private def relComp (r q : Rel) : Rel := fun i k => ∃ j, r i j ∧ q j k

private lemma relComp_id_left (r : Rel) : relComp Eq r = r :=
  funext fun i => funext fun _ => propext ⟨fun ⟨_, h, hr⟩ => h ▸ hr, fun hr => ⟨i, rfl, hr⟩⟩

private lemma relComp_id_right (r : Rel) : relComp r Eq = r :=
  funext fun _ => funext fun k => propext ⟨fun ⟨_, hr, h⟩ => h ▸ hr, fun hr => ⟨k, hr, rfl⟩⟩

private lemma relComp_assoc (r q t : Rel) :
    relComp (relComp r q) t = relComp r (relComp q t) :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨_, ⟨j, a, b⟩, c⟩ => ⟨j, a, _, b, c⟩, fun ⟨j, a, _, b, c⟩ => ⟨_, ⟨j, a, b⟩, c⟩⟩

private def sRel (r : Rel) : Rel := fun m k =>
  (phi.symm m).1 = (phi.symm k).1 ∧ r (phi.symm m).2 (phi.symm k).2

private lemma sRel_id : sRel Eq = Eq :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨h1, h2⟩ => phi.symm.injective (Prod.ext h1 h2), fun h => h ▸ ⟨rfl, rfl⟩⟩

private lemma sRel_comp (r q : Rel) : sRel (relComp r q) = relComp (sRel r) (sRel q) := by
  funext m k; apply propext; constructor
  · rintro ⟨hb, j, h1, h2⟩
    exact ⟨phi ((phi.symm m).1, j), by simp [sRel, h1], by simp [sRel, hb, h2]⟩
  · rintro ⟨n, ⟨hb1, h1⟩, ⟨hb2, h2⟩⟩
    exact ⟨hb1.trans hb2, (phi.symm n).2, h1, h2⟩

private def sPerm (π : Equiv.Perm ℕ) : Equiv.Perm ℕ :=
  phi.symm.trans (((Equiv.refl Bool).prodCongr π).trans phi)

private lemma phi_symm_sPerm_symm (π : Equiv.Perm ℕ) (m : ℕ) :
    phi.symm ((sPerm π).symm m) = ((phi.symm m).1, π.symm (phi.symm m).2) := by
  simp [sPerm, Prod.map]

private lemma sPerm_ne_swap (π : Equiv.Perm ℕ) : sPerm π ≠ Equiv.swap 1 2 := by
  intro h
  have h0 : 2 * π 0 = 0 := by
    have happ := Equiv.congr_fun h 0
    have hL : sPerm π 0 = 2 * π 0 := by
      change phi ((0 % 2 == 1), π (0 / 2)) = 2 * π 0
      simp [phi]
    rw [hL, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at happ
    exact happ
  have h1 : 2 * π 0 + 1 = 2 := by
    have happ := Equiv.congr_fun h 1
    have hL : sPerm π 1 = 2 * π 0 + 1 := by
      change phi ((1 % 2 == 1), π (1 / 2)) = 2 * π 0 + 1
      simp [phi]
    rw [hL, Equiv.swap_apply_left] at happ
    exact happ
  omega

private def twistRel (x y : Equiv.Perm ℕ) (r : Rel) : Rel :=
  fun i j => r (x.symm i) (y.symm j)

private lemma sRel_twistRel (x y : Equiv.Perm ℕ) (r : Rel) :
    sRel (twistRel x y r) = twistRel (sPerm x) (sPerm y) (sRel r) := by
  funext m k; simp [sRel, twistRel, phi_symm_sPerm_symm]

private def relAdjEquiv : Rel ≃ Rel where
  toFun r i k := r (phi ((phi.symm k).1, i)) (phi.symm k).2
  invFun q m j := q (phi.symm m).2 (phi ((phi.symm m).1, j))
  left_inv r := funext fun m => funext fun j => by simp
  right_inv q := funext fun i => funext fun k => by simp

private lemma relAdj_nat_left (h g : Rel) :
    relAdjEquiv.symm (relComp h g) = relComp (sRel h) (relAdjEquiv.symm g) := by
  funext m k; apply propext; constructor
  · rintro ⟨j, hh, hg⟩
    exact ⟨phi ((phi.symm m).1, j), by simp [sRel, hh], by simp [relAdjEquiv, hg]⟩
  · rintro ⟨n, ⟨hb, hh⟩, hg⟩
    exact ⟨(phi.symm n).2, hh, by simpa [relAdjEquiv, hb] using hg⟩

private lemma relAdj_nat_right (f g : Rel) :
    relAdjEquiv (relComp f g) = relComp (relAdjEquiv f) (sRel g) := by
  funext i k; apply propext; constructor
  · rintro ⟨j, hf, hg⟩
    exact ⟨phi ((phi.symm k).1, j), by simp [relAdjEquiv, hf], by simp [sRel, hg]⟩
  · rintro ⟨n, hf, hb, hg⟩
    exact ⟨(phi.symm n).2, by simpa [relAdjEquiv, ← hb] using hf, hg⟩

private structure IsoRelObj : Type u where
  perm : Equiv.Perm ℕ

private instance : SmallCategory IsoRelObj.{u} where
  Hom _ _ := ULift.{u} Rel
  id _ := ULift.up Eq
  comp r q := ULift.up (relComp r.down q.down)
  id_comp r := ULift.ext _ _ (relComp_id_left r.down)
  comp_id r := ULift.ext _ _ (relComp_id_right r.down)
  assoc r q t := ULift.ext _ _ (relComp_assoc r.down q.down t.down)

private def sIsoFunctor : IsoRelObj.{u} ⥤ IsoRelObj.{u} where
  obj x := ⟨sPerm x.perm⟩
  map r := ULift.up (sRel r.down)
  map_id _ := ULift.ext _ _ sRel_id
  map_comp r q := ULift.ext _ _ (sRel_comp r.down q.down)

private def sIsoSelfAdj : sIsoFunctor.{u} ⊣ sIsoFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => Equiv.ulift.trans (relAdjEquiv.trans Equiv.ulift.symm)
      homEquiv_naturality_left_symm := fun h g => ULift.ext _ _ (relAdj_nat_left h.down g.down)
      homEquiv_naturality_right := fun f g => ULift.ext _ _ (relAdj_nat_right f.down g.down) }

def objA : CatE.{u} := ⟨Cat.of IsoRelObj.{u}, sIsoFunctor.{u}⟩

lemma frobA : isFrobenius objA.{u} :=
  ⟨sIsoFunctor.{u}, ⟨sIsoSelfAdj.{u}⟩, ⟨sIsoSelfAdj.{u}⟩⟩

private structure OneObj : Type u where
  mk ::

private instance : SmallCategory OneObj.{u} where
  Hom _ _ := ULift.{u} (Rel × Rel)
  id _ := ULift.up (Eq, Eq)
  comp r q := ULift.up (relComp r.down.1 q.down.1, relComp r.down.2 q.down.2)
  id_comp r := ULift.ext _ _ (Prod.ext (relComp_id_left r.down.1) (relComp_id_left r.down.2))
  comp_id r := ULift.ext _ _ (Prod.ext (relComp_id_right r.down.1) (relComp_id_right r.down.2))
  assoc r q t := ULift.ext _ _ (Prod.ext
    (relComp_assoc r.down.1 q.down.1 t.down.1) (relComp_assoc r.down.2 q.down.2 t.down.2))

private def sProdFunctor : OneObj.{u} ⥤ OneObj.{u} where
  obj _ := OneObj.mk
  map r := ULift.up (sRel r.down.1, sRel r.down.2)
  map_id _ := ULift.ext _ _ (Prod.ext sRel_id sRel_id)
  map_comp r q := ULift.ext _ _ (Prod.ext (sRel_comp r.down.1 q.down.1)
    (sRel_comp r.down.2 q.down.2))

private def sProdSelfAdj : sProdFunctor.{u} ⊣ sProdFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        Equiv.ulift.trans ((relAdjEquiv.prodCongr relAdjEquiv).trans Equiv.ulift.symm)
      homEquiv_naturality_left_symm := fun h g => ULift.ext _ _ (Prod.ext
        (relAdj_nat_left h.down.1 g.down.1) (relAdj_nat_left h.down.2 g.down.2))
      homEquiv_naturality_right := fun f g => ULift.ext _ _ (Prod.ext
        (relAdj_nat_right f.down.1 g.down.1) (relAdj_nat_right f.down.2 g.down.2)) }

def objB : CatE.{u} := ⟨Cat.of OneObj.{u}, sProdFunctor.{u}⟩

lemma frobB : isFrobenius objB.{u} :=
  ⟨sProdFunctor.{u}, ⟨sProdSelfAdj.{u}⟩, ⟨sProdSelfAdj.{u}⟩⟩

private lemma bothOfFrob {X : CatE.{u}} (h : isFrobenius X) : hasBothAdjoints X :=
  let ⟨F, hL, hR⟩ := h; ⟨F, F, hL, hR⟩

private structure DiscPerm : Type u where
  perm : Equiv.Perm ℕ

private instance : SmallCategory DiscPerm.{u} where
  Hom x y := ULift.{u} (PLift (x = y))
  id _ := ULift.up (PLift.up rfl)
  comp f g := ULift.up (PLift.up (f.down.down.trans g.down.down))

private def sDiscFunctor : DiscPerm.{u} ⥤ DiscPerm.{u} where
  obj x := ⟨sPerm x.perm⟩
  map f := ULift.up (PLift.up
    (congrArg (fun z : DiscPerm.{u} => (⟨sPerm z.perm⟩ : DiscPerm.{u})) f.down.down))

private def objE : CatE.{u} := ⟨Cat.of DiscPerm.{u}, sDiscFunctor.{u}⟩

private lemma not_hasBothAdjoints_objE : ¬ hasBothAdjoints objE.{u} := by
  rintro ⟨F, _, ⟨adjL⟩, _⟩
  let x₀ : DiscPerm.{u} := ⟨Equiv.swap 1 2⟩
  have h : x₀ = sDiscFunctor.{u}.obj (F.obj x₀) := (adjL.unit.app x₀).down.down
  exact sPerm_ne_swap (F.obj x₀).perm (congrArg DiscPerm.perm h).symm

private def funEA : DiscPerm.{u} ⥤ IsoRelObj.{u} where
  obj x := ⟨x.perm⟩
  map _ := ULift.up Eq
  map_id _ := rfl
  map_comp _ _ := ULift.ext _ _ (relComp_id_left Eq).symm

private def incEA : objE.{u} ⟶ objA.{u} :=
  ⟨funEA.{u}, Functor.ext (fun _ => rfl) (fun _ _ _ => congrArg ULift.up.{u}
    (sRel_id.symm.trans ((relComp_id_right (sRel Eq)).symm.trans (relComp_id_left _).symm)))⟩

private def funH1 : IsoRelObj.{u} ⥤ OneObj.{u} where
  obj _ := OneObj.mk
  map {x y} r := ULift.up (r.down, twistRel x.perm y.perm r.down)
  map_id x := ULift.ext _ _ (Prod.ext rfl
    (funext fun i => funext fun j => propext x.perm.symm.injective.eq_iff))
  map_comp {x y z} r q := ULift.ext _ _ (Prod.ext rfl
    (funext fun i => funext fun k => propext
      ⟨fun ⟨j, hr, hq⟩ => ⟨y.perm j,
        by simpa [twistRel] using hr, by simpa [twistRel] using hq⟩,
       fun ⟨j, hr, hq⟩ => ⟨y.perm.symm j, hr, hq⟩⟩))

private def homH1 : objA.{u} ⟶ objB.{u} :=
  ⟨funH1.{u}, Functor.ext (fun _ => rfl) (fun {x y} r => congrArg ULift.up.{u} (Prod.ext
      ((relComp_id_right _).symm.trans (relComp_id_left _).symm)
      ((sRel_twistRel x.perm y.perm r.down).symm.trans
        ((relComp_id_right _).symm.trans (relComp_id_left _).symm))))⟩

private def funH2 : IsoRelObj.{u} ⥤ OneObj.{u} where
  obj _ := OneObj.mk
  map _ := ULift.up (Eq, Eq)
  map_id _ := rfl
  map_comp _ _ := ULift.ext _ _ (Prod.ext (relComp_id_left Eq).symm (relComp_id_left Eq).symm)

private def homH2 : objA.{u} ⟶ objB.{u} :=
  ⟨funH2.{u}, Functor.ext (fun _ => rfl) (fun _ _ _ => congrArg ULift.up.{u} (Prod.ext
    (sRel_id.symm.trans ((relComp_id_right (sRel Eq)).symm.trans (relComp_id_left _).symm))
    (sRel_id.symm.trans ((relComp_id_right (sRel Eq)).symm.trans (relComp_id_left _).symm))))⟩

private lemma eq_H1_H2 {x y : IsoRelObj.{u}} {r : x ⟶ y}
    (h : funH1.{u}.map r = funH2.{u}.map r) :
    x = y ∧ r = ULift.up Eq := by
  have hpair : (r.down, twistRel x.perm y.perm r.down) = (Eq, Eq) := congrArg ULift.down h
  have hr : r.down = Eq := congrArg Prod.fst hpair
  have htw : twistRel x.perm y.perm Eq = Eq := hr ▸ congrArg Prod.snd hpair
  have hxy : x.perm = y.perm := by
    apply Equiv.symm_bijective.injective
    ext i
    have hi : (x.perm.symm i = y.perm.symm i) = (i = i) := congrFun (congrFun htw i) i
    exact hi.symm.mp rfl
  cases x; cases y; cases hxy
  exact ⟨rfl, ULift.ext _ _ hr⟩

private lemma incEA_comp : incEA.{u} ≫ homH1.{u} = incEA.{u} ≫ homH2.{u} := by
  apply Subtype.ext
  change funEA.{u} ⋙ funH1.{u} = funEA.{u} ⋙ funH2.{u}
  refine Functor.ext (fun _ => rfl) (fun {x y} f => ?_)
  cases f.down.down
  have htw : twistRel x.perm x.perm Eq = Eq :=
    funext fun _ => funext fun _ => propext x.perm.symm.injective.eq_iff
  exact congrArg ULift.up.{u} (Prod.ext
    ((relComp_id_right Eq).symm.trans (relComp_id_left _).symm)
    (htw.trans ((relComp_id_right Eq).symm.trans (relComp_id_left _).symm)))

private lemma incEA_mono {Z : CatE.{u}} (f g : Z ⟶ objE.{u})
    (h : f ≫ incEA.{u} = g ≫ incEA.{u}) : f = g := by
  apply Subtype.ext
  have hf : f.1 ⋙ funEA.{u} = g.1 ⋙ funEA.{u} := congrArg Subtype.val h
  refine Functor.ext (fun z => ?_) (fun _ _ _ =>
      ULift.ext _ _ (congrArg PLift.up (Subsingleton.elim _ _)))
  have hz : (f.1.obj z).perm = (g.1.obj z).perm :=
    congrArg IsoRelObj.perm (Functor.congr_obj hf z)
  cases hfz : f.1.obj z; cases hgz : g.1.obj z
  rw [hfz, hgz] at hz; exact congrArg DiscPerm.mk hz

private lemma incEA_lift {Z : CatE.{u}} (f : Z ⟶ objA.{u})
    (h : f ≫ homH1.{u} = f ≫ homH2.{u}) :
    ∃ g : Z ⟶ objE.{u}, g ≫ incEA.{u} = f := by
  have hf : f.1 ⋙ funH1.{u} = f.1 ⋙ funH2.{u} := congrArg Subtype.val h
  have hmap : ∀ {z1 z2 : Z.cat} (k : z1 ⟶ z2),
      f.1.obj z1 = f.1.obj z2 ∧ f.1.map k = ULift.up Eq := fun k => by
    have hk : funH1.{u}.map (f.1.map k) =
        eqToHom rfl ≫ funH2.{u}.map (f.1.map k) ≫ eqToHom rfl := Functor.congr_hom hf k
    rw [eqToHom_refl, Category.id_comp, Category.comp_id] at hk
    exact eq_H1_H2 hk
  let G : Z.cat ⥤ DiscPerm.{u} :=
    { obj := fun z => ⟨(f.1.obj z).perm⟩
      map := fun k => ULift.up (PLift.up
        (congrArg (fun w : IsoRelObj.{u} => (⟨w.perm⟩ : DiscPerm.{u})) (hmap k).1)) }
  have hcomm : Z.endo ⋙ G = G ⋙ sDiscFunctor.{u} :=
    Functor.ext (fun z => congrArg (fun w : IsoRelObj.{u} => (⟨w.perm⟩ : DiscPerm.{u}))
      (Functor.congr_obj f.2 z)) (fun _ _ _ =>
      ULift.ext _ _ (congrArg PLift.up (Subsingleton.elim _ _)))
  refine ⟨⟨G, hcomm⟩, Subtype.ext ?_⟩
  change G ⋙ funEA.{u} = f.1
  have hobj_eq : ∀ z : Z.cat, (G ⋙ funEA.{u}).obj z = f.1.obj z := fun z => by
    cases hfz : f.1.obj z; change (⟨(f.1.obj z).perm⟩ : IsoRelObj.{u}) = _; rw [hfz]
  refine Functor.ext hobj_eq (fun {z1 z2} k => ?_)
  rcases hmap k with ⟨_, hk⟩
  have h1 : eqToHom (hobj_eq z1) = ULift.up Eq := by cases hobj_eq z1; rfl
  have h2 : eqToHom (hobj_eq z2).symm = ULift.up Eq := by cases hobj_eq z2; rfl
  change ULift.up Eq = eqToHom (hobj_eq z1) ≫ f.1.map k ≫ eqToHom (hobj_eq z2).symm
  rw [h1, h2, hk]
  exact congrArg ULift.up.{u}
    ((relComp_id_left (relComp Eq Eq)).trans (relComp_id_left Eq)).symm

lemma not_reflective (P : ObjectProperty CatE.{u})
    (hA : P objA.{u}) (hB : P objB.{u})
    (hsub : ∀ X, P X → hasBothAdjoints X) : ¬ Nonempty (Reflective P.ι) := by
  rintro ⟨hRefl⟩
  obtain ⟨R, hR, ⟨e⟩⟩ := @reflective_equalizer_iso P hRefl _ _ _ hA hB
    incEA.{u} homH1.{u} homH2.{u} incEA_comp (fun f g => incEA_mono f g)
    (fun f => incEA_lift f)
  exact not_hasBothAdjoints_objE (hasBothAdjoints_of_iso e (hsub R hR))

lemma not_frob : ¬ Nonempty (Reflective isFrobenius.{u}.ι) :=
  not_reflective isFrobenius.{u} frobA frobB (fun _ => bothOfFrob)

lemma not_both : ¬ Nonempty (Reflective hasBothAdjoints.{u}.ι) :=
  not_reflective hasBothAdjoints.{u} (bothOfFrob frobA) (bothOfFrob frobB) (fun _ h => h)

/-! ### Disproof of 2-categorical bireflectivity via invertible binary relations -/

private structure RelOne : Type u where
  mk ::

private instance : SmallCategory RelOne.{u} where
  Hom _ _ := ULift.{u} Rel
  id _ := ULift.up Eq
  comp r q := ULift.up (relComp r.down q.down)
  id_comp r := ULift.ext _ _ (relComp_id_left r.down)
  comp_id r := ULift.ext _ _ (relComp_id_right r.down)
  assoc r q t := ULift.ext _ _ (relComp_assoc r.down q.down t.down)

private def sRelFunctor : RelOne.{u} ⥤ RelOne.{u} where
  obj _ := RelOne.mk
  map r := ULift.up (sRel r.down)
  map_id _ := ULift.ext _ _ sRel_id
  map_comp r q := ULift.ext _ _ (sRel_comp r.down q.down)

private def sRelSelfAdj : sRelFunctor.{u} ⊣ sRelFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => Equiv.ulift.trans (relAdjEquiv.trans Equiv.ulift.symm)
      homEquiv_naturality_left_symm := fun h g => ULift.ext _ _ (relAdj_nat_left h.down g.down)
      homEquiv_naturality_right := fun f g => ULift.ext _ _ (relAdj_nat_right f.down g.down) }

private def objRel : CatE.{u} := ⟨Cat.of RelOne.{u}, sRelFunctor.{u}⟩

private lemma frobRel : isFrobenius objRel.{u} :=
  ⟨sRelFunctor.{u}, ⟨sRelSelfAdj.{u}⟩, ⟨sRelSelfAdj.{u}⟩⟩

private def graphRel (π : Equiv.Perm ℕ) : Rel := fun i j => π i = j

private lemma graphRel_comp (π₁ π₂ : Equiv.Perm ℕ) :
    relComp (graphRel π₁) (graphRel π₂) = graphRel (π₁.trans π₂) :=
  funext fun i => funext fun k => propext
    ⟨fun ⟨_, h1, h2⟩ => by dsimp [graphRel] at h1 h2 ⊢; rw [h1]; exact h2,
     fun h => ⟨π₁ i, rfl, h⟩⟩

private lemma sRel_graphRel (π : Equiv.Perm ℕ) : sRel (graphRel π) = graphRel (sPerm π) := by
  funext m k; apply propext; constructor
  · rintro ⟨hb, hr⟩
    apply phi.symm.injective
    change phi.symm (phi ((phi.symm m).1, π (phi.symm m).2)) = phi.symm k
    rw [phi.symm_apply_apply]; exact Prod.ext hb hr
  · rintro rfl
    change (phi.symm m).1 = (phi.symm (phi ((phi.symm m).1, π (phi.symm m).2))).1 ∧
      π (phi.symm m).2 = (phi.symm (phi ((phi.symm m).1, π (phi.symm m).2))).2
    rw [phi.symm_apply_apply]; exact ⟨rfl, rfl⟩

private lemma exists_perm_of_rel_inv {r q : Rel} (hrq : relComp r q = Eq)
    (hqr : relComp q r = Eq) : ∃ π : Equiv.Perm ℕ, r = graphRel π := by
  have hmem_rq : ∀ i k, (∃ j, r i j ∧ q j k) ↔ i = k := fun i k =>
    iff_of_eq (congrFun (congrFun hrq i) k)
  have hmem_qr : ∀ j l, (∃ i, q j i ∧ r i l) ↔ j = l := fun j l =>
    iff_of_eq (congrFun (congrFun hqr j) l)
  have hrq_imp : ∀ {i j}, r i j → q j i := fun {i j} hij => by
    obtain ⟨i₀, hji₀, _⟩ := (hmem_qr j j).mpr rfl
    have hii₀ : i = i₀ := (hmem_rq i i₀).mp ⟨j, hij, hji₀⟩
    exact hii₀ ▸ hji₀
  have hqr_imp : ∀ {j i}, q j i → r i j := fun {j i} hji => by
    obtain ⟨j₀, hij₀, _⟩ := (hmem_rq i i).mpr rfl
    have hjj₀ : j = j₀ := (hmem_qr j j₀).mp ⟨i, hji, hij₀⟩
    exact hjj₀ ▸ hij₀
  have htot_r : ∀ i, ∃ j, r i j := fun i =>
    let ⟨j, hij, _⟩ := (hmem_rq i i).mpr rfl; ⟨j, hij⟩
  have htot_q : ∀ j, ∃ i, q j i := fun j =>
    let ⟨i, hji, _⟩ := (hmem_qr j j).mpr rfl; ⟨i, hji⟩
  refine ⟨{
    toFun := fun i => (htot_r i).choose
    invFun := fun j => (htot_q j).choose
    left_inv := fun i => (hmem_rq _ i).mp
      ⟨(htot_r i).choose, hqr_imp (htot_q _).choose_spec, hrq_imp (htot_r i).choose_spec⟩
    right_inv := fun j => (hmem_qr _ j).mp
      ⟨(htot_q j).choose, hrq_imp (htot_r _).choose_spec,
       hqr_imp (htot_q j).choose_spec⟩ }, ?_⟩
  funext i j; apply propext
  exact ⟨fun hij => (hmem_qr _ j).mp ⟨i, hrq_imp (htot_r i).choose_spec, hij⟩,
    fun h => h ▸ (htot_r i).choose_spec⟩

private lemma graphRel_injective {π₁ π₂ : Equiv.Perm ℕ} (h : graphRel π₁ = graphRel π₂) :
    π₁ = π₂ :=
  Equiv.ext fun i => (iff_of_eq (congrFun (congrFun h i) (π₂ i))).mpr rfl

private def constRel (X : CatE.{u}) : PseudoHom X objRel.{u} where
  functor :=
    { obj := fun _ => RelOne.mk
      map := fun _ => ULift.up Eq
      map_id := fun _ => rfl
      map_comp := fun _ _ => ULift.ext _ _ (relComp_id_left Eq).symm }
  comm := NatIso.ofComponents (fun _ => Iso.refl RelOne.mk)
    (fun _ => congrArg ULift.up.{u}
      ((relComp_id_right Eq).trans (sRel_id.symm.trans (relComp_id_left _).symm)))

private lemma not_bireflective (P : ObjectProperty CatE.{u}) (hRel : P objRel.{u})
    (hsub : ∀ X, P X → hasBothAdjoints X) : ¬ IsBireflective P := by
  intro hBi
  obtain ⟨R, hR, η, hEqv⟩ := hBi objE.{u}
  have : (η.precomp objRel.{u}).IsEquivalence := hEqv objRel.{u} hRel
  let k : PseudoHom R objRel.{u} := constRel R
  let ek : PseudoHom objE.{u} objRel.{u} := (η.precomp objRel.{u}).obj k
  have hek_comm : ∀ x : DiscPerm.{u}, ek.comm.hom.app x = ULift.up Eq := fun x => by
    have h1 : ek.comm.hom.app x =
        k.functor.map (η.comm.hom.app x) ≫ k.comm.hom.app (η.functor.obj x) :=
      (Category.id_comp _).trans
        (congrArg (k.functor.map (η.comm.hom.app x) ≫ ·)
          ((Category.id_comp _).trans (Category.comp_id _)))
    exact h1.trans (congrArg ULift.up.{u} (relComp_id_left Eq))
  let ωHom : ek ⟶ ek :=
    ⟨{ app := fun x => ULift.up (graphRel x.perm)
       naturality := fun {x y} f => by
         cases f.down.down
         exact ULift.ext _ _ ((relComp_id_left _).trans (relComp_id_right _).symm) },
     fun x => by
       change ek.comm.hom.app x ≫ ULift.up (sRel (graphRel x.perm)) =
         ULift.up (graphRel (sPerm x.perm)) ≫ ek.comm.hom.app (sDiscFunctor.{u}.obj x)
       rw [hek_comm x, hek_comm (sDiscFunctor.{u}.obj x)]
       exact congrArg ULift.up.{u} ((relComp_id_left _).trans
         ((sRel_graphRel x.perm).trans (relComp_id_right _).symm))⟩
  let ωInv : ek ⟶ ek :=
    ⟨{ app := fun x => ULift.up (graphRel x.perm.symm)
       naturality := fun {x y} f => by
         cases f.down.down
         exact ULift.ext _ _ ((relComp_id_left _).trans (relComp_id_right _).symm) },
     fun x => by
       change ek.comm.hom.app x ≫ ULift.up (sRel (graphRel x.perm.symm)) =
         ULift.up (graphRel (sPerm x.perm).symm) ≫ ek.comm.hom.app (sDiscFunctor.{u}.obj x)
       rw [hek_comm x, hek_comm (sDiscFunctor.{u}.obj x)]
       have hsymm : sPerm x.perm.symm = (sPerm x.perm).symm :=
         Equiv.ext fun m => by simp [sPerm, Prod.map]
       exact congrArg ULift.up.{u} ((relComp_id_left _).trans
         ((sRel_graphRel x.perm.symm).trans
           ((congrArg graphRel hsymm).trans (relComp_id_right _).symm)))⟩
  have hgraph_refl : graphRel (Equiv.refl ℕ) = Eq := rfl
  have hω1 : ωHom ≫ ωInv = 𝟙 ek := Subtype.ext (NatTrans.ext (funext fun x =>
    congrArg ULift.up.{u} ((graphRel_comp x.perm x.perm.symm).trans
      ((congrArg graphRel x.perm.self_trans_symm).trans hgraph_refl))))
  have hω2 : ωInv ≫ ωHom = 𝟙 ek := Subtype.ext (NatTrans.ext (funext fun x =>
    congrArg ULift.up.{u} ((graphRel_comp x.perm.symm x.perm).trans
      ((congrArg graphRel x.perm.symm_trans_self).trans hgraph_refl))))
  let ff := (η.precomp objRel.{u}).asEquivalence.fullyFaithfulFunctor
  let ΩHom : k ⟶ k := ff.preimage ωHom
  let ΩInv : k ⟶ k := ff.preimage ωInv
  have hmap1 : (η.precomp objRel.{u}).map ΩHom = ωHom := ff.map_preimage ωHom
  have hmap2 : (η.precomp objRel.{u}).map ΩInv = ωInv := ff.map_preimage ωInv
  have hΩ1 : ΩHom ≫ ΩInv = 𝟙 k := ff.map_injective (by
    change (η.precomp objRel.{u}).map (ΩHom ≫ ΩInv) = (η.precomp objRel.{u}).map (𝟙 k)
    rw [Functor.map_comp, Functor.map_id, hmap1, hmap2, hω1])
  have hΩ2 : ΩInv ≫ ΩHom = 𝟙 k := ff.map_injective (by
    change (η.precomp objRel.{u}).map (ΩInv ≫ ΩHom) = (η.precomp objRel.{u}).map (𝟙 k)
    rw [Functor.map_comp, Functor.map_id, hmap2, hmap1, hω2])
  have hperm : ∀ z : R.cat, ∃ π : Equiv.Perm ℕ, (ΩHom.1.app z).down = graphRel π := fun z =>
    exists_perm_of_rel_inv
      (congrArg (fun α : k ⟶ k => (α.1.app z).down) hΩ1)
      (congrArg (fun α : k ⟶ k => (α.1.app z).down) hΩ2)
  let πOf : R.cat → Equiv.Perm ℕ := fun z => (hperm z).choose
  have hπ : ∀ z : R.cat, (ΩHom.1.app z).down = graphRel (πOf z) := fun z => (hperm z).choose_spec
  have hπ_hom : ∀ {z1 z2 : R.cat} (_ : z1 ⟶ z2), πOf z1 = πOf z2 := fun {z1 z2} f => by
    have hnat : relComp Eq (ΩHom.1.app z2).down = relComp (ΩHom.1.app z1).down Eq :=
      congrArg (fun r : ULift.{u} Rel => r.down) (ΩHom.1.naturality f)
    rw [relComp_id_left, relComp_id_right, hπ z1, hπ z2] at hnat
    exact graphRel_injective hnat.symm
  have hπ_endo : ∀ z : R.cat, πOf (R.endo.obj z) = sPerm (πOf z) := fun z => by
    have hcoh : relComp Eq (sRel (ΩHom.1.app z).down) =
        relComp (ΩHom.1.app (R.endo.obj z)).down Eq :=
      congrArg (fun r : ULift.{u} Rel => r.down) (ΩHom.2 z)
    rw [relComp_id_left, relComp_id_right, hπ z, hπ (R.endo.obj z), sRel_graphRel] at hcoh
    exact graphRel_injective hcoh.symm
  have hπ_η : ∀ x : DiscPerm.{u}, πOf (η.functor.obj x) = x.perm := fun x => by
    have happ : (ΩHom.1.app (η.functor.obj x)).down = graphRel x.perm :=
      congrArg (fun α : ek ⟶ ek => (α.1.app x).down) (ff.map_preimage ωHom)
    rw [hπ] at happ
    exact graphRel_injective happ
  rcases hsub R hR with ⟨F, _, ⟨adjL⟩, _⟩
  let x₀ : DiscPerm.{u} := ⟨Equiv.swap 1 2⟩
  let z₀ : R.cat := η.functor.obj x₀
  have hstep : πOf z₀ = sPerm (πOf (F.obj z₀)) :=
    (hπ_hom (adjL.unit.app z₀)).trans (hπ_endo (F.obj z₀))
  rw [hπ_η x₀] at hstep
  exact sPerm_ne_swap (πOf (F.obj z₀)) hstep.symm

lemma not_birefl_frob : ¬ IsBireflective isFrobenius.{u} :=
  not_bireflective isFrobenius.{u} frobRel (fun _ => bothOfFrob)

lemma not_birefl_both : ¬ IsBireflective hasBothAdjoints.{u} :=
  not_bireflective hasBothAdjoints.{u} (bothOfFrob frobRel) (fun _ h => h)

end Mo207014

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207014.main) := fun h =>
  h.elim Mo207014.not_frob fun h =>
    h.elim Mo207014.not_both fun h =>
      h.elim Mo207014.not_birefl_frob Mo207014.not_birefl_both
