import OMAStatements.S_mo_242568

/-!
Lozio. A minimal principal ideal turns pairwise equalization into
simultaneous equalization. We only take a single equalizer of schemes.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_242568

namespace Lozio

universe u

variable {X : LocallyRingedSpace.{u}} {S : Scheme.{u}} {f : X ⟶ U.obj S}

lemma unit_mem (f : X ⟶ U.obj S) : 𝟙 S ∈ stabilizer f := by
  change f ≫ U.map (𝟙 S) = f
  rw [U.map_id,Category.comp_id]

lemma compose_mem {r s : S ⟶ S} (hr : r ∈ stabilizer f) (hs : s ∈ stabilizer f) :
    r ≫ s ∈ stabilizer f := by
  change f ≫ U.map r = f at hr
  change f ≫ U.map (r ≫ s) = f
  rw [U.map_comp,← Category.assoc,hr]
  exact hs

lemma necessary (w : Weak f) (h : Schemifiable X) :
    PairTest f ∧ ∃ e, MinimalGenerator f e := by
  obtain ⟨Y,i,hi⟩ := h
  obtain ⟨a,ha⟩ := (hi S f).exists
  obtain ⟨b,hb⟩ := w Y i
  let e := b ≫ a
  have he : e ∈ stabilizer f := by
    change f ≫ U.map (b ≫ a) = f
    rw [U.map_comp,← Category.assoc,hb,ha]
  have eq (T : Scheme.{u}) (g h : S ⟶ T) (agree : f ≫ U.map g = f ≫ U.map h) :
      e ≫ g = e ≫ h := by
    have hu : a ≫ g = a ≫ h := by
      apply (hi T (f ≫ U.map h)).unique
      · rw [U.map_comp,← Category.assoc,ha,agree]
      · rw [U.map_comp,← Category.assoc,ha]
    unfold e
    rw [Category.assoc,Category.assoc,hu]
  refine ⟨fun T g h hag => ⟨e,he,eq T g h hag⟩,e,he,?_⟩
  intro z hz _ r hr
  obtain ⟨v,hv,rfl⟩ := hr
  have hez : e ≫ z = e := by
    have hh := eq S z (𝟙 S)
      (Eq.trans (show f ≫ U.map z = f from hz) (show f ≫ U.map (𝟙 S) = f from unit_mem f).symm)
    rwa [Category.comp_id] at hh
  exact ⟨v ≫ e,compose_mem hv he,by rw [Category.assoc,hez]⟩

lemma simultaneous (ht : PairTest f) {e : S ⟶ S} (he : MinimalGenerator f e)
    (T : Scheme.{u}) (g h : S ⟶ T) (agree : f ≫ U.map g = f ≫ U.map h) :
    e ≫ g = e ≫ h := by
  have fe : f ≫ U.map e = f := he.1
  obtain ⟨z,hz,hzh⟩ := ht T (e ≫ g) (e ≫ h) (by
    rw [U.map_comp,U.map_comp,← Category.assoc,← Category.assoc,fe,agree])
  have sub : principal f (z ≫ e) ⊆ principal f e := by
    rintro r ⟨v,hv,rfl⟩
    exact ⟨v ≫ z,compose_mem hv hz,Category.assoc _ _ _⟩
  obtain ⟨w,_,hw⟩ := he.2 (z ≫ e) (compose_mem hz he.1) sub
    (show e ∈ principal f e from ⟨𝟙 S,unit_mem f,Category.id_comp e⟩)
  calc
    e ≫ g = (w ≫ z ≫ e) ≫ g := by rw [hw]
    _ = (w ≫ z ≫ e) ≫ h := by simp only [Category.assoc,hzh]
    _ = e ≫ h := by rw [hw]

lemma construct (w : Weak f) (ht : PairTest f) (e : S ⟶ S) (he : MinimalGenerator f e) :
    e ≫ e = e ∧ ∃ i : X ⟶ U.obj (equalizer e (𝟙 S)),
      i ≫ U.map (equalizer.ι e (𝟙 S)) = f ∧ Universal i := by
  have fe : f ≫ U.map e = f := he.1
  have idem : e ≫ e = e ≫ 𝟙 S := simultaneous ht he S e (𝟙 S)
    (fe.trans (show f ≫ U.map (𝟙 S) = f from unit_mem f).symm)
  let Y := equalizer e (𝟙 S)
  let a : Y ⟶ S := equalizer.ι e (𝟙 S)
  let b : S ⟶ Y := equalizer.lift e idem
  have hba : b ≫ a = e := equalizer.lift_ι _ _
  have hab : a ≫ b = 𝟙 Y := by
    apply equalizer.hom_ext
    change (a ≫ b) ≫ a = 𝟙 Y ≫ a
    rw [Category.assoc,hba,Category.id_comp]
    exact (equalizer.condition e (𝟙 S)).trans (Category.comp_id a)
  let i := f ≫ U.map b
  have hi : i ≫ U.map a = f := by
    unfold i
    rw [Category.assoc,← U.map_comp,hba,fe]
  refine ⟨idem.trans (Category.comp_id e),i,hi,?_⟩
  intro T g
  obtain ⟨v,hv⟩ := w T g
  have hex : i ≫ U.map (a ≫ v) = g := by rw [U.map_comp,← Category.assoc,hi,hv]
  refine ⟨a ≫ v,hex,?_⟩
  intro j hj
  have hh : e ≫ b ≫ j = e ≫ b ≫ (a ≫ v) := by
    apply simultaneous ht he
    rw [U.map_comp,U.map_comp,← Category.assoc,← Category.assoc]
    exact hj.trans hex.symm
  have kill (r : Y ⟶ T) : a ≫ e ≫ b ≫ r = r := by
    have ha : a ≫ e = a := (equalizer.condition e (𝟙 S)).trans (Category.comp_id a)
    rw [← Category.assoc,ha,← Category.assoc,hab,Category.id_comp]
  calc
    j = a ≫ e ≫ b ≫ j := (kill j).symm
    _ = a ≫ e ≫ b ≫ (a ≫ v) := by rw [hh]
    _ = a ≫ v := kill _

lemma iff_test (w : Weak f) :
    Schemifiable X ↔ PairTest f ∧ ∃ e, MinimalGenerator f e := by
  refine ⟨necessary w,?_⟩
  rintro ⟨ht,e,he⟩
  obtain ⟨i,_,hi⟩ := (construct w ht e he).2
  exact ⟨_,i,hi⟩

end Lozio

theorem OMA.solution : type_of% @OMA.S_mo_242568.main := by
  intro X
  constructor
  · constructor
    · rintro ⟨S,f,hf⟩
      have hw : Weak f := fun T g => (hf T g).exists
      exact ⟨S,f,hw,Lozio.necessary hw ⟨S,f,hf⟩⟩
    · rintro ⟨S,f,hw,h⟩
      exact (Lozio.iff_test hw).mpr h
  · intro S f hw
    refine ⟨Lozio.iff_test hw,?_,Lozio.construct hw⟩
    intro fin
    refine ⟨fun h => (Lozio.necessary hw h).1,fun ht => ?_⟩
    obtain ⟨e,he⟩ := Set.Finite.exists_minimalFor (principal f) (stabilizer f) fin
      ⟨𝟙 S,Lozio.unit_mem f⟩
    exact (Lozio.iff_test hw).mpr ⟨ht,e,he.1,fun z hz h => he.2 hz h⟩
