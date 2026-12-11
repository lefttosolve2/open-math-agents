import OMAStatements.S_mo_449461

open CategoryTheory CategoryTheory.Limits OMA.S_mo_449461

namespace OMA.S_mo_449461_Proof

universe w v u

private lemma compact_leftAdjoint {C D : Type u} [Category.{v} C] [Category.{v} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (hR : ContinuousSums.{w} R)
    {A : C} (hA : Compact.{w} A) : Compact.{w} (L.obj A) := by
  intro I Y c hc f
  obtain ⟨hcR⟩ := hR I Y c hc
  obtain ⟨s, hs⟩ := hA I (fun i => R.obj (Y i)) (Cofan.mk (R.obj c.pt) (fun i => R.map (c.inj i)))
    hcR (adj.homEquiv A c.pt f)
  refine ⟨s, fun T g h hgh => ?_⟩
  apply (adj.homEquiv A T).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  apply hs (R.obj T) (R.map g) (R.map h)
  intro i hi
  change R.map (c.inj i) ≫ R.map g = R.map (c.inj i) ≫ R.map h
  rw [← R.map_comp, ← R.map_comp, hgh i hi]

private lemma compact_biprod {X : Type u} [Category.{v} X] [Preadditive X] [HasBinaryBiproducts X]
    {A B : X} (hA : Compact.{w} A) (hB : Compact.{w} B) : Compact.{w} (A ⊞ B) := by
  classical
  intro I Y c hc f
  obtain ⟨s₁, hs₁⟩ := hA I Y c hc (biprod.inl ≫ f)
  obtain ⟨s₂, hs₂⟩ := hB I Y c hc (biprod.inr ≫ f)
  refine ⟨s₁ ∪ s₂, fun T g h hgh => ?_⟩
  apply biprod.hom_ext'
  · rw [← Category.assoc, ← Category.assoc]
    exact hs₁ T g h (fun i hi => hgh i (Finset.mem_union_left s₂ hi))
  · rw [← Category.assoc, ← Category.assoc]
    exact hs₂ T g h (fun i hi => hgh i (Finset.mem_union_right s₁ hi))

end OMA.S_mo_449461_Proof

theorem OMA.solution : type_of% @OMA.S_mo_449461.main := by
  intro U Z X _ _ _ _ _ _ _ _ _ _ _ _ _ jBang jStar iStar iShriek
    adjJ adjI hJsum hIsum isoJ isoI hdet a b ha hb hga hgb
  constructor
  · exact OMA.S_mo_449461_Proof.compact_biprod
      (OMA.S_mo_449461_Proof.compact_leftAdjoint adjJ hJsum ha)
      (OMA.S_mo_449461_Proof.compact_leftAdjoint adjI hIsum hb)
  · intro M hM
    apply hdet M
    · apply hga (jStar.obj M)
      intro n
      refine ⟨fun u v => ?_⟩
      let u' : jBang.obj a ⟶ M⟦n⟧ := (adjJ.homEquiv a (M⟦n⟧)).symm (u ≫ (isoJ M n).inv)
      let v' : jBang.obj a ⟶ M⟦n⟧ := (adjJ.homEquiv a (M⟦n⟧)).symm (v ≫ (isoJ M n).inv)
      have h1 : biprod.fst ≫ u' = biprod.fst ≫ v' :=
        @Subsingleton.elim _ (hM n) (biprod.fst ≫ u') (biprod.fst ≫ v')
      have h2 : u' = v' := by
        simpa [Category.assoc] using congrArg (fun k => biprod.inl ≫ k) h1
      have h3 : u ≫ (isoJ M n).inv = v ≫ (isoJ M n).inv :=
        (adjJ.homEquiv a (M⟦n⟧)).symm.injective h2
      simpa [Category.assoc] using congrArg (fun k => k ≫ (isoJ M n).hom) h3
    · apply hgb (iShriek.obj M)
      intro n
      refine ⟨fun u v => ?_⟩
      let u' : iStar.obj b ⟶ M⟦n⟧ := (adjI.homEquiv b (M⟦n⟧)).symm (u ≫ (isoI M n).inv)
      let v' : iStar.obj b ⟶ M⟦n⟧ := (adjI.homEquiv b (M⟦n⟧)).symm (v ≫ (isoI M n).inv)
      have h1 : biprod.snd ≫ u' = biprod.snd ≫ v' :=
        @Subsingleton.elim _ (hM n) (biprod.snd ≫ u') (biprod.snd ≫ v')
      have h2 : u' = v' := by
        simpa [Category.assoc] using congrArg (fun k => biprod.inr ≫ k) h1
      have h3 : u ≫ (isoI M n).inv = v ≫ (isoI M n).inv :=
        (adjI.homEquiv b (M⟦n⟧)).symm.injective h2
      simpa [Category.assoc] using congrArg (fun k => k ≫ (isoI M n).hom) h3
