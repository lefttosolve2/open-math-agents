import OMAStatements.S_mo_386702
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_386702

theorem OMA.solution : type_of% @OMA.S_mo_386702.main := by
  intro C _ _ O A dom cod m hd hc α lm rm
  have part1 : ∀ (W : C) (f g h : W ⟶ A) (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom),
      tripleL dom cod f g h hfg hgh ≫ α.hom = tripleR dom cod f g h hfg hgh := by
    intro W f g h hfg hgh
    apply pullback.hom_ext
    · simp only [α, tripleL, tripleR, Category.assoc, pullbackAssoc_hom_fst]
      erw [pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
    · apply pullback.hom_ext
      · simp only [α, tripleL, tripleR, Category.assoc, pullbackAssoc_hom_snd_fst]
        erw [pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          pullback.lift_fst]
      · simp only [α, tripleL, tripleR, Category.assoc, pullbackAssoc_hom_snd_snd]
        erw [pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
  refine ⟨part1, (Iso.inv_comp_eq α).symm, ?_⟩
  constructor
  · intro heq W f g h hfg hgh
    rw [heq, ← Category.assoc, part1]
  · intro H
    have c1 : (l12 dom cod ≫ pullback.fst cod dom) ≫ cod =
        (l12 dom cod ≫ pullback.snd cod dom) ≫ dom := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have c2 : (l12 dom cod ≫ pullback.snd cod dom) ≫ cod = l3 dom cod ≫ dom := by
      rw [Category.assoc]; exact pullback.condition
    have hid : tripleL dom cod _ _ _ c1 c2 = 𝟙 _ := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [tripleL, Category.assoc, Category.id_comp]
          erw [pullback.lift_fst_assoc, pullback.lift_fst]
        · simp only [tripleL, Category.assoc, Category.id_comp]
          erw [pullback.lift_fst_assoc, pullback.lift_snd]
      · simp only [tripleL, Category.id_comp]
        erw [pullback.lift_snd]
    have e := H _ _ _ _ c1 c2
    rw [hid, Category.id_comp, ← part1 _ _ _ _ c1 c2, hid, Category.id_comp] at e
    exact e
