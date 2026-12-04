import OMAStatements.S_mo_352607
import Mathlib

namespace OMA.X_mo_352607
open CategoryTheory CategoryTheory.Limits Opposite
theorem move {J : Type*} [Category J] (F : Jᵒᵖ ⥤ J ⥤ AddCommGrpCat) [HasCoend F] {i k : J}
    (s : i ⟶ k) (r : k ⟶ i) (h : s ≫ r = 𝟙 i) (y : (F.obj (op i)).obj i) :
    coend.ι F i y = coend.ι F k ((F.map r.op).app k ((F.obj (op i)).map s y)) := by
  have := ConcreteCategory.congr_hom (coend.condition F r) ((F.obj (op i)).map s y)
  simp only [ConcreteCategory.comp_apply] at this
  rw [this]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  rfl

end OMA.X_mo_352607

open CategoryTheory CategoryTheory.Limits Opposite OMA.X_mo_352607 in
theorem OMA.solution : type_of% @OMA.S_mo_352607.main := by
  intro J _ _ hret F _ x
  let S : AddSubgroup ↥(coend F) :=
    { carrier := {x | ∃ (j : J) (y : (F.obj (op j)).obj j), coend.ι F j y = x}
      zero_mem' := by
        obtain ⟨j⟩ := ‹Nonempty J›
        exact ⟨j, 0, map_zero (coend.ι F j).hom⟩
      add_mem' := by
        rintro _ _ ⟨i, y, rfl⟩ ⟨j, z, rfl⟩
        obtain ⟨k, ⟨s1, r1, h1⟩, ⟨s2, r2, h2⟩⟩ := hret i j
        refine ⟨k, (F.map r1.op).app k ((F.obj (op i)).map s1 y) +
          (F.map r2.op).app k ((F.obj (op j)).map s2 z), ?_⟩
        rw [move F s1 r1 h1 y, move F s2 r2 h2 z]
        exact map_add (coend.ι F k).hom _ _
      neg_mem' := by
        rintro _ ⟨j, y, rfl⟩
        exact ⟨j, -y, map_neg (coend.ι F j).hom y⟩ }
  let π : coend F ⟶ AddCommGrpCat.of (↥(coend F) ⧸ S) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)
  have hπ : π = 0 := by
    apply coend.hom_ext
    intro j
    ext y
    change (QuotientAddGroup.mk' S) ((coend.ι F j).hom y) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨j, y, rfl⟩
  have hx : (QuotientAddGroup.mk' S) x = 0 := by
    change π.hom x = 0
    rw [hπ]; rfl
  rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hx
