import OMAStatements.S_mo_194609

open CategoryTheory OMA.S_mo_194609
universe u
namespace Mo194609
private def Chain := ULift.{u+1} (Fin 3)
private instance : Category.{u} Chain.{u} where
  Hom a b := ULift.{u} (PLift (a.down ≤ b.down))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
private instance (a b : Chain.{u}) : Subsingleton (a ⟶ b) := inferInstanceAs (Subsingleton (ULift (PLift (_ ≤ _))))
private def pt (i : Fin 3) : Chain.{u} := ⟨i⟩
private def V : Chain.{u} ⥤ Chain.{u} := (Functor.const _).obj (pt 0)
private instance : V.{u}.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
private def P : ObjectProperty Chain.{u} := fun a => a = pt 2
private theorem reflP : ConcretelyReflective V.{u} P := by
  intro b
  have hb : b.down ≤ (2 : Fin 3) := by omega
  refine ⟨pt 2, ⟨⟨hb⟩⟩, ⟨rfl, ?_⟩, ⟨rfl, Subsingleton.elim _ _⟩⟩
  intro a ha f
  change a = pt 2 at ha
  subst a
  exact ⟨𝟙 _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
end Mo194609
open Mo194609

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194609.main) := by
  intro h
  obtain ⟨ι, a, f, ha, hs⟩ := h Chain Chain V P reflP (pt 1)
  have hn (i : ι) : False := by
    have he : a i = pt 2 := ha i
    have k := (f i).down.down
    rw [he] at k
    exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) k
  obtain ⟨k, _⟩ := hs (pt 0) (𝟙 _) (fun i => (hn i).elim)
  exact (by decide : ¬ ((1 : Fin 3) ≤ 0)) k.down.down
