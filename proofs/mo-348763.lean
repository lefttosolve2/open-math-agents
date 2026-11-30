import OMAStatements.S_mo_348763

open CategoryTheory Opposite OMA.S_mo_348763
namespace MO348763
inductive Point where | p

instance : SmallCategory Point where
  Hom _ _ := ZMod 2
  id _ := 0
  comp f g := f + g
  id_comp := by intros; exact zero_add _
  comp_id := by intros; exact add_zero _
  assoc := by intros; exact add_assoc _ _ _

def mixed : (Point × Point)ᵒᵖ ⥤ Type where
  obj _ := ZMod 2
  map h := TypeCat.ofHom (fun z => z + h.unop.1 + h.unop.2)
  map_id := by intro x; ext z; change z + 0 + 0 = z; simp
  map_comp := by
    intro x y z f g
    ext w
    let F : ZMod 2 := f.unop.1
    let H : ZMod 2 := f.unop.2
    let G : ZMod 2 := g.unop.1
    let K : ZMod 2 := g.unop.2
    change (w : ZMod 2) + (G + F) + (K + H) = w + F + H + G + K
    ac_rfl

end MO348763
open MO348763

theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  refine ⟨Point, Point, inferInstance, inferInstance, mixed, ?_⟩
  intro X Y h
  obtain ⟨e, hi, hn⟩ := h
  let t : Point.p ⟶ Point.p := (1 : ZMod 2)
  have h₁ := congrArg Prod.fst (hn (𝟙 Point.p) t (0 : ZMod 2))
  have h₂ := congrArg Prod.snd (hn t (𝟙 Point.p) (0 : ZMod 2))
  have he₁ : (e Point.p Point.p (1 : ZMod 2)).1 = (e Point.p Point.p (0 : ZMod 2)).1 := by
    change (e Point.p Point.p (1 : ZMod 2)).1 = X.map (𝟙 (op Point.p)) _ at h₁
    simpa using h₁
  have he₂ : (e Point.p Point.p (1 : ZMod 2)).2 = (e Point.p Point.p (0 : ZMod 2)).2 := by
    change (e Point.p Point.p (1 : ZMod 2)).2 = Y.map (𝟙 (op Point.p)) _ at h₂
    simpa using h₂
  have hf : (1 : ZMod 2) = 0 := hi Point.p Point.p (Prod.ext he₁ he₂)
  exact one_ne_zero hf
