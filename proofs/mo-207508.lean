import OMAStatements.S_mo_207508

namespace OMA.X_mo_207508
open OMA.S_mo_207508

/-- Triples with at most two distinct entries. -/
def T (X : Type) : Type := {t : X × X × X // t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2}

def tmap {X Y : Type} (f : X → Y) (t : T X) : T Y :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), by
    rcases t.2 with h | h | h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (Or.inl (congrArg f h))
    · exact Or.inr (Or.inr (congrArg f h))⟩

def F : Endofunctor where
  obj := T
  map := tmap
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

lemma tmap_surj {X Y : Type} (f : X → Y) (hf : Function.Surjective f) :
    Function.Surjective (tmap f) := by
  rintro ⟨⟨y1, y2, y3⟩, h⟩
  obtain ⟨x1, rfl⟩ := hf y1
  obtain ⟨x2, rfl⟩ := hf y2
  obtain ⟨x3, rfl⟩ := hf y3
  rcases h with h | h | h
  · simp only at h
    refine ⟨⟨(x1, x1, x3), Or.inl rfl⟩, ?_⟩
    apply Subtype.ext
    simp [tmap, h]
  · simp only at h
    refine ⟨⟨(x1, x2, x2), Or.inr (Or.inl rfl)⟩, ?_⟩
    apply Subtype.ext
    simp [tmap, h]
  · simp only at h
    refine ⟨⟨(x1, x2, x1), Or.inr (Or.inr rfl)⟩, ?_⟩
    apply Subtype.ext
    simp [tmap, h]

lemma tmap_inj {X Y : Type} (f : X → Y) (hf : Function.Injective f) :
    Function.Injective (tmap f) := by
  rintro ⟨⟨x1, x2, x3⟩, h⟩ ⟨⟨y1, y2, y3⟩, h'⟩ e
  have e' := congrArg Subtype.val e
  simp only [tmap, Prod.mk.injEq] at e'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf e'.1, hf e'.2.1, hf e'.2.2⟩

def xT : T Bool := ⟨(false, false, true), Or.inl rfl⟩
def yT : T Bool := ⟨(false, true, true), Or.inr (Or.inl rfl)⟩

lemma no_lift : ¬ ∃ p : T (Bool × Bool), tmap Prod.fst p = xT ∧ tmap Prod.snd p = yT := by
  rintro ⟨⟨⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩, h⟩, h1, h2⟩
  have e1 := congrArg Subtype.val h1
  have e2 := congrArg Subtype.val h2
  simp only [tmap, xT, yT, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl, rfl⟩ := e1
  obtain ⟨rfl, rfl, rfl⟩ := e2
  simp at h

end OMA.X_mo_207508

open OMA.S_mo_207508 OMA.X_mo_207508 in
theorem OMA.solution : type_of% @OMA.S_mo_207508.main := by
  refine ⟨F, ?_, ?_, Bool × Bool, Bool, Bool, Unit, Prod.fst, Prod.snd, fun _ => (), fun _ => (),
    ?_, ?_, ?_, ?_⟩
  · intro X Y f hf
    exact ⟨tmap_inj f hf.1, tmap_surj f hf.2⟩
  · intro X Y f hf
    exact tmap_surj f hf
  · refine ⟨fun _ => rfl, fun x y _ => ⟨(x, y), ⟨rfl, rfl⟩, ?_⟩⟩
    rintro ⟨a, b⟩ ⟨rfl, rfl⟩
    rfl
  · rintro ⟨-, h⟩
    obtain ⟨p, hp, -⟩ := h xT yT (Subtype.ext rfl)
    exact no_lift ⟨p, hp⟩
  · refine ⟨fun _ => rfl, fun _ => ⟨true, rfl⟩, fun x y _ => ⟨(x, y), rfl, rfl⟩⟩
  · rintro ⟨-, -, h⟩
    obtain ⟨p, hp⟩ := h xT yT (Subtype.ext rfl)
    exact no_lift ⟨p, hp⟩
