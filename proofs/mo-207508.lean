import OMAStatements.S_mo_207508
import Mathlib

/-!
The functor sending a type to the triples with at most two distinct entries preserves bijections and
surjections, but does not preserve the pullback of `Bool → Unit ← Bool`: the triples
`(true, true, false)` and `(true, false, false)` have the same image in `Unit`, while the only
candidate triple of pairs has three distinct entries.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207508.main := by
  let F : OMA.S_mo_207508.Endofunctor :=
    { obj := fun X => {t : X × X × X // t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2}
      map := fun f t => ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), by
        rcases t.2 with h | h | h
        exacts [Or.inl (congrArg f h), Or.inr (Or.inl (congrArg f h)),
          Or.inr (Or.inr (congrArg f h))]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }
  have hsurj : ∀ {X Y : Type} (f : X → Y), Function.Surjective f →
      Function.Surjective (F.map f) := by
    intro X Y f hf t
    exact ⟨F.map (Function.surjInv hf) t, Subtype.ext (Prod.ext (Function.surjInv_eq hf _)
      (Prod.ext (Function.surjInv_eq hf _) (Function.surjInv_eq hf _)))⟩
  have hbij : ∀ {X Y : Type} (f : X → Y), Function.Bijective f →
      Function.Bijective (F.map f) := by
    intro X Y f hf
    refine ⟨?_, hsurj f hf.2⟩
    intro t t' h
    exact Subtype.ext (Prod.ext
      (hf.1 (congrArg (fun u : F.obj Y => u.1.1) h : f t.1.1 = f t'.1.1))
      (Prod.ext (hf.1 (congrArg (fun u : F.obj Y => u.1.2.1) h : f t.1.2.1 = f t'.1.2.1))
        (hf.1 (congrArg (fun u : F.obj Y => u.1.2.2) h : f t.1.2.2 = f t'.1.2.2))))
  let u : {t : Bool × Bool × Bool // t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2} :=
    ⟨(true, true, false), Or.inl rfl⟩
  let v : {t : Bool × Bool × Bool // t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2} :=
    ⟨(true, false, false), Or.inr (Or.inl rfl)⟩
  have huv : F.map (fun _ : Bool => ()) u = F.map (fun _ : Bool => ()) v := rfl
  have hbad : ¬ ∃ w, F.map (Prod.fst : Bool × Bool → Bool) w = u ∧
      F.map (Prod.snd : Bool × Bool → Bool) w = v := by
    rintro ⟨⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩⟩, hw⟩, h1, h2⟩
    have e1 : (p1, q1, r1) = (true, true, false) := congrArg Subtype.val h1
    have e2 : (p2, q2, r2) = (true, false, false) := congrArg Subtype.val h2
    simp only [Prod.mk.injEq] at e1 e2
    obtain ⟨rfl, rfl, rfl⟩ := e1
    obtain ⟨rfl, rfl, rfl⟩ := e2
    simp at hw
  refine ⟨F, hbij, hsurj, Bool × Bool, Bool, Bool, Unit, Prod.fst, Prod.snd,
    fun _ => (), fun _ => (), ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => rfl, fun x y _ => ⟨(x, y), ⟨rfl, rfl⟩, fun p hp => Prod.ext hp.1 hp.2⟩⟩
  · intro hc
    obtain ⟨_, hc⟩ := hc
    exact hbad (hc u v huv).exists
  · exact ⟨fun _ => rfl, fun _ => ⟨true, rfl⟩, fun x y _ => ⟨(x, y), rfl, rfl⟩⟩
  · intro hr
    obtain ⟨_, _, hr⟩ := hr
    exact hbad (hr u v huv)
