import OMAStatements.S_mo_207508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207508.main := by
  -- The Aczel-Mendler functor: triples with at most two distinct entries.
  have hsurj : ∀ {X Y : Type} (f : X → Y), Function.Surjective f →
      Function.Surjective
        (fun t : {t : X × X × X // t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2} =>
          (⟨(f t.1.1, f t.1.2.1, f t.1.2.2),
            Or.imp (congrArg f) (Or.imp (congrArg f) (congrArg f)) t.2⟩ :
            {t : Y × Y × Y // t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2})) := by
    intro X Y f hf
    rintro ⟨⟨y1, y2, y3⟩, h⟩
    refine ⟨⟨(Function.surjInv hf y1, Function.surjInv hf y2, Function.surjInv hf y3), ?_⟩, ?_⟩
    · exact Or.imp (congrArg (Function.surjInv hf))
        (Or.imp (congrArg (Function.surjInv hf)) (congrArg (Function.surjInv hf))) h
    · apply Subtype.ext
      simp [Function.surjInv_eq]
  refine ⟨{ obj := fun X => {t : X × X × X // t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2}
            map := fun f t => ⟨(f t.1.1, f t.1.2.1, f t.1.2.2),
              Or.imp (congrArg f) (Or.imp (congrArg f) (congrArg f)) t.2⟩
            map_id := fun x => rfl
            map_comp := fun f g x => rfl }, ?_, ?_, ?_⟩
  · intro X Y f hf
    refine ⟨?_, hsurj f hf.2⟩
    rintro ⟨⟨s1, s2, s3⟩, hs⟩ ⟨⟨t1, t2, t3⟩, ht⟩ hst
    have h := congrArg Subtype.val hst
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    exact ⟨hf.1 h1, hf.1 h2, hf.1 h3⟩
  · intro X Y f hf
    exact hsurj f hf
  · have hno : ∀ p : {t : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) //
          t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2},
        (p.1.1.1, p.1.2.1.1, p.1.2.2.1) = (false, false, true) →
        (p.1.1.2, p.1.2.1.2, p.1.2.2.2) = (false, true, true) → False := by
      rintro ⟨⟨⟨p11, p12⟩, ⟨p21, p22⟩, ⟨p31, p32⟩⟩, hp⟩ ha hb
      simp only [Prod.mk.injEq] at ha hb hp
      obtain ⟨a1, a2, a3⟩ := ha
      obtain ⟨b1, b2, b3⟩ := hb
      subst a1 a2 a3 b1 b2 b3
      simp at hp
    refine ⟨Bool × Bool, Bool, Bool, Unit, Prod.fst, Prod.snd, fun _ => (), fun _ => (),
      ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => rfl, fun x y _ => ⟨(x, y), ⟨rfl, rfl⟩, fun p hp => Prod.ext hp.1 hp.2⟩⟩
    · intro hC
      obtain ⟨p, ⟨hpa, hpb⟩, -⟩ := hC.2 ⟨(false, false, true), Or.inl rfl⟩
        ⟨(false, true, true), Or.inr (Or.inr rfl)⟩ rfl
      exact hno p (congrArg Subtype.val hpa) (congrArg Subtype.val hpb)
    · exact ⟨fun _ => rfl, fun u => ⟨true, rfl⟩, fun x y _ => ⟨(x, y), rfl, rfl⟩⟩
    · intro hR
      obtain ⟨p, hpa, hpb⟩ := hR.2.2 ⟨(false, false, true), Or.inl rfl⟩
        ⟨(false, true, true), Or.inr (Or.inr rfl)⟩ rfl
      exact hno p (congrArg Subtype.val hpa) (congrArg Subtype.val hpb)
