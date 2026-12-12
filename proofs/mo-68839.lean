import OMAStatements.S_mo_68839
import Mathlib

/-!
Everything is defined on cocycle representatives with `Quot.lift`: equivariance of the
differential sends cocycles to cocycles and coboundaries to coboundaries, the action and
the induced maps are well defined, and the identities are checked on representatives
(`Quot.ind`). Chain homotopic maps differ by a coboundary on cocycles. The inverse limit
structure is coordinatewise.
-/

open OMA.S_mo_68839 in
theorem OMA.solution : type_of% @OMA.S_mo_68839.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ C _ d act hC n
    obtain ⟨_, h1, hmul, hda⟩ := hC
    refine ⟨⟨fun _ => ⟨0, by rw [map_zero, sub_self]⟩, fun h => ?_, fun h h' => ?_⟩,
      fun g => Quot.lift (fun x : Cocycles d n =>
          Quot.mk (CohomRel d n) ⟨act (n + 1) g x.1, by rw [hda, x.2, map_zero]⟩)
        (fun x y h => by
          obtain ⟨z, hz⟩ := h
          exact Quot.sound ⟨act n g z, by rw [hda, hz, map_sub]⟩),
      fun _ _ _ => rfl, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := h
      exact ⟨-z, by rw [map_neg, hz, neg_sub]⟩
    · obtain ⟨z₁, hz₁⟩ := h
      obtain ⟨z₂, hz₂⟩ := h'
      exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, sub_add_sub_cancel]⟩
    · refine Quot.ind fun x => ?_
      exact congrArg (Quot.mk _) (Subtype.ext (h1 _ _))
    · intro g h
      refine Quot.ind fun x => ?_
      exact congrArg (Quot.mk _) (Subtype.ext (hmul _ _ _ _))
  · intro G _ C D _ _ dC actC dD actD hC hD f hf n HactC HactD hHC hHD
    obtain ⟨hfd, hfa⟩ := hf
    let Hf : Cohom dC n → Cohom dD n := Quot.lift (fun x : Cocycles dC n =>
        Quot.mk (CohomRel dD n) ⟨f (n + 1) x.1, by rw [hfd, x.2, map_zero]⟩)
      (fun x y h => by
        obtain ⟨z, hz⟩ := h
        exact Quot.sound ⟨f n z, by rw [hfd, hz, map_sub]⟩)
    have ha : ∀ g c, Hf (HactC g c) = HactD g (Hf c) := by
      refine fun g => Quot.ind fun x => ?_
      have hxC : dC (n + 1) (actC (n + 1) g x.1) = 0 := by rw [hC.2.2.2, x.2, map_zero]
      have hy : dD (n + 1) (f (n + 1) x.1) = 0 := by rw [hfd, x.2, map_zero]
      have hy' : dD (n + 1) (actD (n + 1) g (f (n + 1) x.1)) = 0 := by
        rw [hD.2.2.2, hy, map_zero]
      rw [hHC g x hxC]
      have e : Hf (Quot.mk _ x) = Quot.mk _ ⟨f (n + 1) x.1, hy⟩ := rfl
      rw [e, hHD g ⟨f (n + 1) x.1, hy⟩ hy']
      exact congrArg (Quot.mk _) (Subtype.ext (hfa _ _ _))
    refine ⟨Hf, fun _ _ => rfl, ha, ?_, ?_⟩
    · rintro f' _ hHf' hf'cyc ⟨h, hh⟩
      refine Quot.ind fun x => ?_
      rw [hHf' x (hf'cyc x)]
      exact Quot.sound ⟨h n x.1, by
        show dD n (h n x.1) = f (n + 1) x.1 - f' (n + 1) x.1
        rw [hh, x.2, map_zero, add_zero]⟩
    · intro Hinv hl hr g c
      calc Hinv (HactD g c) = Hinv (HactD g (Hf (Hinv c))) := by rw [hr c]
        _ = Hinv (Hf (HactC g (Hinv c))) := by rw [ha]
        _ = HactC g (Hinv c) := hl _
  · intro G _ C _ d act hC
    obtain ⟨_, _, _, hda⟩ := hC
    refine ⟨fun n x hx g => by rw [← hda, hx], fun n Hact hH x hx g => ?_⟩
    rw [hH g x (by rw [hx]; exact x.2)]
    exact congrArg (Quot.mk _) (Subtype.ext (hx g))
  · intro G _ C _ d act π hC hπ
    refine ⟨fun n s => ⟨fun k => d k n (s.1 k), fun k => by rw [← (hπ k).1, s.2 k]⟩,
      fun n g s => ⟨fun k => act k n g (s.1 k), fun k => by rw [(hπ k).2, s.2 k]⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun n s k => (hC k).1 n (s.1 k),
      fun n s => Subtype.ext (funext fun k => (hC k).2.1 n (s.1 k)),
      fun n g h s => Subtype.ext (funext fun k => (hC k).2.2.1 n g h (s.1 k)),
      fun n g s => Subtype.ext (funext fun k => (hC k).2.2.2 n g (s.1 k)),
      fun m _ _ hH s hs g hgs => hH g ⟨s.1 m, hs m⟩ hgs⟩
