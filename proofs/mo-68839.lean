import OMAStatements.S_mo_68839
import Mathlib

open OMA.S_mo_68839 in
theorem OMA.mo68839_lift {C D : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (dC : ∀ n, C n →+ C (n + 1)) (dD : ∀ n, D n →+ D (n + 1)) (f : ∀ n, C n →+ D n)
    (hf : ∀ n x, dD n (f n x) = f (n + 1) (dC n x)) (n : ℕ) :
    ∃ Hf : Cohom dC n → Cohom dD n, ∀ (x : Cocycles dC n)
      (hx : dD (n + 1) (f (n + 1) x.1) = 0), Hf (Quot.mk _ x) = Quot.mk _ ⟨f (n + 1) x.1, hx⟩ :=
  ⟨Quot.lift (fun x => Quot.mk _ ⟨f (n + 1) x.1, by rw [hf, x.2, map_zero]⟩)
    (fun x y ⟨z, hz⟩ => Quot.sound ⟨f n z, by rw [hf, hz, map_sub]⟩), fun _ _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_68839.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ C _ d act hC n
    refine ⟨⟨fun x => ⟨0, by rw [map_zero, sub_self]⟩,
      fun ⟨z, hz⟩ => ⟨-z, by rw [map_neg, hz, neg_sub]⟩,
      fun ⟨z1, h1⟩ ⟨z2, h2⟩ => ⟨z1 + z2, by rw [map_add, h1, h2, sub_add_sub_cancel]⟩⟩, ?_⟩
    have key : ∀ g : G, ∃ Hf : OMA.S_mo_68839.Cohom d n → OMA.S_mo_68839.Cohom d n,
        ∀ (x : OMA.S_mo_68839.Cocycles d n) (hx : d (n + 1) (act (n + 1) g x.1) = 0),
          Hf (Quot.mk _ x) = Quot.mk _ ⟨act (n + 1) g x.1, hx⟩ :=
      fun g => OMA.mo68839_lift d d (fun m => act m g) (fun m x => hC.2.2.2 m g x) n
    choose Hact hH using key
    refine ⟨Hact, hH, ?_, ?_⟩
    · intro c
      obtain ⟨x, rfl⟩ := Quot.exists_rep (r := OMA.S_mo_68839.CohomRel _ n) c
      rw [hH 1 x (by rw [hC.2.1]; exact x.2)]
      exact congrArg (Quot.mk _) (Subtype.ext (hC.2.1 _ _))
    · intro g h c
      obtain ⟨x, rfl⟩ := Quot.exists_rep (r := OMA.S_mo_68839.CohomRel _ n) c
      have e1 : d (n + 1) (act (n + 1) h x.1) = 0 := by rw [hC.2.2.2, x.2, map_zero]
      have e2 : d (n + 1) (act (n + 1) g (act (n + 1) h x.1)) = 0 := by
        rw [hC.2.2.2, e1, map_zero]
      have e3 : d (n + 1) (act (n + 1) (g * h) x.1) = 0 := by rw [hC.2.2.1]; exact e2
      rw [hH (g * h) x e3, hH h x e1, hH g ⟨act (n + 1) h x.1, e1⟩ e2]
      exact congrArg (Quot.mk _) (Subtype.ext (hC.2.2.1 _ _ _ _))
  · intro G _ C D _ _ dC actC dD actD hC hD f hf n HactC HactD hCa hDa
    obtain ⟨Hf, hHf⟩ := OMA.mo68839_lift dC dD f hf.1 n
    refine ⟨Hf, hHf, ?_, ?_, ?_⟩
    · intro g c
      obtain ⟨x, rfl⟩ := Quot.exists_rep (r := OMA.S_mo_68839.CohomRel _ n) c
      have h1 : dC (n + 1) (actC (n + 1) g x.1) = 0 := by rw [hC.2.2.2, x.2, map_zero]
      have h2 : dD (n + 1) (f (n + 1) x.1) = 0 := by rw [hf.1, x.2, map_zero]
      have h3 : dD (n + 1) (f (n + 1) (actC (n + 1) g x.1)) = 0 := by rw [hf.1, h1, map_zero]
      have h4 : dD (n + 1) (actD (n + 1) g (f (n + 1) x.1)) = 0 := by
        rw [hD.2.2.2, h2, map_zero]
      rw [hCa g x h1, hHf ⟨actC (n + 1) g x.1, h1⟩ h3, hHf x h2,
        hDa g ⟨f (n + 1) x.1, h2⟩ h4]
      exact congrArg (Quot.mk _) (Subtype.ext (hf.2 _ _ _))
    · intro f' Hf' hHf' hf'c ⟨h, hh⟩ c
      obtain ⟨x, rfl⟩ := Quot.exists_rep (r := OMA.S_mo_68839.CohomRel _ n) c
      have h2 : dD (n + 1) (f (n + 1) x.1) = 0 := by rw [hf.1, x.2, map_zero]
      rw [hHf x h2, hHf' x (hf'c x)]
      refine Quot.sound ⟨h n x.1, ?_⟩
      show dD n (h n x.1) = f (n + 1) x.1 - f' (n + 1) x.1
      rw [hh, x.2, map_zero, add_zero]
    · intro Hinv i1 i2 g c
      have hEq : ∀ g c, Hf (HactC g c) = HactD g (Hf c) := by
        intro g c
        obtain ⟨x, rfl⟩ := Quot.exists_rep (r := OMA.S_mo_68839.CohomRel _ n) c
        have h1 : dC (n + 1) (actC (n + 1) g x.1) = 0 := by rw [hC.2.2.2, x.2, map_zero]
        have h2 : dD (n + 1) (f (n + 1) x.1) = 0 := by rw [hf.1, x.2, map_zero]
        have h3 : dD (n + 1) (f (n + 1) (actC (n + 1) g x.1)) = 0 := by
          rw [hf.1, h1, map_zero]
        have h4 : dD (n + 1) (actD (n + 1) g (f (n + 1) x.1)) = 0 := by
          rw [hD.2.2.2, h2, map_zero]
        rw [hCa g x h1, hHf ⟨actC (n + 1) g x.1, h1⟩ h3, hHf x h2,
          hDa g ⟨f (n + 1) x.1, h2⟩ h4]
        exact congrArg (Quot.mk _) (Subtype.ext (hf.2 _ _ _))
      have e : Hf (Hinv (HactD g c)) = Hf (HactC g (Hinv c)) := by
        rw [i2, hEq, i2]
      calc Hinv (HactD g c) = Hinv (Hf (Hinv (HactD g c))) := (i1 _).symm
        _ = Hinv (Hf (HactC g (Hinv c))) := by rw [e]
        _ = _ := i1 _
  · intro G _ C _ d act hC
    refine ⟨fun n x hx g => by rw [← hC.2.2.2, hx], ?_⟩
    intro n Hact hH x hx g
    rw [hH g x (by rw [hx g]; exact x.2)]
    exact congrArg (Quot.mk _) (Subtype.ext (hx g))
  · intro G _ C _ d act π hC hπ
    refine ⟨fun n s => ⟨fun k => d k n (s.1 k), fun k => by
        show π k (n + 1) (d (k + 1) n (s.1 (k + 1))) = d k n (s.1 k)
        rw [← (hπ k).1, s.2 k]⟩,
      fun n g s => ⟨fun k => act k n g (s.1 k), fun k => by
        show π k n (act (k + 1) n g (s.1 (k + 1))) = act k n g (s.1 k)
        rw [(hπ k).2, s.2 k]⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun n s k => (hC k).1 n (s.1 k),
      fun n s => Subtype.ext (funext fun k => (hC k).2.1 n (s.1 k)),
      fun n g h s => Subtype.ext (funext fun k => (hC k).2.2.1 n g h (s.1 k)),
      fun n g s => Subtype.ext (funext fun k => (hC k).2.2.2 n g (s.1 k)),
      fun m n Hm hHm s hs g hgs => hHm g ⟨s.1 m, hs m⟩ hgs⟩
