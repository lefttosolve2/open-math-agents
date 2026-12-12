import OMAStatements.S_mo_68839

open OMA.S_mo_68839

theorem OMA.solution : type_of% @OMA.S_mo_68839.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ C _ d act hC n
    rcases hC with ⟨_, h1, hmul, hcomm⟩
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · intro x
        exact ⟨0, by rw [map_zero, sub_self]⟩
      · intro x y ⟨z, hz⟩
        refine ⟨-z, ?_⟩
        rw [map_neg, hz, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
      · intro x y w ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
        refine ⟨z₁ + z₂, ?_⟩
        rw [map_add, hz₁, hz₂, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          add_assoc, ← add_assoc (-y.1) y.1, neg_add_cancel, zero_add]
    · refine ⟨fun g => Quot.lift
        (fun x : Cocycles d n =>
          Quot.mk (CohomRel d n) ⟨act (n + 1) g x.1, by rw [hcomm, x.2, map_zero]⟩)
        (fun x y ⟨z, hz⟩ => Quot.sound ⟨act n g z, by rw [hcomm, hz, map_sub]⟩),
        ?_, ?_, ?_⟩
      · intro g x hx
        rfl
      · intro c
        refine Quot.ind (β := fun c : Cohom d n =>
          Quot.lift _ _ c = c) (fun ⟨x, hx⟩ => ?_) c
        exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (h1 (n + 1) x))
      · intro g h c
        refine Quot.ind (β := fun c : Cohom d n =>
          Quot.lift _ _ c = Quot.lift _ _ (Quot.lift _ _ c)) (fun ⟨x, hx⟩ => ?_) c
        exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (hmul (n + 1) g h x))
  · intro G _ C D _ _ dC actC dD actD hC hD f hf n HactC HactD hHactC hHactD
    rcases hC with ⟨_, _, _, hcommC⟩
    rcases hD with ⟨_, _, _, hcommD⟩
    rcases hf with ⟨hf_d, hf_act⟩
    let Hf : Cohom dC n → Cohom dD n := Quot.lift
      (fun x : Cocycles dC n =>
        Quot.mk (CohomRel dD n) ⟨f (n + 1) x.1, by rw [hf_d, x.2, map_zero]⟩)
      (fun x y ⟨z, hz⟩ => Quot.sound ⟨f n z, by rw [hf_d, hz, map_sub]⟩)
    have hHf_eq : ∀ g c, Hf (HactC g c) = HactD g (Hf c) := by
      intro g c
      refine Quot.ind (β := fun c : Cohom dC n => Hf (HactC g c) = HactD g (Hf c))
        (fun ⟨x, hx⟩ => ?_) c
      have hxC : dC (n + 1) (actC (n + 1) g x) = 0 := by rw [hcommC, hx, map_zero]
      have hxD : dD (n + 1) (f (n + 1) x) = 0 := by rw [hf_d, hx, map_zero]
      have hfx : dD (n + 1) (actD (n + 1) g (f (n + 1) x)) = 0 := by
        rw [hcommD, hxD, map_zero]
      rw [hHactC g ⟨x, hx⟩ hxC]
      change Quot.mk (CohomRel dD n) ⟨f (n + 1) (actC (n + 1) g x), _⟩ =
        HactD g (Quot.mk (CohomRel dD n) ⟨f (n + 1) x, hxD⟩)
      rw [hHactD g ⟨f (n + 1) x, hxD⟩ hfx]
      exact congrArg (Quot.mk (CohomRel dD n)) (Subtype.ext (hf_act (n + 1) g x))
    refine ⟨Hf, ?_, hHf_eq, ?_, ?_⟩
    · intro x hx
      rfl
    · intro f' Hf' hHf' hf'_coc ⟨h, hh⟩ c
      refine Quot.ind (β := fun c : Cohom dC n => Hf c = Hf' c) (fun ⟨x, hx⟩ => ?_) c
      rw [hHf' ⟨x, hx⟩ (hf'_coc ⟨x, hx⟩)]
      refine Quot.sound ⟨h n x, ?_⟩
      have hx0 := hh x
      rw [hx, map_zero, add_zero] at hx0
      exact hx0.symm
    · intro Hinv hleft hright g c
      calc Hinv (HactD g c)
          = Hinv (HactD g (Hf (Hinv c))) := by rw [hright c]
        _ = Hinv (Hf (HactC g (Hinv c))) := by rw [hHf_eq g (Hinv c)]
        _ = HactC g (Hinv c) := hleft _
  · intro G _ C _ d act hC
    rcases hC with ⟨_, _, _, hcomm⟩
    constructor
    · intro n x hx g
      rw [← hcomm, hx g]
    · intro n Hact hHact ⟨x, hx⟩ hinv g
      have hgx : d (n + 1) (act (n + 1) g x) = 0 := by rw [hinv g, hx]
      rw [hHact g ⟨x, hx⟩ hgx]
      exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (hinv g))
  · intro G _ C _ d act π hC hπ
    let dLim : ∀ n, InvLim C π n → InvLim C π (n + 1) :=
      fun n s => ⟨fun k => d k n (s.1 k), fun k => by dsimp only; rw [← (hπ k).1, s.2 k]⟩
    let actLim : ∀ n, G → InvLim C π n → InvLim C π n :=
      fun n g s => ⟨fun k => act k n g (s.1 k), fun k => by dsimp only; rw [(hπ k).2, s.2 k]⟩
    refine ⟨dLim, actLim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n s k; rfl
    · intro n g s k; rfl
    · intro n s k
      exact (hC k).1 n (s.1 k)
    · intro n ⟨s, hs⟩
      exact Subtype.ext (funext (fun k => (hC k).2.1 n (s k)))
    · intro n g h ⟨s, hs⟩
      exact Subtype.ext (funext (fun k => (hC k).2.2.1 n g h (s k)))
    · intro n g ⟨s, hs⟩
      exact Subtype.ext (funext (fun k => (hC k).2.2.2 n g (s k)))
    · intro m n Hactm hHactm s hs g hgs
      exact hHactm g ⟨s.1 m, hs m⟩ hgs
