import OMAStatements.S_mo_481612

open OMA.S_mo_481612

theorem OMA.solution : type_of% @OMA.S_mo_481612.main := by
  intro T _ h hmono hpred htree hlev hchain
  constructor
  · rintro ⟨P, _, ⟨p₀⟩, hccc, R, hRdownP, hRdownT, hRcomp, hRdens⟩
    refine ⟨{t : T | ∃ p : P, R p t}, ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Ordinal.{0}) < Ordinal.omega 1 := by
        calc (0 : Ordinal.{0}) < Ordinal.omega 0 := by
              rw [Ordinal.omega_zero]
              exact Ordinal.omega0_pos
          _ < Ordinal.omega 1 := Ordinal.omega_strictMono (by norm_num)
      obtain ⟨q, t, _, _, hqt⟩ := hRdens p₀ ⟨0, h0⟩
      exact ⟨t, q, hqt⟩
    · rintro t ⟨p, hpt⟩ u hut
      exact ⟨p, hRdownT p t u hut hpt⟩
    · rintro t ⟨p, hpt⟩ a hta
      obtain ⟨q, u, hqp, hua, hqu⟩ := hRdens p a
      have hqt : R q t := hRdownP p q t hqp hpt
      have htu : t ≤ u := by
        rcases hRcomp q t u hqt hqu with hle | hle
        · exact hle
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exfalso
            have hlt' : h u < h t := hmono hlt
            rw [hua] at hlt'
            exact not_lt_of_ge hta hlt'
      exact ⟨u, ⟨q, hqu⟩, htu, hua⟩
    · intro A hAS hAanti
      choose f hf using fun x : A => hAS x.2
      have hinj : Function.Injective f := by
        intro x y hxy
        by_contra hne
        have hne' : (x : T) ≠ (y : T) := fun h => hne (Subtype.ext h)
        have hnc : ¬ Comp (x : T) (y : T) := hAanti x.2 y.2 hne'
        have hfy : R (f x) y := hxy ▸ hf y
        exact hnc (hRcomp (f x) x y (hf x) hfy)
      have hpair : (Set.range f).Pairwise (fun p q => ¬ ∃ r, r ≤ p ∧ r ≤ q) := by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne ⟨r, hrx, hry⟩
        have hxy : (x : T) ≠ (y : T) := fun h => hne (congrArg f (Subtype.ext h))
        have hnc : ¬ Comp (x : T) (y : T) := hAanti x.2 y.2 hxy
        exact hnc (hRcomp r x y (hRdownP (f x) r x hrx (hf x)) (hRdownP (f y) r y hry (hf y)))
      have hrc : (Set.range f).Countable := hccc (Set.range f) hpair
      have hAc : Countable A := by
        have hrc' : Countable (Set.range f) := hrc.to_subtype
        exact Function.Injective.countable (f := fun x : A => (⟨f x, ⟨x, rfl⟩⟩ : Set.range f))
          (fun x y h => hinj (congrArg (fun z : Set.range f => z.1) h))
      exact Set.countable_coe_iff.mp hAc
  · rintro ⟨S, ⟨s₀, hs₀⟩, hSdown, hSpruned, hSccc⟩
    refine ⟨OrderDual S, inferInstance, ⟨OrderDual.toDual ⟨s₀, hs₀⟩⟩, ?_,
      fun p t => t ≤ (OrderDual.ofDual p : S).1, ?_, ?_, ?_, ?_⟩
    · intro A hA
      let g : OrderDual S → T := fun p => (OrderDual.ofDual p : S).1
      have hg_inj : Function.Injective g := fun p q h =>
        OrderDual.ofDual.injective (Subtype.ext h)
      have hg_sub : g '' A ⊆ S := by
        rintro _ ⟨p, _, rfl⟩
        exact (OrderDual.ofDual p : S).2
      have hg_anti : (g '' A).Pairwise (fun x y => ¬ Comp x y) := by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne hcomp
        have hpq : p ≠ q := fun h => hne (congrArg g h)
        apply hA hp hq hpq
        rcases hcomp with hle | hle
        · exact ⟨q, hle, le_rfl⟩
        · exact ⟨p, le_rfl, hle⟩
      have hgc : (g '' A).Countable := hSccc (g '' A) hg_sub hg_anti
      have : Countable (g '' A) := hgc.to_subtype
      have hAc : Countable A :=
        Function.Injective.countable (f := fun x : A => (⟨g x.1, x.1, x.2, rfl⟩ : g '' A))
          (fun x y h => Subtype.ext (hg_inj (congrArg (fun z : g '' A => z.1) h)))
      exact Set.countable_coe_iff.mp hAc
    · intro p q t hqp htp
      exact le_trans htp hqp
    · intro p t u hut htp
      exact le_trans hut htp
    · intro p t u htp hup
      exact htree t u (OrderDual.ofDual p : S).1 htp hup
    · intro p a
      rcases le_total (h (OrderDual.ofDual p : S).1) a with hle | hle
      · obtain ⟨u, huS, hpu, hua⟩ := hSpruned (OrderDual.ofDual p : S).1 (OrderDual.ofDual p : S).2 a hle
        exact ⟨OrderDual.toDual ⟨u, huS⟩, u, hpu, hua, le_rfl⟩
      · obtain ⟨y, ⟨hyp, hya⟩, _⟩ := hpred (OrderDual.ofDual p : S).1 a hle
        exact ⟨p, y, le_rfl, hya, hyp⟩
