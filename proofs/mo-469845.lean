import OMAStatements.S_mo_469845

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  -- Show RootedCycles G is Finite by injecting into List V of length ≤ card V + 1
  have hfin_G : Finite (OMA.S_mo_469845.RootedCycles G) := by
    let enc : OMA.S_mo_469845.RootedCycles G → {l : List V // l.length ≤ Fintype.card V + 1} :=
      fun ⟨v, w, hw⟩ =>
        ⟨w.support, by
          rw [SimpleGraph.Walk.length_support]
          have hnodup : w.support.tail.Nodup := hw.support_nodup
          have hlen : w.support.tail.length ≤ Fintype.card V := hnodup.length_le_card
          rw [List.length_tail, SimpleGraph.Walk.length_support] at hlen
          omega⟩
    have henc_inj : Function.Injective enc := by
      rintro ⟨v₁, w₁, hw₁⟩ ⟨v₂, w₂, hw₂⟩ h
      have hsup : w₁.support = w₂.support := congrArg Subtype.val h
      have hv : v₁ = v₂ := by
        have h1 := SimpleGraph.Walk.support_eq_cons w₁
        have h2 := SimpleGraph.Walk.support_eq_cons w₂
        rw [h1, h2] at hsup
        exact (List.cons.inj hsup).1
      subst hv
      have hw : w₁ = w₂ := SimpleGraph.Walk.ext_support hsup
      subst hw
      rfl
    have hfin_lists : ∀ m : ℕ, Finite {l : List V // l.length ≤ m} := by
      intro m
      induction m with
      | zero =>
        have : Subsingleton {l : List V // l.length ≤ 0} := by
          refine ⟨fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ => Subtype.ext ?_⟩
          exact (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h₁)).trans
            (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h₂)).symm
        exact Finite.of_subsingleton
      | succ m ih =>
        let step : {l : List V // l.length ≤ m + 1} → Option (V × {l : List V // l.length ≤ m}) :=
          fun ⟨l, hl⟩ => match l, hl with
            | [], _ => none
            | a :: t, hl => some (a, ⟨t, by simp at hl; omega⟩)
        have hstep_inj : Function.Injective step := by
          rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ heq
          cases l₁ with
          | nil =>
            cases l₂ with
            | nil => rfl
            | cons _ _ => simp [step] at heq
          | cons a₁ t₁ =>
            cases l₂ with
            | nil => simp [step] at heq
            | cons a₂ t₂ =>
              simp only [step, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rfl
        exact Finite.of_injective step hstep_inj
    haveI : Finite {l : List V // l.length ≤ Fintype.card V + 1} := hfin_lists (Fintype.card V + 1)
    exact Finite.of_injective enc henc_inj
  -- Take n = Nat.card (RootedCycles G) and add n isolated vertices
  let n := Nat.card (OMA.S_mo_469845.RootedCycles G)
  let H : SimpleGraph (V ⊕ Fin n) :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl u, Sum.inl v => G.Adj u v
        | _, _ => False
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp at h ⊢
        exact G.adj_symm h⟩
      loopless := ⟨fun x h => by
        cases x
        · exact G.loopless.irrefl _ h
        · exact h⟩ }
  refine ⟨n, H, ?_, ?_⟩
  · refine ⟨⟨⟨Sum.inl, Sum.inl_injective⟩, ?_⟩⟩
    intro u v
    rfl
  · -- Inject RootedCycles H into RootedCycles G
    let emb : G ↪g H := ⟨⟨Sum.inl, Sum.inl_injective⟩, fun {_ _} => Iff.rfl⟩
    have hwalk_inl : ∀ {x y : V ⊕ Fin n} (p : H.Walk x y) (u : V),
        x = Sum.inl u → ∃ v : V, y = Sum.inl v ∧ ∃ q : G.Walk u v,
          q.support.map Sum.inl = p.support := by
      intro x y p
      induction p with
      | nil =>
        intro u hu
        exact ⟨u, hu, SimpleGraph.Walk.nil, by simp [hu]⟩
      | @cons x z y hadj p ih =>
        intro u hu
        subst hu
        cases z with
        | inr k => exact False.elim hadj
        | inl w =>
          obtain ⟨v, hv, q, hq⟩ := ih w rfl
          refine ⟨v, hv, SimpleGraph.Walk.cons hadj q, ?_⟩
          simp [hq]
    have hpull : ∀ rc : OMA.S_mo_469845.RootedCycles H,
        ∃ rc' : OMA.S_mo_469845.RootedCycles G,
          rc = ⟨Sum.inl rc'.1, ⟨rc'.2.1.map emb.toHom, rc'.2.2.map emb.injective⟩⟩ := by
      rintro ⟨x, w, hw⟩
      cases x with
      | inr k =>
        exfalso
        cases w with
        | nil => exact hw.ne_nil rfl
        | @cons _ z _ hadj _ => exact hadj
      | inl u =>
        obtain ⟨v, hv, q, hq⟩ := hwalk_inl w u rfl
        have huv : u = v := Sum.inl_injective hv
        subst huv
        have hqeq : q.map emb.toHom = w := by
          apply SimpleGraph.Walk.ext_support
          simpa [SimpleGraph.Walk.support_map, emb] using hq
        have hqcyc : q.IsCycle := by
          rw [← hqeq] at hw
          refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
          · have ht := hw.isTrail.edges_nodup
            rw [SimpleGraph.Walk.edges_map] at ht
            exact List.Nodup.of_map _ ht
          · intro hnil
            apply hw.ne_nil
            rw [hnil]; rfl
          · have hn := hw.support_nodup
            rw [SimpleGraph.Walk.support_map, ← List.map_tail] at hn
            exact List.Nodup.of_map _ hn
        refine ⟨⟨u, ⟨q, hqcyc⟩⟩, ?_⟩
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hqeq.symm))
    let dec : OMA.S_mo_469845.RootedCycles H → OMA.S_mo_469845.RootedCycles G :=
      fun rc => (hpull rc).choose
    have hdec_inj : Function.Injective dec := by
      intro rc₁ rc₂ h
      have h1 := (hpull rc₁).choose_spec
      have h2 := (hpull rc₂).choose_spec
      dsimp only [dec] at h
      rw [h1, h2, h]
    have hle := Nat.card_le_card_of_injective dec hdec_inj
    have hcard_sum : Fintype.card (V ⊕ Fin n) = Fintype.card V + n := by
      rw [Fintype.card_sum, Fintype.card_fin]
    rw [hcard_sum]
    exact le_trans hle (Nat.le_add_left n (Fintype.card V))
