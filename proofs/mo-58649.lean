import OMAStatements.S_mo_58649

open FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_58649.main := by
  classical
  intro L M _ A B C hB hC
  let N := Sum B {c : C // c.val ∉ A}
  let fMap : B → N := Sum.inl
  let gMap : C → N := fun c =>
    if h : c.val ∈ A then Sum.inl ⟨c.val, hB h⟩ else Sum.inr ⟨c, h⟩
  have hf_inj : Function.Injective fMap := Sum.inl_injective
  have hg_inj : Function.Injective gMap := by
    intro c₁ c₂ heq
    dsimp [gMap] at heq
    split_ifs at heq with h1 h2
    · have h := Sum.inl.inj heq
      exact Subtype.ext (congr_arg (Subtype.val : B → M) h)
    · have h := Sum.inr.inj heq
      exact congr_arg Subtype.val h
  have hfg_agree : ∀ x : A, fMap (A.inclusion hB x) = gMap (A.inclusion hC x) := by
    intro x
    dsimp [fMap, gMap]
    rw [dif_pos x.prop]
  have hfg_eq_val : ∀ (b : B) (c : C), fMap b = gMap c → c.val ∈ A ∧ b.val = c.val := by
    intro b c heq
    dsimp [fMap, gMap] at heq
    split_ifs at heq with hc
    have h := Sum.inl.inj heq
    exact ⟨hc, congr_arg Subtype.val h⟩
  let instN : L.Structure N := {
    funMap := fun {n} fn v =>
      if h1 : ∃ vB : Fin n → B, fMap ∘ vB = v then
        fMap (Language.Structure.funMap fn h1.choose)
      else if h2 : ∃ vC : Fin n → C, gMap ∘ vC = v then
        gMap (Language.Structure.funMap fn h2.choose)
      else
        have hn : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          exact h1 ⟨Fin.elim0, by funext i; exact Fin.elim0 i⟩
        v ⟨0, hn⟩
    RelMap := fun {n} rel v =>
      (∃ vB : Fin n → B, fMap ∘ vB = v ∧ Language.Structure.RelMap rel vB) ∨
      (∃ vC : Fin n → C, gMap ∘ vC = v ∧ Language.Structure.RelMap rel vC)
  }
  let _ : L.Structure N := instN
  let f : L.Embedding B N := {
    toFun := fMap
    inj' := hf_inj
    map_fun' := fun {n} fn vB => by
      symm
      change (if h1 : ∃ vB' : Fin n → B, fMap ∘ vB' = fMap ∘ vB then _ else _) = _
      have hex : ∃ vB' : Fin n → B, fMap ∘ vB' = fMap ∘ vB := ⟨vB, rfl⟩
      rw [dif_pos hex]
      have hch : hex.choose = vB := by
        funext i
        exact hf_inj (congr_fun hex.choose_spec i)
      rw [hch]
    map_rel' := fun {n} rel vB => by
      change ((∃ vB' : Fin n → B, fMap ∘ vB' = fMap ∘ vB ∧ Language.Structure.RelMap rel vB') ∨
        (∃ vC : Fin n → C, gMap ∘ vC = fMap ∘ vB ∧ Language.Structure.RelMap rel vC)) ↔
        Language.Structure.RelMap rel vB
      constructor
      · rintro (⟨vB', hEq, hR⟩ | ⟨vC, hEq, hR⟩)
        · have : vB' = vB := funext fun i => hf_inj (congr_fun hEq i)
          exact this ▸ hR
        · have hval : (fun i => (vC i).val) = (fun i => (vB i).val) := by
            funext i
            exact ((hfg_eq_val (vB i) (vC i) (congr_fun hEq i).symm).2).symm
          change Language.Structure.RelMap rel (fun i => (vC i).val) at hR
          change Language.Structure.RelMap rel (fun i => (vB i).val)
          exact hval ▸ hR
      · intro hR
        exact Or.inl ⟨vB, rfl, hR⟩
  }
  let g : L.Embedding C N := {
    toFun := gMap
    inj' := hg_inj
    map_fun' := fun {n} fn vC => by
      symm
      change (if h1 : ∃ vB : Fin n → B, fMap ∘ vB = gMap ∘ vC then _ else _) = _
      by_cases h1 : ∃ vB : Fin n → B, fMap ∘ vB = gMap ∘ vC
      · rw [dif_pos h1]
        have hmemA : ∀ i, (h1.choose i).val ∈ A ∧ (h1.choose i).val = (vC i).val := by
          intro i
          have h := hfg_eq_val (h1.choose i) (vC i) (congr_fun h1.choose_spec i)
          exact ⟨h.2 ▸ h.1, h.2⟩
        have hval_eq : (fun i => (h1.choose i).val) = (fun i => (vC i).val) :=
          funext fun i => (hmemA i).2
        have hfunA : Language.Structure.funMap fn (fun i => (vC i).val) ∈ A :=
          A.fun_mem fn (fun i => (vC i).val) (fun i => (hmemA i).2 ▸ (hmemA i).1)
        dsimp [fMap, gMap]
        have hfunC_val : (Language.Structure.funMap fn vC).val =
            Language.Structure.funMap fn (fun i => (vC i).val) := rfl
        have hfunB_val : (Language.Structure.funMap fn h1.choose).val =
            Language.Structure.funMap fn (fun i => (h1.choose i).val) := rfl
        rw [dif_pos (hfunC_val.symm ▸ hfunA)]
        congr 1
        apply Subtype.ext
        rw [hfunB_val, hval_eq]; rfl
      · rw [dif_neg h1]
        have hex : ∃ vC' : Fin n → C, gMap ∘ vC' = gMap ∘ vC := ⟨vC, rfl⟩
        rw [dif_pos hex]
        have hch : hex.choose = vC := funext fun i => hg_inj (congr_fun hex.choose_spec i)
        rw [hch]
    map_rel' := fun {n} rel vC => by
      change ((∃ vB : Fin n → B, fMap ∘ vB = gMap ∘ vC ∧ Language.Structure.RelMap rel vB) ∨
        (∃ vC' : Fin n → C, gMap ∘ vC' = gMap ∘ vC ∧ Language.Structure.RelMap rel vC')) ↔
        Language.Structure.RelMap rel vC
      constructor
      · rintro (⟨vB, hEq, hR⟩ | ⟨vC', hEq, hR⟩)
        · have hval : (fun i => (vB i).val) = (fun i => (vC i).val) :=
            funext fun i => (hfg_eq_val (vB i) (vC i) (congr_fun hEq i)).2
          change Language.Structure.RelMap rel (fun i => (vB i).val) at hR
          change Language.Structure.RelMap rel (fun i => (vC i).val)
          exact hval ▸ hR
        · have : vC' = vC := funext fun i => hg_inj (congr_fun hEq i)
          exact this ▸ hR
      · intro hR
        exact Or.inr ⟨vC, rfl, hR⟩
  }
  refine ⟨N, instN, f, g, hfg_agree, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨b, rfl⟩, ⟨c, hgc⟩⟩
    obtain ⟨hcA, hbc⟩ := hfg_eq_val b c hgc.symm
    refine ⟨⟨c.val, hcA⟩, ?_⟩
    change fMap (A.inclusion hB ⟨c.val, hcA⟩) = fMap b
    congr 1
    exact Subtype.ext hbc.symm
  · rintro ⟨a, rfl⟩
    exact ⟨⟨A.inclusion hB a, rfl⟩, ⟨A.inclusion hC a, (hfg_agree a).symm⟩⟩
