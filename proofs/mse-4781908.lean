import OMAStatements.S_mse_4781908

open OMA.S_mse_4781908

private def sheet {V : Type} (b : Bool) : V ↪ V × Bool :=
  ⟨fun u => (u,b),fun _ _ h => congrArg Prod.fst h⟩

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S,hS,hk⟩
    have lift (b : Bool) : dominates (doubled G) (S.map (sheet b)) := by
      rintro ⟨v,t⟩
      obtain ⟨u,hu,huv⟩ := hS v
      refine ⟨(u,b), Finset.mem_map.mpr ⟨u,hu,rfl⟩, ?_⟩
      rcases huv with rfl | h
      · by_cases e : b = t
        · exact Or.inl (by rw [e])
        · exact Or.inr (Or.inr ⟨rfl,e⟩)
      · exact Or.inr (Or.inl h)
    have hd : Disjoint (S.map (sheet false)) (S.map (sheet true)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hy
      have he : true = false := congrArg Prod.snd hv
      cases he
    refine ⟨S.map (sheet false), S.map (sheet true), lift false, lift true, ?_⟩
    rw [Finset.card_map, Finset.card_map, Finset.disjoint_iff_inter_eq_empty.mp hd,
      Finset.card_empty]
    omega
  · rintro ⟨A,B,hA,hB,hk⟩
    have project (S : Finset (V × Bool)) (hS : dominates (doubled G) S) (hsmall : S.card ≤ k) :
        ∃ T : Finset V, dominates G T ∧ T.card ≤ k := by
      refine ⟨S.image Prod.fst, ?_, Finset.card_image_le.trans hsmall⟩
      intro v
      obtain ⟨x,hx,h⟩ := hS (v,false)
      refine ⟨x.1, Finset.mem_image_of_mem _ hx, ?_⟩
      rcases h with he | ha
      · exact Or.inl (congrArg Prod.fst he)
      · exact ha.elim Or.inr (fun he => Or.inl he.1)
    by_cases ha : A.card ≤ k
    · exact project A hA ha
    · exact project B hB (by omega)