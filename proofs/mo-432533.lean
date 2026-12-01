import OMAStatements.S_mo_432533
open OMA.S_mo_432533

private theorem choose_bound {n d : ℕ} (hd : 2 ≤ d) (hn : d < n) : n-d+1 < n.choose d := by
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨t, rfl⟩ : ∃ t, n = (k+1+1)+t := ⟨n-(k+1+1), by omega⟩
    clear hn
    induction t with
    | zero => simp only [Nat.add_zero, Nat.choose_succ_self_right]; omega
    | succ t ih =>
      change _ < ((k+1+1+t)+1).choose (k+1)
      rw [Nat.choose_succ_succ]
      change _ < (k+1+1+t).choose k + (k+1+1+t).choose (k+1)
      have hp : 0 < (k+1+1+t).choose k := Nat.choose_pos (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_mo_432533.main := by
  classical
  intro F _ n d hd hn
  refine ⟨?_, ?_, choose_bound hd hn⟩
  · let J : Type := ↑(Set.powersetCard (Fin n) d)
    let b := Pi.basisFun F (Fin n)
    let e : Fin (n.choose d) ≃ J := (Fintype.equivFinOfCardEq (by
      change Fintype.card (Set.powersetCard (Fin n) d) = _
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Set.powersetCard.card (Fin n) d)).symm
    let emb (s : J) : Fin d ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
    let v (s : J) := (⇑b) ∘ ⇑(emb s)
    have li (s : J) : LinearIndependent F (v s) := b.linearIndependent.comp _ (emb s).injective
    let G (s : J) : Gr F n d := ⟨Submodule.span F (Set.range (v s)), by simpa using finrank_span_eq_card (li s)⟩
    have mem (s : J) (x : Fin n) : b x ∈ (G s).val ↔ x ∈ s.val := by
      have hr : Set.range ⇑(emb s) = (↑s.val : Set (Fin n)) := Finset.range_orderEmbOfFin s.val (show s.val.card = d from s.property)
      change b x ∈ Submodule.span F (Set.range (⇑b ∘ ⇑(emb s))) ↔ _
      rw [Set.range_comp, hr]
      exact b.self_mem_span_image
    have inj : Function.Injective G := by
      intro s t h
      apply Subtype.ext
      apply Finset.ext
      intro x
      rw [← mem, ← mem, h]
    refine ⟨G ∘ e, inj.comp e.injective, fun i => v (e i), fun i => ⟨li _, rfl⟩, ?_⟩
    have he := (b.exteriorPower d).linearIndependent.comp (⇑e) e.injective
    convert he using 1
    · funext i
      exact (exteriorPower.basis_apply F d b (e i)).symm
    · rfl
  · intro N U h
    cases N with
    | zero => omega
    | succ m =>
      have h₁ := h Finset.univ Finset.univ_nonempty
      have h₂ := Submodule.finrank_le (⨆ i ∈ (Finset.univ : Finset (Fin (m+1))), (U i).val)
      simp only [Finset.card_univ, Fintype.card_fin] at h₁
      rw [Module.finrank_pi, Fintype.card_fin] at h₂
      omega
