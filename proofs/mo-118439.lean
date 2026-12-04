import OMAStatements.S_mo_118439

open OMA.S_mo_118439

noncomputable def mo118439Inv {V : Type} [Fintype V] (G : SimpleGraph V) : ℚ :=
  if Even (Fintype.card V) then 1 + (G.cliqueNum : ℚ) else 0

lemma mo118439CliqueMono {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    G.cliqueNum ≤ H.cliqueNum := by
  classical
  have hmax : ∃ s : Finset V, G.IsNClique G.cliqueNum s :=
    SimpleGraph.exists_isNClique_cliqueNum
  obtain ⟨s, hs⟩ := hmax
  have hf : Set.InjOn f (↑s : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    have hab := f.map_rel (hs.1 hx hy hne)
    rw [hxy] at hab
    exact H.loopless.irrefl _ hab
  have ht : H.IsNClique G.cliqueNum (s.image f) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact f.map_rel (hs.1 hx hy (fun h => hab (congrArg f h)))
    · rw [Finset.card_image_iff.mpr hf, hs.2]
  rw [← ht.2]
  apply SimpleGraph.IsClique.card_le_cliqueNum
  exact ht.1

lemma mo118439Card {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma mo118439Nonneg {V : Type} [Fintype V] (G : SimpleGraph V) :
    0 ≤ mo118439Inv G := by
  unfold mo118439Inv
  split
  · positivity
  · exact le_rfl

lemma mo118439CardZero {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (he : Even (Fintype.card V)) : mo118439Inv (cardG G v) = 0 := by
  have hn : ¬ Even (Fintype.card {w : V // w ≠ v}) := by
    rw [mo118439Card]
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    rcases he with ⟨k, hk⟩
    rintro ⟨l, hl⟩
    omega
  exact if_neg hn

theorem OMA.solution : type_of% @OMA.S_mo_118439.main := by
  classical
  refine ⟨@mo118439Inv, ?_, ?_, ?_⟩
  · intro V W _ _ G H e
    have hclique : G.cliqueNum = H.cliqueNum :=
      le_antisymm (mo118439CliqueMono e.toHom) (mo118439CliqueMono e.symm.toHom)
    unfold mo118439Inv
    rw [Fintype.card_congr e.toEquiv, hclique]
  · intro V _ G
    have f : clones G →g G := ⟨Prod.fst, fun h => h⟩
    have g : G →g clones G := ⟨fun v => (v, false), fun h => h⟩
    have hclique : (clones G).cliqueNum = G.cliqueNum :=
      le_antisymm (mo118439CliqueMono f) (mo118439CliqueMono g)
    have he : Even (Fintype.card (V × Bool)) := by
      refine ⟨Fintype.card V, ?_⟩
      rw [Fintype.card_prod]
      simp
      omega
    unfold mo118439Inv
    rw [if_pos he, hclique]
  · intro V _ _ G h
    obtain ⟨u, v, huv⟩ := h
    have hn : ¬ Even (Fintype.card V) := by
      intro he
      exact huv ((mo118439CardZero G u he).trans (mo118439CardZero G v he).symm)
    have hpos : ∃ w : V, 0 < mo118439Inv (cardG G w) := by
      by_cases hu : 0 < mo118439Inv (cardG G u)
      · exact ⟨u, hu⟩
      · have huz := le_antisymm (le_of_not_gt hu) (mo118439Nonneg (cardG G u))
        exact ⟨v, lt_of_le_of_ne (mo118439Nonneg (cardG G v)) (huz.symm.trans_ne huv)⟩
    obtain ⟨w, hw⟩ := hpos
    have hsum : 0 < ∑ x : V, mo118439Inv (cardG G x) :=
      hw.trans_le (Finset.single_le_sum (fun x _ => mo118439Nonneg (cardG G x))
        (Finset.mem_univ w))
    exact ⟨ne_of_gt hsum, by rw [show mo118439Inv G = 0 from if_neg hn, zero_div]⟩
