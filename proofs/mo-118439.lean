import OMAStatements.S_mo_118439

open OMA.S_mo_118439

private def hasEvenTwins {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  Even (Fintype.card V) ∧ ∀ x : V, ∃ y : V, y ≠ x ∧ ∀ z : V, G.Adj x z ↔ G.Adj y z

private noncomputable def psi : Inv := by
  intro V _ G
  classical
  exact if hasEvenTwins G then 1 + (G.cliqueNum : ℚ) else 0

private lemma hasEvenTwins_iff_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    hasEvenTwins G ↔ hasEvenTwins H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  constructor
  · rintro ⟨hev, htw⟩
    refine ⟨hcard ▸ hev, fun w => ?_⟩
    obtain ⟨y, hyx, hy⟩ := htw (e.symm w)
    refine ⟨e y, fun heq => hyx (by rw [← heq, e.symm_apply_apply]), fun z => ?_⟩
    calc
      H.Adj w z ↔ H.Adj (e (e.symm w)) (e (e.symm z)) := by simp
      _ ↔ G.Adj (e.symm w) (e.symm z) := e.map_rel_iff
      _ ↔ G.Adj y (e.symm z) := hy (e.symm z)
      _ ↔ H.Adj (e y) (e (e.symm z)) := e.map_rel_iff.symm
      _ ↔ H.Adj (e y) z := by simp
  · rintro ⟨hev, htw⟩
    refine ⟨hcard.symm ▸ hev, fun x => ?_⟩
    obtain ⟨y, hyx, hy⟩ := htw (e x)
    refine ⟨e.symm y, fun heq => hyx (by rw [← heq, e.apply_symm_apply]), fun z => ?_⟩
    calc
      G.Adj x z ↔ H.Adj (e x) (e z) := e.map_rel_iff.symm
      _ ↔ H.Adj y (e z) := hy (e z)
      _ ↔ H.Adj (e (e.symm y)) (e z) := by simp
      _ ↔ G.Adj (e.symm y) z := e.map_rel_iff

private lemma cliqueNum_eq_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum := by
  classical
  have hset : {n : ℕ | ∃ s, G.IsNClique n s} = {n : ℕ | ∃ s, H.IsNClique n s} := by
    ext n
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s.map e.toEquiv.toEmbedding, ⟨?_, ?_⟩⟩
      · intro a ha b hb hab
        rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
        exact e.map_rel_iff.mpr (hs.1 ha₀ hb₀ (fun h => hab (congrArg e h)))
      · rw [Finset.card_map, hs.2]
    · rintro ⟨s, hs⟩
      refine ⟨s.map e.symm.toEquiv.toEmbedding, ⟨?_, ?_⟩⟩
      · intro a ha b hb hab
        rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
        exact e.symm.map_rel_iff.mpr (hs.1 ha₀ hb₀ (fun h => hab (congrArg e.symm h)))
      · rw [Finset.card_map, hs.2]
  simp only [SimpleGraph.cliqueNum, hset]

private lemma cliqueNum_clones {V : Type} [Fintype V] (G : SimpleGraph V) :
    (clones G).cliqueNum = G.cliqueNum := by
  classical
  have hset : {n : ℕ | ∃ s, (clones G).IsNClique n s} = {n : ℕ | ∃ s, G.IsNClique n s} := by
    ext n
    constructor
    · rintro ⟨s, hs⟩
      have hinj : Set.InjOn (Prod.fst : V × Bool → V) (s : Set (V × Bool)) := by
        intro p hp q hq hpq
        by_contra hne
        have hadj : (clones G).Adj p q := hs.1 hp hq hne
        have hadjG : G.Adj p.1 q.1 := hadj
        rw [hpq] at hadjG
        exact G.loopless.irrefl q.1 hadjG
      refine ⟨s.image Prod.fst, ⟨?_, ?_⟩⟩
      · intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
        exact hs.1 hp hq (fun h => hab (congrArg Prod.fst h))
      · rw [Finset.card_image_of_injOn hinj, hs.2]
    · rintro ⟨s, hs⟩
      let emb : V ↪ V × Bool := ⟨fun v => (v, false), fun _ _ h => congrArg Prod.fst h⟩
      refine ⟨s.map emb, ⟨?_, ?_⟩⟩
      · intro p hp q hq hpq
        rcases Finset.mem_map.mp hp with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hq with ⟨b, hb, rfl⟩
        exact hs.1 ha hb (fun h => hpq (congrArg emb h))
      · rw [Finset.card_map, hs.2]
  simp only [SimpleGraph.cliqueNum, hset]

theorem OMA.solution : type_of% @OMA.S_mo_118439.main := by
  refine ⟨psi, ?_, ?_, ?_⟩
  · intro V W _ _ G H e
    classical
    simp only [psi, hasEvenTwins_iff_of_iso e, cliqueNum_eq_of_iso e]
  · intro V _ G
    classical
    have htw : hasEvenTwins (clones G) := by
      refine ⟨⟨Fintype.card V, ?_⟩, fun p => ?_⟩
      · rw [Fintype.card_prod, Fintype.card_bool]
        ring
      · refine ⟨(p.1, !p.2), ?_, fun z => ?_⟩
        · intro h
          have hb : (!p.2) = p.2 := congrArg Prod.snd h
          cases p.2 <;> simp at hb
        · simp [clones]
    simp only [psi, if_pos htw, cliqueNum_clones]
  · intro V _ _ G ⟨u, v, huv⟩
    classical
    have hex_nonzero : ∃ w : V, psi (cardG G w) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact huv ((hall u).trans (hall v).symm)
    rcases hex_nonzero with ⟨w0, hw0⟩
    have htw0 : hasEvenTwins (cardG G w0) := by
      by_contra hnot
      apply hw0
      simp [psi, hnot]
    have hw0_ge : (1 : ℚ) ≤ psi (cardG G w0) := by
      simp only [psi, if_pos htw0]
      have hnn : (0 : ℚ) ≤ ((cardG G w0).cliqueNum : ℚ) := Nat.cast_nonneg _
      linarith
    have hall_nn : ∀ w : V, (0 : ℚ) ≤ psi (cardG G w) := by
      intro w
      by_cases hw : hasEvenTwins (cardG G w)
      · simp only [psi, if_pos hw]
        positivity
      · simp [psi, hw]
    have hsum_pos : (0 : ℚ) < ∑ w : V, psi (cardG G w) :=
      lt_of_lt_of_le (by norm_num)
        (le_trans hw0_ge (Finset.single_le_sum (fun w _ => hall_nn w) (Finset.mem_univ w0)))
    have hcard_sub : Fintype.card ↥({w : V | w ≠ w0}) = Fintype.card V - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl) :
        ↥({w : V | w ≠ w0}) ≃ {x : V // x ≠ w0})]
      exact Fintype.card_subtype_compl (fun x : V => x = w0)
    have hodd : ¬ Even (Fintype.card V) := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w0⟩
      rcases htw0.1 with ⟨m, hm⟩
      rw [hcard_sub] at hm
      rintro ⟨k, hk⟩
      omega
    have hnot_tw : ¬ hasEvenTwins G := fun h => hodd h.1
    refine ⟨ne_of_gt hsum_pos, ?_⟩
    simp [psi, hnot_tw]
