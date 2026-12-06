import OMAStatements.S_mo_186126
import Mathlib

namespace MO186126

open OMA.S_mo_186126 OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorGrid
  OMA.S_mo_186126.CorridorSampling

open scoped Classical

section generic

variable {E : Type*} [DecidableEq E]

theorem fits_cons_req (T : Finset E) (e : E) (req del : List E) :
    fits T (e :: req) del ↔ e ∈ T ∧ fits T req del := by
  unfold fits; simp only [List.mem_cons, forall_eq_or_imp]; tauto

theorem fits_cons_del (T : Finset E) (e : E) (req del : List E) :
    fits T req (e :: del) ↔ e ∉ T ∧ fits T req del := by
  unfold fits; simp only [List.mem_cons, forall_eq_or_imp]; tauto

theorem fits_append (T : Finset E) (r1 r2 d1 d2 : List E) :
    fits T (r1 ++ r2) (d1 ++ d2) ↔ fits T r1 d1 ∧ fits T r2 d2 := by
  unfold fits; simp only [List.mem_append]; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun e he => h1 e (Or.inl he), fun e he => h2 e (Or.inl he)⟩,
      ⟨fun e he => h1 e (Or.inr he), fun e he => h2 e (Or.inr he)⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    exact ⟨fun e he => he.elim (a1 e) (b1 e), fun e he => he.elim (a2 e) (b2 e)⟩

theorem card_split (s : Finset (Finset E)) (e : E) :
    (s.filter fun T => e ∈ T).card + (s.filter fun T => e ∉ T).card = s.card :=
  Finset.card_filter_add_card_filter_not _

theorem force_eq (U : Finset (Finset E)) (oracle : List E → ℤ)
    (ho : ∀ del, oracle del = ((U.filter fun T => ∀ e ∈ del, e ∉ T).card : ℤ)) :
    ∀ req del, force oracle req del = ((U.filter fun T => fits T req del).card : ℤ) := by
  intro req
  induction req with
  | nil =>
    intro del
    rw [force, ho]
    congr 2
    ext T
    simp [fits]
  | cons e req ih =>
    intro del
    rw [force, ih, ih]
    have h := card_split (U.filter fun T => fits T req del) e
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have h1 : (U.filter fun T => fits T req del ∧ e ∈ T) = U.filter fun T => fits T (e :: req) del := by
      apply Finset.filter_congr; intro T _; rw [fits_cons_req]; tauto
    have h2 : (U.filter fun T => fits T req del ∧ e ∉ T) = U.filter fun T => fits T req (e :: del) := by
      apply Finset.filter_congr; intro T _; rw [fits_cons_del]; tauto
    rw [h1, h2] at h
    omega

theorem avoid_eq (U : Finset (Finset E)) (oracle : List E → ℤ)
    (ho : ∀ del, oracle del = ((U.filter fun T => ∀ e ∈ del, e ∉ T).card : ℤ)) :
    ∀ pats req del, avoid oracle pats req del =
      ((U.filter fun T => fits T req del ∧ ∀ p ∈ pats, ¬ fits T p.1 p.2).card : ℤ) := by
  intro pats
  induction pats with
  | nil =>
    intro req del
    rw [avoid, force_eq U oracle ho]
    congr 2
    ext T
    simp
  | cons b rest ih =>
    intro req del
    rw [avoid, ih, ih]
    set s := U.filter fun T => fits T req del ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2
    have h : (s.filter fun T => fits T b.1 b.2).card + (s.filter fun T => ¬ fits T b.1 b.2).card = s.card :=
      Finset.card_filter_add_card_filter_not _
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have h1 : (U.filter fun T => (fits T req del ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2) ∧ fits T b.1 b.2) =
        U.filter fun T => fits T (b.1 ++ req) (b.2 ++ del) ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2 := by
      apply Finset.filter_congr; intro T _; rw [fits_append]; tauto
    have h2 : (U.filter fun T => (fits T req del ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2) ∧ ¬ fits T b.1 b.2) =
        U.filter fun T => fits T req del ∧ ∀ p ∈ b :: rest, ¬ fits T p.1 p.2 := by
      apply Finset.filter_congr; intro T _; simp only [List.mem_cons, forall_eq_or_imp]; tauto
    rw [h1, h2] at h
    omega

/-- decoding is a bijection onto the fitting family -/
theorem decode_prop (CF : Finset (Finset E)) (G : Finset E) (hsub : ∀ T ∈ CF, T ⊆ G)
    (ways : List E → List E → ℕ)
    (hw : ∀ r d, ways r d = (CF.filter fun T => fits T r d).card) :
    ∀ es r d, (∀ e ∈ G, e ∈ es ∨ e ∈ r ∨ e ∈ d) →
      (∀ i < (CF.filter fun T => fits T r d).card, decode ways es r d i ∈ CF.filter fun T => fits T r d) ∧
      ∀ i < (CF.filter fun T => fits T r d).card, ∀ j < (CF.filter fun T => fits T r d).card,
        decode ways es r d i = decode ways es r d j → i = j := by
  intro es
  induction es with
  | nil =>
    intro r d hcov
    have hall : ∀ T ∈ CF.filter (fun T => fits T r d), T = r.toFinset := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨hTC, hreq, hdel⟩ := hT
      ext x
      rw [List.mem_toFinset]
      constructor
      · intro hx
        rcases hcov x (hsub T hTC hx) with h | h | h
        · simp at h
        · exact h
        · exact absurd hx (hdel x h)
      · intro hx; exact hreq x hx
    have hcard : (CF.filter fun T => fits T r d).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [hall a ha, hall b hb]
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < (CF.filter fun T => fits T r d).card)
      have := hall T hT
      simp only [decode]
      rw [← this]; exact hT
    · intro i hi j hj _
      omega
  | cons e es ih =>
    intro r d hcov
    have hcovL : ∀ x ∈ G, x ∈ es ∨ x ∈ r ∨ x ∈ e :: d := by
      intro x hx
      rcases hcov x hx with h | h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl h)))
        · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inr h)))
    have hcovR : ∀ x ∈ G, x ∈ es ∨ x ∈ e :: r ∨ x ∈ d := by
      intro x hx
      rcases hcov x hx with h | h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl h)))
        · exact Or.inl h
      · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inr h)))
      · exact Or.inr (Or.inr h)
    obtain ⟨memL, injL⟩ := ih r (e :: d) hcovL
    obtain ⟨memR, injR⟩ := ih (e :: r) d hcovR
    set SL := CF.filter fun T => fits T r (e :: d)
    set SR := CF.filter fun T => fits T (e :: r) d
    set S := CF.filter fun T => fits T r d
    have hsplit : SR.card + SL.card = S.card := by
      have h := card_split S e
      rw [Finset.filter_filter, Finset.filter_filter] at h
      have h1 : (CF.filter fun T => fits T r d ∧ e ∈ T) = SR := by
        apply Finset.filter_congr; intro T _; rw [fits_cons_req]; tauto
      have h2 : (CF.filter fun T => fits T r d ∧ e ∉ T) = SL := by
        apply Finset.filter_congr; intro T _; rw [fits_cons_del]; tauto
      rw [h1, h2] at h; exact h
    have hSLS : SL ⊆ S := by
      intro T hT; rw [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, (fits_cons_del T e r d).mp hT.2 |>.2⟩
    have hSRS : SR ⊆ S := by
      intro T hT; rw [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, (fits_cons_req T e r d).mp hT.2 |>.2⟩
    have hwL : ways r (e :: d) = SL.card := hw r (e :: d)
    have hdec : ∀ i, decode ways (e :: es) r d i =
        if i < SL.card then decode ways es r (e :: d) i else decode ways es (e :: r) d (i - SL.card) := by
      intro i; simp only [decode, hwL]
    have notinL : ∀ i < SL.card, e ∉ decode ways es r (e :: d) i := by
      intro i hi
      have := memL i hi
      rw [Finset.mem_filter, fits_cons_del] at this
      exact this.2.1
    have inR : ∀ i < SR.card, e ∈ decode ways es (e :: r) d i := by
      intro i hi
      have := memR i hi
      rw [Finset.mem_filter, fits_cons_req] at this
      exact this.2.1
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [hdec]
      split_ifs with h
      · exact hSLS (memL i h)
      · exact hSRS (memR (i - SL.card) (by omega))
    · intro i hi j hj hij
      rw [hdec, hdec] at hij
      split_ifs at hij with h1 h2 h2
      · exact injL i h1 j h2 hij
      · exact absurd (hij ▸ inR (j - SL.card) (by omega)) (notinL i h1)
      · exact absurd (hij.symm ▸ inR (i - SL.card) (by omega)) (notinL j h2)
      · have := injR (i - SL.card) (by omega) (j - SL.card) (by omega) hij
        omega

end generic

section grid

variable {r c : ℕ}

theorem ordinary_eq (del : List (Edge r c)) :
    ordinaryTreeCount r c del = (((trees r c).filter fun T => ∀ e ∈ del, e ∉ T).card : ℤ) := by
  unfold ordinaryTreeCount trees
  congr 2
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h3⟩, fun e he heT => ?_⟩
    exact Finset.disjoint_left.mp h2 heT (List.mem_toFinset.mpr he)
  · rintro ⟨⟨h1, h3⟩, h2⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [Finset.disjoint_left]
    intro e heT hed
    exact h2 e (List.mem_toFinset.mp hed) heT

theorem tree_sub {T : Finset (Edge r c)} (hT : T ∈ trees r c) : T ⊆ gridEdges r c := by
  unfold trees at hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  exact hT.1

theorem adj_iff {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c) (v w : Cell r c) :
    (edgeGraph T).Adj v w ↔ s(v, w) ∈ T := by
  unfold edgeGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have := hT h
    unfold gridEdges at this
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
    exact this.ne

theorem corridor_iff {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c) :
    hasCorridor T ↔ ∃ p ∈ patterns r c, fits T p.1 p.2 := by
  constructor
  · rintro ⟨v, a, b, hop, hadj⟩
    refine ⟨pattern v a b, ?_, ?_⟩
    · unfold patterns
      rw [List.mem_map]
      exact ⟨(v, a, b), by rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hop⟩, rfl⟩
    · unfold pattern fits
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (adj_iff hT v a).mp ((hadj a).mpr (Or.inl rfl))
        · exact (adj_iff hT v b).mp ((hadj b).mpr (Or.inr rfl))
      · intro e he heT
        rw [List.mem_map] at he
        obtain ⟨w, hw, rfl⟩ := he
        rw [Finset.mem_toList, Finset.mem_filter] at hw
        obtain ⟨_, _, hwa, hwb⟩ := hw
        have := (hadj w).mp ((adj_iff hT v w).mpr heT)
        tauto
  · rintro ⟨p, hp, hfit⟩
    unfold patterns at hp
    rw [List.mem_map] at hp
    obtain ⟨⟨v, a, b⟩, ht, rfl⟩ := hp
    rw [Finset.mem_toList, Finset.mem_filter] at ht
    have hop : opposite v a b := ht.2
    refine ⟨v, a, b, hop, fun w => ?_⟩
    unfold pattern fits at hfit
    obtain ⟨hreq, hdel⟩ := hfit
    rw [adj_iff hT]
    constructor
    · intro hw
      by_contra hne
      push Not at hne
      have hgrid : (grid r c).Adj v w := by
        have := hT hw
        unfold gridEdges at this
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
      apply hdel (s(v, w)) _ hw
      rw [List.mem_map]
      exact ⟨w, by rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgrid, hne.1, hne.2⟩, rfl⟩
    · rintro (rfl | rfl)
      · exact hreq _ (by simp)
      · exact hreq _ (by simp)

set_option maxHeartbeats 1000000 in
theorem count_eq (req del : List (Edge r c)) :
    corridorCount r c req del =
      (((corridorFreeTrees r c).filter (fun T => fits T req del)).card : ℤ) := by
  show avoid (ordinaryTreeCount r c) (patterns r c) req del = _
  have hcor : ∀ T ∈ trees r c, hasCorridor T ↔ ∃ p ∈ patterns r c, fits T p.1 p.2 :=
    fun T hT => corridor_iff (tree_sub hT)
  generalize patterns r c = P at hcor ⊢
  rw [avoid_eq (trees r c) (ordinaryTreeCount r c) (by intro del; rw [ordinary_eq]; congr 2; ext T; simp only [Finset.mem_filter]) P req del]
  have hset : ((trees r c).filter fun T => fits T req del ∧ ∀ p ∈ P, ¬ fits T p.1 p.2) =
      (corridorFreeTrees r c).filter (fun T => fits T req del) := by
    ext T
    unfold corridorFreeTrees
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hT, h1, h2⟩
      refine ⟨⟨hT, ?_⟩, h1⟩
      rw [hcor T hT]
      exact fun ⟨p, hp, hf⟩ => h2 p hp hf
    · rintro ⟨⟨hT, h2⟩, h1⟩
      rw [hcor T hT] at h2
      exact ⟨hT, h1, fun p hp hf => h2 ⟨p, hp, hf⟩⟩
  rw [hset]

end grid

end MO186126

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  refine ⟨fun req del => MO186126.count_eq req del, ?_⟩
  have hsub : ∀ T ∈ OMA.S_mo_186126.CorridorGrid.corridorFreeTrees r c,
      T ⊆ OMA.S_mo_186126.CorridorGrid.gridEdges r c :=
    fun T hT => MO186126.tree_sub (Finset.mem_filter.mp hT).1
  obtain ⟨hmem, hinj⟩ := MO186126.decode_prop (OMA.S_mo_186126.CorridorGrid.corridorFreeTrees r c)
    (OMA.S_mo_186126.CorridorGrid.gridEdges r c) hsub
    (fun required deleted => (OMA.S_mo_186126.CorridorGrid.corridorCount r c required deleted).toNat)
    (by
      intro rq dl
      show (OMA.S_mo_186126.CorridorGrid.corridorCount r c rq dl).toNat = _
      rw [MO186126.count_eq, Int.toNat_natCast])
    (OMA.S_mo_186126.CorridorGrid.gridEdges r c).toList [] []
    (fun e he => Or.inl (Finset.mem_toList.mpr he))
  have hcard : ((OMA.S_mo_186126.CorridorGrid.corridorFreeTrees r c).filter
      fun T => OMA.S_mo_186126.CorridorCount.fits T [] []).card =
      (OMA.S_mo_186126.CorridorGrid.corridorFreeTrees r c).card := by
    congr 1; ext T; simp [OMA.S_mo_186126.CorridorCount.fits]
  let f : Fin (OMA.S_mo_186126.CorridorGrid.corridorFreeTrees r c).card →
      ↥(OMA.S_mo_186126.CorridorGrid.corridorFreeTrees r c) := fun i =>
    ⟨OMA.S_mo_186126.CorridorSampling.decode
      (fun required deleted => (OMA.S_mo_186126.CorridorGrid.corridorCount r c required deleted).toNat)
      (OMA.S_mo_186126.CorridorGrid.gridEdges r c).toList [] [] i.val,
      (Finset.mem_filter.mp (hmem i.val (by rw [hcard]; exact i.isLt))).1⟩
  have finj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact hinj i.val (by rw [hcard]; exact i.isLt) j.val (by rw [hcard]; exact j.isLt)
      (congrArg Subtype.val h)
  have fbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨finj, by simp⟩
  exact ⟨Equiv.ofBijective f fbij, fun i => rfl⟩
