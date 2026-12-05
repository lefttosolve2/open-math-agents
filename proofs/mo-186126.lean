import OMAStatements.S_mo_186126
import Mathlib

namespace OMA.P_mo_186126

open OMA.S_mo_186126
open OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorGrid
open OMA.S_mo_186126.CorridorSampling

open scoped Classical

section Fits

variable {E : Type*}

theorem fits_cons_req (T : Finset E) (e : E) (req d : List E) :
    fits T (e :: req) d ↔ e ∈ T ∧ fits T req d := by
  simp only [fits, List.forall_mem_cons]
  tauto

theorem fits_cons_del (T : Finset E) (e : E) (req d : List E) :
    fits T req (e :: d) ↔ e ∉ T ∧ fits T req d := by
  simp only [fits, List.forall_mem_cons]
  tauto

theorem fits_append (T : Finset E) (a b req d : List E) :
    fits T (a ++ req) (b ++ d) ↔ fits T a b ∧ fits T req d := by
  simp only [fits, List.forall_mem_append]
  tauto

theorem fits_nil_left (T : Finset E) (d : List E) : fits T [] d ↔ ∀ e ∈ d, e ∉ T := by
  simp [fits]

end Fits

section Generic

variable {E : Type*} [DecidableEq E]

theorem force_eq (U : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((U.filter fun T => fits T [] d).card : ℤ)) :
    ∀ (req d : List E), force oracle req d = ((U.filter fun T => fits T req d).card : ℤ)
  | [], d => by
    rw [force, h]
  | e :: req, d => by
    rw [force, force_eq U oracle h req d, force_eq U oracle h req (e :: d)]
    have h1 : U.filter (fun T => fits T (e :: req) d) =
        (U.filter fun T => fits T req d).filter (fun T => e ∈ T) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun T _ => by rw [fits_cons_req]; tauto
    have h2 : U.filter (fun T => fits T req (e :: d)) =
        (U.filter fun T => fits T req d).filter (fun T => ¬ e ∈ T) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun T _ => by rw [fits_cons_del]; tauto
    have h3 := Finset.card_filter_add_card_filter_not
      (s := U.filter fun T => fits T req d) (fun T => e ∈ T)
    rw [h1, h2]
    omega

theorem avoid_eq (U : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((U.filter fun T => fits T [] d).card : ℤ)) :
    ∀ (L : List (List E × List E)) (req d : List E),
      avoid oracle L req d =
        ((U.filter fun T => fits T req d ∧ ∀ p ∈ L, ¬ fits T p.1 p.2).card : ℤ)
  | [], req, d => by
    rw [avoid, force_eq U oracle h]
    have : (U.filter fun T => fits T req d) =
        U.filter fun T => fits T req d ∧ ∀ p ∈ ([] : List (List E × List E)), ¬ fits T p.1 p.2 :=
      Finset.filter_congr fun T _ => by simp
    rw [this]
  | q :: L, req, d => by
    rw [avoid, avoid_eq U oracle h L req d, avoid_eq U oracle h L (q.1 ++ req) (q.2 ++ d)]
    have h1 : U.filter (fun T => fits T req d ∧ ∀ p ∈ q :: L, ¬ fits T p.1 p.2) =
        (U.filter fun T => fits T req d ∧ ∀ p ∈ L, ¬ fits T p.1 p.2).filter
          (fun T => ¬ fits T q.1 q.2) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun T _ => by rw [List.forall_mem_cons]; tauto
    have h2 : U.filter (fun T => fits T (q.1 ++ req) (q.2 ++ d) ∧ ∀ p ∈ L, ¬ fits T p.1 p.2) =
        (U.filter fun T => fits T req d ∧ ∀ p ∈ L, ¬ fits T p.1 p.2).filter
          (fun T => fits T q.1 q.2) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun T _ => by rw [fits_append]; tauto
    have h3 := Finset.card_filter_add_card_filter_not
      (s := U.filter fun T => fits T req d ∧ ∀ p ∈ L, ¬ fits T p.1 p.2)
      (fun T => fits T q.1 q.2)
    rw [h1, h2]
    omega

theorem filter_split (S : Finset (Finset E)) (e : E) (r d : List E) :
    (S.filter fun T => fits T r d).card =
      (S.filter fun T => fits T r (e :: d)).card + (S.filter fun T => fits T (e :: r) d).card := by
  have h1 : S.filter (fun T => fits T (e :: r) d) =
      (S.filter fun T => fits T r d).filter (fun T => e ∈ T) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun T _ => by rw [fits_cons_req]; tauto
  have h2 : S.filter (fun T => fits T r (e :: d)) =
      (S.filter fun T => fits T r d).filter (fun T => ¬ e ∈ T) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun T _ => by rw [fits_cons_del]; tauto
  have h3 := Finset.card_filter_add_card_filter_not
    (s := S.filter fun T => fits T r d) (fun T => e ∈ T)
  rw [h1, h2]
  omega

theorem decode_spec (S : Finset (Finset E)) (G : Finset E) (hS : ∀ T ∈ S, T ⊆ G)
    (ways : List E → List E → ℕ)
    (hw : ∀ req d, ways req d = (S.filter fun T => fits T req d).card) :
    ∀ (es r d : List E), (∀ e ∈ G, e ∈ es ∨ e ∈ r ∨ e ∈ d) →
      (∀ i < (S.filter fun T => fits T r d).card,
        decode ways es r d i ∈ S.filter fun T => fits T r d) ∧
      (∀ i < (S.filter fun T => fits T r d).card, ∀ j < (S.filter fun T => fits T r d).card,
        decode ways es r d i = decode ways es r d j → i = j)
  | [], r, d, hcov => by
    have huniq : ∀ T ∈ S.filter (fun T => fits T r d), T = r.toFinset := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨hTS, hreq, hdel⟩ := hT
      ext x
      rw [List.mem_toFinset]
      constructor
      · intro hx
        rcases hcov x (hS T hTS hx) with h | h | h
        · simp at h
        · exact h
        · exact absurd hx (hdel x h)
      · intro hx
        exact hreq x hx
    have hle : (S.filter fun T => fits T r d).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => (huniq a ha).trans (huniq b hb).symm
    refine ⟨fun i hi => ?_, fun i hi j hj _ => by omega⟩
    obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun T => fits T r d).card)
    have hdec : decode ways [] r d i = r.toFinset := by simp [decode]
    rw [hdec, ← huniq T hT]
    exact hT
  | e :: es, r, d, hcov => by
    have hcov0 : ∀ x ∈ G, x ∈ es ∨ x ∈ r ∨ x ∈ e :: d := by
      intro x hx
      rcases hcov x hx with h | h | h
      · rcases List.mem_cons.mp h with h' | h'
        · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl h')))
        · exact Or.inl h'
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
    have hcov1 : ∀ x ∈ G, x ∈ es ∨ x ∈ e :: r ∨ x ∈ d := by
      intro x hx
      rcases hcov x hx with h | h | h
      · rcases List.mem_cons.mp h with h' | h'
        · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl h')))
        · exact Or.inl h'
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · exact Or.inr (Or.inr h)
    obtain ⟨m0, i0⟩ := decode_spec S G hS ways hw es r (e :: d) hcov0
    obtain ⟨m1, i1⟩ := decode_spec S G hS ways hw es (e :: r) d hcov1
    have hcard := filter_split S e r d
    set N0 := (S.filter fun T => fits T r (e :: d)).card with hN0
    set N1 := (S.filter fun T => fits T (e :: r) d).card with hN1
    have hdec : ∀ i, decode ways (e :: es) r d i =
        if i < N0 then decode ways es r (e :: d) i else decode ways es (e :: r) d (i - N0) := by
      intro i
      rw [decode, hw r (e :: d)]
    have sub0 : ∀ T ∈ S.filter (fun T => fits T r (e :: d)),
        T ∈ S.filter (fun T => fits T r d) ∧ e ∉ T := by
      intro T hT
      rw [Finset.mem_filter, fits_cons_del] at hT
      exact ⟨Finset.mem_filter.mpr ⟨hT.1, hT.2.2⟩, hT.2.1⟩
    have sub1 : ∀ T ∈ S.filter (fun T => fits T (e :: r) d),
        T ∈ S.filter (fun T => fits T r d) ∧ e ∈ T := by
      intro T hT
      rw [Finset.mem_filter, fits_cons_req] at hT
      exact ⟨Finset.mem_filter.mpr ⟨hT.1, hT.2.2⟩, hT.2.1⟩
    have mem : ∀ i < N0 + N1, (i < N0 → e ∉ decode ways (e :: es) r d i) ∧
        (¬ i < N0 → e ∈ decode ways (e :: es) r d i) ∧
        decode ways (e :: es) r d i ∈ S.filter (fun T => fits T r d) := by
      intro i hi
      rw [hdec i]
      by_cases h : i < N0
      · rw [if_pos h]
        exact ⟨fun _ => (sub0 _ (m0 i h)).2, fun h' => absurd h h', (sub0 _ (m0 i h)).1⟩
      · rw [if_neg h]
        have hi' : i - N0 < N1 := by omega
        exact ⟨fun h' => absurd h' h, fun _ => (sub1 _ (m1 _ hi')).2, (sub1 _ (m1 _ hi')).1⟩
    refine ⟨fun i hi => (mem i (by omega)).2.2, fun i hi j hj hij => ?_⟩
    have mi := mem i (by omega)
    have mj := mem j (by omega)
    by_cases hi0 : i < N0
    · by_cases hj0 : j < N0
      · rw [hdec i, hdec j, if_pos hi0, if_pos hj0] at hij
        exact i0 i hi0 j hj0 hij
      · exact absurd (hij ▸ mj.2.1 hj0) (mi.1 hi0)
    · by_cases hj0 : j < N0
      · exact absurd (hij ▸ mi.2.1 hi0) (mj.1 hj0)
      · rw [hdec i, hdec j, if_neg hi0, if_neg hj0] at hij
        have := i1 (i - N0) (by omega) (j - N0) (by omega) hij
        omega

end Generic

section Grid

variable {r c : ℕ}

theorem edgeGraph_adj (T : Finset (Edge r c)) (v w : Cell r c) :
    (edgeGraph T).Adj v w ↔ s(v, w) ∈ T ∧ v ≠ w := by
  simp [edgeGraph, SimpleGraph.fromEdgeSet_adj]

theorem mem_gridEdges (v w : Cell r c) : s(v, w) ∈ gridEdges r c ↔ (grid r c).Adj v w := by
  simp [gridEdges, SimpleGraph.mem_edgeFinset]

theorem fits_pattern (T : Finset (Edge r c)) (v a b : Cell r c) :
    fits T (pattern v a b).1 (pattern v a b).2 ↔
      s(v, a) ∈ T ∧ s(v, b) ∈ T ∧
        ∀ w, (grid r c).Adj v w → w ≠ a → w ≠ b → s(v, w) ∉ T := by
  simp only [fits, pattern, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, List.forall_mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨ha, hb⟩, hw⟩
    exact ⟨ha, hb, fun w h1 h2 h3 => hw w ⟨h1, h2, h3⟩⟩
  · rintro ⟨ha, hb, hw⟩
    exact ⟨⟨ha, hb⟩, fun w h => hw w h.1 h.2.1 h.2.2⟩

theorem mem_patterns (p : List (Edge r c) × List (Edge r c)) :
    p ∈ patterns r c ↔ ∃ v a b, opposite v a b ∧ pattern v a b = p := by
  simp only [patterns, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]

theorem hasCorridor_iff (T : Finset (Edge r c)) (hT : T ⊆ gridEdges r c) :
    hasCorridor T ↔ ∃ p ∈ patterns r c, fits T p.1 p.2 := by
  constructor
  · rintro ⟨v, a, b, hop, hadj⟩
    refine ⟨pattern v a b, (mem_patterns _).mpr ⟨v, a, b, hop, rfl⟩, ?_⟩
    rw [fits_pattern]
    have ha := (hadj a).mpr (Or.inl rfl)
    have hb := (hadj b).mpr (Or.inr rfl)
    rw [edgeGraph_adj] at ha hb
    refine ⟨ha.1, hb.1, fun w hw hwa hwb hmem => ?_⟩
    have := (hadj w).mp ((edgeGraph_adj T v w).mpr ⟨hmem, (grid r c).ne_of_adj hw⟩)
    rcases this with h | h
    · exact hwa h
    · exact hwb h
  · rintro ⟨p, hp, hfit⟩
    obtain ⟨v, a, b, hop, rfl⟩ := (mem_patterns _).mp hp
    rw [fits_pattern] at hfit
    obtain ⟨ha, hb, hw⟩ := hfit
    refine ⟨v, a, b, hop, fun w => ?_⟩
    rw [edgeGraph_adj]
    constructor
    · rintro ⟨hmem, hne⟩
      have hg : (grid r c).Adj v w := (mem_gridEdges v w).mp (hT hmem)
      by_contra hcon
      push Not at hcon
      exact hw w hg hcon.1 hcon.2 hmem
    · rintro (rfl | rfl)
      · exact ⟨ha, (grid r c).ne_of_adj hop.1⟩
      · exact ⟨hb, (grid r c).ne_of_adj hop.2.1⟩

theorem trees_subset (T : Finset (Edge r c)) (hT : T ∈ trees r c) : T ⊆ gridEdges r c :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1

theorem ordinaryTreeCount_eq (d : List (Edge r c)) :
    ordinaryTreeCount r c d = (((trees r c).filter fun T => fits T [] d).card : ℤ) := by
  rw [ordinaryTreeCount]
  congr 2
  ext T
  simp only [trees, Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff, fits_nil_left]
  constructor
  · rintro ⟨⟨hsub, hdis⟩, htree⟩
    refine ⟨⟨hsub, htree⟩, fun e he heT => ?_⟩
    exact Finset.disjoint_left.mp hdis heT (List.mem_toFinset.mpr he)
  · rintro ⟨⟨hsub, htree⟩, hd⟩
    refine ⟨⟨hsub, Finset.disjoint_left.mpr fun e heT hed => hd e (List.mem_toFinset.mp hed) heT⟩,
      htree⟩

theorem corridorCount_eq (req d : List (Edge r c)) :
    corridorCount r c req d =
      (((corridorFreeTrees r c).filter (fun T => fits T req d)).card : ℤ) := by
  rw [corridorCount, avoid_eq (trees r c) _ ordinaryTreeCount_eq]
  congr 2
  rw [corridorFreeTrees, Finset.filter_filter]
  exact Finset.filter_congr fun T hT => by
    rw [hasCorridor_iff T (trees_subset T hT)]
    push Not
    tauto

end Grid

end OMA.P_mo_186126

open OMA.P_mo_186126 in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  refine ⟨corridorCount_eq, ?_⟩
  set S := OMA.S_mo_186126.CorridorGrid.corridorFreeTrees r c with hSdef
  have hS : ∀ T ∈ S, T ⊆ OMA.S_mo_186126.CorridorGrid.gridEdges r c := fun T hT =>
    trees_subset T (Finset.filter_subset _ _ hT)
  have hw : ∀ req d, (fun req d => (OMA.S_mo_186126.CorridorGrid.corridorCount r c req d).toNat)
      req d = (S.filter fun T => OMA.S_mo_186126.CorridorCount.fits T req d).card := by
    intro req d
    simp only [corridorCount_eq, Int.toNat_natCast]
    rfl
  obtain ⟨hm, hi⟩ := decode_spec S (OMA.S_mo_186126.CorridorGrid.gridEdges r c) hS _ hw
    (OMA.S_mo_186126.CorridorGrid.gridEdges r c).toList [] []
    (fun e he => Or.inl (Finset.mem_toList.mpr he))
  have hfull : (S.filter fun T => OMA.S_mo_186126.CorridorCount.fits T [] []).card = S.card := by
    congr 1
    exact Finset.filter_true_of_mem fun T _ => by simp [OMA.S_mo_186126.CorridorCount.fits]
  let f : Fin S.card → S := fun i =>
    ⟨OMA.S_mo_186126.CorridorSampling.decode
      (fun req d => (OMA.S_mo_186126.CorridorGrid.corridorCount r c req d).toNat)
      (OMA.S_mo_186126.CorridorGrid.gridEdges r c).toList [] [] i.val,
      (Finset.mem_filter.mp (hm i.val (by rw [hfull]; exact i.isLt))).1⟩
  have finj : Function.Injective f := by
    intro i j hij
    have := congrArg Subtype.val hij
    exact Fin.ext (hi i.val (by rw [hfull]; exact i.isLt) j.val (by rw [hfull]; exact j.isLt) this)
  have fbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨finj, by simp⟩
  exact ⟨Equiv.ofBijective f fbij, fun i => rfl⟩
