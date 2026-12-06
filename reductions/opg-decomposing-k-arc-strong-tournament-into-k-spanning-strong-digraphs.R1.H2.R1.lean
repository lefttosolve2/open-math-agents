import OMAReductions.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1

-- Reduction opg-decomposing-k-arc-strong-tournament-into-k-spanning-strong-digraphs.R1.H2.R1 of step opg-decomposing-k-arc-strong-tournament-into-k-spanning-strong-digraphs.R1.H2
-- Credit: @magnusbjorklof

namespace OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1_H2_R1

open Finset
open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

variable {V : Type} [Fintype V]

-- Published cases: J. Bang-Jensen and A. Yeo, Combinatorica 24 (2004), 331–349.
-- https://pure.royalholloway.ac.uk/files/889922/paper_yeo_2.pdf
/-- The nontrivial tight-cut case of Bang-Jensen and Yeo. The equality is
expressed using just the lowest scores with the given shore size. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → IsTournament G → IsKArcStrong G k →
    (∃ S : Finset V, 2 ≤ S.card ∧ S.card+2 ≤ Fintype.card V ∧ (∀ x ∈ S, ∀ y ∉ S, (univ.filter (G.Adj x)).card ≤ (univ.filter (G.Adj y)).card) ∧
      2 * (∑ v ∈ S, (univ.filter (G.Adj v)).card) + S.card = S.card*S.card + 2*k) → 
    ∃ c : V → V → Fin k, ∀ i : Fin k, IsStrong ({ Adj := fun x y => G.Adj x y ∧ c x y = i } : Digraph V)

/-- The published high minimum semidegree case of Bang-Jensen and Yeo. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → IsTournament G → IsKArcStrong G k →
    (∀ v, 37*k ≤ (univ.filter (G.Adj v)).card ∧ 37*k ≤ (univ.filter (fun u => G.Adj u v)).card) → 
    ∃ c : V → V → Fin k, ∀ i : Fin k, IsStrong ({ Adj := fun x y => G.Adj x y ∧ c x y = i } : Digraph V)

/-- The remaining case uses score data alone for the connectivity assumptions.
The singleton and cosingleton inequalities may be equalities. -/
def H3 : Prop := ∀ (V : Type) [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → IsTournament G →
    (∃ v, (univ.filter (G.Adj v)).card < 37*k ∨ (univ.filter (fun u => G.Adj u v)).card < 37*k) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V → (∀ x ∈ S, ∀ y ∉ S, (univ.filter (G.Adj x)).card ≤ (univ.filter (G.Adj y)).card) →
      S.card*S.card + 2*k ≤ 2*(∑ v ∈ S, (univ.filter (G.Adj v)).card) + S.card) →
    (∀ S : Finset V, 2 ≤ S.card → S.card+2 ≤ Fintype.card V → (∀ x ∈ S, ∀ y ∉ S, (univ.filter (G.Adj x)).card ≤ (univ.filter (G.Adj y)).card) →
      S.card*S.card + 2*k < 2*(∑ v ∈ S, (univ.filter (G.Adj v)).card) + S.card) → 
    ∃ c : V → V → Fin k, ∀ i : Fin k, IsStrong ({ Adj := fun x y => G.Adj x y ∧ c x y = i } : Digraph V)

-- Cut characterization and the tournament arc count from @Air-crypto, parent reduction R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4006b89c2032ffc59a737da3f7125ee8014f265b/reductions/opg-decomposing-k-arc-strong-tournament-into-k-spanning-strong-digraphs.R2.lean#L121-L158 (via LTS Wiki)
theorem strong_iff_cut {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V] {k : ℕ} :
    IsKArcStrong G k ↔ ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      k ≤ ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  constructor
  · intro h S hn hc
    by_contra! hk
    let F := (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
      by_contra! h'
      exact hc (Finset.eq_univ_of_forall h')
    have hkeep (u v : V) (hu : u ∈ S) (he : (deleteArcs G F).Adj u v) : v ∈ S := by
      by_contra hv
      exact he.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hu,Finset.mem_compl.mpr hv⟩,he.1⟩)
    have hall (w : V) (p : Relation.ReflTransGen (deleteArcs G F).Adj a w) : w ∈ S := by
      induction p with
      | refl => exact ha
      | tail hp he ih => exact hkeep _ _ ih he
    exact hb (hall b (h F hk a b))
  · intro h F hF a b
    by_contra hab
    let S := Finset.univ.filter (Relation.ReflTransGen (deleteArcs G F).Adj a)
    have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    have hb : b ∉ S := by simpa [S] using hab
    have hs : S ≠ Finset.univ := by
      intro he
      exact hb (he ▸ Finset.mem_univ b)
    have hc := h S ⟨a,ha⟩ hs
    have hsub : (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2) ⊆ F := by
      rintro ⟨u,v⟩ hm
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hm
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
      by_contra hv'
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2.tail ⟨he,hv'⟩⟩)
    exact (not_lt_of_ge (hc.trans (Finset.card_le_card hsub))) hF

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4006b89c2032ffc59a737da3f7125ee8014f265b/reductions/opg-decomposing-k-arc-strong-tournament-into-k-spanning-strong-digraphs.R2.lean#L207-L274 (via LTS Wiki)
private theorem arc_count_formula {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V]
    (ht : IsTournament G) (S : Finset V) :
    2 * (∑ v ∈ S, (Finset.univ.filter (G.Adj v)).card) + S.card =
      S.card * S.card + 2 * ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  let I := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  let E := (S ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2)
  let O := (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)
  let R := I.map (Equiv.prodComm V V).toEmbedding
  let D := S.map (⟨fun p => (p,p),fun _ _ h => congrArg Prod.fst h⟩ : V ↪ V × V)
  have hI (p : V × V) : p ∈ I ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 := by
    simp [I,and_assoc]
  have hR (p : V × V) : p ∈ R ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.2 p.1 := by
    rcases p with ⟨v,w⟩
    simp [R,I,and_assoc,and_comm]
  have hD (p : V × V) : p ∈ D ↔ p.1 ∈ S ∧ p.1 = p.2 := by
    rcases p with ⟨u,v⟩
    simp only [D,Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl,rfl⟩
      exact ⟨hx,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨u,h,rfl⟩
  have hIR : Disjoint I R := by
    rw [Finset.disjoint_left]
    intro p hi hr
    have he := ((hI p).mp hi).2.2
    have hn : p.1 ≠ p.2 := by intro h; exact ht.1 _ (h ▸ he)
    exact (ht.2 _ _ hn).mp he ((hR p).mp hr).2.2
  have hIRD : Disjoint (I ∪ R) D := by
    rw [Finset.disjoint_left]
    intro p hr hd
    have he := ((hD p).mp hd).2
    rcases Finset.mem_union.mp hr with h | h
    · exact ht.1 _ (he ▸ ((hI p).mp h).2.2)
    · exact ht.1 _ (he ▸ ((hR p).mp h).2.2)
  have hU : (I ∪ R) ∪ D = S ×ˢ S := by
    ext p
    simp only [Finset.mem_union,hI,hR,hD,Finset.mem_product]
    by_cases h : p.1 = p.2
    · simp [h,ht.1]
    · have h' := ht.2 p.1 p.2 h
      tauto
  have hnI : 2 * I.card + S.card = S.card*S.card := by
    have h := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint hIRD, Finset.card_union_of_disjoint hIR,
      Finset.card_product] at h
    simp only [D,R,Finset.card_map] at h
    omega
  have hE : E = I ∪ O := by
    ext p
    simp only [E,O,hI,Finset.mem_union,Finset.mem_filter,Finset.mem_product,
      Finset.mem_univ,and_true,Finset.mem_compl, and_assoc]
    tauto
  have hIO : Disjoint I O := by
    rw [Finset.disjoint_left]
    intro p hi ho
    have he := (Finset.mem_product.mp (Finset.mem_filter.mp ho).1).2
    exact (Finset.mem_compl.mp he) ((hI p).mp hi).2.1
  have hSum : E.card = ∑ v ∈ S, (Finset.univ.filter (G.Adj v)).card := by
    let T : Finset (Σ _ : V, V) := S.sigma (fun v => Finset.univ.filter (G.Adj v))
    have he : T.map (Equiv.sigmaEquivProd V V).toEmbedding = E := by
      ext ⟨v,w⟩
      simp [T,E,Equiv.sigmaEquivProd]
    rw [← he,Finset.card_map,Finset.card_sigma]
  rw [hE,Finset.card_union_of_disjoint hIO] at hSum
  change _ = S.card * S.card + 2 * O.card
  omega

/-- For each shore there is a lowest-score shore of the same size, with a cut
no larger. Ties in the score sequence may be broken arbitrarily. -/
theorem prefix_cut_le {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V]
    (ht : IsTournament G) (S : Finset V) :
    ∃ T : Finset V, T.card = S.card ∧ (∀ x ∈ T, ∀ y ∉ T, (univ.filter (G.Adj x)).card ≤ (univ.filter (G.Adj y)).card) ∧
      ((T ×ˢ Tᶜ).filter (fun e => G.Adj e.1 e.2)).card ≤
      ((S ×ˢ Sᶜ).filter (fun e => G.Adj e.1 e.2)).card := by
  classical
  let choices := (univ : Finset V).powersetCard S.card
  have hS : S ∈ choices := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image choices (fun A => ∑ v ∈ A, (univ.filter (G.Adj v)).card) ⟨S,hS⟩
  have hc := (mem_powersetCard.mp hT).2
  refine ⟨T, hc, ?_, ?_⟩
  · intro x hx y hy
    let B := T.erase x
    have hyB : y ∉ B := fun h => hy (mem_of_mem_erase h)
    have hcard := card_erase_add_one hx
    have hswap : insert y B ∈ choices := by
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem hyB]
      exact hcard.trans hc
    have hle := hmin _ hswap
    have he := sum_erase_add (s := T) (fun v => (univ.filter (G.Adj v)).card) hx
    rw [sum_insert hyB] at hle
    dsimp [B] at hle
    omega
  · have hle := hmin S hS
    change (∑ v ∈ T, (univ.filter (G.Adj v)).card) ≤ ∑ v ∈ S, (univ.filter (G.Adj v)).card at hle
    have hTcount := arc_count_formula ht T
    have hScount := arc_count_formula ht S
    rw [hc] at hTcount
    omega

/-- Prefix inequalities suffice for every cut, even with repeated scores. -/
theorem arcstrong_iff_prefixes {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V]
    (ht : IsTournament G) (k : ℕ) :
    IsKArcStrong G k ↔ ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V → (∀ x ∈ S, ∀ y ∉ S, (univ.filter (G.Adj x)).card ≤ (univ.filter (G.Adj y)).card) →
      S.card*S.card+2*k ≤ 2*(∑ v ∈ S, (univ.filter (G.Adj v)).card)+S.card := by
  classical
  rw [strong_iff_cut]
  constructor
  · intro h S hn hs _
    have hnu : S ≠ univ := by intro he; simp [he] at hs
    have hc := h S hn hnu
    have H := arc_count_formula ht S
    omega
  · intro h S hn hs
    obtain ⟨T, he, hp, hle⟩ := prefix_cut_le ht S
    have hsize := card_lt_card (ssubset_univ_iff.mpr hs)
    rw [card_univ] at hsize
    have hTn : T.Nonempty := card_pos.mp (he ▸ card_pos.mpr hn)
    have hsum := h T hTn (he ▸ hsize) hp
    have H := arc_count_formula ht T
    omega

theorem main : H1 → H2 → H3 → OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1.H2 := by
  classical
  intro hcut hhigh hrest V inst G k hk ht hs
  have hpre := (arcstrong_iff_prefixes ht k).mp hs
  by_cases tight : ∃ S : Finset V, 2 ≤ S.card ∧ S.card+2 ≤ Fintype.card V ∧ (∀ x ∈ S, ∀ y ∉ S, (univ.filter (G.Adj x)).card ≤ (univ.filter (G.Adj y)).card) ∧
      2 * (∑ v ∈ S, (univ.filter (G.Adj v)).card) + S.card = S.card*S.card + 2*k
  · exact hcut V G k hk ht hs tight
  by_cases high : ∀ v, 37*k ≤ (univ.filter (G.Adj v)).card ∧ 37*k ≤ (univ.filter (fun u => G.Adj u v)).card
  · exact hhigh V G k hk ht hs high
  push Not at high
  refine hrest V G k hk ht ?_ hpre ?_
  · obtain ⟨v,hv⟩ := high
    exact ⟨v, by by_cases h : 37*k ≤ (univ.filter (G.Adj v)).card; exact Or.inr (hv h); exact Or.inl (by omega)⟩
  · intro S h₂ h₂' hP
    have hle := hpre S (card_pos.mp (by omega)) (by omega) hP
    exact lt_of_le_of_ne hle (fun he => tight ⟨S,h₂,h₂',hP,he.symm⟩)

end OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1_H2_R1
