import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2

-- Step BergeFulkersonConjecture.berge_fulkerson_conjecture.R2.H2: hypothesis H2 of reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.R2
-- Credit: @alestolfo

/-!
# Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.R2.H2`

Proves the small-cut surgery lemma for simple bridgeless cubic graphs by choosing a nontrivial
cut `S` of minimum cardinality `k ≤ 3` (necessarily `k ∈ {0, 2, 3}` by bridgelessness) and
constructing valid local two-color edge labelings on both shores `S` and `Sᶜ`:
- `k = 0`: apply the induction hypothesis directly to the induced subgraphs on `S` and `Sᶜ`.
- `k = 2`: prove shore labeling by strong induction on `|S|`: if the two cut endpoints in `S`
  are non-adjacent, join them by an edge to get a strictly smaller simple bridgeless cubic graph;
  if they are adjacent, peel them off (forcing `|S| ≥ 6`), apply induction to `S \ {u₁, u₂}`,
  match the two inner cut-edge 2-sets by parity on the even shore, and split the remaining four
  colors into two pairs.
- `k = 3`: minimality forces `|S| ≥ 3`, `|Sᶜ| ≥ 3`, and pairwise distinct cut endpoints in `S`
  (and in `Sᶜ`); contract the opposite shore to a single vertex to obtain a strictly smaller
  simple bridgeless cubic graph and pull back its 6-perfect-matching double cover.
-/

noncomputable section

namespace BergeFulkersonR2H2

open SimpleGraph Finset BergeFulkersonConjecture
open scoped Classical

private def cut {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  (S.product Finset.univ).filter (fun e : V × V => e.2 ∉ S ∧ G.Adj e.1 e.2)

private lemma mem_cut {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (e : V × V) :
    e ∈ cut G S ↔ e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2 := by
  simp [cut]

private lemma cut_card_eq_raw {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidablePred (fun e : V × V => e.2 ∉ S ∧ G.Adj e.1 e.2)] :
    ((S.product Finset.univ).filter (fun e : V × V => e.2 ∉ S ∧ G.Adj e.1 e.2)).card =
      (cut G S).card := by
  congr 1
  ext e
  simp [cut]

private lemma deleteEdges_singleton_adj {W : Type*} (H : SimpleGraph W) {u v a b : W} :
    (H.deleteEdges {s(u, v)}).Adj a b ↔ H.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  simp [SimpleGraph.deleteEdges_adj]

private lemma cut_compl_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (cut G Sᶜ).card = (cut G S).card := by
  refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
  · intro e he
    rw [mem_cut] at he ⊢
    rcases he with ⟨h1, h2, hadj⟩
    simp only [mem_compl] at h1 h2
    exact ⟨by simpa using h2, h1, hadj.symm⟩
  · intro e₁ _ e₂ _ h
    exact Prod.swap_injective h
  · intro e he
    rw [mem_cut] at he
    refine ⟨e.swap, ?_, Prod.swap_swap e⟩
    rw [mem_cut]
    simp only [Prod.fst_swap, Prod.snd_swap, mem_compl]
    exact ⟨he.2.1, not_not.mpr he.1, he.2.2.symm⟩

private lemma not_reachable_of_cut_empty {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) (U : Finset W) {u v : W}
    (hu : u ∈ U) (hv : v ∉ U) (hno : ∀ a ∈ U, ∀ b, b ∉ U → ¬ H.Adj a b) :
    ¬ H.Reachable u v := by
  rintro ⟨p⟩
  induction p with
  | nil => exact hv hu
  | @cons a b c hadj _ ih =>
    have hb : b ∈ U := by
      by_contra hbn
      exact hno a hu b hbn hadj
    exact ih hb hv

private lemma isBridgeless_iff {V : Type*} (G : SimpleGraph V) :
    G.IsBridgeless ↔ ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v := by
  constructor
  · intro h u v hadj
    have hnb := h s(u, v) (G.mem_edgeSet.mpr hadj)
    rw [SimpleGraph.isBridge_iff] at hnb
    exact not_not.mp hnb
  · intro h e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.isBridge_iff, not_not]
      exact h u v (G.mem_edgeSet.mp he)

private lemma cut_card_ne_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hbr : G.IsBridgeless) (S : Finset V) :
    (cut G S).card ≠ 1 := by
  intro hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hmem : e ∈ cut G S := by rw [he]; exact mem_singleton_self e
  rcases e with ⟨u, v⟩
  rw [mem_cut] at hmem
  rcases hmem with ⟨hu, hv, hadj⟩
  have hreach := (isBridgeless_iff G).mp hbr u v hadj
  refine not_reachable_of_cut_empty (G.deleteEdges {s(u, v)}) S hu hv (fun a ha b hb hdel => ?_) hreach
  rw [deleteEdges_singleton_adj] at hdel
  have hmem' : (a, b) ∈ cut G S := (mem_cut G S (a, b)).mpr ⟨ha, hb, hdel.1⟩
  rw [he, mem_singleton] at hmem'
  rcases Prod.mk.inj hmem' with ⟨rfl, rfl⟩
  exact hdel.2 rfl

private lemma even_card_of_involution {A : Type*} [Fintype A]
    (f : A → A) (hi : Function.Involutive f) (hn : ∀ a, f a ≠ a) :
    Even (Fintype.card A) := by
  let H : SimpleGraph A := {
    Adj := fun a b => f a = b
    symm := ⟨fun a b h => by rw [← h]; exact hi a⟩
    loopless := ⟨hn⟩
  }
  have hpm : (⊤ : H.Subgraph).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro a
    refine ⟨f a, by simp [H], fun b hb => ?_⟩
    simpa [H, eq_comm] using hb
  exact hpm.even_card

private lemma cubic_cut_degree_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G) (S : Finset V) :
    ((S.product S).filter (fun e : V × V => G.Adj e.1 e.2)).card + (cut G S).card = 3 * S.card := by
  let E := (S.product Finset.univ).filter (fun e : V × V => G.Adj e.1 e.2)
  have hE_card : E.card = 3 * S.card := by
    have heq : E = S.biUnion (fun v => (G.neighborFinset v).map
        ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨u, v⟩
      simp only [E, mem_filter, Finset.product_eq_sprod, mem_product, mem_univ, and_true,
        mem_biUnion, mem_map, G.mem_neighborFinset]
      constructor
      · intro ⟨hu, hadj⟩
        exact ⟨u, hu, v, hadj, rfl⟩
      · rintro ⟨u', hu', v', hadj, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hu', hadj⟩
    rw [heq, Finset.card_biUnion]
    · calc ∑ v ∈ S, ((G.neighborFinset v).map _).card
          = ∑ v ∈ S, (G.neighborFinset v).card := Finset.sum_congr rfl fun v _ => card_map _
        _ = ∑ v ∈ S, 3 := Finset.sum_congr rfl fun v _ => by
            rw [G.card_neighborFinset_eq_degree, hc v]
        _ = 3 * S.card := by simp [mul_comm]
    · intro x _ y _ hxy
      simp only [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      simp only [mem_map] at he1 he2
      rcases he1 with ⟨_, _, rfl⟩
      rcases he2 with ⟨_, _, h2⟩
      exact hxy (Prod.mk.inj h2).1.symm
  have hpart : ((S.product S).filter (fun e : V × V => G.Adj e.1 e.2)) = E.filter (fun e => e.2 ∈ S) := by
    ext ⟨u, v⟩
    simp only [E, mem_filter, Finset.product_eq_sprod, mem_product, mem_univ, and_true]
    tauto
  have hpart2 : cut G S = E.filter (fun e => e.2 ∉ S) := by
    ext ⟨u, v⟩
    simp only [E, cut, mem_filter, Finset.product_eq_sprod, mem_product, mem_univ, and_true]
    tauto
  rw [hpart, hpart2, Finset.card_filter_add_card_filter_not, hE_card]

private lemma cubic_cut_parity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G) (S : Finset V) :
    (cut G S).card % 2 = S.card % 2 := by
  let T := (S.product S).filter (fun e : V × V => G.Adj e.1 e.2)
  have hT_even : Even T.card := by
    have hev := even_card_of_involution (A := {e // e ∈ T})
      (fun a => ⟨a.val.swap, by
        have ha := Finset.mem_filter.mp a.property
        have hp : a.val.1 ∈ S ∧ a.val.2 ∈ S := by
          simpa [Finset.product_eq_sprod] using ha.1
        exact Finset.mem_filter.mpr
          ⟨by simpa [Finset.product_eq_sprod] using And.intro hp.2 hp.1, ha.2.symm⟩⟩)
      (fun a => Subtype.ext (Prod.swap_swap a.val))
      (fun a h => by
        have h1 : a.val.2 = a.val.1 := (Prod.mk.inj (congrArg Subtype.val h)).1
        have hadj := (Finset.mem_filter.mp a.property).2
        rw [h1] at hadj
        exact G.loopless.irrefl a.val.1 hadj)
    simpa only [Fintype.card_coe] using hev
  have hdeg : T.card + (cut G S).card = 3 * S.card := cubic_cut_degree_eq G hc S
  rcases hT_even with ⟨k, hk⟩
  omega

private lemma cubic_cut_ge_four_of_card_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G) (S : Finset V) (hS2 : S.card = 2) :
    4 ≤ (cut G S).card := by
  have hdeg := cubic_cut_degree_eq G hc S
  have hsub : (S.product S).filter (fun e : V × V => G.Adj e.1 e.2) ⊆
      (S.product S).filter (fun e : V × V => e.1 ≠ e.2) := by
    intro e he
    rw [mem_filter] at he ⊢
    exact ⟨he.1, G.ne_of_adj he.2⟩
  have hcard_off : ((S.product S).filter (fun e : V × V => e.1 ≠ e.2)).card = S.card * S.card - S.card := by
    have hdiag : ((S.product S).filter (fun e : V × V => e.1 = e.2)).card = S.card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        have hp := (mem_filter.mp he).1
        rw [Finset.product_eq_sprod, mem_product] at hp
        exact hp.1
      · intro e₁ he₁ e₂ he₂ h
        have h1 := (mem_filter.mp he₁).2
        have h2 := (mem_filter.mp he₂).2
        exact Prod.ext h (by rw [← h1, h, h2])
      · intro x hx
        exact ⟨(x, x), mem_filter.mpr
          ⟨by rw [Finset.product_eq_sprod, mem_product]; exact ⟨hx, hx⟩, rfl⟩, rfl⟩
    have htot := Finset.card_filter_add_card_filter_not (s := S.product S) (p := fun e : V × V => e.1 = e.2)
    rw [Finset.product_eq_sprod, card_product] at htot
    change ((S ×ˢ S).filter (fun e : V × V => e.1 = e.2)).card +
      ((S ×ˢ S).filter (fun e : V × V => e.1 ≠ e.2)).card = S.card * S.card at htot
    rw [Finset.product_eq_sprod] at hdiag ⊢
    omega
  have hle : ((S.product S).filter (fun e : V × V => G.Adj e.1 e.2)).card ≤ 2 := by
    calc _ ≤ ((S.product S).filter (fun e : V × V => e.1 ≠ e.2)).card := card_le_card hsub
      _ = S.card * S.card - S.card := hcard_off
      _ = 2 := by rw [hS2]
  omega

private def coverToLab {W : Type*} (H : SimpleGraph W) (M : Fin 6 → H.Subgraph)
    (v w : W) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => (M i).Adj v w)

private lemma coverToLab_symm {W : Type*} (H : SimpleGraph W) (M : Fin 6 → H.Subgraph) (v w : W) :
    coverToLab H M v w = coverToLab H M w v := by
  ext i
  simp only [coverToLab, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (M i).symm.symm _ _ h, fun h => (M i).symm.symm _ _ h⟩

private lemma coverToLab_eq_empty_of_not_adj {W : Type*} (H : SimpleGraph W)
    (M : Fin 6 → H.Subgraph) {v w : W} (hn : ¬ H.Adj v w) :
    coverToLab H M v w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  simp only [coverToLab, mem_filter, mem_univ, true_and] at hi
  exact hn ((M i).adj_sub hi)

private lemma coverToLab_card_eq_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (M : Fin 6 → H.Subgraph)
    (hcov : IsPerfectMatchingCover H 6 2 M) {v w : W} (hadj : H.Adj v w) :
    (coverToLab H M v w).card = 2 := by
  have h := hcov.2 s(v, w) (H.mem_edgeSet.mpr hadj)
  simpa only [coverToLab, Subgraph.mem_edgeSet] using h

private lemma coverToLab_existsUnique {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (M : Fin 6 → H.Subgraph)
    (hcov : IsPerfectMatchingCover H 6 2 M) (v : W) (i : Fin 6) :
    ∃! w : W, i ∈ coverToLab H M v w := by
  have h := (Subgraph.isPerfectMatching_iff.mp (hcov.1 i)) v
  simpa only [coverToLab, mem_filter, mem_univ, true_and] using h

private def ShoreLabeling {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ L : V → V → Finset (Fin 6),
    (∀ v w, L v w = L w v) ∧
    (∀ v w, v ∈ S → ¬ G.Adj v w → L v w = ∅) ∧
    (∀ v w, v ∈ S → G.Adj v w → (L v w).card = 2) ∧
    (∀ v, v ∈ S → ∀ i : Fin 6, ∃! w, i ∈ L v w)

/- ### Case 0: Zero-cut shore labeling -/

private lemma shoreLabeling_zero_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : IsCubic G) (hbr : G.IsBridgeless)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 M)
    (S : Finset V) (hS_lt : S.card < Fintype.card V) (hcut0 : (cut G S).card = 0) :
    ShoreLabeling G S := by
  have hno_cross : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S := by
    intro u hu v hadj
    by_contra hv
    have hmem : (u, v) ∈ cut G S := (mem_cut G S (u, v)).mpr ⟨hu, hv, hadj⟩
    rw [Finset.card_eq_zero.mp hcut0] at hmem
    exact notMem_empty _ hmem
  let W := {x : V // x ∈ S}
  let H : SimpleGraph W := {
    Adj := fun x y => G.Adj x.val y.val
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => G.loopless.irrefl x.val h⟩
  }
  have hcardW : Fintype.card W < Fintype.card V := by
    simpa only [W, Fintype.card_coe] using hS_lt
  have hcubicH : IsCubic H := by
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    have hbij : (H.neighborFinset x).card = (G.neighborFinset x.val).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy
        rw [H.mem_neighborFinset] at hy
        exact (G.mem_neighborFinset _ _).mpr hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro v hv
        rw [G.mem_neighborFinset] at hv
        have hvS : v ∈ S := hno_cross x.val x.property v hv
        exact ⟨⟨v, hvS⟩, (H.mem_neighborFinset _ _).mpr hv, rfl⟩
    rw [hbij, G.card_neighborFinset_eq_degree, hc x.val]
  have hbrH : H.IsBridgeless := by
    rw [isBridgeless_iff]
    intro x y hadj
    by_contra hnr
    let U : Finset V := S.filter (fun v => ∃ hv : v ∈ S, (H.deleteEdges {s(x, y)}).Reachable x ⟨v, hv⟩)
    have hxU : x.val ∈ U := mem_filter.mpr ⟨x.property, x.property, SimpleGraph.Reachable.refl x⟩
    have hyU : y.val ∉ U := by
      intro hy
      obtain ⟨_, _, hr⟩ := mem_filter.mp hy
      exact hnr hr
    have hno : ∀ a ∈ U, ∀ b, b ∉ U → ¬ (G.deleteEdges {s(x.val, y.val)}).Adj a b := by
      intro a ha b hb hdel
      rw [deleteEdges_singleton_adj] at hdel
      obtain ⟨haS, _, hra⟩ := mem_filter.mp ha
      have hbS : b ∈ S := hno_cross a haS b hdel.1
      have hne : s((⟨a, haS⟩ : W), (⟨b, hbS⟩ : W)) ≠ s(x, y) := by
        intro heq
        apply hdel.2
        have := congrArg (Sym2.map Subtype.val) heq
        simpa only [Sym2.map_mk] using this
      have hadjH : (H.deleteEdges {s(x, y)}).Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
        (deleteEdges_singleton_adj H).mpr ⟨hdel.1, hne⟩
      exact hb (mem_filter.mpr ⟨hbS, hbS, hra.trans hadjH.reachable⟩)
    exact not_reachable_of_cut_empty (G.deleteEdges {s(x.val, y.val)}) U hxU hyU hno
      ((isBridgeless_iff G).mp hbr x.val y.val hadj)
  obtain ⟨M, hcov⟩ := ih H hcardW hcubicH hbrH
  let L : V → V → Finset (Fin 6) := fun v w =>
    if hv : v ∈ S then
      if hw : w ∈ S then coverToLab H M ⟨v, hv⟩ ⟨w, hw⟩ else ∅
    else ∅
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro v w
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · simp only [L, dif_pos hv, dif_pos hw]
      exact coverToLab_symm H M ⟨v, hv⟩ ⟨w, hw⟩
    · simp only [L, dif_pos hv, dif_neg hw]
    · simp only [L, dif_neg hv, dif_pos hw]
    · simp only [L, dif_neg hv, dif_neg hw]
  · intro v w hv hna
    dsimp only [L]
    rw [dif_pos hv]
    split_ifs with hw
    · exact coverToLab_eq_empty_of_not_adj H M hna
    · rfl
  · intro v w hv hadj
    have hw : w ∈ S := hno_cross v hv w hadj
    dsimp only [L]
    rw [dif_pos hv, dif_pos hw]
    exact coverToLab_card_eq_two H M hcov hadj
  · intro v hv i
    obtain ⟨w, hw_mem, hw_uniq⟩ := coverToLab_existsUnique H M hcov ⟨v, hv⟩ i
    refine ⟨w.val, ?_, ?_⟩
    · dsimp only [L]
      rw [dif_pos hv, dif_pos w.property]
      exact hw_mem
    · intro y hy
      dsimp only [L] at hy
      rw [dif_pos hv] at hy
      split_ifs at hy with hyS
      · exact congrArg Subtype.val (hw_uniq ⟨y, hyS⟩ hy)
      · exact (notMem_empty _ hy).elim

/- ### Case 2: Two-cut shore labeling (by strong induction on `|S|`) -/

private lemma two_cut_endpoints {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : IsCubic G) (hbr : G.IsBridgeless)
    (S : Finset V) (hS1 : 1 < S.card) (hcut2 : (cut G S).card = 2) :
    4 ≤ S.card ∧ Even S.card ∧
    ∃ u₁ v₁ u₂ v₂ : V,
      u₁ ∈ S ∧ v₁ ∉ S ∧ G.Adj u₁ v₁ ∧
      u₂ ∈ S ∧ v₂ ∉ S ∧ G.Adj u₂ v₂ ∧
      u₁ ≠ u₂ ∧ cut G S = {(u₁, v₁), (u₂, v₂)} := by
  have hpar : S.card % 2 = 0 := by
    have := cubic_cut_parity G hc S
    omega
  have hne2 : S.card ≠ 2 := by
    intro h2
    have := cubic_cut_ge_four_of_card_two G hc S h2
    omega
  have hge4 : 4 ≤ S.card := by omega
  have heven : Even S.card := Nat.even_iff.mpr hpar
  obtain ⟨e₁, e₂, hne, heq⟩ := Finset.card_eq_two.mp hcut2
  rcases e₁ with ⟨u₁, v₁⟩
  rcases e₂ with ⟨u₂, v₂⟩
  have hm1 : (u₁, v₁) ∈ cut G S := by rw [heq]; simp
  have hm2 : (u₂, v₂) ∈ cut G S := by rw [heq]; simp
  rw [mem_cut] at hm1 hm2
  have hu_ne : u₁ ≠ u₂ := by
    intro h_eq
    subst h_eq
    have hv_ne : v₁ ≠ v₂ := fun hv => hne (Prod.ext rfl hv)
    let S' := S.erase u₁
    have hcutS' : cut G S' = (G.neighborFinset u₁ ∩ S').map
        ⟨fun a => (a, u₁), fun _ _ h => (Prod.mk.inj h).1⟩ := by
      ext ⟨a, b⟩
      simp only [mem_cut, mem_map, mem_inter, G.mem_neighborFinset]
      constructor
      · intro ⟨haS', hbS', hadj⟩
        have haS : a ∈ S := Finset.mem_of_mem_erase haS'
        have ha_ne : a ≠ u₁ := Finset.ne_of_mem_erase haS'
        have hbS : b ∈ S := by
          by_contra hbns
          have hmem : (a, b) ∈ cut G S := (mem_cut G S (a, b)).mpr ⟨haS, hbns, hadj⟩
          rw [heq, mem_insert, mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact ha_ne (Prod.mk.inj h1).1
          · exact ha_ne (Prod.mk.inj h2).1
        have hbu : b = u₁ := by
          by_contra hbu
          exact hbS' (Finset.mem_erase.mpr ⟨hbu, hbS⟩)
        subst hbu
        exact ⟨a, ⟨hadj.symm, haS'⟩, rfl⟩
      · rintro ⟨a', ⟨hadj, ha'S'⟩, heq'⟩
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
        exact ⟨ha'S', Finset.notMem_erase u₁ S, hadj.symm⟩
    have hdeg_split : (G.neighborFinset u₁ ∩ S').card +
        ((G.neighborFinset u₁).filter (fun w => w ∉ S')).card = 3 := by
      have h1 : G.neighborFinset u₁ ∩ S' = (G.neighborFinset u₁).filter (fun w => w ∈ S') := by
        ext w; simp
      rw [h1, Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree, hc u₁]
    have hout_eq : (G.neighborFinset u₁).filter (fun w => w ∉ S') = {v₁, v₂} := by
      ext w
      simp only [mem_filter, G.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · intro ⟨hadj, hwn⟩
        have hwnS : w ∉ S := by
          intro hwS
          have hwu : w ≠ u₁ := (G.ne_of_adj hadj).symm
          exact hwn (Finset.mem_erase.mpr ⟨hwu, hwS⟩)
        have hmem : (u₁, w) ∈ cut G S := (mem_cut G S (u₁, w)).mpr ⟨hm1.1, hwnS, hadj⟩
        rw [heq, mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact Or.inl (Prod.mk.inj h1).2
        · exact Or.inr (Prod.mk.inj h2).2
      · rintro (rfl | rfl)
        · exact ⟨hm1.2.2, fun h => hm1.2.1 (Finset.mem_of_mem_erase h)⟩
        · exact ⟨hm2.2.2, fun h => hm2.2.1 (Finset.mem_of_mem_erase h)⟩
    have hout_card : ((G.neighborFinset u₁).filter (fun w => w ∉ S')).card = 2 := by
      rw [hout_eq, Finset.card_pair hv_ne]
    have hcutS'_card : (cut G S').card = 1 := by
      rw [hcutS', card_map]
      omega
    exact cut_card_ne_one G hbr S' hcutS'_card
  exact ⟨hge4, heven, u₁, v₁, u₂, v₂, hm1.1, hm1.2.1, hm1.2.2, hm2.1, hm2.2.1, hm2.2.2, hu_ne, heq⟩

private lemma two_cut_parity_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hS_even : Even S.card)
    {w₁ u₁ w₂ u₂ : V} (hcut : cut G S = {(w₁, u₁), (w₂, u₂)})
    (L : V → V → Finset (Fin 6))
    (hsym : ∀ v w, L v w = L w v)
    (hempty : ∀ v w, v ∈ S → ¬ G.Adj v w → L v w = ∅)
    (huniq : ∀ v, v ∈ S → ∀ i : Fin 6, ∃! w, i ∈ L v w) :
    L w₁ u₁ = L w₂ u₂ := by
  ext i
  let A := S.filter (fun x => ∀ y ∈ S, i ∉ L x y)
  let B := S.filter (fun x => ∃ y ∈ S, i ∈ L x y)
  have hB_even : Even B.card := by
    have hpartner : ∀ a : {x // x ∈ B}, ∃ b : {x // x ∈ B}, i ∈ L a.val b.val := by
      intro a
      obtain ⟨haS, y, hyS, hiy⟩ := mem_filter.mp a.property
      have hyB : y ∈ B := mem_filter.mpr ⟨hyS, a.val, haS, by rwa [hsym]⟩
      exact ⟨⟨y, hyB⟩, hiy⟩
    choose f hf using hpartner
    have hinv : Function.Involutive f := by
      intro a
      have hfaS : (f a).val ∈ S := (mem_filter.mp (f a).property).1
      have h1 : i ∈ L (f a).val (f (f a)).val := hf (f a)
      have h2 : i ∈ L (f a).val a.val := by rw [hsym]; exact hf a
      obtain ⟨_, _, huniq'⟩ := huniq (f a).val hfaS i
      exact Subtype.ext ((huniq' _ h1).trans (huniq' _ h2).symm)
    have hne_f : ∀ a, f a ≠ a := by
      intro a heq
      have hmem := hf a
      rw [heq] at hmem
      have haS : a.val ∈ S := (mem_filter.mp a.property).1
      rw [hempty a.val a.val haS (G.loopless.irrefl a.val)] at hmem
      exact notMem_empty _ hmem
    simpa only [Fintype.card_coe] using even_card_of_involution f hinv hne_f
  have hAB : A.card + B.card = S.card := by
    have h1 : B = S.filter (fun x => ¬ ∀ y ∈ S, i ∉ L x y) := by
      ext x; simp [B]
    rw [h1]
    exact Finset.card_filter_add_card_filter_not _
  have hA_even : Even A.card := by
    rcases hS_even with ⟨k, hk⟩
    rcases hB_even with ⟨m, hm⟩
    exact ⟨k - m, by omega⟩
  let C := (cut G S).filter (fun e => i ∈ L e.1 e.2)
  have hAC : A.card = C.card := by
    refine Finset.card_bij (fun x hx => (x, Classical.choose (huniq x (mem_filter.mp hx).1 i))) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hno_in⟩ := mem_filter.mp hx
      set y := Classical.choose (huniq x hxS i)
      have hy_spec := Classical.choose_spec (huniq x hxS i)
      have hy_mem : i ∈ L x y := hy_spec.1
      have hy_out : y ∉ S := fun hyS => hno_in y hyS hy_mem
      have hadj : G.Adj x y := by
        by_contra hna
        rw [hempty x y hxS hna] at hy_mem
        exact notMem_empty _ hy_mem
      exact mem_filter.mpr ⟨(mem_cut G S (x, y)).mpr ⟨hxS, hy_out, hadj⟩, hy_mem⟩
    · intro x₁ _ x₂ _ h
      exact (Prod.mk.inj h).1
    · intro ⟨x, y⟩ hxy
      obtain ⟨hcut_xy, hi_xy⟩ := mem_filter.mp hxy
      rw [mem_cut] at hcut_xy
      rcases hcut_xy with ⟨hxS, hyS, _⟩
      have hxA : x ∈ A := by
        refine mem_filter.mpr ⟨hxS, fun z hzS hiz => ?_⟩
        obtain ⟨_, _, hu⟩ := huniq x hxS i
        have hzy : z = y := (hu z hiz).trans (hu y hi_xy).symm
        exact hyS (hzy ▸ hzS)
      refine ⟨x, hxA, Prod.ext rfl ?_⟩
      have hspec := Classical.choose_spec (huniq x hxS i)
      exact (hspec.2 y hi_xy).symm
  have hC_even : Even C.card := hAC ▸ hA_even
  have hC_eq : C = ({(w₁, u₁), (w₂, u₂)} : Finset (V × V)).filter (fun e => i ∈ L e.1 e.2) := by
    simp only [C, hcut]
  by_cases h1 : i ∈ L w₁ u₁ <;> by_cases h2 : i ∈ L w₂ u₂
  · simp [h1, h2]
  · exfalso
    have hC1 : C = {(w₁, u₁)} := by
      rw [hC_eq]; ext e
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hi⟩
        · rfl
        · exact (h2 hi).elim
      · rintro rfl; exact ⟨Or.inl rfl, h1⟩
    rw [hC1, card_singleton] at hC_even
    rcases hC_even with ⟨k, hk⟩; omega
  · exfalso
    have hC2 : C = {(w₂, u₂)} := by
      rw [hC_eq]; ext e
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hi⟩
        · exact (h1 hi).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, h2⟩
    rw [hC2, card_singleton] at hC_even
    rcases hC_even with ⟨k, hk⟩; omega
  · simp [h1, h2]

private lemma fin6_split_compl (A : Finset (Fin 6)) (hA : A.card = 2) :
    ∃ B C : Finset (Fin 6),
      B.card = 2 ∧ C.card = 2 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      ∀ i : Fin 6, i ∈ A ∨ i ∈ B ∨ i ∈ C := by
  have hAc : Aᶜ.card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
  obtain ⟨B, hBAc, hB2⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ Aᶜ.card)
  let C := Aᶜ \ B
  have hC2 : C.card = 2 := by
    rw [Finset.card_sdiff_of_subset hBAc, hAc, hB2]
  refine ⟨B, C, hB2, hC2, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hiA hiB
    exact (Finset.mem_compl.mp (hBAc hiB)) hiA
  · rw [Finset.disjoint_left]
    intro i hiA hiC
    exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hiC).1) hiA
  · exact Finset.disjoint_sdiff
  · intro i
    by_cases hiA : i ∈ A
    · exact Or.inl hiA
    · by_cases hiB : i ∈ B
      · exact Or.inr (Or.inl hiB)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hiA, hiB⟩))

private lemma shoreLabeling_two_cut_nonadj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : IsCubic G) (hbr : G.IsBridgeless)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 M)
    (S : Finset V) (hS_lt : S.card < Fintype.card V)
    {u₁ v₁ u₂ v₂ : V} (hu₁S : u₁ ∈ S) (hv₁S : v₁ ∉ S) (hadj1 : G.Adj u₁ v₁)
    (hu₂S : u₂ ∈ S) (hv₂S : v₂ ∉ S) (hadj2 : G.Adj u₂ v₂)
    (hu_ne : u₁ ≠ u₂) (hcut_eq : cut G S = {(u₁, v₁), (u₂, v₂)})
    (hadj_u : ¬ G.Adj u₁ u₂) :
    ShoreLabeling G S := by
  have huniq_out : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y → (x = u₁ ∧ y = v₁) ∨ (x = u₂ ∧ y = v₂) := by
    intro x hxS y hyS hadj
    have hmem : (x, y) ∈ cut G S := (mem_cut G S (x, y)).mpr ⟨hxS, hyS, hadj⟩
    rw [hcut_eq, mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (Prod.mk.inj h1)
    · exact Or.inr (Prod.mk.inj h2)
  let W := {x : V // x ∈ S}
  let p₁ : W := ⟨u₁, hu₁S⟩
  let p₂ : W := ⟨u₂, hu₂S⟩
  have hp_ne : p₁ ≠ p₂ := fun h => hu_ne (congrArg Subtype.val h)
  let H : SimpleGraph W := {
    Adj := fun x y => G.Adj x.val y.val ∨ (x = p₁ ∧ y = p₂) ∨ (x = p₂ ∧ y = p₁)
    symm := ⟨by
      intro x y h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact G.loopless.irrefl x.val h
      · exact hp_ne (h1.symm.trans h2)
      · exact hp_ne (h2.symm.trans h1)⟩
  }
  have hcardW : Fintype.card W < Fintype.card V := by
    simpa only [W, Fintype.card_coe] using hS_lt
  have hcubicH : IsCubic H := by
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    by_cases hx1 : x = p₁
    · subst hx1
      have h_in : (G.neighborFinset u₁).filter (fun w => w ∉ S) = {v₁} := by
        ext w; simp only [mem_filter, G.mem_neighborFinset, mem_singleton]
        constructor
        · intro ⟨hadj, hwnS⟩
          rcases huniq_out u₁ hu₁S w hwnS hadj with ⟨_, rfl⟩ | ⟨hc', _⟩
          · rfl
          · exact (hu_ne hc').elim
        · rintro rfl; exact ⟨hadj1, hv₁S⟩
      have h_in_card : ((G.neighborFinset u₁).filter (fun w => w ∈ S)).card = 2 := by
        have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u₁) (p := fun w => w ∈ S)
        rw [G.card_neighborFinset_eq_degree, hc u₁, h_in, card_singleton] at htot
        omega
      have hbij : ((H.neighborFinset p₁).erase p₂).card =
          ((G.neighborFinset u₁).filter (fun w => w ∈ S)).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy
          rw [mem_erase, H.mem_neighborFinset] at hy
          rcases hy with ⟨hyp2, hadj | ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, y.property⟩
          · exact (hyp2 h2).elim
          · exact (hp_ne h1).elim
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro w hw
          obtain ⟨hadj, hwS⟩ := mem_filter.mp hw
          rw [G.mem_neighborFinset] at hadj
          have hne2 : (⟨w, hwS⟩ : W) ≠ p₂ := by
            intro h; have hwu : w = u₂ := congrArg Subtype.val h; exact hadj_u (hwu ▸ hadj)
          exact ⟨⟨w, hwS⟩, mem_erase.mpr ⟨hne2, (H.mem_neighborFinset _ _).mpr (Or.inl hadj)⟩, rfl⟩
      have hp2_mem : p₂ ∈ H.neighborFinset p₁ :=
        (H.mem_neighborFinset _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [← Finset.card_erase_add_one hp2_mem, hbij, h_in_card]
    · by_cases hx2 : x = p₂
      · subst hx2
        have h_in : (G.neighborFinset u₂).filter (fun w => w ∉ S) = {v₂} := by
          ext w; simp only [mem_filter, G.mem_neighborFinset, mem_singleton]
          constructor
          · intro ⟨hadj, hwnS⟩
            rcases huniq_out u₂ hu₂S w hwnS hadj with ⟨hc', _⟩ | ⟨_, rfl⟩
            · exact (hu_ne hc'.symm).elim
            · rfl
          · rintro rfl; exact ⟨hadj2, hv₂S⟩
        have h_in_card : ((G.neighborFinset u₂).filter (fun w => w ∈ S)).card = 2 := by
          have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u₂) (p := fun w => w ∈ S)
          rw [G.card_neighborFinset_eq_degree, hc u₂, h_in, card_singleton] at htot
          omega
        have hbij : ((H.neighborFinset p₂).erase p₁).card =
            ((G.neighborFinset u₂).filter (fun w => w ∈ S)).card := by
          refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy
            rw [mem_erase, H.mem_neighborFinset] at hy
            rcases hy with ⟨hyp1, hadj | ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, y.property⟩
            · exact (hp_ne h1.symm).elim
            · exact (hyp1 h2).elim
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro w hw
            obtain ⟨hadj, hwS⟩ := mem_filter.mp hw
            rw [G.mem_neighborFinset] at hadj
            have hne1 : (⟨w, hwS⟩ : W) ≠ p₁ := by
              intro h; have hwu : w = u₁ := congrArg Subtype.val h; exact hadj_u (hwu ▸ hadj).symm
            exact ⟨⟨w, hwS⟩, mem_erase.mpr ⟨hne1, (H.mem_neighborFinset _ _).mpr (Or.inl hadj)⟩, rfl⟩
        have hp1_mem : p₁ ∈ H.neighborFinset p₂ :=
          (H.mem_neighborFinset _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        rw [← Finset.card_erase_add_one hp1_mem, hbij, h_in_card]
      · have hbij : (H.neighborFinset x).card = (G.neighborFinset x.val).card := by
          refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy
            rw [H.mem_neighborFinset] at hy
            rcases hy with hadj | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (G.mem_neighborFinset _ _).mpr hadj
            · exact (hx1 h1).elim
            · exact (hx2 h1).elim
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro w hw
            rw [G.mem_neighborFinset] at hw
            have hwS : w ∈ S := by
              by_contra hwnS
              rcases huniq_out x.val x.property w hwnS hw with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact hx1 (Subtype.ext h1)
              · exact hx2 (Subtype.ext h2)
            exact ⟨⟨w, hwS⟩, (H.mem_neighborFinset _ _).mpr (Or.inl hw), rfl⟩
        rw [hbij, G.card_neighborFinset_eq_degree, hc x.val]
  have hbrH : H.IsBridgeless := by
    rw [isBridgeless_iff]
    intro x y hadj
    by_contra hnr
    by_cases he : s(x, y) = s(p₁, p₂)
    · have hnr12 : ¬ (H.deleteEdges {s(p₁, p₂)}).Reachable p₁ p₂ := by
        rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnr
        · rw [Sym2.eq_swap] at hnr
          exact fun h => hnr h.symm
      let U : Finset V := S.filter (fun v => ∃ hv : v ∈ S, (H.deleteEdges {s(p₁, p₂)}).Reachable p₁ ⟨v, hv⟩)
      have hu1U : u₁ ∈ U := mem_filter.mpr ⟨hu₁S, hu₁S, SimpleGraph.Reachable.refl p₁⟩
      have hu2U : u₂ ∉ U := by
        intro h
        obtain ⟨_, _, hr⟩ := mem_filter.mp h
        exact hnr12 hr
      have hv1U : v₁ ∉ U := fun h => hv₁S (mem_filter.mp h).1
      have hno : ∀ a ∈ U, ∀ b, b ∉ U → ¬ (G.deleteEdges {s(u₁, v₁)}).Adj a b := by
        intro a ha b hb hdel
        rw [deleteEdges_singleton_adj] at hdel
        obtain ⟨haS, _, hra⟩ := mem_filter.mp ha
        by_cases hbS : b ∈ S
        · have hne12 : s((⟨a, haS⟩ : W), (⟨b, hbS⟩ : W)) ≠ s(p₁, p₂) := by
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ha1 : a = u₁ := congrArg Subtype.val h1
              have hb2 : b = u₂ := congrArg Subtype.val h2
              exact hadj_u (ha1 ▸ hb2 ▸ hdel.1)
            · have ha2 : a = u₂ := congrArg Subtype.val h1
              have hb1 : b = u₁ := congrArg Subtype.val h2
              exact hadj_u (ha2 ▸ hb1 ▸ hdel.1).symm
          have hadj' : (H.deleteEdges {s(p₁, p₂)}).Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
            (deleteEdges_singleton_adj H).mpr ⟨Or.inl hdel.1, hne12⟩
          exact hb (mem_filter.mpr ⟨hbS, hbS, hra.trans hadj'.reachable⟩)
        · rcases huniq_out a haS b hbS hdel.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdel.2 rfl
          · exact hu2U ha
      exact not_reachable_of_cut_empty (G.deleteEdges {s(u₁, v₁)}) U hu1U hv1U hno
        ((isBridgeless_iff G).mp hbr u₁ v₁ hadj1)
    · have hadjG : G.Adj x.val y.val := by
        rcases hadj with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact (he rfl).elim
        · exact (he Sym2.eq_swap).elim
      let T : Finset W := Finset.univ.filter (fun z => (H.deleteEdges {s(x, y)}).Reachable x z)
      have hp12_adj : (H.deleteEdges {s(x, y)}).Adj p₁ p₂ :=
        (deleteEdges_singleton_adj H).mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Ne.symm he⟩
      have hp12_iff : p₁ ∈ T ↔ p₂ ∈ T := by
        simp only [T, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.trans hp12_adj.reachable, fun h => h.trans hp12_adj.symm.reachable⟩
      let U : Finset V := (if p₁ ∈ T then Sᶜ else ∅) ∪
          S.filter (fun v => ∃ hv : v ∈ S, (⟨v, hv⟩ : W) ∈ T)
      have hxU : x.val ∈ U :=
        mem_union_right _ (mem_filter.mpr ⟨x.property, x.property,
          mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl x⟩⟩)
      have hyU : y.val ∉ U := by
        intro hy
        rcases mem_union.mp hy with h1 | h2
        · split_ifs at h1
          · exact (mem_compl.mp h1) y.property
          · exact notMem_empty _ h1
        · obtain ⟨_, _, hT⟩ := mem_filter.mp h2
          exact hnr (mem_filter.mp hT).2
      have hno : ∀ a ∈ U, ∀ b, b ∉ U → ¬ (G.deleteEdges {s(x.val, y.val)}).Adj a b := by
        intro a ha b hb hdel
        rw [deleteEdges_singleton_adj] at hdel
        by_cases haS : a ∈ S
        · have haT : (⟨a, haS⟩ : W) ∈ T := by
            rcases mem_union.mp ha with h1 | h2
            · split_ifs at h1
              · exact ((mem_compl.mp h1) haS).elim
              · exact (notMem_empty _ h1).elim
            · exact (mem_filter.mp h2).2.choose_spec
          by_cases hbS : b ∈ S
          · have hne_xy : s((⟨a, haS⟩ : W), (⟨b, hbS⟩ : W)) ≠ s(x, y) := by
              intro heq
              apply hdel.2
              have := congrArg (Sym2.map Subtype.val) heq
              simpa only [Sym2.map_mk] using this
            have hadj' : (H.deleteEdges {s(x, y)}).Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
              (deleteEdges_singleton_adj H).mpr ⟨Or.inl hdel.1, hne_xy⟩
            have hbT : (⟨b, hbS⟩ : W) ∈ T :=
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp haT).2.trans hadj'.reachable⟩
            exact hb (mem_union_right _ (mem_filter.mpr ⟨hbS, hbS, hbT⟩))
          · rcases huniq_out a haS b hbS hdel.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hb (mem_union_left _ (by rw [if_pos haT]; exact mem_compl.mpr hbS))
            · exact hb (mem_union_left _ (by rw [if_pos (hp12_iff.mpr haT)]; exact mem_compl.mpr hbS))
        · have hp1T : p₁ ∈ T := by
            rcases mem_union.mp ha with h1 | h2
            · by_contra hnp1
              rw [if_neg hnp1] at h1
              exact notMem_empty _ h1
            · exact (haS (mem_filter.mp h2).1).elim
          by_cases hbS : b ∈ S
          · rcases huniq_out b hbS a haS hdel.1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hb (mem_union_right _ (mem_filter.mpr ⟨hbS, hbS, hp1T⟩))
            · exact hb (mem_union_right _ (mem_filter.mpr ⟨hbS, hbS, hp12_iff.mp hp1T⟩))
          · exact hb (mem_union_left _ (by rw [if_pos hp1T]; exact mem_compl.mpr hbS))
      exact not_reachable_of_cut_empty (G.deleteEdges {s(x.val, y.val)}) U hxU hyU hno
        ((isBridgeless_iff G).mp hbr x.val y.val hadjG)
  obtain ⟨M, hcov⟩ := ih H hcardW hcubicH hbrH
  let L₀ := coverToLab H M
  let A := L₀ p₁ p₂
  have hA_card : A.card = 2 :=
    coverToLab_card_eq_two H M hcov (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let L : V → V → Finset (Fin 6) := fun x y =>
    if hx : x ∈ S then
      if hy : y ∈ S then
        if G.Adj x y then L₀ ⟨x, hx⟩ ⟨y, hy⟩ else ∅
      else if G.Adj x y then A else ∅
    else if hy : y ∈ S then
      if G.Adj x y then A else ∅
    else ∅
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hxy : G.Adj x y
    · simp only [L, dif_pos hx, dif_pos hy, if_pos hxy, if_pos hxy.symm]
      exact coverToLab_symm H M ⟨x, hx⟩ ⟨y, hy⟩
    · simp only [L, dif_pos hx, dif_pos hy, if_neg hxy, if_neg (fun (h : G.Adj y x) => hxy h.symm)]
    · simp only [L, dif_pos hx, dif_neg hy, if_pos hxy, if_pos hxy.symm]
    · simp only [L, dif_pos hx, dif_neg hy, if_neg hxy, if_neg (fun (h : G.Adj y x) => hxy h.symm)]
    · simp only [L, dif_neg hx, dif_pos hy, if_pos hxy, if_pos hxy.symm]
    · simp only [L, dif_neg hx, dif_pos hy, if_neg hxy, if_neg (fun (h : G.Adj y x) => hxy h.symm)]
    · simp only [L, dif_neg hx, dif_neg hy]
    · simp only [L, dif_neg hx, dif_neg hy]
  · intro x y hx hna
    by_cases hy : y ∈ S
    · simp only [L, dif_pos hx, dif_pos hy, if_neg hna]
    · simp only [L, dif_pos hx, dif_neg hy, if_neg hna]
  · intro x y hx hadj
    by_cases hy : y ∈ S
    · simp only [L, dif_pos hx, dif_pos hy, if_pos hadj]
      exact coverToLab_card_eq_two H M hcov (Or.inl hadj)
    · simp only [L, dif_pos hx, dif_neg hy, if_pos hadj]
      exact hA_card
  · intro x hx i
    obtain ⟨q, hq_mem, hq_uniq⟩ := coverToLab_existsUnique H M hcov ⟨x, hx⟩ i
    have hq_adj : H.Adj ⟨x, hx⟩ q := by
      by_contra hna
      rw [coverToLab_eq_empty_of_not_adj H M hna] at hq_mem
      exact notMem_empty _ hq_mem
    rcases hq_adj with hG_adj | ⟨hx1, hq2⟩ | ⟨hx2, hq1⟩
    · refine ⟨q.val, ?_, ?_⟩
      · simp only [L, dif_pos hx, dif_pos q.property, if_pos hG_adj]
        exact hq_mem
      · intro w hw
        by_cases hwS : w ∈ S <;> by_cases hadj : G.Adj x w
        · simp only [L, dif_pos hx, dif_pos hwS, if_pos hadj] at hw
          exact congrArg Subtype.val (hq_uniq ⟨w, hwS⟩ hw)
        · simp only [L, dif_pos hx, dif_pos hwS, if_neg hadj] at hw
          exact (notMem_empty _ hw).elim
        · simp only [L, dif_pos hx, dif_neg hwS, if_pos hadj] at hw
          rcases huniq_out x hx w hwS hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hq_eq : p₂ = q := hq_uniq p₂ hw
            rw [← hq_eq] at hG_adj
            exact (hadj_u hG_adj).elim
          · have hw' : i ∈ L₀ p₂ p₁ := by
              dsimp only [A, L₀] at hw ⊢
              rwa [coverToLab_symm] at hw
            have hq_eq : p₁ = q := hq_uniq p₁ hw'
            rw [← hq_eq] at hG_adj
            exact (hadj_u hG_adj.symm).elim
        · simp only [L, dif_pos hx, dif_neg hwS, if_neg hadj] at hw
          exact (notMem_empty _ hw).elim
    · have hxu1 : x = u₁ := congrArg Subtype.val hx1
      subst x
      have hiA : i ∈ A := by
        have h1 : (⟨u₁, hx⟩ : W) = p₁ := rfl
        rw [h1, hq2] at hq_mem
        exact hq_mem
      refine ⟨v₁, ?_, ?_⟩
      · simp only [L, dif_pos hx, dif_neg hv₁S, if_pos hadj1]
        exact hiA
      · intro w hw
        by_cases hwS : w ∈ S <;> by_cases hadj : G.Adj u₁ w
        · simp only [L, dif_pos hx, dif_pos hwS, if_pos hadj] at hw
          have hq_eq : (⟨w, hwS⟩ : W) = q := hq_uniq ⟨w, hwS⟩ hw
          rw [hq2] at hq_eq
          have : w = u₂ := congrArg Subtype.val hq_eq
          exact (hadj_u (this ▸ hadj)).elim
        · simp only [L, dif_pos hx, dif_pos hwS, if_neg hadj] at hw
          exact (notMem_empty _ hw).elim
        · rcases huniq_out u₁ hx w hwS hadj with ⟨_, rfl⟩ | ⟨hc', _⟩
          · rfl
          · exact (hu_ne hc').elim
        · simp only [L, dif_pos hx, dif_neg hwS, if_neg hadj] at hw
          exact (notMem_empty _ hw).elim
    · have hxu2 : x = u₂ := congrArg Subtype.val hx2
      subst x
      have hiA : i ∈ A := by
        have h2 : (⟨u₂, hx⟩ : W) = p₂ := rfl
        rw [h2, hq1, coverToLab_symm] at hq_mem
        exact hq_mem
      refine ⟨v₂, ?_, ?_⟩
      · simp only [L, dif_pos hx, dif_neg hv₂S, if_pos hadj2]
        exact hiA
      · intro w hw
        by_cases hwS : w ∈ S <;> by_cases hadj : G.Adj u₂ w
        · simp only [L, dif_pos hx, dif_pos hwS, if_pos hadj] at hw
          have hq_eq : (⟨w, hwS⟩ : W) = q := hq_uniq ⟨w, hwS⟩ hw
          rw [hq1] at hq_eq
          have : w = u₁ := congrArg Subtype.val hq_eq
          exact (hadj_u (this ▸ hadj).symm).elim
        · simp only [L, dif_pos hx, dif_pos hwS, if_neg hadj] at hw
          exact (notMem_empty _ hw).elim
        · rcases huniq_out u₂ hx w hwS hadj with ⟨hc', _⟩ | ⟨_, rfl⟩
          · exact (hu_ne hc'.symm).elim
          · rfl
        · simp only [L, dif_pos hx, dif_neg hwS, if_neg hadj] at hw
          exact (notMem_empty _ hw).elim

private lemma two_cut_adj_peel {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G)
    (S : Finset V) (hge4 : 4 ≤ S.card) (heven : Even S.card)
    {u₁ v₁ u₂ v₂ : V} (hu₁S : u₁ ∈ S) (hv₁S : v₁ ∉ S) (hadj1 : G.Adj u₁ v₁)
    (hu₂S : u₂ ∈ S) (hv₂S : v₂ ∉ S) (hadj2 : G.Adj u₂ v₂)
    (hu_ne : u₁ ≠ u₂) (hcut_eq : cut G S = {(u₁, v₁), (u₂, v₂)})
    (hadj_u : G.Adj u₁ u₂) :
    let S' := (S.erase u₁).erase u₂
    4 ≤ S'.card ∧ Even S'.card ∧ S'.card < S.card ∧
    ∃ w₁ w₂ : V,
      w₁ ∈ S' ∧ G.Adj u₁ w₁ ∧ (G.neighborFinset u₁).filter (fun w => w ∈ S') = {w₁} ∧
      (G.neighborFinset u₁).filter (fun w => w ∉ S') = {u₂, v₁} ∧
      w₂ ∈ S' ∧ G.Adj u₂ w₂ ∧ (G.neighborFinset u₂).filter (fun w => w ∈ S') = {w₂} ∧
      (G.neighborFinset u₂).filter (fun w => w ∉ S') = {u₁, v₂} ∧
      cut G S' = {(w₁, u₁), (w₂, u₂)} ∧ (cut G S').card = 2 := by
  have huniq_out : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y → (x = u₁ ∧ y = v₁) ∨ (x = u₂ ∧ y = v₂) := by
    intro x hxS y hyS hadj
    have hmem : (x, y) ∈ cut G S := (mem_cut G S (x, y)).mpr ⟨hxS, hyS, hadj⟩
    rw [hcut_eq, mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (Prod.mk.inj h1)
    · exact Or.inr (Prod.mk.inj h2)
  have hne4 : S.card ≠ 4 := by
    intro h4
    let R := (S.erase u₁).erase u₂
    have hR2 : R.card = 2 := by
      have hu2_in : u₂ ∈ S.erase u₁ := Finset.mem_erase.mpr ⟨hu_ne.symm, hu₂S⟩
      rw [Finset.card_erase_of_mem hu2_in, Finset.card_erase_of_mem hu₁S, h4]
    obtain ⟨x, y, hxy, hReq⟩ := Finset.card_eq_two.mp hR2
    have hxR : x ∈ R := by rw [hReq]; simp
    have hyR : y ∈ R := by rw [hReq]; simp
    have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR)
    have hx_u1 : x ≠ u₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxR)
    have hx_u2 : x ≠ u₂ := Finset.ne_of_mem_erase hxR
    have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)
    have hy_u1 : y ≠ u₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hyR)
    have hy_u2 : y ≠ u₂ := Finset.ne_of_mem_erase hyR
    have h_all_in : ∀ z ∈ R, G.neighborFinset z = S.erase z := by
      intro z hzR
      have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzR)
      have hzu1 : z ≠ u₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzR)
      have hzu2 : z ≠ u₂ := Finset.ne_of_mem_erase hzR
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        rw [G.mem_neighborFinset] at hw
        have hwS : w ∈ S := by
          by_contra hwnS
          rcases huniq_out z hzS w hwnS hw with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hzu1 h1
          · exact hzu2 h2
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, hwS⟩
      · rw [G.card_neighborFinset_eq_degree, hc z, Finset.card_erase_of_mem hzS, h4]
    have hxu1 : G.Adj u₁ x := by
      have h : G.Adj x u₁ := by
        rw [← G.mem_neighborFinset, h_all_in x hxR]
        exact Finset.mem_erase.mpr ⟨hx_u1.symm, hu₁S⟩
      exact h.symm
    have hyu1 : G.Adj u₁ y := by
      have h : G.Adj y u₁ := by
        rw [← G.mem_neighborFinset, h_all_in y hyR]
        exact Finset.mem_erase.mpr ⟨hy_u1.symm, hu₁S⟩
      exact h.symm
    have hsub : ({x, y, u₂, v₁} : Finset V) ⊆ G.neighborFinset u₁ := by
      intro w hw
      rw [G.mem_neighborFinset]
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hxu1
      · exact hyu1
      · exact hadj_u
      · exact hadj1
    have hcard4 : ({x, y, u₂, v₁} : Finset V).card = 4 := by
      have hxv1 : x ≠ v₁ := fun h => hv₁S (h ▸ hxS)
      have hyv1 : y ≠ v₁ := fun h => hv₁S (h ▸ hyS)
      have hu2v1 : u₂ ≠ v₁ := fun h => hv₁S (h ▸ hu₂S)
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hu2v1]
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hy_u2, hyv1⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hxy, hx_u2, hxv1⟩
    have hle := Finset.card_le_card hsub
    rw [hcard4, G.card_neighborFinset_eq_degree, hc u₁] at hle
    omega
  let S' := (S.erase u₁).erase u₂
  have hu2_in_e1 : u₂ ∈ S.erase u₁ := Finset.mem_erase.mpr ⟨hu_ne.symm, hu₂S⟩
  have hS'_card : S'.card = S.card - 2 := by
    rw [Finset.card_erase_of_mem hu2_in_e1, Finset.card_erase_of_mem hu₁S]
    omega
  have hS'_ge4 : 4 ≤ S'.card := by
    rcases heven with ⟨k, hk⟩
    omega
  have hS'_lt : S'.card < S.card := by omega
  have hS'_even : Even S'.card := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hu1_not_S' : u₁ ∉ S' := fun h => Finset.notMem_erase u₁ S (Finset.mem_of_mem_erase h)
  have hu2_not_S' : u₂ ∉ S' := Finset.notMem_erase u₂ (S.erase u₁)
  have hv1_not_S' : v₁ ∉ S' := fun h => hv₁S (hS'_sub h)
  have hv2_not_S' : v₂ ∉ S' := fun h => hv₂S (hS'_sub h)
  have hnbr1_out : (G.neighborFinset u₁).filter (fun w => w ∉ S') = {u₂, v₁} := by
    ext w
    simp only [mem_filter, G.mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · intro ⟨hadj, hwnS'⟩
      by_cases hwS : w ∈ S
      · have hwu1 : w ≠ u₁ := (G.ne_of_adj hadj).symm
        by_contra hne2
        rw [not_or] at hne2
        exact hwnS' (Finset.mem_erase.mpr ⟨hne2.1, Finset.mem_erase.mpr ⟨hwu1, hwS⟩⟩)
      · rcases huniq_out u₁ hu₁S w hwS hadj with ⟨_, rfl⟩ | ⟨hcontra, _⟩
        · exact Or.inr rfl
        · exact (hu_ne hcontra).elim
    · rintro (rfl | rfl)
      · exact ⟨hadj_u, hu2_not_S'⟩
      · exact ⟨hadj1, hv1_not_S'⟩
  have hnbr1_in : ((G.neighborFinset u₁).filter (fun w => w ∈ S')).card = 1 := by
    have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u₁) (p := fun w => w ∈ S')
    rw [G.card_neighborFinset_eq_degree, hc u₁, hnbr1_out,
      Finset.card_pair (fun (h : u₂ = v₁) => hv₁S (h ▸ hu₂S))] at htot
    omega
  obtain ⟨w₁, hw1_eq⟩ := Finset.card_eq_one.mp hnbr1_in
  have hw1_mem : w₁ ∈ (G.neighborFinset u₁).filter (fun w => w ∈ S') := by rw [hw1_eq]; simp
  have hw1_adj : G.Adj u₁ w₁ := (G.mem_neighborFinset _ _).mp (mem_filter.mp hw1_mem).1
  have hw1_S' : w₁ ∈ S' := (mem_filter.mp hw1_mem).2
  have hnbr2_out : (G.neighborFinset u₂).filter (fun w => w ∉ S') = {u₁, v₂} := by
    ext w
    simp only [mem_filter, G.mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · intro ⟨hadj, hwnS'⟩
      by_cases hwS : w ∈ S
      · have hwu2 : w ≠ u₂ := (G.ne_of_adj hadj).symm
        by_contra hne2
        rw [not_or] at hne2
        exact hwnS' (Finset.mem_erase.mpr ⟨hwu2, Finset.mem_erase.mpr ⟨hne2.1, hwS⟩⟩)
      · rcases huniq_out u₂ hu₂S w hwS hadj with ⟨hcontra, _⟩ | ⟨_, rfl⟩
        · exact (hu_ne hcontra.symm).elim
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hadj_u.symm, hu1_not_S'⟩
      · exact ⟨hadj2, hv2_not_S'⟩
  have hnbr2_in : ((G.neighborFinset u₂).filter (fun w => w ∈ S')).card = 1 := by
    have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u₂) (p := fun w => w ∈ S')
    rw [G.card_neighborFinset_eq_degree, hc u₂, hnbr2_out,
      Finset.card_pair (fun (h : u₁ = v₂) => hv₂S (h ▸ hu₁S))] at htot
    omega
  obtain ⟨w₂, hw2_eq⟩ := Finset.card_eq_one.mp hnbr2_in
  have hw2_mem : w₂ ∈ (G.neighborFinset u₂).filter (fun w => w ∈ S') := by rw [hw2_eq]; simp
  have hw2_adj : G.Adj u₂ w₂ := (G.mem_neighborFinset _ _).mp (mem_filter.mp hw2_mem).1
  have hw2_S' : w₂ ∈ S' := (mem_filter.mp hw2_mem).2
  have hcutS'_eq : cut G S' = {(w₁, u₁), (w₂, u₂)} := by
    ext ⟨a, b⟩
    simp only [mem_cut, mem_insert, mem_singleton]
    constructor
    · intro ⟨haS', hbS', hadj⟩
      have haS : a ∈ S := hS'_sub haS'
      have hau1 : a ≠ u₁ := fun h => hu1_not_S' (h ▸ haS')
      have hau2 : a ≠ u₂ := fun h => hu2_not_S' (h ▸ haS')
      have hbS : b ∈ S := by
        by_contra hbnS
        rcases huniq_out a haS b hbnS hadj with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hau1 h1
        · exact hau2 h2
      have hb_u : b = u₁ ∨ b = u₂ := by
        by_contra hbu
        rw [not_or] at hbu
        exact hbS' (Finset.mem_erase.mpr ⟨hbu.2, Finset.mem_erase.mpr ⟨hbu.1, hbS⟩⟩)
      rcases hb_u with hb1 | hb2
      · subst b
        left
        have ha_in : a ∈ (G.neighborFinset u₁).filter (fun w => w ∈ S') :=
          mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, haS'⟩
        rw [hw1_eq, mem_singleton] at ha_in
        exact Prod.ext ha_in rfl
      · subst b
        right
        have ha_in : a ∈ (G.neighborFinset u₂).filter (fun w => w ∈ S') :=
          mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, haS'⟩
        rw [hw2_eq, mem_singleton] at ha_in
        exact Prod.ext ha_in rfl
    · rintro (heq | heq)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hw1_S', hu1_not_S', hw1_adj.symm⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hw2_S', hu2_not_S', hw2_adj.symm⟩
  have hne_pair : (w₁, u₁) ≠ (w₂, u₂) := fun h => hu_ne (Prod.mk.inj h).2
  have hcutS'_card : (cut G S').card = 2 := by
    rw [hcutS'_eq, Finset.card_pair hne_pair]
  exact ⟨hS'_ge4, hS'_even, hS'_lt, w₁, w₂,
    hw1_S', hw1_adj, hw1_eq, hnbr1_out,
    hw2_S', hw2_adj, hw2_eq, hnbr2_out,
    hcutS'_eq, hcutS'_card⟩

private lemma shoreLabeling_two_cut_adj_extend {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {u₁ v₁ u₂ v₂ w₁ w₂ : V}
    (hu₁S : u₁ ∈ S) (hv₁S : v₁ ∉ S) (hadj1 : G.Adj u₁ v₁)
    (hu₂S : u₂ ∈ S) (hv₂S : v₂ ∉ S) (hadj2 : G.Adj u₂ v₂)
    (hu_ne : u₁ ≠ u₂) (hadj_u : G.Adj u₁ u₂)
    (hS'_even : Even ((S.erase u₁).erase u₂).card)
    (hw1_S' : w₁ ∈ (S.erase u₁).erase u₂) (hw1_adj : G.Adj u₁ w₁)
    (hw1_eq : (G.neighborFinset u₁).filter (fun w => w ∈ (S.erase u₁).erase u₂) = {w₁})
    (hnbr1_out : (G.neighborFinset u₁).filter (fun w => w ∉ (S.erase u₁).erase u₂) = {u₂, v₁})
    (hw2_S' : w₂ ∈ (S.erase u₁).erase u₂) (hw2_adj : G.Adj u₂ w₂)
    (hw2_eq : (G.neighborFinset u₂).filter (fun w => w ∈ (S.erase u₁).erase u₂) = {w₂})
    (hnbr2_out : (G.neighborFinset u₂).filter (fun w => w ∉ (S.erase u₁).erase u₂) = {u₁, v₂})
    (hcutS'_eq : cut G ((S.erase u₁).erase u₂) = {(w₁, u₁), (w₂, u₂)})
    (hL' : ShoreLabeling G ((S.erase u₁).erase u₂)) :
    ShoreLabeling G S := by
  let S' := (S.erase u₁).erase u₂
  have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hu1_not_S' : u₁ ∉ S' := fun h => Finset.notMem_erase u₁ S (Finset.mem_of_mem_erase h)
  have hu2_not_S' : u₂ ∉ S' := Finset.notMem_erase u₂ (S.erase u₁)
  have hv1_not_S' : v₁ ∉ S' := fun h => hv₁S (hS'_sub h)
  have hv2_not_S' : v₂ ∉ S' := fun h => hv₂S (hS'_sub h)
  obtain ⟨L', hL'_sym, hL'_empty, hL'_card, hL'_uniq⟩ := hL'
  have hA_eq : L' w₁ u₁ = L' w₂ u₂ :=
    two_cut_parity_eq G S' hS'_even hcutS'_eq L' hL'_sym hL'_empty hL'_uniq
  let A := L' w₁ u₁
  have hA_card : A.card = 2 := hL'_card w₁ u₁ hw1_S' hw1_adj.symm
  obtain ⟨B, C, hB2, hC2, hAB, hAC, hBC, hABC⟩ := fin6_split_compl A hA_card
  let L : V → V → Finset (Fin 6) := fun x y =>
    if x ∈ S' ∨ y ∈ S' then L' x y
    else if (x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁) then B
    else if (x = u₁ ∧ y = v₁) ∨ (x = v₁ ∧ y = u₁) ∨
            (x = u₂ ∧ y = v₂) ∨ (x = v₂ ∧ y = u₂) then C
    else ∅
  have hu1v1 : u₁ ≠ v₁ := fun h => hv₁S (h ▸ hu₁S)
  have hu1v2 : u₁ ≠ v₂ := fun h => hv₂S (h ▸ hu₁S)
  have hu2v1 : u₂ ≠ v₁ := fun h => hv₁S (h ▸ hu₂S)
  have hu2v2 : u₂ ≠ v₂ := fun h => hv₂S (h ▸ hu₂S)
  have hL_u1 : ∀ y, L u₁ y = if y = w₁ then A else if y = u₂ then B else if y = v₁ then C else ∅ := by
    intro y
    by_cases hyS' : y ∈ S'
    · have hy_u2 : y ≠ u₂ := fun h => hu2_not_S' (h ▸ hyS')
      have hy_v1 : y ≠ v₁ := fun h => hv1_not_S' (h ▸ hyS')
      have hL_eq : L u₁ y = L' u₁ y := by dsimp only [L]; rw [if_pos (Or.inr hyS')]
      rw [hL_eq, if_neg hy_u2, if_neg hy_v1]
      by_cases hyw1 : y = w₁
      · subst hyw1; rw [if_pos rfl, hL'_sym]
      · rw [if_neg hyw1]
        have hna : ¬ G.Adj y u₁ := by
          intro hadj
          have hmem : y ∈ (G.neighborFinset u₁).filter (fun w => w ∈ S') :=
            mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hyS'⟩
          rw [hw1_eq, mem_singleton] at hmem
          exact hyw1 hmem
        rw [hL'_sym]; exact hL'_empty y u₁ hyS' hna
    · have hy_w1 : y ≠ w₁ := fun h => hyS' (h ▸ hw1_S')
      have hnot : ¬ (u₁ ∈ S' ∨ y ∈ S') := by tauto
      dsimp only [L]
      rw [if_neg hnot, if_neg hy_w1]
      by_cases hyu2 : y = u₂
      · subst hyu2
        rw [if_pos (Or.inl ⟨rfl, rfl⟩), if_pos rfl]
      · have h1 : ¬ ((u₁ = u₁ ∧ y = u₂) ∨ (u₁ = u₂ ∧ y = u₁)) := by
          simp only [not_or, not_and]; exact ⟨fun _ => hyu2, fun h => (hu_ne h).elim⟩
        rw [if_neg h1, if_neg hyu2]
        by_cases hyv1 : y = v₁
        · subst hyv1
          rw [if_pos (Or.inl ⟨rfl, rfl⟩), if_pos rfl]
        · have h2 : ¬ ((u₁ = u₁ ∧ y = v₁) ∨ (u₁ = v₁ ∧ y = u₁) ∨
              (u₁ = u₂ ∧ y = v₂) ∨ (u₁ = v₂ ∧ y = u₂)) := by
            simp only [not_or, not_and]
            exact ⟨fun _ => hyv1, fun h => (hu1v1 h).elim, fun h => (hu_ne h).elim, fun h => (hu1v2 h).elim⟩
          rw [if_neg h2, if_neg hyv1]
  have hL_u2 : ∀ y, L u₂ y = if y = w₂ then A else if y = u₁ then B else if y = v₂ then C else ∅ := by
    intro y
    by_cases hyS' : y ∈ S'
    · have hy_u1 : y ≠ u₁ := fun h => hu1_not_S' (h ▸ hyS')
      have hy_v2 : y ≠ v₂ := fun h => hv2_not_S' (h ▸ hyS')
      have hL_eq : L u₂ y = L' u₂ y := by dsimp only [L]; rw [if_pos (Or.inr hyS')]
      rw [hL_eq, if_neg hy_u1, if_neg hy_v2]
      by_cases hyw2 : y = w₂
      · subst hyw2; rw [if_pos rfl, hL'_sym, ← hA_eq]
      · rw [if_neg hyw2]
        have hna : ¬ G.Adj y u₂ := by
          intro hadj
          have hmem : y ∈ (G.neighborFinset u₂).filter (fun w => w ∈ S') :=
            mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hyS'⟩
          rw [hw2_eq, mem_singleton] at hmem
          exact hyw2 hmem
        rw [hL'_sym]; exact hL'_empty y u₂ hyS' hna
    · have hy_w2 : y ≠ w₂ := fun h => hyS' (h ▸ hw2_S')
      have hnot : ¬ (u₂ ∈ S' ∨ y ∈ S') := by tauto
      dsimp only [L]
      rw [if_neg hnot, if_neg hy_w2]
      by_cases hyu1 : y = u₁
      · subst hyu1
        rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_pos rfl]
      · have h1 : ¬ ((u₂ = u₁ ∧ y = u₂) ∨ (u₂ = u₂ ∧ y = u₁)) := by
          simp only [not_or, not_and]; exact ⟨fun h => (hu_ne.symm h).elim, fun _ => hyu1⟩
        rw [if_neg h1, if_neg hyu1]
        by_cases hyv2 : y = v₂
        · subst hyv2
          rw [if_pos (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), if_pos rfl]
        · have h2 : ¬ ((u₂ = u₁ ∧ y = v₁) ∨ (u₂ = v₁ ∧ y = u₁) ∨
              (u₂ = u₂ ∧ y = v₂) ∨ (u₂ = v₂ ∧ y = u₂)) := by
            simp only [not_or, not_and]
            exact ⟨fun h => (hu_ne.symm h).elim, fun h => (hu2v1 h).elim, fun _ => hyv2, fun h => (hu2v2 h).elim⟩
          rw [if_neg h2, if_neg hyv2]
  have hS_cases : ∀ v ∈ S, v ∈ S' ∨ v = u₁ ∨ v = u₂ := by
    intro v hvS
    by_cases hv1 : v = u₁
    · exact Or.inr (Or.inl hv1)
    · by_cases hv2 : v = u₂
      · exact Or.inr (Or.inr hv2)
      · exact Or.inl (Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hvS⟩⟩)
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [L]
    have hor : (x ∈ S' ∨ y ∈ S') ↔ (y ∈ S' ∨ x ∈ S') := or_comm
    by_cases h1 : x ∈ S' ∨ y ∈ S'
    · rw [if_pos h1, if_pos (hor.mp h1)]; exact hL'_sym x y
    · rw [if_neg h1, if_neg (fun h => h1 (hor.mpr h))]
      have hB_iff : ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) ↔
          ((y = u₁ ∧ x = u₂) ∨ (y = u₂ ∧ x = u₁)) := by
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
      have hC_iff : ((x = u₁ ∧ y = v₁) ∨ (x = v₁ ∧ y = u₁) ∨
            (x = u₂ ∧ y = v₂) ∨ (x = v₂ ∧ y = u₂)) ↔
          ((y = u₁ ∧ x = v₁) ∨ (y = v₁ ∧ x = u₁) ∨
            (y = u₂ ∧ x = v₂) ∨ (y = v₂ ∧ x = u₂)) := by
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      by_cases hb : (x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)
      · rw [if_pos hb, if_pos (hB_iff.mp hb)]
      · rw [if_neg hb, if_neg (fun h => hb (hB_iff.mpr h))]
        by_cases hc' : (x = u₁ ∧ y = v₁) ∨ (x = v₁ ∧ y = u₁) ∨
            (x = u₂ ∧ y = v₂) ∨ (x = v₂ ∧ y = u₂)
        · rw [if_pos hc', if_pos (hC_iff.mp hc')]
        · rw [if_neg hc', if_neg (fun h => hc' (hC_iff.mpr h))]
  · intro v w hvS hna
    rcases hS_cases v hvS with hvS' | rfl | rfl
    · dsimp only [L]; rw [if_pos (Or.inl hvS')]
      exact hL'_empty v w hvS' hna
    · rw [hL_u1 w]
      have h1 : w ≠ w₁ := fun h => hna (h ▸ hw1_adj)
      have h2 : w ≠ u₂ := fun h => hna (h ▸ hadj_u)
      have h3 : w ≠ v₁ := fun h => hna (h ▸ hadj1)
      rw [if_neg h1, if_neg h2, if_neg h3]
    · rw [hL_u2 w]
      have h1 : w ≠ w₂ := fun h => hna (h ▸ hw2_adj)
      have h2 : w ≠ u₁ := fun h => hna (h ▸ hadj_u.symm)
      have h3 : w ≠ v₂ := fun h => hna (h ▸ hadj2)
      rw [if_neg h1, if_neg h2, if_neg h3]
  · intro v w hvS hadj
    rcases hS_cases v hvS with hvS' | hv1 | hv2
    · dsimp only [L]; rw [if_pos (Or.inl hvS')]
      exact hL'_card v w hvS' hadj
    · subst v
      rw [hL_u1 w]
      by_cases hw1 : w = w₁
      · rw [if_pos hw1]; exact hA_card
      · rw [if_neg hw1]
        have hwnS' : w ∉ S' := by
          intro hwS'
          have hmem : w ∈ (G.neighborFinset u₁).filter (fun z => z ∈ S') :=
            mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hwS'⟩
          rw [hw1_eq, mem_singleton] at hmem
          exact hw1 hmem
        have hmem : w ∈ (G.neighborFinset u₁).filter (fun z => z ∉ S') :=
          mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hwnS'⟩
        rw [hnbr1_out, mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · rw [if_pos rfl]; exact hB2
        · rw [if_neg hu2v1.symm, if_pos rfl]; exact hC2
    · subst v
      rw [hL_u2 w]
      by_cases hw2 : w = w₂
      · rw [if_pos hw2]; exact hA_card
      · rw [if_neg hw2]
        have hwnS' : w ∉ S' := by
          intro hwS'
          have hmem : w ∈ (G.neighborFinset u₂).filter (fun z => z ∈ S') :=
            mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hwS'⟩
          rw [hw2_eq, mem_singleton] at hmem
          exact hw2 hmem
        have hmem : w ∈ (G.neighborFinset u₂).filter (fun z => z ∉ S') :=
          mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hwnS'⟩
        rw [hnbr2_out, mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · rw [if_pos rfl]; exact hB2
        · rw [if_neg hu1v2.symm, if_pos rfl]; exact hC2
  · intro v hvS i
    rcases hS_cases v hvS with hvS' | hv1 | hv2
    · have hEq : ∀ w, L v w = L' v w := fun w => by dsimp only [L]; rw [if_pos (Or.inl hvS')]
      simp_rw [hEq]
      exact hL'_uniq v hvS' i
    · subst v
      have hw1_u2 : w₁ ≠ u₂ := fun h => hu2_not_S' (h ▸ hw1_S')
      have hw1_v1 : w₁ ≠ v₁ := fun h => hv1_not_S' (h ▸ hw1_S')
      rcases hABC i with hiA | hiB | hiC
      · refine ⟨w₁, by dsimp only; rw [hL_u1, if_pos rfl]; exact hiA, fun w hw => ?_⟩
        dsimp only at hw; rw [hL_u1] at hw
        split_ifs at hw with h1 h2 h3
        · exact h1
        · exact (Finset.disjoint_left.mp hAB hiA hw).elim
        · exact (Finset.disjoint_left.mp hAC hiA hw).elim
        · exact (notMem_empty _ hw).elim
      · refine ⟨u₂, by dsimp only; rw [hL_u1, if_neg hw1_u2.symm, if_pos rfl]; exact hiB, fun w hw => ?_⟩
        dsimp only at hw; rw [hL_u1] at hw
        split_ifs at hw with h1 h2 h3
        · exact (Finset.disjoint_right.mp hAB hiB hw).elim
        · exact h2
        · exact (Finset.disjoint_left.mp hBC hiB hw).elim
        · exact (notMem_empty _ hw).elim
      · refine ⟨v₁, by dsimp only; rw [hL_u1, if_neg hw1_v1.symm, if_neg hu2v1.symm, if_pos rfl]; exact hiC, fun w hw => ?_⟩
        dsimp only at hw; rw [hL_u1] at hw
        split_ifs at hw with h1 h2 h3
        · exact (Finset.disjoint_right.mp hAC hiC hw).elim
        · exact (Finset.disjoint_right.mp hBC hiC hw).elim
        · exact h3
        · exact (notMem_empty _ hw).elim
    · subst v
      have hw2_u1 : w₂ ≠ u₁ := fun h => hu1_not_S' (h ▸ hw2_S')
      have hw2_v2 : w₂ ≠ v₂ := fun h => hv2_not_S' (h ▸ hw2_S')
      rcases hABC i with hiA | hiB | hiC
      · refine ⟨w₂, by dsimp only; rw [hL_u2, if_pos rfl]; exact hiA, fun w hw => ?_⟩
        dsimp only at hw; rw [hL_u2] at hw
        split_ifs at hw with h1 h2 h3
        · exact h1
        · exact (Finset.disjoint_left.mp hAB hiA hw).elim
        · exact (Finset.disjoint_left.mp hAC hiA hw).elim
        · exact (notMem_empty _ hw).elim
      · refine ⟨u₁, by dsimp only; rw [hL_u2, if_neg hw2_u1.symm, if_pos rfl]; exact hiB, fun w hw => ?_⟩
        dsimp only at hw; rw [hL_u2] at hw
        split_ifs at hw with h1 h2 h3
        · exact (Finset.disjoint_right.mp hAB hiB hw).elim
        · exact h2
        · exact (Finset.disjoint_left.mp hBC hiB hw).elim
        · exact (notMem_empty _ hw).elim
      · refine ⟨v₂, by dsimp only; rw [hL_u2, if_neg hw2_v2.symm, if_neg hu1v2.symm, if_pos rfl]; exact hiC, fun w hw => ?_⟩
        dsimp only at hw; rw [hL_u2] at hw
        split_ifs at hw with h1 h2 h3
        · exact (Finset.disjoint_right.mp hAC hiC hw).elim
        · exact (Finset.disjoint_right.mp hBC hiC hw).elim
        · exact h3
        · exact (notMem_empty _ hw).elim

private lemma shoreLabeling_two_cut_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : IsCubic G) (hbr : G.IsBridgeless)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 M) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      1 < S.card → S.card < Fintype.card V → (cut G S).card = 2 →
      ShoreLabeling G S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n hind =>
    intro S hSn hS1 hS_lt hcut2
    obtain ⟨hge4, heven, u₁, v₁, u₂, v₂, hu₁S, hv₁S, hadj1, hu₂S, hv₂S, hadj2, hu_ne, hcut_eq⟩ :=
      two_cut_endpoints G hc hbr S hS1 hcut2
    by_cases hadj_u : G.Adj u₁ u₂
    · obtain ⟨hS'_ge4, hS'_even, hS'_lt, w₁, w₂,
          hw1_S', hw1_adj, hw1_eq, hnbr1_out,
          hw2_S', hw2_adj, hw2_eq, hnbr2_out,
          hcutS'_eq, hcutS'_card⟩ :=
        two_cut_adj_peel G hc S hge4 heven hu₁S hv₁S hadj1 hu₂S hv₂S hadj2 hu_ne hcut_eq hadj_u
      have hL' : ShoreLabeling G ((S.erase u₁).erase u₂) :=
        hind ((S.erase u₁).erase u₂).card (by omega) _ rfl (by omega) (by omega) hcutS'_card
      exact shoreLabeling_two_cut_adj_extend G S hu₁S hv₁S hadj1 hu₂S hv₂S hadj2 hu_ne hadj_u
        hS'_even hw1_S' hw1_adj hw1_eq hnbr1_out hw2_S' hw2_adj hw2_eq hnbr2_out hcutS'_eq hL'
    · exact shoreLabeling_two_cut_nonadj G hc hbr ih S hS_lt
        hu₁S hv₁S hadj1 hu₂S hv₂S hadj2 hu_ne hcut_eq hadj_u

/- ### Case 3: Three-cut shore labeling (when no smaller nontrivial cut exists) -/

private lemma shoreLabeling_three_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : IsCubic G) (hbr : G.IsBridgeless)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 M)
    (hmin : ∀ T : Finset V, 1 < T.card → T.card + 1 < Fintype.card V → 3 ≤ (cut G T).card)
    (S : Finset V) (hS1 : 1 < S.card) (hS_compl1 : S.card + 1 < Fintype.card V)
    (hcut3 : (cut G S).card = 3) :
    ShoreLabeling G S := by
  have hS_ne2 : S.card ≠ 2 := by
    intro h2; have := cubic_cut_ge_four_of_card_two G hc S h2; omega
  have hS_ge3 : 3 ≤ S.card := by omega
  have hSc_card : Sᶜ.card = Fintype.card V - S.card := Finset.card_compl S
  have hSc_ne2 : Sᶜ.card ≠ 2 := by
    intro h2
    have h4 := cubic_cut_ge_four_of_card_two G hc Sᶜ h2
    rw [cut_compl_card] at h4
    omega
  have hSc_ge3 : 3 ≤ Sᶜ.card := by omega
  have hout_uniq : ∀ u ∈ S, ∀ v₁ v₂, v₁ ∉ S → v₂ ∉ S → G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂ := by
    intro u huS v₁ v₂ hv1 hv2 ha1 ha2
    by_contra hv_eq
    have hv_ne : v₁ ≠ v₂ := hv_eq
    let S' := S.erase u
    have hS'_ge2 : 1 < S'.card := by rw [Finset.card_erase_of_mem huS]; omega
    have hS'_lt : S'.card + 1 < Fintype.card V := by rw [Finset.card_erase_of_mem huS]; omega
    have hpart_out : (cut G S').filter (fun e => e.2 ∉ S) ⊆ ((cut G S).erase (u, v₁)).erase (u, v₂) := by
      intro ⟨a, b⟩ h
      obtain ⟨hcut', hbnS⟩ := mem_filter.mp h
      rw [mem_cut] at hcut'
      have haS : a ∈ S := Finset.mem_of_mem_erase hcut'.1
      have hau : a ≠ u := Finset.ne_of_mem_erase hcut'.1
      refine Finset.mem_erase.mpr ⟨fun h2 => hau (Prod.mk.inj h2).1,
        Finset.mem_erase.mpr ⟨fun h1 => hau (Prod.mk.inj h1).1,
          (mem_cut G S (a, b)).mpr ⟨haS, hbnS, hcut'.2.2⟩⟩⟩
    have hm1 : (u, v₁) ∈ cut G S := (mem_cut G S (u, v₁)).mpr ⟨huS, hv1, ha1⟩
    have hm2 : (u, v₂) ∈ (cut G S).erase (u, v₁) :=
      Finset.mem_erase.mpr ⟨fun h => hv_ne (Prod.mk.inj h).2.symm, (mem_cut G S (u, v₂)).mpr ⟨huS, hv2, ha2⟩⟩
    have hcard_out : ((cut G S').filter (fun e => e.2 ∉ S)).card ≤ 1 := by
      calc _ ≤ (((cut G S).erase (u, v₁)).erase (u, v₂)).card := card_le_card hpart_out
        _ = 1 := by rw [card_erase_of_mem hm2, card_erase_of_mem hm1, hcut3]
    have hpart_in : ((cut G S').filter (fun e => e.2 ∈ S)).card ≤ 1 := by
      have hsub : (cut G S').filter (fun e => e.2 ∈ S) ⊆
          (((G.neighborFinset u).erase v₁).erase v₂).map
            ⟨fun a => (a, u), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        intro ⟨a, b⟩ h
        obtain ⟨hcut', hbS⟩ := mem_filter.mp h
        rw [mem_cut] at hcut'
        have hbu : b = u := by
          by_contra hbu
          exact hcut'.2.1 (Finset.mem_erase.mpr ⟨hbu, hbS⟩)
        subst hbu
        have haS : a ∈ S := Finset.mem_of_mem_erase hcut'.1
        refine mem_map.mpr ⟨a, ?_, rfl⟩
        exact mem_erase.mpr ⟨fun h2 => hv2 (h2 ▸ haS),
          mem_erase.mpr ⟨fun h1 => hv1 (h1 ▸ haS), (G.mem_neighborFinset _ _).mpr hcut'.2.2.symm⟩⟩
      have hv1_n : v₁ ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr ha1
      have hv2_n : v₂ ∈ (G.neighborFinset u).erase v₁ :=
        mem_erase.mpr ⟨hv_ne.symm, (G.mem_neighborFinset _ _).mpr ha2⟩
      calc _ ≤ _ := card_le_card hsub
        _ = (((G.neighborFinset u).erase v₁).erase v₂).card := card_map _
        _ = 1 := by rw [card_erase_of_mem hv2_n, card_erase_of_mem hv1_n, G.card_neighborFinset_eq_degree, hc u]
    have htot := Finset.card_filter_add_card_filter_not (s := cut G S') (p := fun e => e.2 ∈ S)
    have hle2 : (cut G S').card ≤ 2 := by omega
    have hge3 := hmin S' hS'_ge2 hS'_lt
    omega
  let cutVerts : Finset V := S.filter (fun u => ∃ v, v ∉ S ∧ G.Adj u v)
  have hcutVerts_card : cutVerts.card = 3 := by
    rw [← hcut3]
    refine Finset.card_bij (fun u hu => (u, Classical.choose (mem_filter.mp hu).2)) ?_ ?_ ?_
    · intro u hu
      have huS : u ∈ S := (mem_filter.mp hu).1
      have hspec := Classical.choose_spec (mem_filter.mp hu).2
      exact (mem_cut G S _).mpr ⟨huS, hspec.1, hspec.2⟩
    · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
    · intro ⟨u, v⟩ huv
      rw [mem_cut] at huv
      have huCV : u ∈ cutVerts := mem_filter.mpr ⟨huv.1, v, huv.2.1, huv.2.2⟩
      refine ⟨u, huCV, Prod.ext rfl ?_⟩
      have hspec := Classical.choose_spec (mem_filter.mp huCV).2
      exact hout_uniq u huv.1 _ v hspec.1 huv.2.1 hspec.2 huv.2.2
  let W := {x : V // x ∈ S} ⊕ Unit
  let H : SimpleGraph W := {
    Adj := fun p q =>
      match p, q with
      | Sum.inl x, Sum.inl y => G.Adj x.val y.val
      | Sum.inl x, Sum.inr () => x.val ∈ cutVerts
      | Sum.inr (), Sum.inl y => y.val ∈ cutVerts
      | Sum.inr (), Sum.inr () => False
    symm := ⟨by
      rintro (x | ⟨⟩) (y | ⟨⟩) h
      · exact h.symm
      · exact h
      · exact h
      · exact h⟩
    loopless := ⟨by
      rintro (x | ⟨⟩) h
      · exact G.loopless.irrefl x.val h
      · exact h⟩
  }
  have hcardW : Fintype.card W < Fintype.card V := by
    simp only [W, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  have hcubicH : IsCubic H := by
    rintro (x | ⟨⟩)
    · rw [← H.card_neighborFinset_eq_degree]
      by_cases hxCV : x.val ∈ cutVerts
      · obtain ⟨_, v₀, hv₀S, hadj0⟩ := mem_filter.mp hxCV
        have h_out : (G.neighborFinset x.val).filter (fun w => w ∉ S) = {v₀} := by
          ext w; simp only [mem_filter, G.mem_neighborFinset, mem_singleton]
          constructor
          · intro ⟨hadj, hwnS⟩; exact hout_uniq x.val x.property w v₀ hwnS hv₀S hadj hadj0
          · rintro rfl; exact ⟨hadj0, hv₀S⟩
        have h_in_card : ((G.neighborFinset x.val).filter (fun w => w ∈ S)).card = 2 := by
          have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x.val) (p := fun w => w ∈ S)
          rw [G.card_neighborFinset_eq_degree, hc x.val, h_out, card_singleton] at htot
          omega
        have hinr_mem : Sum.inr () ∈ H.neighborFinset (Sum.inl x) :=
          (H.mem_neighborFinset _ _).mpr hxCV
        have hbij : ((H.neighborFinset (Sum.inl x)).erase (Sum.inr ())).card =
            ((G.neighborFinset x.val).filter (fun w => w ∈ S)).card := by
          refine Finset.card_bij
            (fun q _ => match q with | Sum.inl y => y.val | Sum.inr () => x.val) ?_ ?_ ?_
          · rintro (y | ⟨⟩) hq
            · rw [mem_erase, H.mem_neighborFinset] at hq
              exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hq.2, y.property⟩
            · exact ((mem_erase.mp hq).1 rfl).elim
          · rintro (y₁ | ⟨⟩) hq₁ (y₂ | ⟨⟩) hq₂ h
            · exact congrArg Sum.inl (Subtype.ext h)
            · exact ((mem_erase.mp hq₂).1 rfl).elim
            · exact ((mem_erase.mp hq₁).1 rfl).elim
            · rfl
          · intro w hw
            obtain ⟨hadj, hwS⟩ := mem_filter.mp hw
            rw [G.mem_neighborFinset] at hadj
            exact ⟨Sum.inl ⟨w, hwS⟩,
              mem_erase.mpr ⟨by simp, (H.mem_neighborFinset _ _).mpr hadj⟩, rfl⟩
        rw [← Finset.card_erase_add_one hinr_mem, hbij, h_in_card]
      · have hbij : (H.neighborFinset (Sum.inl x)).card = (G.neighborFinset x.val).card := by
          refine Finset.card_bij
            (fun q _ => match q with | Sum.inl y => y.val | Sum.inr () => x.val) ?_ ?_ ?_
          · rintro (y | ⟨⟩) hq
            · rw [H.mem_neighborFinset] at hq
              exact (G.mem_neighborFinset _ _).mpr hq
            · rw [H.mem_neighborFinset] at hq
              exact (hxCV hq).elim
          · rintro (y₁ | ⟨⟩) hq₁ (y₂ | ⟨⟩) hq₂ h
            · exact congrArg Sum.inl (Subtype.ext h)
            · exact (hxCV ((H.mem_neighborFinset _ _).mp hq₂)).elim
            · exact (hxCV ((H.mem_neighborFinset _ _).mp hq₁)).elim
            · rfl
          · intro w hw
            rw [G.mem_neighborFinset] at hw
            have hwS : w ∈ S := by
              by_contra hwnS
              exact hxCV (mem_filter.mpr ⟨x.property, w, hwnS, hw⟩)
            exact ⟨Sum.inl ⟨w, hwS⟩, (H.mem_neighborFinset _ _).mpr hw, rfl⟩
        rw [hbij, G.card_neighborFinset_eq_degree, hc x.val]
    · rw [← H.card_neighborFinset_eq_degree]
      have hbij : cutVerts.card = (H.neighborFinset (Sum.inr ())).card := by
        refine Finset.card_bij (fun u hu => Sum.inl ⟨u, (mem_filter.mp hu).1⟩) ?_ ?_ ?_
        · intro u hu
          exact (H.mem_neighborFinset _ _).mpr hu
        · intro u₁ _ u₂ _ h
          exact congrArg Subtype.val (Sum.inl.inj h)
        · rintro (y | ⟨⟩) hy
          · rw [H.mem_neighborFinset] at hy
            exact ⟨y.val, hy, rfl⟩
          · rw [H.mem_neighborFinset] at hy
            exact hy.elim
      rw [← hbij, hcutVerts_card]
  have hbrH : H.IsBridgeless := by
    rw [isBridgeless_iff]
    have hbr_inl_inr : ∀ x : {v : V // v ∈ S}, x.val ∈ cutVerts →
        (H.deleteEdges {s(Sum.inl x, Sum.inr ())}).Reachable (Sum.inl x) (Sum.inr ()) := by
      intro x hxCV
      by_contra hnr
      obtain ⟨_, v₀, hv₀S, hadj0⟩ := mem_filter.mp hxCV
      let T : Finset W := Finset.univ.filter
        (fun z => (H.deleteEdges {s(Sum.inl x, Sum.inr ())}).Reachable (Sum.inl x) z)
      have hxT : Sum.inl x ∈ T := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩
      have hnrT : Sum.inr () ∉ T := fun h => hnr (mem_filter.mp h).2
      let U : Finset V := S.filter (fun v => ∃ hv : v ∈ S, Sum.inl ⟨v, hv⟩ ∈ T)
      have hxU : x.val ∈ U := mem_filter.mpr ⟨x.property, x.property, hxT⟩
      have hv0U : v₀ ∉ U := fun h => hv₀S (mem_filter.mp h).1
      have hno : ∀ a ∈ U, ∀ b, b ∉ U → ¬ (G.deleteEdges {s(x.val, v₀)}).Adj a b := by
        intro a ha b hb hdel
        rw [deleteEdges_singleton_adj] at hdel
        obtain ⟨haS, _, haT⟩ := mem_filter.mp ha
        by_cases hbS : b ∈ S
        · have hne : s((Sum.inl ⟨a, haS⟩ : W), Sum.inl ⟨b, hbS⟩) ≠ s(Sum.inl x, Sum.inr ()) := by
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Sum.inl_ne_inr h2
            · exact Sum.inl_ne_inr h1
          have hadj' : (H.deleteEdges {s(Sum.inl x, Sum.inr ())}).Adj (Sum.inl ⟨a, haS⟩) (Sum.inl ⟨b, hbS⟩) :=
            (deleteEdges_singleton_adj H).mpr ⟨hdel.1, hne⟩
          have hbT : Sum.inl ⟨b, hbS⟩ ∈ T :=
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp haT).2.trans hadj'.reachable⟩
          exact hb (mem_filter.mpr ⟨hbS, hbS, hbT⟩)
        · have haCV : a ∈ cutVerts := mem_filter.mpr ⟨haS, b, hbS, hdel.1⟩
          by_cases hax : a = x.val
          · subst hax
            have hbv : b = v₀ := hout_uniq x.val haS b v₀ hbS hv₀S hdel.1 hadj0
            subst hbv
            exact hdel.2 rfl
          · have hne : s((Sum.inl ⟨a, haS⟩ : W), Sum.inr ()) ≠ s(Sum.inl x, Sum.inr ()) := by
              intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hax (congrArg Subtype.val (Sum.inl.inj h1))
              · exact Sum.inl_ne_inr h1
            have hadj' : (H.deleteEdges {s(Sum.inl x, Sum.inr ())}).Adj (Sum.inl ⟨a, haS⟩) (Sum.inr ()) :=
              (deleteEdges_singleton_adj H).mpr ⟨haCV, hne⟩
            exact hnrT (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp haT).2.trans hadj'.reachable⟩)
      exact not_reachable_of_cut_empty (G.deleteEdges {s(x.val, v₀)}) U hxU hv0U hno
        ((isBridgeless_iff G).mp hbr x.val v₀ hadj0)
    rintro (x | ⟨⟩) (y | ⟨⟩) hadj
    · by_contra hnr
      let T : Finset W := Finset.univ.filter
        (fun z => (H.deleteEdges {s(Sum.inl x, Sum.inl y)}).Reachable (Sum.inl x) z)
      let U : Finset V := (if Sum.inr () ∈ T then Sᶜ else ∅) ∪
          S.filter (fun v => ∃ hv : v ∈ S, Sum.inl ⟨v, hv⟩ ∈ T)
      have hxU : x.val ∈ U := mem_union_right _ (mem_filter.mpr ⟨x.property, x.property,
        mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩⟩)
      have hyU : y.val ∉ U := by
        intro hy
        rcases mem_union.mp hy with h1 | h2
        · split_ifs at h1
          · exact (mem_compl.mp h1) y.property
          · exact notMem_empty _ h1
        · obtain ⟨_, _, hyT⟩ := mem_filter.mp h2
          exact hnr (mem_filter.mp hyT).2
      have hno : ∀ a ∈ U, ∀ b, b ∉ U → ¬ (G.deleteEdges {s(x.val, y.val)}).Adj a b := by
        intro a ha b hb hdel
        rw [deleteEdges_singleton_adj] at hdel
        by_cases haS : a ∈ S
        · have haT : Sum.inl ⟨a, haS⟩ ∈ T := by
            rcases mem_union.mp ha with h1 | h2
            · split_ifs at h1
              · exact ((mem_compl.mp h1) haS).elim
              · exact (notMem_empty _ h1).elim
            · exact (mem_filter.mp h2).2.choose_spec
          by_cases hbS : b ∈ S
          · have hne : s((Sum.inl ⟨a, haS⟩ : W), Sum.inl ⟨b, hbS⟩) ≠ s(Sum.inl x, Sum.inl y) := by
              intro heq
              apply hdel.2
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg Subtype.val (Sum.inl.inj h1), congrArg Subtype.val (Sum.inl.inj h2)⟩
              · exact Or.inr ⟨congrArg Subtype.val (Sum.inl.inj h1), congrArg Subtype.val (Sum.inl.inj h2)⟩
            have hadj' : (H.deleteEdges {s(Sum.inl x, Sum.inl y)}).Adj (Sum.inl ⟨a, haS⟩) (Sum.inl ⟨b, hbS⟩) :=
              (deleteEdges_singleton_adj H).mpr ⟨hdel.1, hne⟩
            have hbT : Sum.inl ⟨b, hbS⟩ ∈ T :=
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp haT).2.trans hadj'.reachable⟩
            exact hb (mem_union_right _ (mem_filter.mpr ⟨hbS, hbS, hbT⟩))
          · have haCV : a ∈ cutVerts := mem_filter.mpr ⟨haS, b, hbS, hdel.1⟩
            have hne : s((Sum.inl ⟨a, haS⟩ : W), Sum.inr ()) ≠ s(Sum.inl x, Sum.inl y) := by
              intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Sum.inr_ne_inl h2
              · exact Sum.inr_ne_inl h2
            have hadj' : (H.deleteEdges {s(Sum.inl x, Sum.inl y)}).Adj (Sum.inl ⟨a, haS⟩) (Sum.inr ()) :=
              (deleteEdges_singleton_adj H).mpr ⟨haCV, hne⟩
            have hzrT : Sum.inr () ∈ T :=
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp haT).2.trans hadj'.reachable⟩
            exact hb (mem_union_left _ (by rw [if_pos hzrT]; exact mem_compl.mpr hbS))
        · have hzrT : Sum.inr () ∈ T := by
            rcases mem_union.mp ha with h1 | h2
            · by_contra hnz
              rw [if_neg hnz] at h1
              exact notMem_empty _ h1
            · exact (haS (mem_filter.mp h2).1).elim
          by_cases hbS : b ∈ S
          · have hbCV : b ∈ cutVerts := mem_filter.mpr ⟨hbS, a, haS, hdel.1.symm⟩
            have hne : s((Sum.inr () : W), Sum.inl ⟨b, hbS⟩) ≠ s(Sum.inl x, Sum.inl y) := by
              intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Sum.inr_ne_inl h1
              · exact Sum.inr_ne_inl h1
            have hadj' : (H.deleteEdges {s(Sum.inl x, Sum.inl y)}).Adj (Sum.inr ()) (Sum.inl ⟨b, hbS⟩) :=
              (deleteEdges_singleton_adj H).mpr ⟨hbCV, hne⟩
            have hbT : Sum.inl ⟨b, hbS⟩ ∈ T :=
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hzrT).2.trans hadj'.reachable⟩
            exact hb (mem_union_right _ (mem_filter.mpr ⟨hbS, hbS, hbT⟩))
          · exact hb (mem_union_left _ (by rw [if_pos hzrT]; exact mem_compl.mpr hbS))
      exact not_reachable_of_cut_empty (G.deleteEdges {s(x.val, y.val)}) U hxU hyU hno
        ((isBridgeless_iff G).mp hbr x.val y.val hadj)
    · exact hbr_inl_inr x hadj
    · rw [Sym2.eq_swap]
      exact (hbr_inl_inr y hadj).symm
    · exact hadj.elim
  obtain ⟨M, hcov⟩ := ih H hcardW hcubicH hbrH
  let L₀ := coverToLab H M
  let L : V → V → Finset (Fin 6) := fun x y =>
    if hx : x ∈ S then
      if hy : y ∈ S then L₀ (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)
      else if G.Adj x y then L₀ (Sum.inl ⟨x, hx⟩) (Sum.inr ())
      else ∅
    else if hy : y ∈ S then
      if G.Adj x y then L₀ (Sum.inl ⟨y, hy⟩) (Sum.inr ())
      else ∅
    else ∅
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hxy : G.Adj x y
    · simp only [L, dif_pos hx, dif_pos hy]
      exact coverToLab_symm H M (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)
    · simp only [L, dif_pos hx, dif_pos hy]
      exact coverToLab_symm H M (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)
    · simp only [L, dif_pos hx, dif_neg hy, if_pos hxy, if_pos hxy.symm]
    · simp only [L, dif_pos hx, dif_neg hy, if_neg hxy, if_neg (fun (h : G.Adj y x) => hxy h.symm)]
    · simp only [L, dif_neg hx, dif_pos hy, if_pos hxy, if_pos hxy.symm]
    · simp only [L, dif_neg hx, dif_pos hy, if_neg hxy, if_neg (fun (h : G.Adj y x) => hxy h.symm)]
    · simp only [L, dif_neg hx, dif_neg hy]
    · simp only [L, dif_neg hx, dif_neg hy]
  · intro x y hx hna
    by_cases hy : y ∈ S
    · simp only [L, dif_pos hx, dif_pos hy]
      exact coverToLab_eq_empty_of_not_adj H M hna
    · simp only [L, dif_pos hx, dif_neg hy, if_neg hna]
  · intro x y hx hadj
    by_cases hy : y ∈ S
    · simp only [L, dif_pos hx, dif_pos hy]
      exact coverToLab_card_eq_two H M hcov hadj
    · simp only [L, dif_pos hx, dif_neg hy, if_pos hadj]
      have hxCV : x ∈ cutVerts := mem_filter.mpr ⟨hx, y, hy, hadj⟩
      exact coverToLab_card_eq_two H M hcov hxCV
  · intro x hx i
    obtain ⟨q, hq_mem, hq_uniq⟩ := coverToLab_existsUnique H M hcov (Sum.inl ⟨x, hx⟩) i
    have hq_adj : H.Adj (Sum.inl ⟨x, hx⟩) q := by
      by_contra hna
      rw [coverToLab_eq_empty_of_not_adj H M hna] at hq_mem
      exact notMem_empty _ hq_mem
    cases q with
    | inl y =>
      refine ⟨y.val, ?_, ?_⟩
      · simp only [L, dif_pos hx, dif_pos y.property]
        exact hq_mem
      · intro w hw
        by_cases hwS : w ∈ S <;> by_cases hadj : G.Adj x w
        · simp only [L, dif_pos hx, dif_pos hwS] at hw
          exact congrArg Subtype.val (Sum.inl.inj (hq_uniq (Sum.inl ⟨w, hwS⟩) hw))
        · simp only [L, dif_pos hx, dif_pos hwS] at hw
          exact congrArg Subtype.val (Sum.inl.inj (hq_uniq (Sum.inl ⟨w, hwS⟩) hw))
        · simp only [L, dif_pos hx, dif_neg hwS, if_pos hadj] at hw
          exact (Sum.inr_ne_inl (hq_uniq (Sum.inr ()) hw)).elim
        · simp only [L, dif_pos hx, dif_neg hwS, if_neg hadj] at hw
          exact (notMem_empty _ hw).elim
    | inr u =>
      cases u
      obtain ⟨_, v₀, hv₀S, hadj0⟩ := mem_filter.mp hq_adj
      refine ⟨v₀, ?_, ?_⟩
      · simp only [L, dif_pos hx, dif_neg hv₀S, if_pos hadj0]
        exact hq_mem
      · intro w hw
        by_cases hwS : w ∈ S <;> by_cases hadj : G.Adj x w
        · simp only [L, dif_pos hx, dif_pos hwS] at hw
          exact (Sum.inl_ne_inr (hq_uniq (Sum.inl ⟨w, hwS⟩) hw)).elim
        · simp only [L, dif_pos hx, dif_pos hwS] at hw
          exact (Sum.inl_ne_inr (hq_uniq (Sum.inl ⟨w, hwS⟩) hw)).elim
        · exact hout_uniq x hx w v₀ hwS hv₀S hadj hadj0
        · simp only [L, dif_pos hx, dif_neg hwS, if_neg hadj] at hw
          exact (notMem_empty _ hw).elim

end BergeFulkersonR2H2

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2.H2 := by
  classical
  open SimpleGraph Finset BergeFulkersonConjecture BergeFulkersonR2H2 in
  intro V _ _ G _ hc hbr ih hex
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset V, 1 < S.card ∧ S.card + 1 < Fintype.card V ∧ (cut G S).card = k
  have hP_ex : ∃ k, P k := by
    obtain ⟨S, h1, h2, _⟩ := hex
    exact ⟨(cut G S).card, S, h1, h2, rfl⟩
  set kmin := Nat.find hP_ex
  obtain ⟨S, hS1, hS2, hSk_raw⟩ := Nat.find_spec hP_ex
  have hSk : (cut G S).card = kmin := hSk_raw
  have hk_le3 : kmin ≤ 3 := by
    obtain ⟨S₀, h1, h2, h3⟩ := hex
    rw [cut_card_eq_raw G S₀] at h3
    exact (Nat.find_min' hP_ex ⟨S₀, h1, h2, rfl⟩).trans h3
  have hk_ne1 : kmin ≠ 1 := by
    intro h1
    rw [h1] at hSk
    exact cut_card_ne_one G hbr S hSk
  have hmin_ge : ∀ T : Finset V, 1 < T.card → T.card + 1 < Fintype.card V → kmin ≤ (cut G T).card :=
    fun T h1 h2 => Nat.find_min' hP_ex ⟨T, h1, h2, rfl⟩
  have hSc_card : Sᶜ.card = Fintype.card V - S.card := Finset.card_compl S
  have hSc1 : 1 < Sᶜ.card := by omega
  have hSc2 : Sᶜ.card + 1 < Fintype.card V := by omega
  have hSck : (cut G Sᶜ).card = kmin := by rw [cut_compl_card, hSk]
  have hshore : ∀ T : Finset V, 1 < T.card → T.card + 1 < Fintype.card V → (cut G T).card = kmin →
      ShoreLabeling G T := by
    intro T hT1 hT2 hTk
    have hk_cases : kmin = 0 ∨ kmin = 2 ∨ kmin = 3 := by omega
    rcases hk_cases with h0 | h2 | h3
    · rw [h0] at hTk
      exact shoreLabeling_zero_cut G hc hbr ih T (by omega) hTk
    · rw [h2] at hTk
      exact shoreLabeling_two_cut_aux G hc hbr ih T.card T rfl hT1 (by omega) hTk
    · rw [h3] at hTk
      have hmin3 : ∀ U : Finset V, 1 < U.card → U.card + 1 < Fintype.card V → 3 ≤ (cut G U).card := by
        intro U hU1 hU2
        have := hmin_ge U hU1 hU2
        omega
      exact shoreLabeling_three_cut G hc hbr ih hmin3 T hT1 hT2 hTk
  have hS_raw : ((S.product Finset.univ).filter (fun e : V × V => e.2 ∉ S ∧ G.Adj e.1 e.2)).card ≤ 3 := by
    rw [cut_card_eq_raw G S, hSk]
    exact hk_le3
  refine ⟨S, hS1, hS2, hS_raw, ?_⟩
  intro b
  cases b
  · obtain ⟨L, h1, h2, h3, h4⟩ := hshore Sᶜ hSc1 hSc2 hSck
    refine ⟨L, h1, ?_, ?_, ?_⟩
    · intro v w hv; exact h2 v w (mem_compl.mpr (by simpa using hv))
    · intro v w hv; exact h3 v w (mem_compl.mpr (by simpa using hv))
    · intro v hv; exact h4 v (mem_compl.mpr (by simpa using hv))
  · obtain ⟨L, h1, h2, h3, h4⟩ := hshore S hS1 hS2 hSk
    refine ⟨L, h1, ?_, ?_, ?_⟩
    · intro v w hv; exact h2 v w (by simpa using hv)
    · intro v w hv; exact h3 v w (by simpa using hv)
    · intro v hv; exact h4 v (by simpa using hv)
