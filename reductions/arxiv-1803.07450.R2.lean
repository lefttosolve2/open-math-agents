import OMAStatements.S_arxiv_1803_07450

/-!
# Total equitable list coloring: degree bound, edgeless/small-order closure, and regime split

Unconditionally proves:
1. Exact maximum-degree bound `(totalGraph G).maxDegree ≤ 2 * G.maxDegree` for every finite
   simple graph `G`.
2. Complete `G.maxDegree = 0` closure (every edgeless graph is equitably `k`-choosable for all
   `k ≥ 1`, via full-color counting).
3. Complete small-order closure (`Nat.card W ≤ k` admits an injective list coloring, hence
   equitable `k`-choosability).

Combining `(totalGraph G).maxDegree ≤ 2 * G.maxDegree` with the regimes of `(Δ(G), k)` splits
the remaining cases orthogonally into three hypotheses:
- `H1`: general-graph equitable `k`-choosability for `H.maxDegree ≤ 8` and `H.maxDegree + 1 ≤ k`
  (which discharges all `1 ≤ G.maxDegree ≤ 4` with `2 * G.maxDegree + 1 ≤ k`, including all
  `G.maxDegree = 1`),
- `H2`: tight small-degree total graphs `2 ≤ G.maxDegree ≤ 4` with `G.maxDegree + 2 ≤ k ≤ 2 * G.maxDegree`,
- `H3`: higher-degree total graphs `5 ≤ G.maxDegree` with `G.maxDegree + 2 ≤ k`.
-/

namespace OMA.R_arxiv_1803_07450_R2

open Classical OMA.S_arxiv_1803_07450 SimpleGraph

private lemma card_incident_edges_le_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).card ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  let S := Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))
  have hmap : ∀ e ∈ S, ∃ w ∈ G.neighborFinset v, (e : Sym2 V) = s(v, w) := by
    intro e he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2
    refine ⟨w, ?_, hw⟩
    rw [mem_neighborFinset]
    have := e.2; rwa [hw] at this
  choose g hg_mem hg_eq using hmap
  calc S.card = S.attach.card := Finset.card_attach.symm
    _ = (S.attach.image fun e => g e.1 e.2).card := by
        symm
        refine Finset.card_image_of_injective _ fun e₁ e₂ heq => ?_
        apply Subtype.ext
        apply Subtype.ext
        rw [hg_eq e₁.1 e₁.2, hg_eq e₂.1 e₂.2, heq]
    _ ≤ (G.neighborFinset v).card := by
        refine Finset.card_le_card fun w hw => ?_
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hw
        exact hg_mem e.1 e.2

private lemma card_incident_edges_erase_le {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (huv : G.Adj u v) :
    (Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 V) ∧ v ∉ (e : Sym2 V))).card ≤
      G.degree u - 1 := by
  have hsub : Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 V) ∧ v ∉ (e : Sym2 V)) ⊆
      (Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 V))).erase ⟨s(u, v), huv⟩ := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at he ⊢
    refine ⟨?_, he.1⟩
    intro hEq
    apply he.2
    rw [hEq]
    exact Sym2.mem_mk_right u v
  have hmem : (⟨s(u, v), huv⟩ : G.edgeSet) ∈ Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 V)) := by
    simp
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h1
  have h2 := card_incident_edges_le_degree G u
  omega

private lemma sym2_eq_of_mem {α : Type*} {a b : α} (hab : a ≠ b) {e : Sym2 α}
    (ha : a ∈ e) (hb : b ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

private lemma totalGraph_maxDegree_le {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (totalGraph G).maxDegree ≤ 2 * G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases x with
  | inl v =>
    let A : Finset (V ⊕ G.edgeSet) := (G.neighborFinset v).image Sum.inl
    let B : Finset (V ⊕ G.edgeSet) :=
      (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).image Sum.inr
    have hsub : (totalGraph G).neighborFinset (Sum.inl v) ⊆ A ∪ B := by
      intro y hy
      rw [mem_neighborFinset] at hy
      cases y with
      | inl u =>
        simp only [totalGraph, SimpleGraph.fromRel_adj, totalRel, ne_eq, Sum.inl.injEq] at hy
        have huv : G.Adj v u := hy.2.elim id (fun h => h.symm)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, (mem_neighborFinset G v u).mpr huv, rfl⟩)
      | inr e =>
        simp only [totalGraph, SimpleGraph.fromRel_adj, totalRel, or_false] at hy
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩)
    have hA : A.card ≤ G.degree v := (Finset.card_image_le).trans (by rw [G.card_neighborFinset_eq_degree])
    have hB : B.card ≤ G.degree v := (Finset.card_image_le).trans (card_incident_edges_le_degree G v)
    have hdeg := G.degree_le_maxDegree v
    calc ((totalGraph G).neighborFinset (Sum.inl v)).card
        ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 2 * G.maxDegree := by omega
  | inr e =>
    rcases e with ⟨eVal, he⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      let A : Finset (V ⊕ G.edgeSet) := {Sum.inl u, Sum.inl v}
      let B₁ : Finset (V ⊕ G.edgeSet) :=
        (Finset.univ.filter (fun f : G.edgeSet => u ∈ (f : Sym2 V) ∧ v ∉ (f : Sym2 V))).image Sum.inr
      let B₂ : Finset (V ⊕ G.edgeSet) :=
        (Finset.univ.filter (fun f : G.edgeSet => v ∈ (f : Sym2 V) ∧ u ∉ (f : Sym2 V))).image Sum.inr
      have hsub : (totalGraph G).neighborFinset (Sum.inr ⟨s(u, v), he⟩) ⊆ A ∪ (B₁ ∪ B₂) := by
        intro y hy
        rw [mem_neighborFinset] at hy
        cases y with
        | inl w =>
          simp only [totalGraph, SimpleGraph.fromRel_adj, totalRel, false_or] at hy
          rw [Sym2.mem_iff] at hy
          rcases hy.2 with rfl | rfl
          · exact Finset.mem_union_left _ (by simp [A])
          · exact Finset.mem_union_left _ (by simp [A])
        | inr f =>
          simp only [totalGraph, SimpleGraph.fromRel_adj, totalRel, ne_eq, Sum.inr.injEq] at hy
          rcases hy with ⟨hne, ⟨w, hw1, hw2⟩ | ⟨w, hw2, hw1⟩⟩
          · rw [Sym2.mem_iff] at hw1
            rcases hw1 with rfl | rfl
            · have hvnot : v ∉ (f : Sym2 V) := fun hvf =>
                hne (Subtype.ext (sym2_eq_of_mem he.ne hw2 hvf).symm)
              exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, hvnot⟩, rfl⟩))
            · have hunot : u ∉ (f : Sym2 V) := fun huf =>
                hne (Subtype.ext (sym2_eq_of_mem he.ne huf hw2).symm)
              exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, hunot⟩, rfl⟩))
          · rw [Sym2.mem_iff] at hw1
            rcases hw1 with rfl | rfl
            · have hvnot : v ∉ (f : Sym2 V) := fun hvf =>
                hne (Subtype.ext (sym2_eq_of_mem he.ne hw2 hvf).symm)
              exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, hvnot⟩, rfl⟩))
            · have hunot : u ∉ (f : Sym2 V) := fun huf =>
                hne (Subtype.ext (sym2_eq_of_mem he.ne huf hw2).symm)
              exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, hunot⟩, rfl⟩))
      have hA : A.card ≤ 2 := Finset.card_le_two
      have hB₁ : B₁.card ≤ G.degree u - 1 :=
        (Finset.card_image_le).trans (card_incident_edges_erase_le G u v he)
      have hB₂ : B₂.card ≤ G.degree v - 1 :=
        (Finset.card_image_le).trans (card_incident_edges_erase_le G v u he.symm)
      have hdu_pos : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr he⟩
      have hdv_pos : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr he.symm⟩
      have hdu := G.degree_le_maxDegree u
      have hdv := G.degree_le_maxDegree v
      calc ((totalGraph G).neighborFinset (Sum.inr ⟨s(u, v), he⟩)).card
          ≤ (A ∪ (B₁ ∪ B₂)).card := Finset.card_le_card hsub
        _ ≤ A.card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
        _ ≤ A.card + (B₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 2 * G.maxDegree := by omega

private lemma edgeless_equitably_choosable {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ)
    (hk : 1 ≤ k) (hedg : ∀ a b, ¬ H.Adj a b) : IsEquitablyChoosable H k := by
  intro L hL
  let q : ℕ := (Nat.card W + k - 1) / k
  have hkq : Nat.card W ≤ k * q := by
    have hmod : (Nat.card W + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod (Nat.card W + k - 1) k
    dsimp [q]; omega
  have hS : ∀ S : Finset W, ∃ c : W → ℕ,
      (∀ w ∈ S, c w ∈ L w) ∧ ∀ col : ℕ, (S.filter (fun w => c w = col)).card ≤ q := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hcL, hceq⟩ := ih
      have hs_lt : s.card < Nat.card W := by
        have h1 : s.card + 1 = (insert a s).card := (Finset.card_insert_of_notMem ha).symm
        have h2 : (insert a s).card ≤ Fintype.card W := Finset.card_le_univ _
        rw [Nat.card_eq_fintype_card]
        omega
      have hq_pos : 1 ≤ q := by
        have : 1 ≤ Nat.card W := by omega
        dsimp [q]
        have : k ≤ Nat.card W + k - 1 := by omega
        exact Nat.div_pos this (by omega)
      let full : Finset ℕ := (L a).filter (fun col => (s.filter (fun w => c w = col)).card = q)
      have hfull_lt : full.card < (L a).card := by
        have hsum : ∑ col ∈ full, (s.filter (fun w => c w = col)).card ≤ s.card := by
          have hdisj : (full : Set ℕ).PairwiseDisjoint (fun col => s.filter (fun w => c w = col)) := by
            intro x _ y _ hxy
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact hxy ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
          rw [← Finset.card_biUnion hdisj]
          refine Finset.card_le_card ?_
          intro w hw
          obtain ⟨col, _, hwc⟩ := Finset.mem_biUnion.mp hw
          exact (Finset.mem_filter.mp hwc).1
        have hconst : ∑ col ∈ full, (s.filter (fun w => c w = col)).card = full.card * q := by
          calc ∑ col ∈ full, (s.filter (fun w => c w = col)).card
              = ∑ _col ∈ full, q := Finset.sum_congr rfl (fun col hcol => (Finset.mem_filter.mp hcol).2)
            _ = full.card * q := by simp
        rw [hL a]
        have hmul : full.card * q < k * q := by omega
        exact Nat.lt_of_mul_lt_mul_right hmul
      obtain ⟨col, hcolL, hcol_not_full⟩ := Finset.exists_mem_notMem_of_card_lt_card hfull_lt
      have hcol_lt : (s.filter (fun w => c w = col)).card < q := by
        have hne : (s.filter (fun w => c w = col)).card ≠ q := fun heq =>
          hcol_not_full (Finset.mem_filter.mpr ⟨hcolL, heq⟩)
        have hle := hceq col
        omega
      refine ⟨fun w => if w = a then col else c w, ?_, ?_⟩
      · intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simpa using hcolL
        · have hwa : w ≠ a := fun h => ha (h ▸ hw)
          simp only [if_neg hwa]
          exact hcL w hw
      · intro col'
        have hfilt : (insert a s).filter (fun w => (if w = a then col else c w) = col') ⊆
            (if col = col' then insert a (s.filter (fun w => c w = col'))
             else s.filter (fun w => c w = col')) := by
          intro w hw
          rw [Finset.mem_filter, Finset.mem_insert] at hw
          rcases hw with ⟨rfl | hw, heq⟩
          · simp only [↓reduceIte] at heq
            simp [heq]
          · have hwa : w ≠ a := fun h => ha (h ▸ hw)
            simp only [if_neg hwa] at heq
            split_ifs
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw, heq⟩)
            · exact Finset.mem_filter.mpr ⟨hw, heq⟩
        calc ((insert a s).filter (fun w => (if w = a then col else c w) = col')).card
            ≤ (if col = col' then insert a (s.filter (fun w => c w = col'))
               else s.filter (fun w => c w = col')).card := Finset.card_le_card hfilt
          _ ≤ q := by
            split_ifs with heq
            · subst heq
              have := Finset.card_insert_le a (s.filter (fun w => c w = col))
              omega
            · exact hceq col'
  obtain ⟨c, hcL, hceq⟩ := hS Finset.univ
  refine ⟨c, fun w => hcL w (Finset.mem_univ _), fun a b hab => absurd hab (hedg a b), ?_⟩
  intro col
  have hncard : Set.ncard {w : W | c w = col} = (Finset.univ.filter (fun w => c w = col)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w; simp
  rw [hncard]
  exact hceq col

private lemma small_order_equitably_choosable {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ)
    (hk : 1 ≤ k) (hW : Nat.card W ≤ k) : IsEquitablyChoosable H k := by
  intro L hL
  have hS : ∀ S : Finset W, ∃ c : W → ℕ,
      (∀ w ∈ S, c w ∈ L w) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u ≠ c v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hcL, hcinj⟩ := ih
      have hused : (s.image c).card < (L a).card := by
        have h1 : (s.image c).card ≤ s.card := Finset.card_image_le
        have h2 : s.card < Fintype.card W := by
          have : s.card + 1 = (insert a s).card := (Finset.card_insert_of_notMem ha).symm
          have : (insert a s).card ≤ Fintype.card W := Finset.card_le_univ _
          omega
        rw [hL a]
        rw [Nat.card_eq_fintype_card] at hW
        omega
      obtain ⟨col, hcolL, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun w => if w = a then col else c w, ?_, ?_⟩
      · intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simpa using hcolL
        · have hwa : w ≠ a := fun h => ha (h ▸ hw)
          simp only [if_neg hwa]
          exact hcL w hw
      · intro u hu v hv huv
        rw [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact absurd rfl huv
        · have hva : v ≠ u := huv.symm
          simp only [↓reduceIte, if_neg hva]
          intro heq
          exact hcol_not (Finset.mem_image.mpr ⟨v, hv, heq.symm⟩)
        · simp only [if_neg huv, ↓reduceIte]
          intro heq
          exact hcol_not (Finset.mem_image.mpr ⟨u, hu, heq⟩)
        · have hua : u ≠ a := fun h => ha (h ▸ hu)
          have hva : v ≠ a := fun h => ha (h ▸ hv)
          simp only [if_neg hua, if_neg hva]
          exact hcinj u hu v hv huv
  obtain ⟨c, hcL, hcinj⟩ := hS Finset.univ
  refine ⟨c, fun w => hcL w (Finset.mem_univ _),
    fun a b hab => hcinj a (Finset.mem_univ _) b (Finset.mem_univ _) (H.ne_of_adj hab), ?_⟩
  intro col
  have hncard : Set.ncard {w : W | c w = col} = (Finset.univ.filter (fun w => c w = col)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext w; simp
  rw [hncard]
  by_cases hemp : (Finset.univ.filter (fun w => c w = col)) = ∅
  · simp [hemp]
  · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hcard1 : (Finset.univ.filter (fun w => c w = col)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv => ?_
      by_contra hne
      exact hcinj u (Finset.mem_univ _) v (Finset.mem_univ _) hne
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    have hpos : 1 ≤ Nat.card W := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨w₀⟩
    have hq1 : 1 ≤ (Nat.card W + k - 1) / k := Nat.div_pos (by omega) (by omega)
    omega

/-- Equitable `k`-choosability of general finite simple graphs with `Δ(H) ≤ 8` and `k ≥ Δ(H) + 1`. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ),
    H.maxDegree ≤ 8 → H.maxDegree + 1 ≤ k → IsEquitablyChoosable H k

/-- Tight small-degree total graphs `2 ≤ Δ(G) ≤ 4` with `Δ(G) + 2 ≤ k ≤ 2 * Δ(G)`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    2 ≤ G.maxDegree → G.maxDegree ≤ 4 → G.maxDegree + 2 ≤ k → k ≤ 2 * G.maxDegree →
    k < Nat.card (V ⊕ G.edgeSet) → IsChoosable (totalGraph G) k →
    IsEquitablyChoosable (totalGraph G) k

/-- Higher-degree total graphs `5 ≤ Δ(G)` with `Δ(G) + 2 ≤ k`. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    5 ≤ G.maxDegree → G.maxDegree + 2 ≤ k →
    k < Nat.card (V ⊕ G.edgeSet) → IsChoosable (totalGraph G) k →
    IsEquitablyChoosable (totalGraph G) k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1803_07450.main := by
  intro h1 h2 h3 V _ G _ k hk hch
  by_cases hsmall : Nat.card (V ⊕ G.edgeSet) ≤ k
  · exact small_order_equitably_choosable (totalGraph G) k (by omega) hsmall
  · by_cases h0 : G.maxDegree = 0
    · refine edgeless_equitably_choosable (totalGraph G) k (by omega) ?_
      intro a b hab
      have hpos : 1 ≤ (totalGraph G).degree a := by
        rw [← (totalGraph G).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset _ a b).mpr hab⟩
      have hle := ((totalGraph G).degree_le_maxDegree a).trans (totalGraph_maxDegree_le G)
      omega
    · by_cases hle4 : G.maxDegree ≤ 4
      · by_cases hbigk : 2 * G.maxDegree + 1 ≤ k
        · have hΔT := totalGraph_maxDegree_le G
          exact h1 (V ⊕ G.edgeSet) (totalGraph G) k (by omega) (by omega)
        · have hge2 : 2 ≤ G.maxDegree := by omega
          exact h2 V G k hge2 hle4 hk (by omega) (by omega) hch
      · exact h3 V G k (by omega) hk (by omega) hch

end OMA.R_arxiv_1803_07450_R2
