import OMAReductions.R_Erdos713_erdos_713_parts_i_R2_H2_R1
import Mathlib

/-!
# Linear extremal density limit for isolate-free forests of maximum degree at least two

Proves `OMA.R_Erdos713_erdos_713_parts_i_R2_H2_R1.H1` by showing that for every finite isolate-free
forest `G` on `Fin q` containing a vertex of degree at least `2`, the normalized Turán ratio
`(extremalNumber n G : ℝ) / n` converges to a strictly positive real limit `c > 0`, contradicting
the hypothesis `hnolin`.

Proof architecture:
1. Boundedness: greedy leaf peeling yields `extremalNumber n G ≤ q * n` for every forest `G`,
   while a maximum matching (maximum degree `≤ 1`) is `G`-free and yields `n / 2 ≤ extremalNumber n G`.
2. Degree-gap replication lemma: given an accuracy parameter `M ≥ 4` and any `G`-free graph `H` on
   `Fin m` (with `m` sufficiently large in terms of `q` and `M`), a pigeonhole argument over a fast-growing
   sequence of degree-ratio thresholds `D_0 < D_1 < ... < D_K` partitions `Fin m` into a bounded-size
   high-degree core `A`, a negligible middle band `M_band`, and a low-degree bulk `B_0`.
3. Greedy disjoint packing inside `B_0`: for every partial attachment `f : Fin q → Option A` and root
   `r : Fin q` defining a connected component `compSet f r` of `G - dom(f)`, either `B_0` contains `q`
   pairwise vertex-disjoint good embeddings of `(f, r)` or a hitting set `S(f, r) ⊆ B_0` of size at
   most `q ^ 2` meets every good embedding. Deleting `S = ⋃ S(f, r)` leaves `B = B_0 \ S` losing at
   most `m / M` total edges.
4. Replicating `B` `k` times while keeping `A` fixed yields a `G`-free graph `repGraph H A B k`:
   any copy of `G` in `repGraph H A B k` projects each component of `G - dom(f)` into `B`, hence
   certifies `q` disjoint embeddings in `B_0`, which can be reassembled greedily into a copy of `G` in `H`.
5. Padding `repGraph H A B k` to `Fin N` shows that for every `ε > 0`, `a_N ≥ a_m - ε` eventually,
   so `liminf a_n ≥ limsup a_n > 0` and the positive linear limit exists.
-/

namespace OMA.P_Erdos713_erdos_713_parts_i_R2_H2_R1_H1

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology Sym2

/- Section 1: Forest upper bound, matching lower bound, and extremal graph existence -/

private lemma tree_copies_into_high_degree {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (htree : T.IsTree) (X : SimpleGraph W) [DecidableRel X.Adj]
    (w₀ : W) (hdeg : ∀ x : W, Fintype.card V ≤ X.degree x) : T ⊑ X := by
  have aux : ∀ (k : ℕ) (U : Type) [Fintype U], Fintype.card U = k →
      ∀ (S : SimpleGraph U), S.IsTree → (∀ x : W, k ≤ X.degree x) → S ⊑ X := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U _ hU S hS hdeg_k
      rcases subsingleton_or_nontrivial U with hsub | hnt
      · exact ⟨⟨⟨fun _ => w₀, fun h => (S.ne_of_adj h (Subsingleton.elim _ _)).elim⟩,
          fun _ _ _ => Subsingleton.elim _ _⟩⟩
      · have : Nontrivial U := hnt
        obtain ⟨leaf, hleaf⟩ := hS.exists_vert_degree_one_of_nontrivial
        obtain ⟨parent, hparent, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
        let V' : Set U := ({leaf}ᶜ : Set U)
        let S' : SimpleGraph V' := S.induce V'
        have htree' : S'.IsTree :=
          ⟨hS.connected.induce_compl_singleton_of_degree_eq_one hleaf, hS.isAcyclic.induce V'⟩
        have hcard : Fintype.card V' < k := by
          rw [← hU]
          exact Fintype.card_lt_of_injective_of_notMem (f := fun x : V' => x.val)
            Subtype.val_injective (b := leaf) (by simp [V'])
        obtain ⟨f⟩ := ih (Fintype.card V') hcard V' rfl S' htree'
          (fun x => hcard.le.trans (hdeg_k x))
        let p : V' := ⟨parent, (S.ne_of_adj hparent).symm⟩
        let used : Finset W := (univ : Finset V').map f.toEmbedding
        have hfresh : ∃ y ∈ X.neighborFinset (f p), y ∉ used := by
          by_contra hno
          have hsub_used : X.neighborFinset (f p) ⊆ used := by
            intro y hy
            exact Classical.not_not.mp (fun hny => hno ⟨y, hy, hny⟩)
          have hc := Finset.card_le_card hsub_used
          rw [X.card_neighborFinset_eq_degree] at hc
          have hused : used.card = Fintype.card V' := by simp [used]
          exact hcard.not_ge ((hdeg_k (f p)).trans (hc.trans_eq hused))
        obtain ⟨y, hy, hynew⟩ := hfresh
        have hy_adj : X.Adj (f p) y := (X.mem_neighborFinset (f p) y).mp hy
        let g : U → W := fun v => if hv : v = leaf then y else f ⟨v, hv⟩
        have hg_ne : ∀ (v : U) (hv : v ≠ leaf), g v = f ⟨v, hv⟩ := fun v hv => dif_neg hv
        have hg_leaf : g leaf = y := dif_pos rfl
        have hg_used : ∀ (v : U) (hv : v ≠ leaf), g v ∈ used := by
          intro v hv
          rw [hg_ne v hv]
          exact mem_map.mpr ⟨⟨v, hv⟩, mem_univ _, rfl⟩
        have hleaf_adj : ∀ (v : U), S.Adj leaf v → X.Adj (g leaf) (g v) := by
          intro v hv_adj
          have hv_eq : v = parent := hunique v hv_adj
          rw [hv_eq, hg_leaf, hg_ne parent (S.ne_of_adj hparent).symm]
          exact hy_adj.symm
        refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
        · intro v u hadj
          rcases eq_or_ne v leaf with rfl | hv
          · exact hleaf_adj u hadj
          · rcases eq_or_ne u leaf with rfl | hu
            · exact (hleaf_adj v hadj.symm).symm
            · rw [hg_ne v hv, hg_ne u hu]
              exact f.toHom.map_adj (show S'.Adj ⟨v, hv⟩ ⟨u, hu⟩ from hadj)
        · intro v u heq
          change g v = g u at heq
          rcases eq_or_ne v leaf with rfl | hv
          · by_contra hne
            rw [hg_leaf] at heq
            exact hynew (heq ▸ hg_used u (Ne.symm hne))
          · rcases eq_or_ne u leaf with rfl | hu
            · rw [hg_leaf] at heq
              exact (hynew (heq ▸ hg_used v hv)).elim
            · rw [hg_ne v hv, hg_ne u hu] at heq
              exact congrArg Subtype.val (f.injective heq)
  exact aux (Fintype.card V) V rfl T htree hdeg

private lemma forest_extremal_upper {q : ℕ} (G : SimpleGraph (Fin q))
    (hacyc : G.IsAcyclic) (n : ℕ) : extremalNumber n G ≤ q * n := by
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff (V := Fin 0)]
    intro X _ _
    simpa using X.card_edgeFinset_le_card_choose_two
  | succ n ih =>
    rw [← Fintype.card_fin (n + 1), extremalNumber_le_iff (V := Fin (n + 1))]
    intro X _ hfree
    by_cases hlow : ∃ x : Fin (n + 1), X.degree x < q
    · obtain ⟨x, hx⟩ := hlow
      have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree x
      rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hdel
      rw [Fintype.card_fin, Nat.mul_succ]
      omega
    · have hdeg : ∀ x : Fin (n + 1), q ≤ X.degree x :=
        fun x => Nat.le_of_not_gt (fun hx => hlow ⟨x, hx⟩)
      rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · have hbot : G = ⊥ := by
          ext v
          exact Fin.elim0 v
        exact (hfree (by rw [hbot, bot_isContained_iff_card_le]; simp)).elim
      · have : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
        obtain ⟨T, hGT, _, hT_tree⟩ :=
          (connected_top (V := Fin q)).exists_isTree_le_of_le_of_isAcyclic
            (show G ≤ ⊤ from le_top) hacyc
        have hTX : T ⊑ X :=
          tree_copies_into_high_degree T hT_tree X (0 : Fin (n + 1)) (by simpa using hdeg)
        exact (hfree ((IsContained.of_le hGT).trans hTX)).elim

private def matchingGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := (x.val % 2 = 0 ∧ y.val = x.val + 1) ∨ (y.val % 2 = 0 ∧ x.val = y.val + 1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩

private lemma matching_extremal_lower {q : ℕ} {G : SimpleGraph (Fin q)}
    (hdeg2 : ∃ v a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) (n : ℕ) :
    n / 2 ≤ extremalNumber n G := by
  have hfree : G.Free (matchingGraph n) := by
    rintro ⟨f⟩
    rcases hdeg2 with ⟨v, a, b, hab, hva, hvb⟩
    have h1 := f.toHom.map_adj hva
    have h2 := f.toHom.map_adj hvb
    change ((f v).val % 2 = 0 ∧ (f a).val = (f v).val + 1) ∨
      ((f a).val % 2 = 0 ∧ (f v).val = (f a).val + 1) at h1
    change ((f v).val % 2 = 0 ∧ (f b).val = (f v).val + 1) ∨
      ((f b).val % 2 = 0 ∧ (f v).val = (f b).val + 1) at h2
    have hval : (f a).val = (f b).val := by
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> omega
    exact hab (f.injective (Fin.ext hval))
  let emb : Fin (n / 2) ↪ Sym2 (Fin n) :=
    ⟨fun i => s(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩), by
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      have hsym := Sym2.eq_iff.mp hij
      rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val h1
        dsimp only at hv
        exact Fin.ext (by omega)
      · have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        dsimp only at hv1 hv2
        omega⟩
  have hsub : (Finset.univ : Finset (Fin (n / 2))).map emb ⊆ (matchingGraph n).edgeFinset := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨i, _, rfl⟩
    rw [mem_edgeFinset]
    change (2 * i.val % 2 = 0 ∧ 2 * i.val + 1 = 2 * i.val + 1) ∨
      ((2 * i.val + 1) % 2 = 0 ∧ 2 * i.val = (2 * i.val + 1) + 1)
    exact Or.inl ⟨by omega, rfl⟩
  have hcard : n / 2 ≤ (matchingGraph n).edgeFinset.card := by
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
  have hex := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin] at hex
  exact hcard.trans hex

private lemma exists_extremal_graph {q : ℕ} {G : SimpleGraph (Fin q)}
    (hedge : ∃ u v : Fin q, G.Adj u v) (n : ℕ) :
    ∃ H : SimpleGraph (Fin n), G.Free H ∧ H.edgeFinset.card = extremalNumber n G := by
  by_cases h0 : extremalNumber n G = 0
  · refine ⟨⊥, ?_, by simp [h0]⟩
    rintro ⟨f⟩
    rcases hedge with ⟨u, v, huv⟩
    exact f.toHom.map_adj huv
  · by_contra hno
    have hle : extremalNumber n G ≤ extremalNumber n G - 1 := by
      rw [← Fintype.card_fin n, extremalNumber_le_iff (V := Fin n)]
      intro X _ hfree
      rw [Fintype.card_fin]
      have hbound : X.edgeFinset.card ≤ extremalNumber n G := by
        simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
      have hne : X.edgeFinset.card ≠ extremalNumber n G := fun heq => hno ⟨X, hfree, by convert heq⟩
      omega
    omega

/- Section 2: Component reachability, good embeddings, and greedy disjoint packing -/

private noncomputable def compSet {q : ℕ} (G : SimpleGraph (Fin q)) {α : Type}
    (f : Fin q → Option α) (r : Fin q) : Finset (Fin q) :=
  if hr : f r = none then
    Finset.univ.filter (fun v => ∃ hv : f v = none,
      (G.induce {x : Fin q | f x = none}).Reachable ⟨r, hr⟩ ⟨v, hv⟩)
  else ∅

private lemma mem_compSet_iff {q : ℕ} {G : SimpleGraph (Fin q)} {α : Type}
    {f : Fin q → Option α} {r v : Fin q} (hr : f r = none) :
    v ∈ compSet G f r ↔ ∃ hv : f v = none,
      (G.induce {x : Fin q | f x = none}).Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
  simp [compSet, hr]

private lemma mem_compSet_self {q : ℕ} {G : SimpleGraph (Fin q)} {α : Type}
    {f : Fin q → Option α} {r : Fin q} (hr : f r = none) :
    r ∈ compSet G f r :=
  (mem_compSet_iff hr).mpr ⟨hr, Reachable.refl _⟩

private lemma f_eq_none_of_mem_compSet {q : ℕ} {G : SimpleGraph (Fin q)} {α : Type}
    {f : Fin q → Option α} {r v : Fin q} (hv : v ∈ compSet G f r) :
    f v = none := by
  unfold compSet at hv
  split_ifs at hv with hr
  · exact (Finset.mem_filter.mp hv).2.1
  · exact (Finset.notMem_empty v hv).elim

private lemma compSet_adj_mem {q : ℕ} {G : SimpleGraph (Fin q)} {α : Type}
    {f : Fin q → Option α} {r u v : Fin q}
    (hu : u ∈ compSet G f r) (huv : G.Adj u v) (hv : f v = none) :
    v ∈ compSet G f r := by
  unfold compSet at hu ⊢
  split_ifs at hu ⊢ with hr
  · rcases (Finset.mem_filter.mp hu).2 with ⟨hu0, hreach⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hreach.trans ?_⟩
    exact SimpleGraph.Adj.reachable (show (G.induce {x : Fin q | f x = none}).Adj ⟨u, hu0⟩ ⟨v, hv⟩ from huv)
  · exact (Finset.notMem_empty u hu).elim

private lemma compSet_eq_of_mem {q : ℕ} {G : SimpleGraph (Fin q)} {α : Type}
    {f : Fin q → Option α} {r₁ r₂ : Fin q} (h : r₂ ∈ compSet G f r₁) :
    compSet G f r₂ = compSet G f r₁ := by
  have hr₁ : f r₁ = none := by
    by_contra hne
    simp [compSet, hne] at h
  rcases (mem_compSet_iff hr₁).mp h with ⟨hr₂, h12⟩
  ext v
  rw [mem_compSet_iff hr₂, mem_compSet_iff hr₁]
  exact ⟨fun ⟨hv, h2v⟩ => ⟨hv, h12.trans h2v⟩, fun ⟨hv, h1v⟩ => ⟨hv, h12.symm.trans h1v⟩⟩

private def IsGoodEmb {q m : ℕ} (G : SimpleGraph (Fin q)) (H : SimpleGraph (Fin m))
    (A B0 : Finset (Fin m)) (f : Fin q → Option A) (r : Fin q) (ψ : Fin q → Fin m) : Prop :=
  (∀ v ∈ compSet G f r, ψ v ∈ B0) ∧
  (∀ u ∈ compSet G f r, ∀ v ∈ compSet G f r, ψ u = ψ v → u = v) ∧
  (∀ u ∈ compSet G f r, ∀ v ∈ compSet G f r, G.Adj u v → H.Adj (ψ u) (ψ v)) ∧
  (∀ v ∈ compSet G f r, ∀ u : Fin q, ∀ a : A, f u = some a → G.Adj v u → H.Adj (ψ v) a.val)

private noncomputable def embImg {q m : ℕ} (G : SimpleGraph (Fin q)) {α : Type}
    (f : Fin q → Option α) (r : Fin q) (ψ : Fin q → Fin m) : Finset (Fin m) :=
  (compSet G f r).image ψ

private lemma embImg_subset {q m : ℕ} {G : SimpleGraph (Fin q)} {H : SimpleGraph (Fin m)}
    {A B0 : Finset (Fin m)} {f : Fin q → Option A} {r : Fin q} {ψ : Fin q → Fin m}
    (hψ : IsGoodEmb G H A B0 f r ψ) : embImg G f r ψ ⊆ B0 := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
  exact hψ.1 v hv

private lemma embImg_card_le {q m : ℕ} (G : SimpleGraph (Fin q)) {α : Type}
    (f : Fin q → Option α) (r : Fin q) (ψ : Fin q → Fin m) :
    (embImg G f r ψ).card ≤ q := by
  calc
    (embImg G f r ψ).card ≤ (compSet G f r).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
    _ = q := Fintype.card_fin q

private lemma greedy_packing {q m : ℕ} (G : SimpleGraph (Fin q)) (H : SimpleGraph (Fin m))
    (A B0 : Finset (Fin m)) (f : Fin q → Option A) (r : Fin q) (t : ℕ) :
    (∃ L : Fin t → (Fin q → Fin m),
      (∀ i, IsGoodEmb G H A B0 f r (L i)) ∧
      (∀ i j, i ≠ j → Disjoint (embImg G f r (L i)) (embImg G f r (L j)))) ∨
    (∃ S : Finset (Fin m), S ⊆ B0 ∧ S.card ≤ t * q ∧
      ∀ ψ, IsGoodEmb G H A B0 f r ψ → ¬ Disjoint (embImg G f r ψ) S) := by
  induction t with
  | zero =>
    left
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    rcases ih with ⟨L, hL_good, hL_disj⟩ | ⟨S, hS_sub, hS_card, hS_hit⟩
    · let U : Finset (Fin m) := Finset.univ.biUnion (fun i : Fin t => embImg G f r (L i))
      have hU_sub : U ⊆ B0 := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
        exact embImg_subset (hL_good i) hxi
      have hU_card : U.card ≤ t * q := by
        calc
          U.card ≤ ∑ i : Fin t, (embImg G f r (L i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _ : Fin t, q := Finset.sum_le_sum (fun i _ => embImg_card_le G f r (L i))
          _ = t * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      by_cases hex : ∃ ψ, IsGoodEmb G H A B0 f r ψ ∧ Disjoint (embImg G f r ψ) U
      · rcases hex with ⟨ψ, hψ_good, hψ_disj⟩
        left
        let L' : Fin (t + 1) → (Fin q → Fin m) := fun i =>
          if h : i.val < t then L ⟨i.val, h⟩ else ψ
        refine ⟨L', ?_, ?_⟩
        · intro i
          dsimp only [L']
          split_ifs with h
          · exact hL_good ⟨i.val, h⟩
          · exact hψ_good
        · intro i j hij
          dsimp only [L']
          by_cases hi : i.val < t <;> by_cases hj : j.val < t
          · rw [dif_pos hi, dif_pos hj]
            exact hL_disj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun heq => hij (Fin.ext (congrArg (Fin.val : Fin t → ℕ) heq)))
          · rw [dif_pos hi, dif_neg hj]
            have hsub : embImg G f r (L ⟨i.val, hi⟩) ⊆ U :=
              Finset.subset_biUnion_of_mem (fun k : Fin t => embImg G f r (L k)) (Finset.mem_univ _)
            exact (hψ_disj.mono_right hsub).symm
          · rw [dif_neg hi, dif_pos hj]
            have hsub : embImg G f r (L ⟨j.val, hj⟩) ⊆ U :=
              Finset.subset_biUnion_of_mem (fun k : Fin t => embImg G f r (L k)) (Finset.mem_univ _)
            exact hψ_disj.mono_right hsub
          · exact (hij (Fin.ext (by omega))).elim
      · right
        refine ⟨U, hU_sub, hU_card.trans (Nat.mul_le_mul_right q (Nat.le_succ t)), ?_⟩
        intro ψ hψ hdisj
        exact hex ⟨ψ, hψ, hdisj⟩
    · right
      exact ⟨S, hS_sub, hS_card.trans (Nat.mul_le_mul_right q (Nat.le_succ t)), hS_hit⟩

/- Section 3: Replication graph, edge lower bound, and G-freeness -/

private def repGraph {m : ℕ} (H : SimpleGraph (Fin m)) (A B : Finset (Fin m)) (k : ℕ) :
    SimpleGraph (↥A ⊕ (↥B × Fin k)) where
  Adj x y := match x, y with
    | Sum.inl a₁, Sum.inl a₂ => H.Adj a₁.val a₂.val
    | Sum.inl a, Sum.inr (b, _) => H.Adj a.val b.val
    | Sum.inr (b, _), Sum.inl a => H.Adj b.val a.val
    | Sum.inr (b₁, i), Sum.inr (b₂, j) => i = j ∧ H.Adj b₁.val b₂.val
  symm := ⟨by
    rintro (a₁ | ⟨b₁, i₁⟩) (a₂ | ⟨b₂, i₂⟩) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨b, i⟩) h
    · exact H.loopless.irrefl a.val h
    · exact H.loopless.irrefl b.val h.2⟩

private lemma repGraph_card_edges_ge {m : ℕ} (H : SimpleGraph (Fin m))
    (A B : Finset (Fin m)) (k : ℕ) :
    k * (((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).card +
      (H.induce (B : Set (Fin m))).edgeFinset.card) ≤
      (repGraph H A B k).edgeFinset.card := by
  let eAB : Finset (Fin m × Fin m) := (A ×ˢ B).filter (fun p => H.Adj p.1 p.2)
  let eB : Finset (Sym2 ↥B) := (H.induce (B : Set (Fin m))).edgeFinset
  let S1 : Finset (Sym2 (↥A ⊕ (↥B × Fin k))) :=
    (eAB.attach ×ˢ (Finset.univ : Finset (Fin k))).image (fun (x : ↥eAB × Fin k) =>
      let ha : x.1.val.1 ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp x.1.property).1).1
      let hb : x.1.val.2 ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp x.1.property).1).2
      s(Sum.inl ⟨x.1.val.1, ha⟩, Sum.inr (⟨x.1.val.2, hb⟩, x.2)))
  let S2 : Finset (Sym2 (↥A ⊕ (↥B × Fin k))) :=
    (eB ×ˢ (Finset.univ : Finset (Fin k))).image (fun (x : Sym2 ↥B × Fin k) =>
      Sym2.map (fun b : ↥B => Sum.inr (b, x.2)) x.1)
  have hS1_sub : S1 ⊆ (repGraph H A B k).edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨⟨⟨a, b⟩, hab⟩, i⟩, _, rfl⟩
    rw [mem_edgeFinset]
    exact (Finset.mem_filter.mp hab).2
  have hS2_sub : S2 ⊆ (repGraph H A B k).edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨e₀, i⟩, hx, rfl⟩
    have he₀ : e₀ ∈ eB := (Finset.mem_product.mp hx).1
    induction e₀ using Sym2.inductionOn with
    | hf b₁ b₂ =>
      rw [Sym2.map_mk, mem_edgeFinset]
      exact ⟨rfl, (mem_edgeFinset.mp he₀)⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨⟨⟨⟨a, b⟩, hab⟩, i⟩, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨⟨e₀, j⟩, _, heq⟩
    induction e₀ using Sym2.inductionOn with
    | hf b₁ b₂ =>
      rw [Sym2.map_mk] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · cases h2
  have hS1_card : S1.card = eAB.card * k := by
    have hinj : Set.InjOn (fun x : ↥eAB × Fin k =>
        let ha : x.1.val.1 ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp x.1.property).1).1
        let hb : x.1.val.2 ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp x.1.property).1).2
        (s(Sum.inl ⟨x.1.val.1, ha⟩, Sum.inr (⟨x.1.val.2, hb⟩, x.2)) : Sym2 (↥A ⊕ (↥B × Fin k))))
        ((eAB.attach ×ˢ (Finset.univ : Finset (Fin k)) : Finset (↥eAB × Fin k)) : Set (↥eAB × Fin k)) := by
      rintro ⟨⟨⟨a₁, b₁⟩, h₁⟩, i₁⟩ _ ⟨⟨⟨a₂, b₂⟩, h₂⟩, i₂⟩ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨hA, hB⟩ | ⟨hA, _⟩
      · have ha : a₁ = a₂ := congrArg Subtype.val (Sum.inl.inj hA)
        have hbi := Sum.inr.inj hB
        have hb : b₁ = b₂ := congrArg Subtype.val (Prod.mk.inj hbi).1
        have hi : i₁ = i₂ := (Prod.mk.inj hbi).2
        exact Prod.ext (Subtype.ext (Prod.ext ha hb)) hi
      · cases hA
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_attach,
      Finset.card_univ, Fintype.card_fin]
  have hS2_card : S2.card = eB.card * k := by
    have hinj : Set.InjOn (fun x : Sym2 ↥B × Fin k =>
        Sym2.map (fun b : ↥B => (Sum.inr (b, x.2) : ↥A ⊕ (↥B × Fin k))) x.1)
        ((eB ×ˢ (Finset.univ : Finset (Fin k)) : Finset (Sym2 ↥B × Fin k)) : Set (Sym2 ↥B × Fin k)) := by
      rintro ⟨e₁, i₁⟩ _ ⟨e₂, i₂⟩ _ heq
      induction e₁ using Sym2.inductionOn with
      | hf b₁ b₂ =>
        induction e₂ using Sym2.inductionOn with
        | hf c₁ c₂ =>
          dsimp only at heq
          rw [Sym2.map_mk, Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases Prod.mk.inj (Sum.inr.inj h1) with ⟨rfl, rfl⟩
            rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨rfl, _⟩
            rfl
          · rcases Prod.mk.inj (Sum.inr.inj h1) with ⟨rfl, rfl⟩
            rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨rfl, _⟩
            exact Prod.ext (Sym2.eq_swap) rfl
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hunion : S1 ∪ S2 ⊆ (repGraph H A B k).edgeFinset := Finset.union_subset hS1_sub hS2_sub
  have hc := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card] at hc
  have hmul : k * (eAB.card + eB.card) = eAB.card * k + eB.card * k := by ring
  change k * (eAB.card + eB.card) ≤ (repGraph H A B k).edgeFinset.card
  omega

private lemma repGraph_free {q m : ℕ} (hm : 0 < m) {G : SimpleGraph (Fin q)} {H : SimpleGraph (Fin m)}
    (hHfree : G.Free H) {A B0 B : Finset (Fin m)}
    (hdisjAB0 : Disjoint A B0) (hBB0 : B ⊆ B0)
    (hpack : ∀ (f : Fin q → Option A) (r : Fin q),
      (∃ ψ, IsGoodEmb G H A B0 f r ψ ∧ embImg G f r ψ ⊆ B) →
      ∃ L : Fin q → (Fin q → Fin m),
        (∀ i, IsGoodEmb G H A B0 f r (L i)) ∧
        (∀ i j, i ≠ j → Disjoint (embImg G f r (L i)) (embImg G f r (L j))))
    (k : ℕ) : G.Free (repGraph H A B k) := by
  rintro ⟨φ⟩
  let f : Fin q → Option A := fun v =>
    match φ v with
    | Sum.inl a => some a
    | Sum.inr _ => none
  have hslice : ∀ (r : Fin q) (hr : f r = none) (b₀ : ↥B) (i₀ : Fin k),
      φ r = Sum.inr (b₀, i₀) →
      ∀ v ∈ compSet G f r, ∃ b : ↥B, φ v = Sum.inr (b, i₀) := by
    intro r hr b₀ i₀ hφr v hv
    rcases (mem_compSet_iff hr).mp hv with ⟨hv0, hreach⟩
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {x y : {u : Fin q // f u = none}} (p : (G.induce {u : Fin q | f u = none}).Walk x y),
        (∃ b : ↥B, φ x.val = Sum.inr (b, i₀)) → ∃ b : ↥B, φ y.val = Sum.inr (b, i₀) := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x₁ x₂ y hadj p' ih =>
        rintro ⟨b₁, hφx₁⟩
        have hadj' : (repGraph H A B k).Adj (φ x₁.val) (φ x₂.val) := φ.toHom.map_adj hadj
        rw [hφx₁] at hadj'
        cases hφx₂ : φ x₂.val with
        | inl a =>
          have hfn := x₂.property
          dsimp only [f] at hfn
          rw [hφx₂] at hfn
          cases hfn
        | inr bi =>
          rcases bi with ⟨b₂, i₂⟩
          rw [hφx₂] at hadj'
          rcases hadj' with ⟨hi_eq, _⟩
          subst hi_eq
          exact ih ⟨b₂, hφx₂⟩
    exact hwalk w ⟨b₀, hφr⟩
  have hgood_from_φ : ∀ r : Fin q, f r = none →
      ∃ L : Fin q → (Fin q → Fin m),
        (∀ i, IsGoodEmb G H A B0 f r (L i)) ∧
        (∀ i j, i ≠ j → Disjoint (embImg G f r (L i)) (embImg G f r (L j))) := by
    intro r hr
    cases hφr : φ r with
    | inl a =>
      dsimp only [f] at hr
      rw [hφr] at hr
      cases hr
    | inr bi =>
      rcases bi with ⟨b₀, i₀⟩
      let ψ : Fin q → Fin m := fun v =>
        match φ v with
        | Sum.inl a => a.val
        | Sum.inr (b, _) => b.val
      refine hpack f r ⟨ψ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro v hv
        obtain ⟨b, hφv⟩ := hslice r hr b₀ i₀ hφr v hv
        dsimp only [ψ]
        rw [hφv]
        exact hBB0 b.property
      · intro u hu v hv huv
        obtain ⟨bu, hφu⟩ := hslice r hr b₀ i₀ hφr u hu
        obtain ⟨bv, hφv⟩ := hslice r hr b₀ i₀ hφr v hv
        dsimp only [ψ] at huv
        rw [hφu, hφv] at huv
        have hb_eq : bu = bv := Subtype.ext huv
        subst hb_eq
        exact φ.injective (hφu.trans hφv.symm)
      · intro u hu v hv hadj
        obtain ⟨bu, hφu⟩ := hslice r hr b₀ i₀ hφr u hu
        obtain ⟨bv, hφv⟩ := hslice r hr b₀ i₀ hφr v hv
        have hadj' : (repGraph H A B k).Adj (φ u) (φ v) := φ.toHom.map_adj hadj
        rw [hφu, hφv] at hadj'
        dsimp only [ψ]
        rw [hφu, hφv]
        exact hadj'.2
      · intro v hv u a hfu hadj
        obtain ⟨bv, hφv⟩ := hslice r hr b₀ i₀ hφr v hv
        have hφu : φ u = Sum.inl a := by
          cases h : φ u with
          | inl a' =>
            dsimp only [f] at hfu
            rw [h] at hfu
            exact congrArg Sum.inl (Option.some.inj hfu)
          | inr _ =>
            dsimp only [f] at hfu
            rw [h] at hfu
            cases hfu
        have hadj' : (repGraph H A B k).Adj (φ v) (φ u) := φ.toHom.map_adj hadj
        rw [hφv, hφu] at hadj'
        dsimp only [ψ]
        rw [hφv]
        exact hadj'
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        obtain ⟨b, hφv⟩ := hslice r hr b₀ i₀ hφr v hv
        dsimp only [ψ]
        rw [hφv]
        exact b.property
  -- Build canonical representatives for the connected components of {v | f v = none}
  let Vnone : Finset (Fin q) := Finset.univ.filter (fun v => f v = none)
  let rep : Fin q → Fin q := fun v =>
    if hv : (compSet G f v).Nonempty then (compSet G f v).min' hv else v
  have hrep_mem : ∀ v : Fin q, f v = none → rep v ∈ compSet G f v := by
    intro v hv
    have hne : (compSet G f v).Nonempty := ⟨v, mem_compSet_self hv⟩
    dsimp only [rep]
    rw [dif_pos hne]
    exact Finset.min'_mem _ hne
  have hrep_eq : ∀ v : Fin q, f v = none → compSet G f (rep v) = compSet G f v :=
    fun v hv => compSet_eq_of_mem (hrep_mem v hv)
  have hrep_none : ∀ v : Fin q, f v = none → f (rep v) = none :=
    fun v hv => f_eq_none_of_mem_compSet (hrep_mem v hv)
  have hmin_eq : ∀ {s t : Finset (Fin q)} (hs : s.Nonempty) (ht : t.Nonempty),
      s = t → s.min' hs = t.min' ht := by
    intro s t hs ht h
    subst h
    rfl
  let R : Finset (Fin q) := Vnone.image rep
  have hR_none : ∀ r ∈ R, f r = none := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
    exact hrep_none v (Finset.mem_filter.mp hv).2
  have hR_disj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → Disjoint (compSet G f r₁) (compSet G f r₂) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rcases Finset.mem_image.mp hr₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨v₂, hv₂, rfl⟩
    have hf1 : f v₁ = none := (Finset.mem_filter.mp hv₁).2
    have hf2 : f v₂ = none := (Finset.mem_filter.mp hv₂).2
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have heq1 : compSet G f u = compSet G f (rep v₁) := compSet_eq_of_mem hu1
    have heq2 : compSet G f u = compSet G f (rep v₂) := compSet_eq_of_mem hu2
    have hcomp_eq : compSet G f v₁ = compSet G f v₂ := by
      rw [← hrep_eq v₁ hf1, ← hrep_eq v₂ hf2, ← heq1, heq2]
    apply hne
    have hne1 : (compSet G f v₁).Nonempty := ⟨v₁, mem_compSet_self hf1⟩
    have hne2 : (compSet G f v₂).Nonempty := ⟨v₂, mem_compSet_self hf2⟩
    dsimp only [rep]
    rw [dif_pos hne1, dif_pos hne2]
    exact hmin_eq hne1 hne2 hcomp_eq
  -- Greedily pick pairwise disjoint good embeddings for all r ∈ R
  have hchoose : ∀ T : Finset (Fin q), T ⊆ R →
      ∃ ch : Fin q → (Fin q → Fin m),
        (∀ r ∈ T, IsGoodEmb G H A B0 f r (ch r)) ∧
        (∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ →
          Disjoint (embImg G f r₁ (ch r₁)) (embImg G f r₂ (ch r₂))) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ _ => ⟨0, hm⟩, by simp, by simp⟩
    | @insert r₀ T' hr₀_not ih =>
      intro hsub
      have hT'_sub : T' ⊆ R := (Finset.subset_insert r₀ T').trans hsub
      have hr₀_R : r₀ ∈ R := hsub (Finset.mem_insert_self r₀ T')
      obtain ⟨ch', hch'_good, hch'_disj⟩ := ih hT'_sub
      obtain ⟨L, hL_good, hL_disj⟩ := hgood_from_φ r₀ (hR_none r₀ hr₀_R)
      let Used : Finset (Fin m) := T'.biUnion (fun r => embImg G f r (ch' r))
      have hUsed_lt : Used.card < q := by
        have hbi_sub : T'.biUnion (fun r => compSet G f r) ⊆ (Finset.univ : Finset (Fin q)).erase r₀ := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨r, hrT', hvr⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
          intro hveq
          rw [hveq] at hvr
          have hne_rr : r₀ ≠ r := fun heq => hr₀_not (heq ▸ hrT')
          have hdis := hR_disj r₀ hr₀_R r (hT'_sub hrT') hne_rr
          exact Finset.disjoint_left.mp hdis (mem_compSet_self (hR_none r₀ hr₀_R)) hvr
        have hsum_comp : ∑ r ∈ T', (compSet G f r).card = (T'.biUnion (fun r => compSet G f r)).card := by
          symm
          refine Finset.card_biUnion ?_
          intro r₁ hr₁ r₂ hr₂ hne
          exact hR_disj r₁ (hT'_sub hr₁) r₂ (hT'_sub hr₂) hne
        have hcard_erase : ((Finset.univ : Finset (Fin q)).erase r₀).card < q := by
          have h1 := Finset.card_erase_add_one (Finset.mem_univ r₀)
          rw [Finset.card_univ, Fintype.card_fin] at h1
          omega
        calc
          Used.card ≤ ∑ r ∈ T', (embImg G f r (ch' r)).card := Finset.card_biUnion_le
          _ ≤ ∑ r ∈ T', (compSet G f r).card := Finset.sum_le_sum (fun r _ => Finset.card_image_le)
          _ = (T'.biUnion (fun r => compSet G f r)).card := hsum_comp
          _ ≤ ((Finset.univ : Finset (Fin q)).erase r₀).card := Finset.card_le_card hbi_sub
          _ < q := hcard_erase
      have hex_j : ∃ j : Fin q, Disjoint (embImg G f r₀ (L j)) Used := by
        by_contra hno
        have hall : ∀ j : Fin q, ∃ x ∈ embImg G f r₀ (L j), x ∈ Used := by
          intro j
          have hnd : ¬ Disjoint (embImg G f r₀ (L j)) Used := fun hd => hno ⟨j, hd⟩
          rw [Finset.not_disjoint_iff] at hnd
          exact hnd
        let pick : Fin q → Fin m := fun j => Classical.choose (hall j)
        have hpick_img : ∀ j : Fin q, pick j ∈ embImg G f r₀ (L j) :=
          fun j => (Classical.choose_spec (hall j)).1
        have hpick_used : ∀ j : Fin q, pick j ∈ Used :=
          fun j => (Classical.choose_spec (hall j)).2
        have hpick_inj : Function.Injective pick := by
          intro j₁ j₂ heq
          by_contra hne
          have hdis := hL_disj j₁ j₂ hne
          exact Finset.disjoint_left.mp hdis (hpick_img j₁) (heq ▸ hpick_img j₂)
        have hle : q ≤ Used.card := by
          have hsub_img : (Finset.univ : Finset (Fin q)).image pick ⊆ Used := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
            exact hpick_used j
          have hc := Finset.card_le_card hsub_img
          rwa [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin] at hc
        omega
      obtain ⟨j₀, hj₀_disj⟩ := hex_j
      let ch : Fin q → (Fin q → Fin m) := fun r => if r = r₀ then L j₀ else ch' r
      refine ⟨ch, ?_, ?_⟩
      · intro r hr
        dsimp only [ch]
        rcases Finset.mem_insert.mp hr with rfl | hrT'
        · rw [if_pos rfl]
          exact hL_good j₀
        · have hr_ne : r ≠ r₀ := fun heq => hr₀_not (heq ▸ hrT')
          rw [if_neg hr_ne]
          exact hch'_good r hrT'
      · intro r₁ hr₁ r₂ hr₂ hne
        dsimp only [ch]
        rcases Finset.mem_insert.mp hr₁ with rfl | hr₁' <;>
          rcases Finset.mem_insert.mp hr₂ with rfl | hr₂'
        · exact (hne rfl).elim
        · have hr₂_ne : r₂ ≠ r₁ := hne.symm
          rw [if_pos rfl, if_neg hr₂_ne]
          exact hj₀_disj.mono_right (Finset.subset_biUnion_of_mem (fun r => embImg G f r (ch' r)) hr₂')
        · have hr₁_ne : r₁ ≠ r₂ := hne
          rw [if_neg hr₁_ne, if_pos rfl]
          exact (hj₀_disj.mono_right (Finset.subset_biUnion_of_mem (fun r => embImg G f r (ch' r)) hr₁')).symm
        · have hr₁_ne : r₁ ≠ r₀ := fun heq => hr₀_not (heq ▸ hr₁')
          have hr₂_ne : r₂ ≠ r₀ := fun heq => hr₀_not (heq ▸ hr₂')
          rw [if_neg hr₁_ne, if_neg hr₂_ne]
          exact hch'_disj r₁ hr₁' r₂ hr₂' hne
  -- Wait: avoid the empty base case issue by using `φ` directly for default value when `m` might be 0
  -- Note `repGraph` already gives `m > 0` whenever `q > 0`, and we pass `hR_sub : R ⊆ R`
  obtain ⟨ch, hch_good, hch_disj⟩ := hchoose R (Finset.Subset.refl R)
  let Φ : Fin q → Fin m := fun v =>
    match f v with
    | some a => a.val
    | none => ch (rep v) v
  have hrep_in_R : ∀ v : Fin q, f v = none → rep v ∈ R :=
    fun v hv => Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
  have hv_in_rep : ∀ v : Fin q, f v = none → v ∈ compSet G f (rep v) := by
    intro v hv
    rw [hrep_eq v hv]
    exact mem_compSet_self hv
  have hΦ_some : ∀ (v : Fin q) (a : A), f v = some a → Φ v = a.val := by
    intro v a hv
    dsimp only [Φ]
    rw [hv]
  have hΦ_none : ∀ (v : Fin q), f v = none → Φ v = ch (rep v) v := by
    intro v hv
    dsimp only [Φ]
    rw [hv]
  have hφ_of_some : ∀ (v : Fin q) (a : A), f v = some a → φ v = Sum.inl a := by
    intro v a hv
    cases h : φ v with
    | inl a' =>
      dsimp only [f] at hv
      rw [h] at hv
      exact congrArg Sum.inl (Option.some.inj hv)
    | inr _ =>
      dsimp only [f] at hv
      rw [h] at hv
      cases hv
  refine hHfree ⟨⟨⟨Φ, ?_⟩, ?_⟩⟩
  · intro u v huv
    cases hfu : f u with
    | some au =>
      cases hfv : f v with
      | some av =>
        rw [hΦ_some u au hfu, hΦ_some v av hfv]
        have hadj : (repGraph H A B k).Adj (φ u) (φ v) := φ.toHom.map_adj huv
        rw [hφ_of_some u au hfu, hφ_of_some v av hfv] at hadj
        exact hadj
      | none =>
        rw [hΦ_some u au hfu, hΦ_none v hfv]
        have hgv := hch_good (rep v) (hrep_in_R v hfv)
        exact (hgv.2.2.2 v (hv_in_rep v hfv) u au hfu huv.symm).symm
    | none =>
      cases hfv : f v with
      | some av =>
        rw [hΦ_none u hfu, hΦ_some v av hfv]
        have hgu := hch_good (rep u) (hrep_in_R u hfu)
        exact hgu.2.2.2 u (hv_in_rep u hfu) v av hfv huv
      | none =>
        have hcomp_eq : compSet G f u = compSet G f v := by
          symm
          exact compSet_eq_of_mem (compSet_adj_mem (mem_compSet_self hfu) huv hfv)
        have hrep_uv : rep u = rep v := by
          have hne1 : (compSet G f u).Nonempty := ⟨u, mem_compSet_self hfu⟩
          have hne2 : (compSet G f v).Nonempty := ⟨v, mem_compSet_self hfv⟩
          dsimp only [rep]
          rw [dif_pos hne1, dif_pos hne2]
          exact hmin_eq hne1 hne2 hcomp_eq
        rw [hΦ_none u hfu, hΦ_none v hfv, ← hrep_uv]
        have hgu := hch_good (rep u) (hrep_in_R u hfu)
        exact hgu.2.2.1 u (hv_in_rep u hfu) v (hrep_uv ▸ hv_in_rep v hfv) huv
  · intro u v heq
    change Φ u = Φ v at heq
    cases hfu : f u with
    | some au =>
      cases hfv : f v with
      | some av =>
        rw [hΦ_some u au hfu, hΦ_some v av hfv] at heq
        have ha : au = av := Subtype.ext heq
        subst ha
        exact φ.injective ((hφ_of_some u au hfu).trans (hφ_of_some v au hfv).symm)
      | none =>
        rw [hΦ_some u au hfu, hΦ_none v hfv] at heq
        have hvB0 : ch (rep v) v ∈ B0 :=
          (hch_good (rep v) (hrep_in_R v hfv)).1 v (hv_in_rep v hfv)
        exact (Finset.disjoint_left.mp hdisjAB0 au.property (heq ▸ hvB0)).elim
    | none =>
      cases hfv : f v with
      | some av =>
        rw [hΦ_none u hfu, hΦ_some v av hfv] at heq
        have huB0 : ch (rep u) u ∈ B0 :=
          (hch_good (rep u) (hrep_in_R u hfu)).1 u (hv_in_rep u hfu)
        exact (Finset.disjoint_left.mp hdisjAB0 av.property (heq.symm ▸ huB0)).elim
      | none =>
        rw [hΦ_none u hfu, hΦ_none v hfv] at heq
        by_cases hrep_uv : rep u = rep v
        · rw [← hrep_uv] at heq
          exact (hch_good (rep u) (hrep_in_R u hfu)).2.1
            u (hv_in_rep u hfu) v (hrep_uv ▸ hv_in_rep v hfv) heq
        · have hdis := hch_disj (rep u) (hrep_in_R u hfu) (rep v) (hrep_in_R v hfv) hrep_uv
          have hu_img : ch (rep u) u ∈ embImg G f (rep u) (ch (rep u)) :=
            Finset.mem_image_of_mem _ (hv_in_rep u hfu)
          have hv_img : ch (rep v) v ∈ embImg G f (rep v) (ch (rep v)) :=
            Finset.mem_image_of_mem _ (hv_in_rep v hfv)
          exact (Finset.disjoint_left.mp hdis hu_img (heq ▸ hv_img)).elim

/- Section 4: Degree-gap decomposition -/

private def Dseq (q M : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => max (Dseq q M j + 1) (4 * M * (q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2 + 1)

private lemma Dseq_strictMono (q M : ℕ) : StrictMono (Dseq q M) := by
  refine strictMono_nat_of_lt_succ (fun j => ?_)
  dsimp only [Dseq]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma Dseq_pos (q M j : ℕ) : 0 < Dseq q M j := by
  cases j with
  | zero =>
    dsimp only [Dseq]
    decide
  | succ j =>
    dsimp only [Dseq]
    omega

private lemma exists_replication_split {q M : ℕ} (hq : 1 ≤ q) (hM : 1 ≤ M)
    {G : SimpleGraph (Fin q)} (hacyc : G.IsAcyclic) :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → ∀ (H : SimpleGraph (Fin m)), G.Free H →
      ∃ (A B : Finset (Fin m)), Disjoint A B ∧
        M * H.edgeFinset.card ≤
          M * (((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).card +
            (H.induce (B : Set (Fin m))).edgeFinset.card) + m ∧
        ∀ k : ℕ, G.Free (repGraph H A B k) := by
  let K : ℕ := 4 * q * M
  have hK_pos : 0 < K := by
    dsimp only [K]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  refine ⟨max 1 (4 * M * (2 * q * Dseq q M K) ^ 2 + 1), fun m hm H hHfree => ?_⟩
  have hm_pos : 0 < m := by omega
  have hdeg_sum : ∑ v : Fin m, H.degree v ≤ 2 * q * m := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hex : H.edgeFinset.card ≤ extremalNumber m G := by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hHfree
    have hup := forest_extremal_upper G hacyc m
    have hmul : 2 * (q * m) = 2 * q * m := by ring
    omega
  let bucket : ℕ → Finset (Fin m) := fun j =>
    Finset.univ.filter (fun v : Fin m =>
      m ≤ Dseq q M (j + 1) * H.degree v ∧ Dseq q M j * H.degree v < m)
  have hbuckets_disj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → Disjoint (bucket j₁) (bucket j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : Dseq q M (j₁ + 1) ≤ Dseq q M j₂ :=
        (Dseq_strictMono q M).monotone (Nat.succ_le_of_lt hlt)
      have hmul := Nat.mul_le_mul_right (H.degree v) hle
      omega
    · have hle : Dseq q M (j₂ + 1) ≤ Dseq q M j₁ :=
        (Dseq_strictMono q M).monotone (Nat.succ_le_of_lt hgt)
      have hmul := Nat.mul_le_mul_right (H.degree v) hle
      omega
  have hsum_buckets : ∑ j ∈ Finset.range K, ∑ v ∈ bucket j, H.degree v ≤ 2 * q * m := by
    rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hbuckets_disj j₁ j₂ hne)]
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hdeg_sum
  have hex_j : ∃ j ∈ Finset.range K, K * (∑ v ∈ bucket j, H.degree v) ≤ 2 * q * m := by
    by_contra hno
    have hall : ∀ j ∈ Finset.range K, 2 * q * m < K * (∑ v ∈ bucket j, H.degree v) := by
      intro j hj
      exact Nat.lt_of_not_ge (fun hle => hno ⟨j, hj, hle⟩)
    have hsum_lt : K * (2 * q * m) < ∑ j ∈ Finset.range K, K * (∑ v ∈ bucket j, H.degree v) := by
      calc
        K * (2 * q * m) = ∑ _ ∈ Finset.range K, (2 * q * m) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ < ∑ j ∈ Finset.range K, K * (∑ v ∈ bucket j, H.degree v) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [← Finset.mul_sum] at hsum_lt
    have hmul_le := Nat.mul_le_mul_left K hsum_buckets
    omega
  rcases hex_j with ⟨j, hj_mem, hj_bound⟩
  have hj_lt : j < K := Finset.mem_range.mp hj_mem
  have hM_band : 2 * M * (∑ v ∈ bucket j, H.degree v) ≤ m := by
    have hK_eq : K * (∑ v ∈ bucket j, H.degree v) = 2 * q * (2 * M * (∑ v ∈ bucket j, H.degree v)) := by
      dsimp only [K]
      ring
    rw [hK_eq] at hj_bound
    exact Nat.le_of_mul_le_mul_left hj_bound (by omega)
  let A : Finset (Fin m) := Finset.univ.filter (fun v => m ≤ Dseq q M j * H.degree v)
  let Mband : Finset (Fin m) := bucket j
  let B0 : Finset (Fin m) := Finset.univ.filter (fun v => Dseq q M (j + 1) * H.degree v < m)
  have hdisjAB0 : Disjoint A B0 := by
    rw [Finset.disjoint_left]
    intro v hvA hvB0
    have h1 : m ≤ Dseq q M j * H.degree v := (Finset.mem_filter.mp hvA).2
    have h2 : Dseq q M (j + 1) * H.degree v < m := (Finset.mem_filter.mp hvB0).2
    have hle : Dseq q M j ≤ Dseq q M (j + 1) := (Dseq_strictMono q M).monotone (Nat.le_succ j)
    have hmul := Nat.mul_le_mul_right (H.degree v) hle
    omega
  have hcover : ∀ v : Fin m, v ∈ A ∨ v ∈ Mband ∨ v ∈ B0 := by
    intro v
    by_cases h1 : m ≤ Dseq q M j * H.degree v
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
    · by_cases h2 : m ≤ Dseq q M (j + 1) * H.degree v
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2, by omega⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩))
  have hA_card : A.card ≤ 2 * q * Dseq q M j := by
    have h1 : A.card * m ≤ Dseq q M j * (∑ v ∈ A, H.degree v) := by
      rw [Finset.mul_sum]
      calc
        A.card * m = ∑ _ ∈ A, m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ A, Dseq q M j * H.degree v :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    have h2 : ∑ v ∈ A, H.degree v ≤ 2 * q * m :=
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hdeg_sum
    have h3 : Dseq q M j * (∑ v ∈ A, H.degree v) ≤ (2 * q * Dseq q M j) * m := by
      have hmul := Nat.mul_le_mul_left (Dseq q M j) h2
      calc
        Dseq q M j * (∑ v ∈ A, H.degree v) ≤ Dseq q M j * (2 * q * m) := hmul
        _ = (2 * q * Dseq q M j) * m := by ring
    exact Nat.le_of_mul_le_mul_right (h1.trans h3) hm_pos
  have hA_sq : 4 * M * A.card ^ 2 ≤ m := by
    have hle1 : Dseq q M j ≤ Dseq q M K := (Dseq_strictMono q M).monotone hj_lt.le
    have hle2 : A.card ≤ 2 * q * Dseq q M K := hA_card.trans (Nat.mul_le_mul_left (2 * q) hle1)
    have hle3 : A.card ^ 2 ≤ (2 * q * Dseq q M K) ^ 2 := Nat.pow_le_pow_left hle2 2
    have hle4 : 4 * M * A.card ^ 2 ≤ 4 * M * (2 * q * Dseq q M K) ^ 2 :=
      Nat.mul_le_mul_left (4 * M) hle3
    omega
  -- For each pair (f, r) : (Fin q → Option A) × Fin q, apply greedy_packing at t = q
  let S_pair : (Fin q → Option A) × Fin q → Finset (Fin m) := fun p =>
    if h : ∃ S : Finset (Fin m), S ⊆ B0 ∧ S.card ≤ q * q ∧
        ∀ ψ, IsGoodEmb G H A B0 p.1 p.2 ψ → ¬ Disjoint (embImg G p.1 p.2 ψ) S then
      Classical.choose h
    else ∅
  have hSpair_sub : ∀ p, S_pair p ⊆ B0 := by
    intro p
    dsimp only [S_pair]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact Finset.empty_subset B0
  have hSpair_card : ∀ p, (S_pair p).card ≤ q ^ 2 := by
    intro p
    dsimp only [S_pair]
    split_ifs with h
    · have hc := (Classical.choose_spec h).2.1
      rwa [sq]
    · simp
  let S : Finset (Fin m) := Finset.univ.biUnion S_pair
  have hS_sub : S ⊆ B0 := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨p, _, hvp⟩
    exact hSpair_sub p hvp
  have hS_card : S.card ≤ (q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2 := by
    have hcard_dom : Fintype.card ((Fin q → Option A) × Fin q) ≤ q * (2 * q * Dseq q M j + 1) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_coe,
        Fintype.card_fin]
      have hbase : A.card + 1 ≤ 2 * q * Dseq q M j + 1 := Nat.add_le_add_right hA_card 1
      have hpow := Nat.pow_le_pow_left hbase q
      calc
        (A.card + 1) ^ q * q = q * (A.card + 1) ^ q := by ring
        _ ≤ q * (2 * q * Dseq q M j + 1) ^ q := Nat.mul_le_mul_left q hpow
    calc
      S.card ≤ ∑ p : (Fin q → Option A) × Fin q, (S_pair p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : (Fin q → Option A) × Fin q, q ^ 2 := Finset.sum_le_sum (fun p _ => hSpair_card p)
      _ = Fintype.card ((Fin q → Option A) × Fin q) * q ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ (q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hcard_dom
  have hS_deg : 4 * M * (∑ v ∈ S, H.degree v) ≤ m := by
    have hD_ge : 4 * M * (q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2 ≤ Dseq q M (j + 1) := by
      dsimp only [Dseq]
      exact Nat.le_trans (Nat.le_succ _) (le_max_right _ _)
    have hsum_le : Dseq q M (j + 1) * (∑ v ∈ S, H.degree v) ≤ S.card * m := by
      rw [Finset.mul_sum]
      calc
        ∑ v ∈ S, Dseq q M (j + 1) * H.degree v ≤ ∑ _ ∈ S, m :=
          Finset.sum_le_sum (fun v hv => Nat.le_of_lt (Finset.mem_filter.mp (hS_sub hv)).2)
        _ = S.card * m := by rw [Finset.sum_const, smul_eq_mul]
    have h1 : (4 * M * (q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2) * (∑ v ∈ S, H.degree v) ≤
        ((q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2) * m :=
      (Nat.mul_le_mul_right _ hD_ge).trans (hsum_le.trans (Nat.mul_le_mul_right m hS_card))
    have hfac_pos : 0 < (q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2 := by
      have hpow_pos : 0 < (2 * q * Dseq q M j + 1) ^ q := Nat.pow_pos (by omega)
      have hq2_pos : 0 < q ^ 2 := Nat.pow_pos (by omega)
      exact Nat.mul_pos (Nat.mul_pos (by omega) hpow_pos) hq2_pos
    have hrearr : (4 * M * (q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2) * (∑ v ∈ S, H.degree v) =
        ((q * (2 * q * Dseq q M j + 1) ^ q) * q ^ 2) * (4 * M * (∑ v ∈ S, H.degree v)) := by ring
    rw [hrearr] at h1
    exact Nat.le_of_mul_le_mul_left h1 hfac_pos
  let B : Finset (Fin m) := B0 \ S
  have hBB0 : B ⊆ B0 := Finset.sdiff_subset
  have hdisjAB : Disjoint A B := hdisjAB0.mono_right hBB0
  -- Edge accounting
  let E_AA : Finset (Sym2 (Fin m)) := (A ×ˢ A).image (fun p => s(p.1, p.2))
  let E_M : Finset (Sym2 (Fin m)) := Mband.biUnion (fun v => H.incidenceFinset v)
  let E_S : Finset (Sym2 (Fin m)) := S.biUnion (fun v => H.incidenceFinset v)
  let eAB : Finset (Fin m × Fin m) := (A ×ˢ B).filter (fun p => H.Adj p.1 p.2)
  let E_AB : Finset (Sym2 (Fin m)) := eAB.image (fun p => s(p.1, p.2))
  let E_B : Finset (Sym2 (Fin m)) :=
    (H.induce (B : Set (Fin m))).edgeFinset.map (Function.Embedding.subtype _).sym2Map
  have hE_cover : H.edgeFinset ⊆ E_AA ∪ (E_M ∪ (E_S ∪ (E_AB ∪ E_B))) := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : H.Adj u v := mem_edgeFinset.mp he
      by_cases huM : u ∈ Mband
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨u, huM, by rw [incidenceFinset_eq_filter]; exact Finset.mem_filter.mpr ⟨he, by simp⟩⟩))
      · by_cases hvM : v ∈ Mband
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨v, hvM, by rw [incidenceFinset_eq_filter]; exact Finset.mem_filter.mpr ⟨he, by simp⟩⟩))
        · by_cases huS : u ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨u, huS, by rw [incidenceFinset_eq_filter]; exact Finset.mem_filter.mpr ⟨he, by simp⟩⟩)))
          · by_cases hvS : v ∈ S
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨v, hvS, by rw [incidenceFinset_eq_filter]; exact Finset.mem_filter.mpr ⟨he, by simp⟩⟩)))
            · have huAB : u ∈ A ∨ u ∈ B := by
                rcases hcover u with huA | huM' | huB0
                · exact Or.inl huA
                · exact (huM huM').elim
                · exact Or.inr (Finset.mem_sdiff.mpr ⟨huB0, huS⟩)
              have hvAB : v ∈ A ∨ v ∈ B := by
                rcases hcover v with hvA | hvM' | hvB0
                · exact Or.inl hvA
                · exact (hvM hvM').elim
                · exact Or.inr (Finset.mem_sdiff.mpr ⟨hvB0, hvS⟩)
              rcases huAB with huA | huB <;> rcases hvAB with hvA | hvB
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(u, v), Finset.mem_product.mpr ⟨huA, hvA⟩, rfl⟩)
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvB⟩, huv⟩, rfl⟩))))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, huB⟩, huv.symm⟩, Sym2.eq_swap⟩))))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_map.mpr
                    ⟨s(⟨u, huB⟩, ⟨v, hvB⟩), by simpa using huv, rfl⟩))))
  have hc_AA : E_AA.card ≤ A.card ^ 2 := by
    calc
      E_AA.card ≤ (A ×ˢ A).card := Finset.card_image_le
      _ = A.card ^ 2 := by rw [Finset.card_product, sq]
  have hc_M : E_M.card ≤ ∑ v ∈ Mband, H.degree v := by
    calc
      E_M.card ≤ ∑ v ∈ Mband, (H.incidenceFinset v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ Mband, H.degree v := by
        refine Finset.sum_congr rfl fun v _ => H.card_incidenceFinset_eq_degree v
  have hc_S : E_S.card ≤ ∑ v ∈ S, H.degree v := by
    calc
      E_S.card ≤ ∑ v ∈ S, (H.incidenceFinset v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ S, H.degree v := by
        refine Finset.sum_congr rfl fun v _ => H.card_incidenceFinset_eq_degree v
  have hc_AB : E_AB.card ≤ eAB.card := Finset.card_image_le
  have hc_B : E_B.card = (H.induce (B : Set (Fin m))).edgeFinset.card := Finset.card_map _
  have hcard_tot : H.edgeFinset.card ≤
      E_AA.card + E_M.card + E_S.card + E_AB.card + E_B.card := by
    have h1 := Finset.card_le_card hE_cover
    have h2 := Finset.card_union_le E_AA (E_M ∪ (E_S ∪ (E_AB ∪ E_B)))
    have h3 := Finset.card_union_le E_M (E_S ∪ (E_AB ∪ E_B))
    have h4 := Finset.card_union_le E_S (E_AB ∪ E_B)
    have h5 := Finset.card_union_le E_AB E_B
    omega
  have hedge_ineq : M * H.edgeFinset.card ≤
      M * (eAB.card + (H.induce (B : Set (Fin m))).edgeFinset.card) + m := by
    have hmul4 : 4 * M * H.edgeFinset.card ≤
        4 * M * (eAB.card + (H.induce (B : Set (Fin m))).edgeFinset.card) + 4 * m := by
      have htot' : H.edgeFinset.card ≤
          A.card ^ 2 + (∑ v ∈ Mband, H.degree v) + (∑ v ∈ S, H.degree v) +
          (eAB.card + (H.induce (B : Set (Fin m))).edgeFinset.card) := by omega
      have hmul := Nat.mul_le_mul_left (4 * M) htot'
      have h4M_band : 4 * M * (∑ v ∈ Mband, H.degree v) ≤ 2 * m := by
        change 2 * M * (∑ v ∈ Mband, H.degree v) ≤ m at hM_band
        have : 4 * M * (∑ v ∈ Mband, H.degree v) = 2 * (2 * M * (∑ v ∈ Mband, H.degree v)) := by ring
        omega
      have hexp : 4 * M * (A.card ^ 2 + (∑ v ∈ Mband, H.degree v) + (∑ v ∈ S, H.degree v) +
          (eAB.card + (H.induce (B : Set (Fin m))).edgeFinset.card)) =
          4 * M * A.card ^ 2 + 4 * M * (∑ v ∈ Mband, H.degree v) + 4 * M * (∑ v ∈ S, H.degree v) +
          4 * M * (eAB.card + (H.induce (B : Set (Fin m))).edgeFinset.card) := by ring
      omega
    have hfac : 4 * (M * H.edgeFinset.card) ≤
        4 * (M * (eAB.card + (H.induce (B : Set (Fin m))).edgeFinset.card) + m) := by
      have hL : 4 * (M * H.edgeFinset.card) = 4 * M * H.edgeFinset.card := by ring
      have hR : 4 * (M * (eAB.card + (H.induce (B : Set (Fin m))).edgeFinset.card) + m) =
          4 * M * (eAB.card + (H.induce (B : Set (Fin m))).edgeFinset.card) + 4 * m := by ring
      omega
    omega
  refine ⟨A, B, hdisjAB, hedge_ineq, fun k => ?_⟩
  refine repGraph_free hm_pos hHfree hdisjAB0 hBB0 ?_ k
  intro f r ⟨ψ, hψ_good, hψ_B⟩
  rcases greedy_packing G H A B0 f r q with hpack | hhit
  · exact hpack
  · exfalso
    have hSp : S_pair (f, r) = Classical.choose hhit := by
      dsimp only [S_pair]
      exact dif_pos hhit
    have hspec := Classical.choose_spec hhit
    have hnot_disj : ¬ Disjoint (embImg G f r ψ) (S_pair (f, r)) := by
      rw [hSp]
      exact hspec.2.2 ψ hψ_good
    rw [Finset.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨x, hx_img, hx_Sp⟩
    have hx_B : x ∈ B := hψ_B hx_img
    have hx_S : x ∈ S := Finset.mem_biUnion.mpr ⟨(f, r), Finset.mem_univ _, hx_Sp⟩
    exact (Finset.mem_sdiff.mp hx_B).2 hx_S

/- Section 5: Padding to Fin N and positive linear limit -/

private lemma card_edges_le_extremalNumber_of_card_le {q N : ℕ} {G : SimpleGraph (Fin q)}
    (hiso : ∀ v, ¬ G.IsIsolated v)
    {W : Type} [Fintype W] (X : SimpleGraph W)
    (hfree : G.Free X) (hcard : Fintype.card W ≤ N) :
    X.edgeFinset.card ≤ extremalNumber N G := by
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let emb : W ↪ Fin N :=
    ⟨fun w => ⟨(eW w).val, lt_of_lt_of_le (eW w).isLt hcard⟩,
      fun w₁ w₂ h => eW.injective (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))⟩
  let Y : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ w₁ w₂ : W, emb w₁ = x ∧ emb w₂ = y ∧ X.Adj w₁ w₂
      symm := ⟨by rintro x y ⟨w₁, w₂, rfl, rfl, h⟩; exact ⟨w₂, w₁, rfl, rfl, h.symm⟩⟩
      loopless := ⟨by rintro x ⟨w₁, w₂, h1, h2, h⟩; exact X.loopless.irrefl w₁ (emb.injective (h1.trans h2.symm) ▸ h)⟩ }
  have hYfree : G.Free Y := by
    rintro ⟨φ⟩
    have hmem : ∀ v : Fin q, ∃ w : W, emb w = φ v := by
      intro v
      obtain ⟨u, hvu⟩ : ∃ u, G.Adj v u := (G.mem_support_iff_not_isIsolated).mpr (hiso v)
      rcases φ.toHom.map_adj hvu with ⟨w₁, _, hw₁, _, _⟩
      exact ⟨w₁, hw₁⟩
    let ψ : Fin q → W := fun v => Classical.choose (hmem v)
    have hψ : ∀ v : Fin q, emb (ψ v) = φ v := fun v => Classical.choose_spec (hmem v)
    refine hfree ⟨⟨⟨ψ, ?_⟩, ?_⟩⟩
    · intro u v huv
      rcases φ.toHom.map_adj huv with ⟨w₁, w₂, h1, h2, hX⟩
      have hu : ψ u = w₁ := emb.injective ((hψ u).trans h1.symm)
      have hv : ψ v = w₂ := emb.injective ((hψ v).trans h2.symm)
      rwa [hu, hv]
    · intro u v heq
      exact φ.injective ((hψ u).symm.trans ((congrArg emb heq).trans (hψ v)))
  have hsub : X.edgeFinset.map emb.sym2Map ⊆ Y.edgeFinset := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
    induction a using Sym2.inductionOn with
    | hf w₁ w₂ =>
      rw [Function.Embedding.sym2Map_apply, Sym2.map_mk, mem_edgeFinset]
      exact ⟨w₁, w₂, rfl, rfl, mem_edgeFinset.mp ha⟩
  have hc : X.edgeFinset.card ≤ Y.edgeFinset.card := by
    simpa only [Finset.card_map] using Finset.card_le_card hsub
  have hex : Y.edgeFinset.card ≤ extremalNumber N G := by
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hYfree
  exact hc.trans hex

private lemma eventually_lower_from_sample {q M m : ℕ} (hM : 4 ≤ M) (hm : 4 ≤ m)
    {G : SimpleGraph (Fin q)} (hdeg2 : ∃ v a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b)
    (hiso : ∀ v, ¬ G.IsIsolated v)
    (H : SimpleGraph (Fin m)) (hH_card : H.edgeFinset.card = extremalNumber m G)
    (A B : Finset (Fin m)) (hdisj : Disjoint A B)
    (hedge : M * H.edgeFinset.card ≤
      M * (((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).card +
        (H.induce (B : Set (Fin m))).edgeFinset.card) + m)
    (hrep : ∀ k : ℕ, G.Free (repGraph H A B k)) :
    ∀ᶠ N : ℕ in atTop,
      ((extremalNumber m G : ℝ) / (m : ℝ) - (1 : ℝ) / (M : ℝ)) * (1 - (m : ℝ) / (N : ℝ)) ≤
        (extremalNumber N G : ℝ) / (N : ℝ) := by
  let E' : ℕ := ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).card +
    (H.induce (B : Set (Fin m))).edgeFinset.card
  change M * H.edgeFinset.card ≤ M * E' + m at hedge
  have hAB_le : A.card + B.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hB_pos : 0 < B.card := by
    by_contra hB0
    have hBeq : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hE'0 : E' = 0 := by
      dsimp only [E']
      subst hBeq
      have h1 : ((A ×ˢ (∅ : Finset (Fin m))).filter (fun p => H.Adj p.1 p.2)).card = 0 := by simp
      have h2 : (H.induce ((∅ : Finset (Fin m)) : Set (Fin m))).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.inductionOn with
        | hf x _ => exact (Finset.notMem_empty x.val x.property).elim
      omega
    have hlow := matching_extremal_lower hdeg2 m
    rw [← hH_card] at hlow
    have hM_mul : M * (m / 2) ≤ M * H.edgeFinset.card := Nat.mul_le_mul_left M hlow
    have h4_mul : 4 * (m / 2) ≤ M * (m / 2) := Nat.mul_le_mul_right (m / 2) hM
    rw [hE'0, mul_zero, zero_add] at hedge
    omega
  have hB_le : B.card ≤ m := by omega
  filter_upwards [eventually_ge_atTop m] with N hNm
  let k : ℕ := (N - A.card) / B.card
  have hcard_rep : Fintype.card (↥A ⊕ (↥B × Fin k)) ≤ N := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin]
    have hdiv : B.card * k ≤ N - A.card := Nat.mul_div_le (N - A.card) B.card
    have hmul_comm : k * B.card = B.card * k := Nat.mul_comm k B.card
    omega
  have hkE'_le : k * E' ≤ extremalNumber N G :=
    (repGraph_card_edges_ge H A B k).trans
      (card_edges_le_extremalNumber_of_card_le hiso (repGraph H A B k) (hrep k) hcard_rep)
  have hkB_ge : N - m ≤ k * B.card := by
    have hmod : B.card * k + (N - A.card) % B.card = N - A.card := Nat.div_add_mod (N - A.card) B.card
    have hrem : (N - A.card) % B.card < B.card := Nat.mod_lt _ hB_pos
    have hmul_comm : B.card * k = k * B.card := Nat.mul_comm B.card k
    omega
  have hnat_ineq : (N - m) * (M * extremalNumber m G - m) ≤ M * m * extremalNumber N G := by
    have h1 : M * extremalNumber m G - m ≤ M * E' := by
      rw [← hH_card]
      omega
    have h2 : (N - m) * (M * extremalNumber m G - m) ≤ (k * B.card) * (M * E') :=
      Nat.mul_le_mul hkB_ge h1
    have h3 : (k * B.card) * (M * E') ≤ (k * m) * (M * E') :=
      Nat.mul_le_mul_right (M * E') (Nat.mul_le_mul_left k hB_le)
    have h4 : (k * m) * (M * E') = M * m * (k * E') := by ring
    have h5 : M * m * (k * E') ≤ M * m * extremalNumber N G :=
      Nat.mul_le_mul_left (M * m) hkE'_le
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMm_pos : (0 : ℝ) < (M : ℝ) * (m : ℝ) := mul_pos hM_pos hm_pos
  have hMmN_pos : (0 : ℝ) < (M : ℝ) * (m : ℝ) * (N : ℝ) := mul_pos hMm_pos hN_pos
  have hm_le_Mex : m ≤ M * extremalNumber m G := by
    have hlow := matching_extremal_lower hdeg2 m
    have hM_mul : M * (m / 2) ≤ M * extremalNumber m G := Nat.mul_le_mul_left M hlow
    have h4_mul : 4 * (m / 2) ≤ M * (m / 2) := Nat.mul_le_mul_right (m / 2) hM
    omega
  have hreal_ineq :
      ((N : ℝ) - (m : ℝ)) * ((M : ℝ) * (extremalNumber m G : ℝ) - (m : ℝ)) ≤
        (M : ℝ) * (m : ℝ) * (extremalNumber N G : ℝ) := by
    have hcast : (((N - m) * (M * extremalNumber m G - m) : ℕ) : ℝ) =
        ((N : ℝ) - (m : ℝ)) * ((M : ℝ) * (extremalNumber m G : ℝ) - (m : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hNm, Nat.cast_sub hm_le_Mex, Nat.cast_mul]
    rw [← hcast]
    exact_mod_cast hnat_ineq
  have hdiv : (((N : ℝ) - (m : ℝ)) * ((M : ℝ) * (extremalNumber m G : ℝ) - (m : ℝ))) /
      ((M : ℝ) * (m : ℝ) * (N : ℝ)) ≤
      ((M : ℝ) * (m : ℝ) * (extremalNumber N G : ℝ)) / ((M : ℝ) * (m : ℝ) * (N : ℝ)) :=
    div_le_div_of_nonneg_right hreal_ineq hMmN_pos.le
  have hL : (((N : ℝ) - (m : ℝ)) * ((M : ℝ) * (extremalNumber m G : ℝ) - (m : ℝ))) /
      ((M : ℝ) * (m : ℝ) * (N : ℝ)) =
      ((extremalNumber m G : ℝ) / (m : ℝ) - (1 : ℝ) / (M : ℝ)) * (1 - (m : ℝ) / (N : ℝ)) := by
    field_simp [hM_pos.ne', hm_pos.ne', hN_pos.ne']
  have hR : ((M : ℝ) * (m : ℝ) * (extremalNumber N G : ℝ)) / ((M : ℝ) * (m : ℝ) * (N : ℝ)) =
      (extremalNumber N G : ℝ) / (N : ℝ) := by
    field_simp [hM_pos.ne', hm_pos.ne', hN_pos.ne']
  rwa [hL, hR] at hdiv

private lemma forest_linear_limit_exists {q : ℕ} (hq : 1 ≤ q) {G : SimpleGraph (Fin q)}
    (hdeg2 : ∃ v a b : Fin q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b)
    (hiso : ∀ v, ¬ G.IsIsolated v) (hacyc : G.IsAcyclic) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  let a : ℕ → ℝ := fun n => (extremalNumber n G : ℝ) / (n : ℝ)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ha_upper : ∀ n : ℕ, a n ≤ (q : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a]
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hnpos]
      exact_mod_cast forest_extremal_upper G hacyc n
  have ha_lower : ∀ n : ℕ, 2 ≤ n → (1 : ℝ) / 4 ≤ a n := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [a]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hnpos]
    have hlow := matching_extremal_lower hdeg2 n
    have h4 : n ≤ 4 * (n / 2) := by omega
    have h4ex : n ≤ 4 * extremalNumber n G := h4.trans (Nat.mul_le_mul_left 4 hlow)
    have hreal : (n : ℝ) ≤ 4 * (extremalNumber n G : ℝ) := by exact_mod_cast h4ex
    linarith
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop a :=
    isBoundedUnder_of ⟨(q : ℝ), ha_upper⟩
  have hcobdd_above : IsCoboundedUnder (· ≤ ·) atTop a :=
    isCoboundedUnder_le_of_le atTop ha_nonneg
  let c : ℝ := Filter.limsup a atTop
  have hc_ge : (1 : ℝ) / 4 ≤ c := by
    refine le_limsup_of_frequently_le ?_ hbdd_above
    refine (eventually_ge_atTop (2 : ℕ)).frequently.mono (fun n hn => ha_lower n hn)
  have hc_pos : 0 < c := by linarith
  have hc_le : c ≤ (q : ℝ) :=
    limsup_le_of_le hcobdd_above (Filter.Eventually.of_forall ha_upper)
  refine ⟨c, hc_pos, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup_ev : ∀ᶠ N : ℕ in atTop, a N < c + ε :=
    eventually_lt_of_limsup_lt (by linarith : c < c + ε) hbdd_above
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((4 : ℝ) / ε)
  let M : ℕ := max 4 M₀
  have hM4 : 4 ≤ M := le_max_left 4 M₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4M_lt : (4 : ℝ) / (M : ℝ) < ε := by
    have hM_gt : (4 : ℝ) / ε < (M : ℝ) := lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_right 4 M₀))
    rw [div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hε).mp hM_gt
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_replication_split hq (by omega : 1 ≤ M) hacyc
  have hfreq : ∃ᶠ m : ℕ in atTop, c - (1 : ℝ) / (M : ℝ) < a m :=
    frequently_lt_of_lt_limsup hcobdd_above (by
      have : (0 : ℝ) < (1 : ℝ) / (M : ℝ) := div_pos one_pos hM_pos
      linarith)
  have hex_m : ∃ m : ℕ, max 4 m₀ ≤ m ∧ c - (1 : ℝ) / (M : ℝ) < a m :=
    (hfreq.and_eventually (eventually_ge_atTop (max 4 m₀))).exists.imp (fun m ⟨h1, h2⟩ => ⟨h2, h1⟩)
  rcases hex_m with ⟨m, hm_ge, hm_gt⟩
  have hm4 : 4 ≤ m := le_trans (le_max_left 4 m₀) hm_ge
  have hm_m0 : m₀ ≤ m := le_trans (le_max_right 4 m₀) hm_ge
  have hedge_G : ∃ u v : Fin q, G.Adj u v := by
    rcases hdeg2 with ⟨v, a₀, _, _, hva, _⟩
    exact ⟨v, a₀, hva⟩
  obtain ⟨H, hHfree, hHcard⟩ := exists_extremal_graph hedge_G m
  obtain ⟨A, B, hdisj, hedge, hrep⟩ := hm₀ m hm_m0 H hHfree
  have hlow_ev := eventually_lower_from_sample hM4 hm4 hdeg2 hiso H hHcard A B hdisj hedge hrep
  have hinv_ev : ∀ᶠ N : ℕ in atTop, ((q : ℝ) * (m : ℝ)) / (N : ℝ) < (1 : ℝ) / (M : ℝ) := by
    have hlim : Tendsto (fun N : ℕ => ((q : ℝ) * (m : ℝ)) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((q : ℝ) * (m : ℝ))
    have hev := (tendsto_order.mp hlim).2 ((1 : ℝ) / (M : ℝ)) (div_pos one_pos hM_pos)
    filter_upwards [hev] with N hN
    rwa [div_eq_mul_inv]
  have hcomb : ∀ᶠ N : ℕ in atTop, dist (a N) c < ε := by
    filter_upwards [hup_ev, hlow_ev, hinv_ev, eventually_ge_atTop m] with N hup hlow hinv hNm
    rw [Real.dist_eq, abs_lt]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1_sub_nonneg : 0 ≤ 1 - (m : ℝ) / (N : ℝ) := by
      have : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hNm)
      linarith
    have hm_le_q : a m ≤ (q : ℝ) := ha_upper m
    have hcoef_le : a m - (1 : ℝ) / (M : ℝ) ≤ (q : ℝ) := by
      have : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := div_nonneg zero_le_one hM_pos.le
      linarith
    have hlow' : a m - (1 : ℝ) / (M : ℝ) - ((q : ℝ) * (m : ℝ)) / (N : ℝ) ≤ a N := by
      have hmul_le : (a m - (1 : ℝ) / (M : ℝ)) * ((m : ℝ) / (N : ℝ)) ≤ ((q : ℝ) * (m : ℝ)) / (N : ℝ) := by
        have hmn : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg m) hN_pos.le
        calc
          (a m - (1 : ℝ) / (M : ℝ)) * ((m : ℝ) / (N : ℝ)) ≤ (q : ℝ) * ((m : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef_le hmn
          _ = ((q : ℝ) * (m : ℝ)) / (N : ℝ) := by ring
      have hcalc : (a m - (1 : ℝ) / (M : ℝ)) * (1 - (m : ℝ) / (N : ℝ)) =
          a m - (1 : ℝ) / (M : ℝ) - (a m - (1 : ℝ) / (M : ℝ)) * ((m : ℝ) / (N : ℝ)) := by ring
      linarith
    have h4M_eq : (4 : ℝ) / (M : ℝ) = 4 * ((1 : ℝ) / (M : ℝ)) := by ring
    constructor <;> linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hcomb
  exact ⟨N₀, hN₀⟩

end OMA.P_Erdos713_erdos_713_parts_i_R2_H2_R1_H1

open OMA.P_Erdos713_erdos_713_parts_i_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R2_H2_R1.H1 := by
  intro q G hq5 _ hdeg2 hiso _ hacyc hnolin
  exact (hnolin (forest_linear_limit_exists (by omega) hdeg2 hiso hacyc)).elim
