import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1 of step LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2
-- Credit: @jeongminl
-- (linear arboricity for maximum degree 3..6).
--
-- Sketch:
--   H1: maximum degree 3 or 4 (Akiyama-Exoo-Harary; proved by peeling from the subcubic case).
--   H2: every 5-regular graph is a union of three linear forests (Enomoto-Peroche, J. Graph
--       Theory 8 (1984)); this is the only part that is not elementary bookkeeping.
-- main:
--   * maximum degree 3, 4: H1.
--   * maximum degree 5: a graph of maximum degree at most 5 embeds into a 5-regular graph
--     (repeat 5 times: take two copies and join the two copies of every vertex of degree < 5);
--     a decomposition of the regular graph restricts to the embedded copy, so H2 applies.
--   * maximum degree 6: peeling. A maximal matching M and Hall's theorem (matching the uncovered
--     vertices of maximum degree into covered neighbours) give a linear forest B meeting every
--     vertex of degree 6, so G minus B has maximum degree at most 5 and needs at most 3 linear
--     forests by the previous case; together with B this gives 4 = (6 + 2) / 2.

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1

open Finset SimpleGraph LinearArboricityConjecture

-- Part 1a: lemmas that need no finiteness.

variable {V : Type}

lemma nb_bot (v : V) : ((⊥ : SimpleGraph V).neighborSet v).ncard = 0 := by
  have h : (⊥ : SimpleGraph V).neighborSet v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w hw => hw
  rw [h, Set.ncard_empty]

lemma nb_sup_le (G H : SimpleGraph V) (v : V) :
    ((G ⊔ H).neighborSet v).ncard ≤ (G.neighborSet v).ncard + (H.neighborSet v).ncard := by
  have h : (G ⊔ H).neighborSet v = G.neighborSet v ∪ H.neighborSet v := by
    ext w
    exact Iff.rfl
  rw [h]
  exact Set.ncard_union_le _ _

lemma nb_add_edge_eq (G : SimpleGraph V) (a b v : V) (ha : v ≠ a) (hb : v ≠ b) :
    ((G ⊔ SimpleGraph.edge a b).neighborSet v).ncard = (G.neighborSet v).ncard := by
  have h : (G ⊔ SimpleGraph.edge a b).neighborSet v = G.neighborSet v := by
    ext w
    constructor
    · intro hw
      have hw' : G.Adj v w ∨ (SimpleGraph.edge a b).Adj v w := hw
      rcases hw' with h | h
      · exact h
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨h, _⟩ | ⟨h, _⟩
        · exact (ha h).elim
        · exact (hb h).elim
    · intro hw
      exact Or.inl hw
  rw [h]

lemma decomp_one (H : SimpleGraph V) (h : IsLinearForest H) :
    HasLinearForestDecomposition H 1 :=
  ⟨fun _ => H, fun _ => ⟨h, le_rfl⟩, fun _ _ =>
    ⟨fun huv => ⟨0, huv, fun j _ => Subsingleton.elim j 0⟩, fun ⟨_, hi, _⟩ => hi⟩⟩

/-- Adding one linear forest `B` to a decomposition of `G \ B`. -/
lemma decomp_succ (G B : SimpleGraph V) {k : ℕ} (hBG : B ≤ G) (hB : IsLinearForest B)
    (h : HasLinearForestDecomposition (G \ B) k) :
    HasLinearForestDecomposition G (k + 1) := by
  obtain ⟨D, hD, hDu⟩ := h
  refine ⟨Fin.cases B D, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hB, hBG⟩
    · exact ⟨(hD j).1, fun _ _ e => ((hD j).2 e).1⟩
  · intro u v
    constructor
    · intro huv
      by_cases hb : B.Adj u v
      · refine ⟨0, hb, ?_⟩
        intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          rfl
        · intro hj
          exact absurd hb ((hD j').2 hj).2
      · obtain ⟨i, hi, huniq⟩ := (hDu u v).mp ⟨huv, hb⟩
        refine ⟨i.succ, hi, ?_⟩
        intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro hj
          exact absurd hj hb
        · intro hj
          exact congrArg Fin.succ (huniq j' hj)
    · rintro ⟨i, hi, -⟩
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi
        exact hBG hi
      · intro hi
        exact ((hD j).2 hi).1

lemma decomp_succ_bot (G : SimpleGraph V) {k : ℕ} (h : HasLinearForestDecomposition G k) :
    HasLinearForestDecomposition G (k + 1) :=
  decomp_succ G ⊥ bot_le isLinearForest_bot (by rwa [sdiff_bot])

lemma decomp_mono (G : SimpleGraph V) {k k' : ℕ} (hk : k ≤ k')
    (h : HasLinearForestDecomposition G k) : HasLinearForestDecomposition G k' := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact decomp_succ_bot G ih

lemma la_le_of_decomp (G : SimpleGraph V) {k : ℕ} (h : HasLinearForestDecomposition G k) :
    linearArboricity G ≤ k := Nat.sInf_le h

-- Part 1b: degrees, Hall, peeling, bookkeeping of decompositions.

variable [Fintype V]

lemma nb_pos_of_adj (G : SimpleGraph V) {v w : V} (h : G.Adj v w) :
    0 < (G.neighborSet v).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, h⟩

lemma nb_le_of_le {G H : SimpleGraph V} (h : G ≤ H) (v : V) :
    (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard :=
  Set.ncard_le_ncard (fun _ hw => h hw) (Set.toFinite _)

lemma nb_sdiff (G H : SimpleGraph V) (h : H ≤ G) (v : V) :
    ((G \ H).neighborSet v).ncard = (G.neighborSet v).ncard - (H.neighborSet v).ncard := by
  have h' : (G \ H).neighborSet v = G.neighborSet v \ H.neighborSet v := by
    ext w
    exact Iff.rfl
  rw [h']
  exact Set.ncard_sdiff (fun _ hw => h hw) (Set.toFinite _)

lemma nb_edge_le_one (a b v : V) : ((SimpleGraph.edge a b).neighborSet v).ncard ≤ 1 := by
  rw [Set.ncard_le_one (Set.toFinite _)]
  intro x hx y hy
  have hx' : (SimpleGraph.edge a b).Adj v x := hx
  have hy' : (SimpleGraph.edge a b).Adj v y := hy
  rw [SimpleGraph.edge_adj] at hx' hy'
  rcases hx'.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases hy'.1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> grind

lemma nb_add_edge_le (G : SimpleGraph V) (a b v : V) :
    ((G ⊔ SimpleGraph.edge a b).neighborSet v).ncard ≤ (G.neighborSet v).ncard + 1 :=
  (nb_sup_le G _ v).trans (Nat.add_le_add_left (nb_edge_le_one a b v) _)

lemma two_le_nb (G : SimpleGraph V) {v x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hne : x ≠ y) :
    2 ≤ (G.neighborSet v).ncard := by
  have h : ({x, y} : Set V) ⊆ G.neighborSet v := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hc := Set.ncard_le_ncard h (Set.toFinite _)
  rwa [Set.ncard_pair hne] at hc

lemma nb_eq (G : SimpleGraph V) {v x y : V}
    (h : (G.neighborSet v).ncard ≤ 1) (hx : G.Adj v x) (hy : G.Adj v y) : x = y := by
  by_contra hne
  have := two_le_nb G hx hy hne
  omega

lemma nb_eq_of_two (G : SimpleGraph V) {v a b c : V}
    (h : (G.neighborSet v).ncard ≤ 2) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra! hne
  have hs : ({c, a, b} : Set V) ⊆ G.neighborSet v := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact hc
    · exact ha
    · exact hb
  have h3 : ({c, a, b} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨c, a, b, hne.1, hne.2, hab, rfl⟩
  have hc' := Set.ncard_le_ncard hs (Set.toFinite _)
  omega

lemma cycle_nb (G : SimpleGraph V) {v : V}
    {p : G.Walk v v} (hc : p.IsCycle) : 2 ≤ (G.neighborSet v).ncard :=
  two_le_nb G (p.adj_snd hc.not_nil) (p.adj_penultimate hc.not_nil).symm
    hc.snd_ne_penultimate

lemma maximum_subgraph (G : SimpleGraph V) (P : SimpleGraph V → Prop)
    (hP : ∃ B ≤ G, P B) :
    ∃ B ≤ G, P B ∧ ∀ C ≤ G, P C → C.edgeSet.ncard ≤ B.edgeSet.ncard := by
  let S : Set ℕ := {m | ∃ B ≤ G, P B ∧ B.edgeSet.ncard = m}
  have hS : S.Nonempty := by
    obtain ⟨B, hB, hBP⟩ := hP
    exact ⟨B.edgeSet.ncard, B, hB, hBP, rfl⟩
  have hbound : BddAbove S := by
    refine ⟨G.edgeSet.ncard, ?_⟩
    rintro m ⟨B, hB, hBP, rfl⟩
    exact Set.ncard_le_ncard (edgeSet_mono hB) (Set.toFinite _)
  obtain ⟨B, hB, hBP, hBc⟩ := Nat.sSup_mem hS hbound
  refine ⟨B, hB, hBP, fun C hC hCP => ?_⟩
  rw [hBc]
  exact le_csSup hbound ⟨C, hC, hCP, rfl⟩

/-- Hall: a set of vertices of maximum degree `k > 0` can be matched injectively to neighbours. -/
lemma hall_neighbors (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (hmax : ∀ v, (G.neighborSet v).ncard ≤ k) (U : Set V)
    (hU : ∀ u ∈ U, (G.neighborSet u).ncard = k) :
    ∃ f : U → V, Function.Injective f ∧ ∀ u : U, G.Adj u.val (f u) := by
  classical
  let t (u : U) : Finset V := (Set.toFinite (G.neighborSet (u : V))).toFinset
  have ht (u : U) (w : V) : w ∈ t u ↔ G.Adj u.val w := by
    simp only [t, Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet]
  have hHall (S : Finset U) : S.card ≤ (S.biUnion t).card := by
    let W := S.biUnion t
    have hs (u : U) (hu : u ∈ S) : t u ⊆ W :=
      fun w hw => Finset.mem_biUnion.mpr ⟨u, hu, hw⟩
    have hs₃ (u : U) : (t u).card = k := by
      have h := Set.ncard_eq_toFinset_card (G.neighborSet (u : V)) (Set.toFinite _)
      rw [hU u.val u.property] at h
      exact h.symm
    have hsum :
        (∑ u ∈ S, (t u).card) = ∑ w ∈ W, (S.filter (fun u => w ∈ t u)).card := by
      calc
        _ = ∑ u ∈ S, ∑ w ∈ W, if w ∈ t u then 1 else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have he : W.filter (fun w => w ∈ t u) = t u := by
            ext w
            exact ⟨fun h => (Finset.mem_filter.mp h).2,
              fun h => Finset.mem_filter.mpr ⟨hs u hu h, h⟩⟩
          rw [← Finset.card_filter, he]
        _ = _ := by rw [Finset.sum_comm]; simp only [Finset.card_filter]
    have hdeg (w : V) : (S.filter (fun u => w ∈ t u)).card ≤ k := by
      have himage : (S.filter (fun u => w ∈ t u)).image Subtype.val ⊆
          (Set.toFinite (G.neighborSet w)).toFinset := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        rw [Set.Finite.mem_toFinset]
        exact ((ht u w).mp (Finset.mem_filter.mp hu).2).symm
      have hh := Finset.card_le_card himage
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        ← Set.ncard_eq_toFinset_card (G.neighborSet w) (Set.toFinite _)] at hh
      exact hh.trans (hmax w)
    have hupper : (∑ w ∈ W, (S.filter (fun u => w ∈ t u)).card) ≤ W.card * k := by
      simpa only [Finset.sum_const, smul_eq_mul] using
        (Finset.sum_le_sum fun w (_ : w ∈ W) => hdeg w)
    simp only [hs₃, Finset.sum_const, smul_eq_mul] at hsum
    rw [← hsum] at hupper
    exact Nat.le_of_mul_le_mul_right hupper hk
  obtain ⟨f, hf, htf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨f, hf, fun u => (ht u (f u)).mp (htf u)⟩

/-- Peeling: a linear forest meeting every vertex of maximum degree. -/
lemma peel (G : SimpleGraph V) (d : ℕ) (hG : ∀ v, (G.neighborSet v).ncard ≤ d + 1) :
    ∃ B ≤ G, IsLinearForest B ∧ ∀ v, ((G \ B).neighborSet v).ncard ≤ d := by
  classical
  obtain ⟨M, hMG, hM, hMmax⟩ := maximum_subgraph G (fun M => ∀ v, (M.neighborSet v).ncard ≤ 1)
    ⟨⊥, bot_le, fun v => by rw [nb_bot]; exact Nat.zero_le 1⟩
  let U : Set V := {v | (M.neighborSet v).ncard = 0 ∧ (G.neighborSet v).ncard = d + 1}
  have independent {a b : V} (ha : (M.neighborSet a).ncard = 0)
      (hb : (M.neighborSet b).ncard = 0) : ¬ G.Adj a b := by
    intro hab
    have hM'le : M ⊔ SimpleGraph.edge a b ≤ G :=
      sup_le hMG ((edge_le_iff (G := G)).mpr (Or.inr hab))
    have hdeg (v : V) : ((M ⊔ SimpleGraph.edge a b).neighborSet v).ncard ≤ 1 := by
      by_cases hva : v = a
      · subst v
        exact (nb_add_edge_le M a b a).trans (by omega)
      by_cases hvb : v = b
      · subst v
        exact (nb_add_edge_le M a b b).trans (by omega)
      exact (nb_add_edge_eq M a b v hva hvb).le.trans (hM v)
    have hnot : ¬ M.Adj a b := by
      intro h
      exact (nb_pos_of_adj M h).ne' ha
    have hincr := Set.ncard_lt_ncard
      (edgeSet_strict_mono (lt_sup_edge M (s := a) (t := b) hab.ne hnot)) (Set.toFinite _)
    exact (hMmax _ hM'le hdeg).not_gt hincr
  obtain ⟨f, hf, hfa⟩ := hall_neighbors G (d + 1) (Nat.succ_pos d) hG U (fun u hu => hu.2)
  have hout (u : U) : (M.neighborSet (f u)).ncard ≠ 0 :=
    fun h => independent u.property.1 h (hfa u)
  let Rel (x y : V) : Prop := ∃ hx : x ∈ U, f ⟨x, hx⟩ = y
  let F := SimpleGraph.fromRel Rel
  have hFG : F ≤ G := by
    intro x y hxy
    rw [SimpleGraph.fromRel_adj] at hxy
    rcases hxy.2 with ⟨hx, he⟩ | ⟨hy, he⟩
    · exact he ▸ hfa ⟨x, hx⟩
    · exact (he ▸ hfa ⟨y, hy⟩).symm
  have hFU {x y : V} (hxy : F.Adj x y) :
      (M.neighborSet x).ncard = 0 ∨ (M.neighborSet y).ncard = 0 := by
    rw [SimpleGraph.fromRel_adj] at hxy
    rcases hxy.2 with ⟨hx, _⟩ | ⟨hy, _⟩
    · exact Or.inl hx.1
    · exact Or.inr hy.1
  have hFD (x : V) : (F.neighborSet x).ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro y hy z hz
    have hy' : F.Adj x y := hy
    have hz' : F.Adj x z := hz
    rw [SimpleGraph.fromRel_adj] at hy' hz'
    rcases hy'.2 with ⟨hx, hxy⟩ | ⟨hy, hyx⟩ <;>
      rcases hz'.2 with ⟨hx', hxz⟩ | ⟨hz, hzx⟩
    · exact hxy.symm.trans hxz
    · exact (hout ⟨z, hz⟩ (hzx.symm ▸ hx.1)).elim
    · exact (hout ⟨y, hy⟩ (hyx.symm ▸ hx'.1)).elim
    · exact congrArg Subtype.val (hf (hyx.trans hzx.symm))
  have hBG : M ⊔ F ≤ G := sup_le hMG hFG
  have hB₂ (x : V) : ((M ⊔ F).neighborSet x).ncard ≤ 2 := by
    have hh := nb_sup_le M F x
    have hm := hM x
    have hf := hFD x
    omega
  have hB₁ (x : V) (hx : (G.neighborSet x).ncard = d + 1) :
      1 ≤ ((M ⊔ F).neighborSet x).ncard := by
    by_cases hxM : (M.neighborSet x).ncard = 0
    · have hxU : x ∈ U := ⟨hxM, hx⟩
      have hadj : F.Adj x (f ⟨x, hxU⟩) :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(hfa ⟨x, hxU⟩).ne, Or.inl ⟨hxU, rfl⟩⟩
      exact (nb_pos_of_adj F hadj).trans_le (nb_le_of_le le_sup_right x)
    · exact (Nat.pos_of_ne_zero hxM).trans_le (nb_le_of_le le_sup_left x)
  have hacyc : (M ⊔ F).IsAcyclic := by
    intro v p hp
    have hu (x : V) (hx : x ∈ p.support) : (M.neighborSet x).ncard ≠ 0 := by
      intro hx0
      have hcyc : (p.rotate x hx).IsCycle := (Walk.isCycle_rotate hx).mpr hp
      have hx2 := cycle_nb (M ⊔ F) hcyc
      have hh := nb_sup_le M F x
      have hF := hFD x
      omega
    have hM_adj {a b : V} (ha : (M.neighborSet a).ncard ≠ 0)
        (hb : (M.neighborSet b).ncard ≠ 0) (hab : (M ⊔ F).Adj a b) : M.Adj a b := by
      rcases hab with hM | hF
      · exact hM
      · rcases hFU hF with h | h
        · exact (ha h).elim
        · exact (hb h).elim
    have hv := hu v p.start_mem_support
    have hsnd := hu p.snd (p.getVert_mem_support 1)
    have hpen := hu p.penultimate (p.getVert_mem_support (p.length - 1))
    have he := nb_eq M (hM v)
      (hM_adj hv hsnd (p.adj_snd hp.not_nil))
      (hM_adj hv hpen (p.adj_penultimate hp.not_nil).symm)
    exact hp.snd_ne_penultimate he
  refine ⟨M ⊔ F, hBG, ⟨hacyc, hB₂⟩, fun x => ?_⟩
  rw [nb_sdiff G (M ⊔ F) hBG]
  have h1 := hG x
  by_cases hx : (G.neighborSet x).ncard = d + 1
  · have := hB₁ x hx
    omega
  · omega

/-- Repeated peeling: maximum degree at most `d` gives `d` linear forests. -/
lemma decomp_of_degree_le (d : ℕ) : ∀ (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ d) → HasLinearForestDecomposition G d := by
  induction d with
  | zero =>
    intro G hG
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun u v =>
      iff_of_false (fun h => ?_) fun ⟨i, _⟩ => i.elim0⟩
    have h1 := nb_pos_of_adj G h
    have h2 := hG u
    omega
  | succ d ih =>
    intro G hG
    obtain ⟨B, hBG, hB, hr⟩ := peel G d hG
    exact decomp_succ G B hBG hB (ih (G \ B) hr)

lemma exists_decomp (G : SimpleGraph V) : ∃ k, HasLinearForestDecomposition G k :=
  ⟨Nat.card V, decomp_of_degree_le _ G fun _ => Set.ncard_le_card _⟩

lemma decomp_of_la_le (G : SimpleGraph V) {k : ℕ} (h : linearArboricity G ≤ k) :
    HasLinearForestDecomposition G k :=
  decomp_mono G h (Nat.sInf_mem (exists_decomp G))

lemma nbr_ncard_le (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (H.neighborSet v).ncard ≤ H.maxDegree := by
  rw [Set.ncard_eq_toFinset_card']
  exact H.degree_le_maxDegree v

lemma maxDegree_le_of_ncard (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ)
    (h : ∀ v, (H.neighborSet v).ncard ≤ k) : H.maxDegree ≤ k := by
  apply H.maxDegree_le_of_forall_degree_le
  intro v
  have h' := h v
  rw [Set.ncard_eq_toFinset_card'] at h'
  exact h'


-- Part 1c: restriction of decompositions along embeddings, and embedding into a 5-regular graph.

/-- A decomposition of a graph restricts along an injective map that preserves adjacency. -/
lemma decomp_of_embedding {U W : Type} [Finite W] (G : SimpleGraph U) (G' : SimpleGraph W)
    (f : U → W) (hf : Function.Injective f) (hadj : ∀ u v, G.Adj u v → G'.Adj (f u) (f v))
    {k : ℕ} (h : HasLinearForestDecomposition G' k) : HasLinearForestDecomposition G k := by
  obtain ⟨D, hD, hDu⟩ := h
  refine ⟨fun i => (D i).comap f ⊓ G, fun i => ⟨⟨?_, ?_⟩, inf_le_right⟩, ?_⟩
  · have h1 : ((D i).comap f).IsAcyclic := (hD i).1.1.of_comap ⟨f, hf⟩
    exact h1.anti inf_le_left
  · intro v
    have hmaps : ∀ w ∈ ((D i).comap f ⊓ G).neighborSet v, f w ∈ (D i).neighborSet (f v) :=
      fun w hw => hw.1
    exact (Set.ncard_le_ncard_of_injOn f hmaps hf.injOn (Set.toFinite _)).trans
      ((hD i).1.2 (f v))
  · intro u v
    constructor
    · intro huv
      obtain ⟨i, hi, huniq⟩ := (hDu (f u) (f v)).mp (hadj u v huv)
      exact ⟨i, ⟨hi, huv⟩, fun j hj => huniq j hj.1⟩
    · rintro ⟨i, hi, -⟩
      exact hi.2

/-- Degrees in the doubled graph: two copies of `G`, with the two copies of every vertex of
degree less than 5 joined by an edge. -/
lemma nb_double {U : Type} [Fintype U] (G : SimpleGraph U) (G₂ : SimpleGraph (U × Bool))
    (hG₂ : ∀ p q, G₂.Adj p q ↔ (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ (G.neighborSet p.1).ncard < 5))
    (v : U) (b : Bool) :
    (G₂.neighborSet (v, b)).ncard =
      (G.neighborSet v).ncard + if (G.neighborSet v).ncard < 5 then 1 else 0 := by
  have himg : G₂.neighborSet (v, b) = (fun w => (w, b)) '' G.neighborSet v ∪
      {q | q = (v, !b) ∧ (G.neighborSet v).ncard < 5} := by
    ext ⟨w, c⟩
    constructor
    · intro hw
      rcases (hG₂ (v, b) (w, c)).mp hw with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · left
        refine ⟨w, h2, ?_⟩
        have h1' : b = c := h1
        rw [h1']
      · right
        have h1' : v = w := h1
        have h2' : b ≠ c := h2
        refine ⟨?_, h3⟩
        rw [h1']
        cases b <;> cases c <;> simp_all
    · rintro (⟨w', hw', he⟩ | ⟨he, hlt⟩)
      · have he' := Prod.mk.inj he
        rw [← he'.1, ← he'.2]
        exact (hG₂ (v, b) (w', b)).mpr (Or.inl ⟨rfl, hw'⟩)
      · rw [he]
        refine (hG₂ (v, b) (v, !b)).mpr (Or.inr ⟨rfl, ?_, hlt⟩)
        cases b <;> simp
  have hdisj : Disjoint ((fun w => (w, b)) '' G.neighborSet v)
      {q : U × Bool | q = (v, !b) ∧ (G.neighborSet v).ncard < 5} := by
    rw [Set.disjoint_left]
    rintro q ⟨w, _, rfl⟩ ⟨he, _⟩
    have := (Prod.mk.inj he).2
    cases b <;> simp at this
  rw [himg, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (fun a a' h => (Prod.mk.inj h).1)]
  congr 1
  by_cases hlt : (G.neighborSet v).ncard < 5
  · have hs : {q : U × Bool | q = (v, !b) ∧ (G.neighborSet v).ncard < 5} = {(v, !b)} := by
      ext q
      exact ⟨fun h => h.1, fun h => ⟨h, hlt⟩⟩
    rw [hs, Set.ncard_singleton, if_pos hlt]
  · have hs : {q : U × Bool | q = (v, !b) ∧ (G.neighborSet v).ncard < 5} = ∅ := by
      ext q
      exact ⟨fun h => hlt h.2, fun h => h.elim⟩
    rw [hs, Set.ncard_empty, if_neg hlt]

/-- Every finite graph of maximum degree at most 5 embeds into a finite 5-regular graph. -/
lemma regular_super (n : ℕ) : ∀ {U : Type} [Fintype U] (G : SimpleGraph U),
    (∀ v, (G.neighborSet v).ncard ≤ 5) → (∀ v, 5 ≤ (G.neighborSet v).ncard + n) →
    ∃ (W : Type) (_ : Fintype W) (G' : SimpleGraph W) (f : U → W), Function.Injective f ∧
      (∀ u v, G.Adj u v → G'.Adj (f u) (f v)) ∧ ∀ x, (G'.neighborSet x).ncard = 5 := by
  induction n with
  | zero =>
    intro U _ G hle hge
    exact ⟨U, inferInstance, G, id, fun _ _ h => h, fun _ _ h => h,
      fun x => le_antisymm (hle x) (by have := hge x; omega)⟩
  | succ n ih =>
    intro U _ G hle hge
    let G₂ : SimpleGraph (U × Bool) :=
      { Adj := fun p q => (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨
          (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ (G.neighborSet p.1).ncard < 5)
        symm := ⟨fun p q h => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h1.symm, h2.symm, h1 ▸ h3⟩⟩
        loopless := ⟨fun p h => by
          rcases h with ⟨_, h2⟩ | ⟨_, h2, _⟩
          · exact G.irrefl h2
          · exact h2 rfl⟩ }
    have hG₂ : ∀ p q, G₂.Adj p q ↔ (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨
        (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ (G.neighborSet p.1).ncard < 5) := fun _ _ => Iff.rfl
    have hle₂ : ∀ x, (G₂.neighborSet x).ncard ≤ 5 := by
      rintro ⟨v, b⟩
      rw [nb_double G G₂ hG₂ v b]
      have := hle v
      split_ifs <;> omega
    have hge₂ : ∀ x, 5 ≤ (G₂.neighborSet x).ncard + n := by
      rintro ⟨v, b⟩
      rw [nb_double G G₂ hG₂ v b]
      have := hge v
      split_ifs <;> omega
    obtain ⟨W, hW, G', f, hf, hadj, hreg⟩ := ih G₂ hle₂ hge₂
    refine ⟨W, hW, G', fun v => f (v, false), fun a a' h => (Prod.mk.inj (hf h)).1, ?_, hreg⟩
    intro u v huv
    exact hadj (u, false) (v, false) ((hG₂ _ _).mpr (Or.inl ⟨rfl, huv⟩))

/-- From the 5-regular case: maximum degree at most 5 gives three linear forests. -/
lemma deg5_three
    (h2 : ∀ {W : Type} [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
      (∀ v, G'.degree v = 5) → linearArboricity G' ≤ 3)
    {U : Type} [Fintype U] (G : SimpleGraph U)
    (hG : ∀ v, (G.neighborSet v).ncard ≤ 5) : HasLinearForestDecomposition G 3 := by
  classical
  obtain ⟨W, hW, G', f, hf, hadj, hreg⟩ := regular_super 5 G hG (fun v => by omega)
  have hdeg : ∀ x, G'.degree x = 5 := by
    intro x
    have h := hreg x
    rw [Set.ncard_eq_toFinset_card'] at h
    exact h
  exact decomp_of_embedding G G' f hf hadj (decomp_of_la_le G' (h2 G' hdeg))

/-- Maximum degree 3 or 4 (Akiyama, Exoo and Harary). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → G.maxDegree ≤ 4 → linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- Every 5-regular graph is a union of three linear forests (Enomoto and Peroche). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 5) → linearArboricity G ≤ 3

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H2 := by
  intro h1 h2 V _ G _ h3 h6
  rcases (by omega : G.maxDegree ≤ 4 ∨ G.maxDegree = 5 ∨ G.maxDegree = 6) with h | h | h
  · exact h1 G h3 h
  · have hd := deg5_three h2 G (fun v => (nbr_ncard_le G v).trans h.le)
    calc linearArboricity G ≤ 3 := Nat.sInf_le hd
      _ ≤ (G.maxDegree + 2) / 2 := by omega
  · have hdeg : ∀ v, (G.neighborSet v).ncard ≤ 5 + 1 :=
      fun v => (nbr_ncard_le G v).trans h.le
    obtain ⟨B, hBG, hB, hr⟩ := peel G 5 hdeg
    have hd := decomp_succ G B hBG hB (deg5_three h2 (G \ B) hr)
    calc linearArboricity G ≤ 4 := Nat.sInf_le hd
      _ ≤ (G.maxDegree + 2) / 2 := by omega

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1
