import OMAStatements.S_mo_268478

namespace OMA
namespace S_mo_268478_Proof

open OMA.S_mo_268478
open SimpleGraph

section BasicBounds

lemma one_le_cliqueNum {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    1 ≤ G.cliqueNum := by
  let s : Finset (Fin n) := {⟨0, hn⟩}
  have hs : G.IsClique (s : Set (Fin n)) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab
  have hle := hs.card_le_cliqueNum
  simpa [s] using hle

lemma qa_lt_n {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    qa G ≤ n - 1 := by
  have hcl : 1 ≤ G.cliqueNum := one_le_cliqueNum G hn
  have hT : IsMaxCliqueTransversal G Finset.univ := by
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.1 (by rw [hs.card_eq]; omega)
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, Finset.mem_univ v, hv⟩
  let A : Finset (Fin n) := {⟨0, hn⟩}
  have hA_sub : A ⊆ Finset.univ := Finset.subset_univ A
  have hA_ind : G.IsIndepSet (A : Set (Fin n)) := by
    rw [isIndepSet_iff]
    intro a ha b hb hab
    simp only [A, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab
  have hmem : Finset.univ.card - A.card ∈ { m : ℕ | ∃ (T A : Finset (Fin n)),
      IsMaxCliqueTransversal G T ∧ A ⊆ T ∧ G.IsIndepSet (A : Set (Fin n)) ∧
      m = T.card - A.card } := ⟨Finset.univ, A, hT, hA_sub, hA_ind, rfl⟩
  have hle : qa G ≤ Finset.univ.card - A.card := Nat.sInf_le hmem
  simpa [A] using hle

lemma q_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    0 ≤ q G ∧ q G < 1 := by
  unfold q
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    rw [div_lt_one hn']
    have hlt : qa G < n := by
      have := qa_lt_n G hn
      omega
    exact_mod_cast hlt

lemma cliqueNum_top (k : ℕ) : (⊤ : SimpleGraph (Fin k)).cliqueNum = k := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin k)).exists_isNClique_cliqueNum
    calc (⊤ : SimpleGraph (Fin k)).cliqueNum
        = s.card := hs.card_eq.symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ s
      _ = k := by simp
  · have hcl : (⊤ : SimpleGraph (Fin k)).IsClique (Set.univ : Set (Fin k)) := by
      intro a _ b _ hab
      exact hab
    have hle := (show (⊤ : SimpleGraph (Fin k)).IsClique ((Finset.univ : Finset (Fin k)) : Set (Fin k))
      by simp only [Finset.coe_univ]; exact hcl).card_le_cliqueNum
    simpa using hle

lemma qSet_nonempty {k : ℕ} (hk : 1 ≤ k) :
    ({ r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ G.cliqueNum = k ∧ r = q G }).Nonempty :=
  ⟨q (⊤ : SimpleGraph (Fin k)), k, ⊤, by omega, cliqueNum_top k, rfl⟩

lemma qSet_bddAbove (k : ℕ) :
    BddAbove { r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ G.cliqueNum = k ∧ r = q G } := by
  refine ⟨1, ?_⟩
  rintro r ⟨n, G, hn, _, rfl⟩
  exact le_of_lt (q_bounds G hn).2

lemma qSup_bounds {k : ℕ} (hk : 1 ≤ k) : 0 ≤ qSup k ∧ qSup k ≤ 1 := by
  unfold qSup
  constructor
  · apply Real.sSup_nonneg
    rintro r ⟨n, G, hn, _, rfl⟩
    exact (q_bounds G hn).1
  · apply csSup_le (qSet_nonempty hk)
    rintro r ⟨n, G, hn, _, rfl⟩
    exact le_of_lt (q_bounds G hn).2

lemma q_eq_zero_of_cliqueNum_one {n : ℕ} (G : SimpleGraph (Fin n)) (_hn : 0 < n)
    (hcl : G.cliqueNum = 1) : q G = 0 := by
  have hno_adj : ∀ u v : Fin n, ¬ G.Adj u v := by
    intro u v huv
    let s : Finset (Fin n) := {u, v}
    have hs_cl : G.IsClique (s : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, s] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact huv.symm
      · exact absurd rfl hab
    have hcard : s.card = 2 := Finset.card_pair huv.ne
    have hle := hs_cl.card_le_cliqueNum
    omega
  have hT : IsMaxCliqueTransversal G Finset.univ := by
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.1 (by rw [hs.card_eq, hcl]; omega)
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, Finset.mem_univ v, hv⟩
  have hA_ind : G.IsIndepSet ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    rw [isIndepSet_iff]
    intro a _ b _ _
    exact hno_adj a b
  have hmem : 0 ∈ { m : ℕ | ∃ (T A : Finset (Fin n)),
      IsMaxCliqueTransversal G T ∧ A ⊆ T ∧ G.IsIndepSet (A : Set (Fin n)) ∧
      m = T.card - A.card } :=
    ⟨Finset.univ, Finset.univ, hT, Finset.Subset.refl _, hA_ind, by simp⟩
  have hqa : qa G = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)
  simp [q, hqa]

lemma qSup_one_eq_zero : qSup 1 = 0 := by
  apply le_antisymm
  · unfold qSup
    apply csSup_le (qSet_nonempty le_rfl)
    rintro r ⟨n, G, hn, hcl, rfl⟩
    rw [q_eq_zero_of_cliqueNum_one G hn hcl]
  · exact (qSup_bounds le_rfl).1

end BasicBounds

section ProbabilisticDeletion

/-- Ordered pairs `p.1 < p.2` in `Fin N`, indexing all unordered edges of `K_N`. -/
def edgePairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2

/-- Edge pairs inside a subset `s ⊆ Fin N`. -/
def subEdgePairs {N : ℕ} (s : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (s ×ˢ s).filter fun p => p.1 < p.2

lemma subEdgePairs_subset {N : ℕ} (s : Finset (Fin N)) :
    subEdgePairs s ⊆ edgePairs N := by
  intro p hp
  simp only [subEdgePairs, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.2

lemma card_subEdgePairs {N : ℕ} (s : Finset (Fin N)) :
    (subEdgePairs s).card = s.card.choose 2 := by
  have heq : (subEdgePairs s).card = (s.powersetCard 2).card := by
    apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin N)))
    · intro p hp
      simp only [subEdgePairs, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hp.2)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp.1.1
      · exact hp.1.2
    · intro p₁ hp₁ p₂ hp₂ heq_set
      simp only [subEdgePairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
        rw [← heq_set]; simp
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
        rw [← heq_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exfalso; exact ne_of_lt hp₁.2 (h1a.trans h2a.symm)
      · exact Prod.ext h1a h2b
      · exfalso
        have hlt1 := hp₁.2
        have hlt2 := hp₂.2
        rw [h1b, h2a] at hlt1
        exact lt_asymm hlt1 hlt2
      · exfalso; exact ne_of_lt hp₁.2 (h1b.trans h2b.symm)
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 ht.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [subEdgePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ht.1 (by simp), ht.1 (by simp)⟩, hlt⟩
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [subEdgePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ht.1 (by simp), ht.1 (by simp)⟩, hgt⟩
  rw [heq, Finset.card_powersetCard]

/-- Colorings of `edgePairs N` with `m` colors (`0` = edge present). -/
abbrev Coloring (N m : ℕ) := {e : Fin N × Fin N // e ∈ edgePairs N} → Fin m

/-- Graph associated to a coloring `c : Coloring N m` (assuming `0 < m`). -/
def graphOf {N m : ℕ} (hm : 0 < m) (c : Coloring N m) : SimpleGraph (Fin N) where
  Adj u v :=
    (∃ h : u < v, c ⟨(u, v), by simp [edgePairs, h]⟩ = ⟨0, hm⟩) ∨
    (∃ h : v < u, c ⟨(v, u), by simp [edgePairs, h]⟩ = ⟨0, hm⟩)
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl u h1⟩

lemma graphOf_adj_of_lt {N m : ℕ} (hm : 0 < m) (c : Coloring N m) {u v : Fin N} (h : u < v) :
    (graphOf hm c).Adj u v ↔ c ⟨(u, v), by simp [edgePairs, h]⟩ = ⟨0, hm⟩ := by
  constructor
  · rintro (⟨_, hc⟩ | ⟨hgt, _⟩)
    · exact hc
    · exact absurd hgt (not_lt.2 (le_of_lt h))
  · intro hc
    exact Or.inl ⟨h, hc⟩

lemma card_filter_all_zero {N m : ℕ} (hm : 0 < m) (S : Finset (Fin N × Fin N))
    (hS : S ⊆ edgePairs N) :
    ((Finset.univ : Finset (Coloring N m)).filter
      (fun c => ∀ e (he : e ∈ S), c ⟨e, hS he⟩ = ⟨0, hm⟩)).card =
      m ^ ((edgePairs N).card - S.card) := by
  classical
  let E := {e : Fin N × Fin N // e ∈ edgePairs N}
  let Rest := {e : E // e.1 ∉ S}
  have hcard_rest : Fintype.card Rest = (edgePairs N).card - S.card := by
    have h1 : Fintype.card Rest = ((edgePairs N) \ S).card := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨⟨e, he⟩, hnot⟩ => ⟨e, Finset.mem_sdiff.2 ⟨he, hnot⟩⟩
          invFun := fun ⟨e, he⟩ => ⟨⟨e, (Finset.mem_sdiff.1 he).1⟩, (Finset.mem_sdiff.1 he).2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, Finset.card_sdiff, Finset.inter_eq_left.2 hS]
  have hbij : ((Finset.univ : Finset (Coloring N m)).filter
      (fun c => ∀ e (he : e ∈ S), c ⟨e, hS he⟩ = ⟨0, hm⟩)).card =
      Fintype.card (Rest → Fin m) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨c, _⟩ r => c r.1
        invFun := fun f =>
          ⟨fun e => if h : e.1 ∈ S then ⟨0, hm⟩ else f ⟨e, h⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      simp [he]
    · rintro ⟨c, hc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      apply Subtype.ext
      funext e
      by_cases h : e.1 ∈ S
      · simp [h, hc e.1 h]
      · simp [h]
    · intro f
      funext r
      simp [r.2]
  rw [hbij, Fintype.card_fun, Fintype.card_fin, hcard_rest]

lemma card_filter_all_nonzero {N m : ℕ} (hm : 0 < m) (S : Finset (Fin N × Fin N))
    (hS : S ⊆ edgePairs N) :
    ((Finset.univ : Finset (Coloring N m)).filter
      (fun c => ∀ e (he : e ∈ S), c ⟨e, hS he⟩ ≠ ⟨0, hm⟩)).card =
      (m - 1) ^ S.card * m ^ ((edgePairs N).card - S.card) := by
  classical
  let E := {e : Fin N × Fin N // e ∈ edgePairs N}
  let InS := {e : E // e.1 ∈ S}
  let Rest := {e : E // e.1 ∉ S}
  let NonZero := {x : Fin m // x ≠ ⟨0, hm⟩}
  have hcard_nz : Fintype.card NonZero = m - 1 := by
    have h1 : Fintype.card NonZero = ((Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩).card := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.1 hx).1⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcard_in : Fintype.card InS = S.card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨⟨e, _⟩, he⟩ => ⟨e, he⟩
        invFun := fun ⟨e, he⟩ => ⟨⟨e, hS he⟩, he⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hcard_rest : Fintype.card Rest = (edgePairs N).card - S.card := by
    have h1 : Fintype.card Rest = ((edgePairs N) \ S).card := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨⟨e, he⟩, hnot⟩ => ⟨e, Finset.mem_sdiff.2 ⟨he, hnot⟩⟩
          invFun := fun ⟨e, he⟩ => ⟨⟨e, (Finset.mem_sdiff.1 he).1⟩, (Finset.mem_sdiff.1 he).2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, Finset.card_sdiff, Finset.inter_eq_left.2 hS]
  have hbij : ((Finset.univ : Finset (Coloring N m)).filter
      (fun c => ∀ e (he : e ∈ S), c ⟨e, hS he⟩ ≠ ⟨0, hm⟩)).card =
      Fintype.card ((InS → NonZero) × (Rest → Fin m)) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨c, hc⟩ =>
          (fun e => ⟨c e.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            exact hc e.1.1 e.2⟩,
           fun r => c r.1)
        invFun := fun ⟨f, g⟩ =>
          ⟨fun e => if h : e.1 ∈ S then (f ⟨e, h⟩).1 else g ⟨e, h⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      simp [he, (f ⟨⟨e, hS he⟩, he⟩).2]
    · rintro ⟨c, hc⟩
      apply Subtype.ext
      funext e
      by_cases h : e.1 ∈ S <;> simp [h]
    · rintro ⟨f, g⟩
      apply Prod.ext
      · funext e; apply Subtype.ext; simp [e.2]
      · funext r; simp [r.2]
  rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hcard_nz, hcard_in,
    Fintype.card_fin, hcard_rest]

/-- Triangles of `graphOf hm c`, as 3-element Finsets. -/
noncomputable def triangles {N m : ℕ} (hm : 0 < m) (c : Coloring N m) : Finset (Finset (Fin N)) := by
  classical
  exact ((Finset.univ : Finset (Fin N)).powersetCard 3).filter
    fun t => (graphOf hm c).IsClique (t : Set (Fin N))

/-- Independent `k`-sets of `graphOf hm c`. -/
noncomputable def indepSets {N m : ℕ} (hm : 0 < m) (k : ℕ) (c : Coloring N m) :
    Finset (Finset (Fin N)) := by
  classical
  exact ((Finset.univ : Finset (Fin N)).powersetCard k).filter
    fun s => (graphOf hm c).IsIndepSet (s : Set (Fin N))

lemma isClique_iff_subEdgePairs_zero {N m : ℕ} (hm : 0 < m) (c : Coloring N m)
    (t : Finset (Fin N)) :
    (graphOf hm c).IsClique (t : Set (Fin N)) ↔
      ∀ e (he : e ∈ subEdgePairs t), c ⟨e, subEdgePairs_subset t he⟩ = ⟨0, hm⟩ := by
  constructor
  · intro hcl e he
    simp only [subEdgePairs, Finset.mem_filter, Finset.mem_product] at he
    have hadj : (graphOf hm c).Adj e.1 e.2 := hcl he.1.1 he.1.2 (ne_of_lt he.2)
    exact (graphOf_adj_of_lt hm c he.2).1 hadj
  · intro hall u hu v hv huv
    have hu' : u ∈ t := Finset.mem_coe.1 hu
    have hv' : v ∈ t := Finset.mem_coe.1 hv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [graphOf_adj_of_lt hm c hlt]
      exact hall (u, v) (by simp [subEdgePairs, hu', hv', hlt])
    · rw [SimpleGraph.adj_comm, graphOf_adj_of_lt hm c hgt]
      exact hall (v, u) (by simp [subEdgePairs, hu', hv', hgt])

lemma isIndepSet_iff_subEdgePairs_nonzero {N m : ℕ} (hm : 0 < m) (c : Coloring N m)
    (s : Finset (Fin N)) :
    (graphOf hm c).IsIndepSet (s : Set (Fin N)) ↔
      ∀ e (he : e ∈ subEdgePairs s), c ⟨e, subEdgePairs_subset s he⟩ ≠ ⟨0, hm⟩ := by
  rw [isIndepSet_iff]
  constructor
  · intro hind e he
    simp only [subEdgePairs, Finset.mem_filter, Finset.mem_product] at he
    have hnadj : ¬ (graphOf hm c).Adj e.1 e.2 := hind he.1.1 he.1.2 (ne_of_lt he.2)
    rwa [graphOf_adj_of_lt hm c he.2] at hnadj
  · intro hall u hu v hv huv
    have hu' : u ∈ s := Finset.mem_coe.1 hu
    have hv' : v ∈ s := Finset.mem_coe.1 hv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [graphOf_adj_of_lt hm c hlt]
      exact hall (u, v) (by simp [subEdgePairs, hu', hv', hlt])
    · rw [SimpleGraph.adj_comm, graphOf_adj_of_lt hm c hgt]
      exact hall (v, u) (by simp [subEdgePairs, hu', hv', hgt])

lemma sum_triangles {N m : ℕ} (hm : 0 < m) :
    ∑ c : Coloring N m, (triangles hm c).card =
      N.choose 3 * m ^ ((edgePairs N).card - 3) := by
  classical
  have h1 : ∑ c : Coloring N m, (triangles hm c).card =
      ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
        ((Finset.univ : Finset (Coloring N m)).filter
          fun c => (graphOf hm c).IsClique (t : Set (Fin N))).card := by
    simp only [triangles, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1]
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
      ((Finset.univ : Finset (Coloring N m)).filter
        fun c => (graphOf hm c).IsClique (t : Set (Fin N))).card =
      m ^ ((edgePairs N).card - 3) := by
    intro t ht
    have ht3 : t.card = 3 := (Finset.mem_powersetCard.1 ht).2
    have hsub3 : (subEdgePairs t).card = 3 := by
      rw [card_subEdgePairs, ht3]; rfl
    have heq_f : ((Finset.univ : Finset (Coloring N m)).filter
        fun c => (graphOf hm c).IsClique (t : Set (Fin N))) =
      ((Finset.univ : Finset (Coloring N m)).filter
        fun c => ∀ e (he : e ∈ subEdgePairs t), c ⟨e, subEdgePairs_subset t he⟩ = ⟨0, hm⟩) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isClique_iff_subEdgePairs_zero hm c t
    rw [heq_f, card_filter_all_zero hm (subEdgePairs t) (subEdgePairs_subset t), hsub3]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma sum_indepSets {N m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∑ c : Coloring N m, (indepSets hm k c).card =
      N.choose k * ((m - 1) ^ (k.choose 2) * m ^ ((edgePairs N).card - k.choose 2)) := by
  classical
  have h1 : ∑ c : Coloring N m, (indepSets hm k c).card =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ((Finset.univ : Finset (Coloring N m)).filter
          fun c => (graphOf hm c).IsIndepSet (s : Set (Fin N))).card := by
    simp only [indepSets, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ((Finset.univ : Finset (Coloring N m)).filter
        fun c => (graphOf hm c).IsIndepSet (s : Set (Fin N))).card =
      (m - 1) ^ (k.choose 2) * m ^ ((edgePairs N).card - k.choose 2) := by
    intro s hs
    have hsk : s.card = k := (Finset.mem_powersetCard.1 hs).2
    have hsubk : (subEdgePairs s).card = k.choose 2 := by
      rw [card_subEdgePairs, hsk]
    have heq_f : ((Finset.univ : Finset (Coloring N m)).filter
        fun c => (graphOf hm c).IsIndepSet (s : Set (Fin N))) =
      ((Finset.univ : Finset (Coloring N m)).filter
        fun c => ∀ e (he : e ∈ subEdgePairs s), c ⟨e, subEdgePairs_subset s he⟩ ≠ ⟨0, hm⟩) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isIndepSet_iff_subEdgePairs_nonzero hm c s
    rw [heq_f, card_filter_all_nonzero hm (subEdgePairs s) (subEdgePairs_subset s), hsubk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma card_edgePairs (N : ℕ) : (edgePairs N).card = N.choose 2 := by
  have h : edgePairs N = subEdgePairs (Finset.univ : Finset (Fin N)) := by
    ext p
    simp [edgePairs, subEdgePairs]
  rw [h, card_subEdgePairs, Finset.card_univ, Fintype.card_fin]

lemma choose_three_le (N : ℕ) : 6 * N.choose 3 ≤ N ^ 3 := by
  have h1 : N * (N - 1) * (N - 2) = 6 * N.choose 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose N 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero] at h
    calc N * (N - 1) * (N - 2) = (N - 2) * ((N - 1) * (N * 1)) := by ring
      _ = Nat.succ 2 * (Nat.succ 1 * (Nat.succ 0 * 1)) * N.choose 3 := h
      _ = 6 * N.choose 3 := by rfl
  have h2 : N * (N - 1) * (N - 2) ≤ N * N * N := by
    gcongr <;> omega
  have h3 : N * N * N = N ^ 3 := by ring
  linarith

lemma choose_le_two_pow (N k : ℕ) : N.choose k ≤ 2 ^ N := by
  by_cases hk : k ≤ N
  · calc N.choose k ≤ ∑ i ∈ Finset.range (N + 1), N.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      _ = 2 ^ N := Nat.sum_range_choose N
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

lemma exists_good_coloring (D M N m k : ℕ) (hD : 10 ≤ D)
    (hM_eq : M = 16 * D ^ 2) (hN_eq : N = M ^ 3)
    (hm_eq : m = 2 * M ^ 2) (hk_eq : k = 16 * D * M ^ 2) :
    ∃ (hm : 0 < m) (c : Coloring N m),
      24 * (triangles hm c).card < N ∧ (indepSets hm k c).card = 0 := by
  classical
  have hM : 1600 ≤ M := by nlinarith
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  have hm : 0 < m := by rw [hm_eq]; positivity
  have hN_ge : 4 ≤ N := by
    have hM2 : 2 ≤ M := by omega
    calc 4 ≤ 2 ^ 3 := by norm_num
      _ ≤ M ^ 3 := Nat.pow_le_pow_left hM2 3
      _ = N := hN_eq.symm
  have hkd : k * D = N := by
    rw [hk_eq, hN_eq, hM_eq]; ring
  have hk_le_N : k ≤ N := by nlinarith
  have hE_ge_3 : 3 ≤ (edgePairs N).card := by
    rw [card_edgePairs, Nat.choose_two_right]
    have hNm1 : 3 ≤ N - 1 := by omega
    have hmul : 4 * 3 ≤ N * (N - 1) := Nat.mul_le_mul hN_ge hNm1
    omega
  have hE_ge_k2 : k.choose 2 ≤ (edgePairs N).card := by
    rw [card_edgePairs]
    exact Nat.choose_le_choose 2 hk_le_N
  let Ω := Fintype.card (Coloring N m)
  have hΩ_eq : Ω = m ^ (edgePairs N).card := by
    simp [Ω, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Ω : ℝ) := by
    rw [hΩ_eq]; positivity
  -- Bound 1: average of 24 * T / N is <= 1/2
  have hT_bound : (24 : ℝ) / (N : ℝ) * (∑ c : Coloring N m, ((triangles hm c).card : ℝ)) ≤
      (1 / 2 : ℝ) * (Ω : ℝ) := by
    rw [← Nat.cast_sum, sum_triangles hm]
    have hpow : m ^ ((edgePairs N).card - 3) * m ^ 3 = Ω := by
      rw [hΩ_eq, ← pow_add, Nat.sub_add_cancel hE_ge_3]
    have hm3_pos : (0 : ℝ) < ((m ^ 3 : ℕ) : ℝ) := by positivity
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hchoose : ((N.choose 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 / 6 := by
      have := choose_three_le N
      have : (6 : ℝ) * (N.choose 3 : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast this
      linarith
    have hM_rel : (N : ℝ) ^ 2 / ((m ^ 3 : ℕ) : ℝ) = (1 / 8 : ℝ) := by
      have : (8 : ℝ) * ((N : ℝ) ^ 2) = ((m ^ 3 : ℕ) : ℝ) := by
        have hnat : 8 * N ^ 2 = m ^ 3 := by rw [hN_eq, hm_eq]; ring
        exact_mod_cast hnat
      have hm3_ne : ((m ^ 3 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm3_pos
      field_simp [hm3_ne]
      linarith
    have hpow_r : ((m ^ ((edgePairs N).card - 3) : ℕ) : ℝ) = (Ω : ℝ) / ((m ^ 3 : ℕ) : ℝ) := by
      have hm3_ne : ((m ^ 3 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm3_pos
      rw [eq_div_iff hm3_ne]
      exact_mod_cast hpow
    rw [Nat.cast_mul, hpow_r]
    calc (24 : ℝ) / (N : ℝ) * ((N.choose 3 : ℝ) * ((Ω : ℝ) / ((m ^ 3 : ℕ) : ℝ)))
        ≤ (24 : ℝ) / (N : ℝ) * (((N : ℝ) ^ 3 / 6) * ((Ω : ℝ) / ((m ^ 3 : ℕ) : ℝ))) := by
          gcongr
      _ = 4 * ((N : ℝ) ^ 2 / ((m ^ 3 : ℕ) : ℝ)) * (Ω : ℝ) := by
          field_simp [ne_of_gt hN_rpos, ne_of_gt hm3_pos]
          ring
      _ = 4 * (1 / 8 : ℝ) * (Ω : ℝ) := by rw [hM_rel]
      _ = (1 / 2 : ℝ) * (Ω : ℝ) := by ring
  -- Bound 2: average of I_k is < 1/4
  have hI_bound : (∑ c : Coloring N m, ((indepSets hm k c).card : ℝ)) <
      (1 / 4 : ℝ) * (Ω : ℝ) := by
    rw [← Nat.cast_sum, sum_indepSets hm k]
    let r := k.choose 2
    have hpow : m ^ ((edgePairs N).card - r) * m ^ r = Ω := by
      rw [hΩ_eq, ← pow_add, Nat.sub_add_cancel hE_ge_k2]
    have hmr_pos : (0 : ℝ) < (m : ℝ) ^ r := by positivity
    have hfrac : (((m - 1) ^ r * m ^ ((edgePairs N).card - r) : ℕ) : ℝ) =
        (1 - 1 / (m : ℝ)) ^ r * (Ω : ℝ) := by
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have h1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        field_simp [ne_of_gt hm_rpos]
      rw [← h1, div_pow]
      have hpow_r : ((m ^ ((edgePairs N).card - r) : ℕ) : ℝ) * (m : ℝ) ^ r = (Ω : ℝ) := by
        exact_mod_cast hpow
      rw [Nat.cast_mul, Nat.cast_pow]
      field_simp [ne_of_gt hmr_pos]
      rw [mul_assoc, hpow_r]
    have h2N : ((N.choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast choose_le_two_pow N k
    have h2_le_exp : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc (2 : ℝ) ^ N ≤ (Real.exp 1) ^ N := pow_le_pow_left₀ (by norm_num) h2e N
        _ = Real.exp (N : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have h1m_le_exp : (1 - 1 / (m : ℝ)) ^ r ≤ Real.exp (-(r : ℝ) / (m : ℝ)) := by
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have h0 : 0 ≤ 1 - 1 / (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [sub_nonneg, div_le_one hm_rpos]
        exact this
      have h1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 : ℝ) / (m : ℝ)) := by
        have h := Real.add_one_le_exp (-(1 : ℝ) / (m : ℝ))
        have heq : 1 - 1 / (m : ℝ) = -(1 : ℝ) / (m : ℝ) + 1 := by ring
        rwa [heq]
      calc (1 - 1 / (m : ℝ)) ^ r
          ≤ (Real.exp (-(1 : ℝ) / (m : ℝ))) ^ r := pow_le_pow_left₀ h0 h1 r
        _ = Real.exp ((r : ℝ) * (-(1 : ℝ) / (m : ℝ))) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (-(r : ℝ) / (m : ℝ)) := by ring_nf
    have hexp_le : (N : ℝ) - (r : ℝ) / (m : ℝ) ≤ -4 := by
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hk_ge : 4 ≤ k := by rw [hk_eq]; nlinarith
      have h2r : 2 * r = k * (k - 1) := by
        dsimp only [r]
        rw [Nat.choose_two_right]
        have hev : Even (k * (k - 1)) := Nat.even_mul_pred_self k
        obtain ⟨t, ht⟩ := hev
        omega
      have hnat_ineq : 2 * (N + 4) * m ≤ k * (k - 1) := by
        have hstep1 : k * k = 16 * M ^ 5 := by rw [hk_eq, hM_eq]; ring
        have hstep2 : 2 * N * m = 4 * M ^ 5 := by rw [hN_eq, hm_eq]; ring
        have hstep3 : 8 * m = 16 * M ^ 2 := by rw [hm_eq]; ring
        have hstep4 : k * (k - 1) + k = k * k := by
          have : 1 ≤ k := by omega
          zify [this]
          ring
        have hstep5 : 16 * M ^ 2 + k ≤ 12 * M ^ 5 := by
          have h1 : k ≤ M ^ 3 := by rw [← hN_eq]; exact hk_le_N
          have hM2_le : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          have hM3_le : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
          have hM5_ge : 2 * M ^ 3 ≤ M ^ 5 := by
            have : 2 ≤ M ^ 2 := by nlinarith
            calc 2 * M ^ 3 ≤ M ^ 2 * M ^ 3 := Nat.mul_le_mul_right _ this
              _ = M ^ 5 := by ring
          have h16 : 16 * M ^ 2 ≤ M ^ 3 := by
            have : 16 ≤ M := by omega
            calc 16 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ this
              _ = M ^ 3 := by ring
          linarith
        linarith
      have hr_ge : ((N : ℝ) + 4) * (m : ℝ) ≤ (r : ℝ) := by
        have h2 : (N + 4) * m ≤ r := by
          have h2a : 2 * ((N + 4) * m) ≤ 2 * r := by
            calc 2 * ((N + 4) * m) = 2 * (N + 4) * m := by ring
              _ ≤ k * (k - 1) := hnat_ineq
              _ = 2 * r := h2r.symm
          omega
        exact_mod_cast h2
      have hdiv : (N : ℝ) + 4 ≤ (r : ℝ) / (m : ℝ) := by
        rwa [le_div_iff₀ hm_rpos]
      linarith
    have hexp_neg4 : Real.exp (-4 : ℝ) < (1 / 4 : ℝ) := by
      have h5 : (5 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ)
        linarith
      rw [Real.exp_neg]
      have hpos : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
      rw [inv_eq_one_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hΩ_nn : (0 : ℝ) ≤ (Ω : ℝ) := le_of_lt hΩ_pos
    have hfrac_nn : (0 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ r * (Ω : ℝ) := by
      rw [← hfrac]; exact Nat.cast_nonneg _
    have hexp_nn : (0 : ℝ) ≤ Real.exp (-(r : ℝ) / (m : ℝ)) * (Ω : ℝ) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) hΩ_nn
    rw [Nat.cast_mul, hfrac]
    calc ((N.choose k : ℕ) : ℝ) * ((1 - 1 / (m : ℝ)) ^ r * (Ω : ℝ))
        ≤ (2 : ℝ) ^ N * (Real.exp (-(r : ℝ) / (m : ℝ)) * (Ω : ℝ)) :=
          mul_le_mul h2N (mul_le_mul_of_nonneg_right h1m_le_exp hΩ_nn) hfrac_nn (by positivity)
      _ ≤ Real.exp (N : ℝ) * (Real.exp (-(r : ℝ) / (m : ℝ)) * (Ω : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le_exp hexp_nn
      _ = Real.exp ((N : ℝ) - (r : ℝ) / (m : ℝ)) * (Ω : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg, neg_div]
      _ ≤ Real.exp (-4 : ℝ) * (Ω : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp_le) hΩ_nn
      _ < (1 / 4 : ℝ) * (Ω : ℝ) :=
          mul_lt_mul_of_pos_right hexp_neg4 hΩ_pos
  -- Combine both bounds by averaging over Coloring N m
  have hsum_lt :
      ∑ c : Coloring N m, ((24 : ℝ) / (N : ℝ) * ((triangles hm c).card : ℝ) +
        ((indepSets hm k c).card : ℝ)) < ∑ _c : Coloring N m, (1 : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    have hΩ_cast : ((Fintype.card (Coloring N m) : ℕ) : ℝ) = (Ω : ℝ) := rfl
    rw [hΩ_cast]
    linarith
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  refine ⟨hm, c, ?_, ?_⟩
  · have hI_nonneg : (0 : ℝ) ≤ ((indepSets hm k c).card : ℝ) := Nat.cast_nonneg _
    have hT_lt : (24 : ℝ) / (N : ℝ) * ((triangles hm c).card : ℝ) < 1 := by linarith
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hmul : (24 : ℝ) * ((triangles hm c).card : ℝ) < (N : ℝ) := by
      have := (div_lt_one hN_rpos).1 (by rwa [div_mul_eq_mul_div] at hT_lt)
      exact this
    exact_mod_cast hmul
  · have hT_nonneg : (0 : ℝ) ≤ (24 : ℝ) / (N : ℝ) * ((triangles hm c).card : ℝ) :=
      mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hI_lt : ((indepSets hm k c).card : ℝ) < (1 : ℕ) := by push_cast; linarith
    have hI_nat : (indepSets hm k c).card < 1 := Nat.cast_lt.1 hI_lt
    omega

lemma qSup_two_from_good_coloring {D N m k : ℕ} (hD : 10 ≤ D)
    (hN_pos : 0 < N) (hkd : k * D = N) (hm : 0 < m) (c : Coloring N m)
    (hT_lt : 24 * (triangles hm c).card < N) (hI_zero : (indepSets hm k c).card = 0)
    (ε : ℝ) (h4D : (4 : ℝ) / (D : ℝ) ≤ ε) :
    1 - ε ≤ qSup 2 := by
  classical
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by omega
    exact_mod_cast this
  let G := graphOf hm c
  -- Delete one vertex from each triangle of G
  let pickVert : Finset (Fin N) → Fin N := fun t =>
    if ht : t.Nonempty then t.min' ht else ⟨0, hN_pos⟩
  let bad : Finset (Fin N) := (triangles hm c).image pickVert
  have hbad_le : bad.card ≤ (triangles hm c).card := Finset.card_image_le
  let keep : Finset (Fin N) := Finset.univ \ bad
  let n' := keep.card
  have hn'_eq : n' = N - bad.card := by
    dsimp only [n', keep]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hn'_ge : 23 * N ≤ 24 * n' := by omega
  have hn'_pos : 0 < n' := by omega
  -- Transport induced subgraph on keep to Fin n'
  let e : keep ≃ Fin n' := keep.equivFin
  let H : SimpleGraph (Fin n') :=
    { Adj := fun u v => G.Adj (e.symm u).1 (e.symm v).1
      symm := ⟨fun _ _ h => (G.adj_comm _ _).1 h⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
  -- H is triangle-free
  have hH_no_tri : ∀ s : Finset (Fin n'), ¬ H.IsNClique 3 s := by
    intro s hs
    let t : Finset (Fin N) := s.map ⟨fun u => (e.symm u).1,
      fun u v huv => e.symm.injective (Subtype.ext huv)⟩
    have ht_card : t.card = 3 := by rw [Finset.card_map, hs.card_eq]
    have ht_cl : G.IsClique (t : Set (Fin N)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, t] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      have huv : u ≠ v := fun heq => hxy (by rw [heq])
      exact hs.isClique hu hv huv
    have ht_mem : t ∈ triangles hm c := by
      simp only [triangles, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, ht_card⟩, ht_cl⟩
    have ht_ne : t.Nonempty := Finset.card_pos.1 (by omega)
    have hp_mem_t : pickVert t ∈ t := by
      simp only [pickVert, ht_ne, ↓reduceDIte]
      exact Finset.min'_mem t ht_ne
    have hp_mem_bad : pickVert t ∈ bad := Finset.mem_image.2 ⟨t, ht_mem, rfl⟩
    simp only [Finset.mem_map, t] at hp_mem_t
    obtain ⟨u, _, hu_eq⟩ := hp_mem_t
    change (e.symm u).1 = pickVert t at hu_eq
    have hu_keep : (e.symm u).1 ∈ keep := (e.symm u).2
    rw [hu_eq] at hu_keep
    exact (Finset.mem_sdiff.1 hu_keep).2 hp_mem_bad
  -- H has no independent set of size >= k
  have hH_indep_lt : ∀ s : Finset (Fin n'), H.IsIndepSet (s : Set (Fin n')) → s.card < k := by
    intro s hs
    by_contra hge
    push Not at hge
    obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hge
    let t : Finset (Fin N) := s'.map ⟨fun u => (e.symm u).1,
      fun u v huv => e.symm.injective (Subtype.ext huv)⟩
    have ht_card : t.card = k := by rw [Finset.card_map, hs'_card]
    have ht_ind : G.IsIndepSet (t : Set (Fin N)) := by
      rw [isIndepSet_iff]
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, t] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      have huv : u ≠ v := fun heq => hxy (by rw [heq])
      exact (H.isIndepSet_iff.1 hs) (hs'_sub hu) (hs'_sub hv) huv
    have ht_mem : t ∈ indepSets hm k c := by
      simp only [indepSets, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, ht_card⟩, ht_ind⟩
    have hpos : 0 < (indepSets hm k c).card := Finset.card_pos.2 ⟨t, ht_mem⟩
    omega
  -- Hence H has cliqueNum = 2
  have h10k_le_N : 10 * k ≤ N := by
    calc 10 * k = k * 10 := by ring
      _ ≤ k * D := Nat.mul_le_mul_left k hD
      _ = N := hkd
  have hk_lt_n' : k < n' := by omega
  have hH_cl : H.cliqueNum = 2 := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
      by_contra hgt
      push Not at hgt
      have h3le : 3 ≤ s.card := by rw [hs.card_eq]; omega
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3le
      have ht_cl : H.IsNClique 3 t := ⟨hs.isClique.subset (Finset.coe_subset.2 ht_sub), ht_card⟩
      exact hH_no_tri t ht_cl
    · have hnot_ind : ¬ H.IsIndepSet ((Finset.univ : Finset (Fin n')) : Set (Fin n')) := by
        intro hind
        have hlt := hH_indep_lt Finset.univ hind
        simp only [Finset.card_univ, Fintype.card_fin] at hlt
        omega
      rw [isIndepSet_iff] at hnot_ind
      unfold Set.Pairwise at hnot_ind
      push Not at hnot_ind
      obtain ⟨u, _, v, _, huv, hadj⟩ := hnot_ind
      let s : Finset (Fin n') := {u, v}
      have hs_cl : H.IsClique (s : Set (Fin n')) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, s] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      have hle := hs_cl.card_le_cliqueNum
      rwa [Finset.card_pair huv] at hle
  -- Lower bound qa H >= n' - 2 * k
  have hqa_ge : n' - 2 * k ≤ qa H := by
    have hne : ({ m : ℕ | ∃ (T A : Finset (Fin n')),
        IsMaxCliqueTransversal H T ∧ A ⊆ T ∧ H.IsIndepSet (A : Set (Fin n')) ∧
        m = T.card - A.card }).Nonempty := by
      have hT : IsMaxCliqueTransversal H Finset.univ := by
        intro s hs
        have : s.Nonempty := Finset.card_pos.1 (by rw [hs.card_eq, hH_cl]; omega)
        obtain ⟨v, hv⟩ := this
        exact ⟨v, Finset.mem_univ v, hv⟩
      exact ⟨n', Finset.univ, ∅, hT, Finset.empty_subset _, by simp [isIndepSet_iff], by simp⟩
    apply le_csInf hne
    rintro m ⟨T, A, hT, _, hA_ind, rfl⟩
    have hTc_ind : H.IsIndepSet ((Finset.univ \ T : Finset (Fin n')) : Set (Fin n')) := by
      rw [isIndepSet_iff]
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
      let s : Finset (Fin n') := {u, v}
      have hs_cl : H.IsNClique H.cliqueNum s := by
        rw [hH_cl]
        refine ⟨?_, Finset.card_pair huv⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, s] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      obtain ⟨w, hwT, hws⟩ := hT s hs_cl
      simp only [Finset.mem_insert, Finset.mem_singleton, s] at hws
      rcases hws with rfl | rfl
      · exact hu hwT
      · exact hv hwT
    have hTc_lt : (Finset.univ \ T).card < k := hH_indep_lt (Finset.univ \ T) hTc_ind
    have hA_lt : A.card < k := hH_indep_lt A hA_ind
    have hT_card : (Finset.univ \ T).card = n' - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hT_le : T.card ≤ n' := by
      simpa using Finset.card_le_univ T
    omega
  -- Therefore 1 - ε ≤ q H ≤ qSup 2
  have hqH_ge : 1 - ε ≤ q H := by
    unfold q
    have hn'_rpos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
    have h2k_le : 2 * k ≤ n' := by omega
    have hqa_r : (n' : ℝ) - 2 * (k : ℝ) ≤ (qa H : ℝ) := by
      have h1 : ((n' - 2 * k : ℕ) : ℝ) ≤ (qa H : ℝ) := by exact_mod_cast hqa_ge
      rw [Nat.cast_sub h2k_le, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1
    have h2k_n' : 2 * (k : ℝ) / (n' : ℝ) ≤ 4 / (D : ℝ) := by
      rw [div_le_div_iff₀ hn'_rpos hD_pos]
      have hnat : 2 * k * D ≤ 4 * n' := by
        calc 2 * k * D = 2 * (k * D) := by ring
          _ = 2 * N := by rw [hkd]
          _ ≤ 4 * n' := by omega
      exact_mod_cast hnat
    calc 1 - ε ≤ 1 - 4 / (D : ℝ) := by linarith
      _ ≤ 1 - 2 * (k : ℝ) / (n' : ℝ) := by linarith
      _ = ((n' : ℝ) - 2 * (k : ℝ)) / (n' : ℝ) := by
          field_simp [ne_of_gt hn'_rpos]
      _ ≤ (qa H : ℝ) / (n' : ℝ) := by gcongr
  have hmem : q H ∈ { r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      0 < n ∧ G.cliqueNum = 2 ∧ r = q G } := ⟨n', H, hn'_pos, hH_cl, rfl⟩
  exact le_trans hqH_ge (le_csSup (qSet_bddAbove 2) hmem)

lemma qSup_two_ge_sub (ε : ℝ) (hε : 0 < ε) : 1 - ε ≤ qSup 2 := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (4 / ε)
  set D := max 10 D₀
  have hD : 10 ≤ D := le_max_left 10 D₀
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by omega
    exact_mod_cast this
  have h4D : (4 : ℝ) / (D : ℝ) ≤ ε := by
    have hD₀_le : (D₀ : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right 10 D₀
    have hlt : 4 / ε < (D : ℝ) := lt_of_lt_of_le hD₀ hD₀_le
    rw [div_le_iff₀ hD_pos]
    have := (div_lt_iff₀ hε).1 hlt
    linarith
  obtain ⟨hm, c, hT_lt, hI_zero⟩ :=
    exists_good_coloring D (16 * D ^ 2) ((16 * D ^ 2) ^ 3) (2 * (16 * D ^ 2) ^ 2)
      (16 * D * (16 * D ^ 2) ^ 2) hD rfl rfl rfl rfl
  have hN_pos : 0 < (16 * D ^ 2) ^ 3 := by positivity
  have hkd : 16 * D * (16 * D ^ 2) ^ 2 * D = (16 * D ^ 2) ^ 3 := by ring
  exact qSup_two_from_good_coloring hD hN_pos hkd hm c hT_lt hI_zero ε h4D

lemma qSup_two_eq_one : qSup 2 = 1 := by
  apply le_antisymm (qSup_bounds (by norm_num)).2
  by_contra hlt
  push Not at hlt
  have hε : 0 < (1 - qSup 2) / 2 := by linarith
  have hge := qSup_two_ge_sub ((1 - qSup 2) / 2) hε
  linarith

end ProbabilisticDeletion

end S_mo_268478_Proof
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_268478.main := by
  exact ⟨fun _ G hn => OMA.S_mo_268478_Proof.q_bounds G hn,
    fun _ hk => OMA.S_mo_268478_Proof.qSup_bounds hk,
    OMA.S_mo_268478_Proof.qSup_one_eq_zero,
    OMA.S_mo_268478_Proof.qSup_two_eq_one⟩
