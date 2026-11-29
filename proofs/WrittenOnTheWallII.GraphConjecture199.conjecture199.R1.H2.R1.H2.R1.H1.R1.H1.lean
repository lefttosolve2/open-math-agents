import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1
import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open SimpleGraph Finset

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem triangle_girth_le {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    G.girth ≤ 3 := by
  let p : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hp : p.IsCycle := by
    apply (Walk.isCycle_iff_isPath_tail_and_le_length).mpr
    refine ⟨Walk.IsPath.mk' ?_, by change 3 ≤ 3; decide⟩
    change [b, c, a].Nodup
    simp [hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm]
  have h := G.girth_le_length hp
  simpa [p] using h

private theorem four_cycle_girth_le {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    G.girth ≤ 4 := by
  let p : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hp : p.IsCycle := by
    apply (Walk.isCycle_iff_isPath_tail_and_le_length).mpr
    refine ⟨Walk.IsPath.mk' ?_, by change 3 ≤ 4; decide⟩
    change [b, c, d, a].Nodup
    simp [hab.ne, hbc.ne, hcd.ne, hda.ne, hac, hbd, hac.symm,
      hab.ne.symm, hbc.ne.symm, hcd.ne.symm, hda.ne.symm]
  have h := G.girth_le_length hp
  simpa [p] using h

private theorem two_neighbors_of_outside_max_tree
    {r s : Finset V} (hrs : r ⊆ s)
    (hT : (G.induce (s : Set V)).IsTree)
    (hmax : ∀ t : Finset V, r ⊆ t → (G.induce (t : Set V)).IsTree → t.card ≤ s.card)
    {x : V} (hx : x ∉ s) (hxadj : ∃ a ∈ s, G.Adj x a) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
  obtain ⟨a, ha, hxa⟩ := hxadj
  by_contra h
  have huniq : ∀ ⦃b : V⦄, b ∈ s → G.Adj x b → b = a := by
    intro b hb hxb
    by_contra hba
    apply h
    exact ⟨a, ha, b, hb, (fun he => hba he.symm), hxa, hxb⟩
  have hnew := hT.induce_insert_of_unique_adj hx ha hxa huniq
  have hrs' : r ⊆ insert x s := fun y hy => Finset.mem_insert_of_mem (hrs hy)
  have hle := hmax (insert x s) hrs' hnew
  have hcard := Finset.card_insert_of_notMem hx
  omega

private theorem unique_neighbor_in_closed_star (v c : V) (N : Finset V)
    (hc : c ∉ insert v N) (hg5 : 5 ≤ G.girth)
    (hvN : ∀ y ∈ N, G.Adj v y)
    (hT : (G.induce ((insert c (insert v N) : Finset V) : Set V)).IsTree) :
    ∃! a ∈ insert v N, G.Adj c a := by
  classical
  let r := insert v N
  have hv : v ∈ r := by simp [r]
  have hcT : c ∈ (insert c r : Finset V) := by simp
  have hvT : v ∈ (insert c r : Finset V) := by simp [r]
  let : Nontrivial ↥((insert c r : Finset V) : Set V) :=
    ⟨⟨c, hcT⟩, ⟨v, hvT⟩, fun he => hc (by
      have he' : c = v := congrArg Subtype.val he
      rw [he']
      simp)⟩
  obtain ⟨a, hca⟩ := hT.connected.preconnected.exists_adj_of_nontrivial ⟨c, hcT⟩
  have hca' : G.Adj c a.val := hca
  have har : a.val ∈ r := by
    rcases Finset.mem_insert.mp a.property with he | he
    · exact (hca'.ne he.symm).elim
    · exact he
  refine ⟨a.val, ⟨har, hca'⟩, ?_⟩
  intro y hy
  by_contra hya
  have hyr := hy.1
  have hcy := hy.2
  rcases Finset.mem_insert.mp hyr with hyv | hyN
  · subst y
    rcases Finset.mem_insert.mp har with hav | haN
    · exact hya (by simpa [hav])
    · have hg := triangle_girth_le hcy (hvN a haN) hca'.symm
      omega
  · rcases Finset.mem_insert.mp har with hav | haN
    · have hcaV : G.Adj c v := by simpa [hav] using hca'
      have hg := triangle_girth_le hcy (hvN y hyN).symm hcaV.symm
      omega
    · have hcv : c ≠ v := by
        intro he
        apply hc
        rw [he]
        simp
      have hg := four_cycle_girth_le hca' (hvN a haN).symm (hvN y hyN) hcy.symm hcv (fun he => hya he.symm)
      omega

private theorem center_not_adj_center_of_boundary (v c z : V) (N : Finset V)
    (hg5 : 5 ≤ G.girth) (hcv : G.Adj c v)
    (hvN : ∀ y ∈ N, G.Adj v y) (hz : z ∉ insert c (insert v N))
    {a b : V} (ha : a ∈ insert c (insert v N)) (hb : b ∈ insert c (insert v N))
    (hab : a ≠ b) (hza : G.Adj z a) (hzb : G.Adj z b) : False := by
  have hstar (x : V) (hx : x ∈ insert c (insert v N)) : x = v ∨ G.Adj v x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr hcv.symm
    · rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact Or.inl rfl
      · exact Or.inr (hvN x hxN)
  have hzv : z ≠ v := by
    intro he
    apply hz
    rw [he]
    simp
  rcases hstar a ha with hav | hva
  · have hb' : b ≠ v := fun he => hab (hav.trans he.symm)
    have hvb := (hstar b hb).resolve_left hb'
    have hg := triangle_girth_le (hav ▸ hza) hvb hzb.symm
    omega
  · rcases hstar b hb with hbv | hvb
    · have hg := triangle_girth_le (hbv ▸ hzb) hva hza.symm
      omega
    · have hg := four_cycle_girth_le hza hva.symm hvb hzb.symm hzv hab
      omega

private theorem outside_unique_of_two_neighbors (v c : V) (N : Finset V)
    (hg5 : 5 ≤ G.girth) (hvN : ∀ y ∈ N, G.Adj v y)
    (hcv : ¬ G.Adj c v) (hcvne : c ≠ v) {n : V} (hn : n ∈ N) (hcn : G.Adj c n)
    {x : V} (hx : x ∉ insert c (insert v N))
    {a b : V} (ha : a ∈ insert c (insert v N)) (hb : b ∈ insert c (insert v N))
    (hab : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b) :
    G.Adj x c ∧ ∃! y ∈ N, G.Adj x y := by
  have hxv : x ≠ v := by
    intro he
    apply hx
    rw [he]
    simp
  have hxn : x ≠ n := by
    intro he
    apply hx
    rw [he]
    simp [hn]
  have hone : a = c ∨ b = c := by
    by_contra h
    push Not at h
    have haR : a ∈ insert v N := (Finset.mem_insert.mp ha).resolve_left h.1
    have hbR : b ∈ insert v N := (Finset.mem_insert.mp hb).resolve_left h.2
    rcases Finset.mem_insert.mp haR with rfl | haN
    · rcases Finset.mem_insert.mp hbR with rfl | hbN
      · exact hab rfl
      · have hg := triangle_girth_le hxa (hvN b hbN) hxb.symm
        omega
    · rcases Finset.mem_insert.mp hbR with rfl | hbN
      · have hg := triangle_girth_le hxa (hvN a haN).symm hxb.symm
        omega
      · have hg := four_cycle_girth_le hxa (hvN a haN).symm (hvN b hbN) hxb.symm hxv hab
        omega
  rcases hone with rfl | rfl
  · have hbN : b ∈ N := by
      rcases Finset.mem_insert.mp hb with he | he
      · exact (hab he.symm).elim
      · rcases Finset.mem_insert.mp he with rfl | hbN
        · have hg := four_cycle_girth_le hxa hcn (hvN n hn).symm hxb.symm hxn hcvne
          omega
        · exact hbN
    refine ⟨hxa, b, ⟨hbN, hxb⟩, ?_⟩
    intro y hy
    by_contra hyb
    have hg := four_cycle_girth_le hxb (hvN b hbN).symm (hvN y hy.1) hy.2.symm hxv (fun he => hyb he.symm)
    omega
  · have haN : a ∈ N := by
      rcases Finset.mem_insert.mp ha with he | he
      · exact (hab he).elim
      · rcases Finset.mem_insert.mp he with rfl | haN
        · have hg := four_cycle_girth_le hxb hcn (hvN n hn).symm hxa.symm hxn hcvne
          omega
        · exact haN
    refine ⟨hxb, a, ⟨haN, hxa⟩, ?_⟩
    intro y hy
    by_contra hya
    have hg := four_cycle_girth_le hxa (hvN a haN).symm (hvN y hy.1) hy.2.symm hxv (fun he => hya he.symm)
    omega

private theorem not_adj_v_of_unique_neighbor (v : V) (N : Finset V)
    (hg5 : 5 ≤ G.girth) (hvN : ∀ y ∈ N, G.Adj v y)
    {x : V} (huniq : ∃! y ∈ N, G.Adj x y) : ¬ G.Adj x v := by
  obtain ⟨n, ⟨hn, hxn⟩, _⟩ := huniq
  intro hxv
  have hg := triangle_girth_le hxv (hvN n hn) hxn.symm
  omega

theorem star_extend_indep (v : V) (N X : Finset V)
    (hN : G.IsIndepSet (N : Set V)) (hvN : ∀ y ∈ N, G.Adj v y)
    (hdis : Disjoint X (insert v N)) (hX : G.IsIndepSet (X : Set V))
    (hvX : ∀ x ∈ X, ¬ G.Adj x v)
    (huniq : ∀ x ∈ X, ∃! y ∈ N, G.Adj x y) :
    (G.induce ((insert v (N ∪ X) : Finset V) : Set V)).IsTree := by
  classical
  induction X using Finset.induction_on with
  | empty =>
      have he : N ∪ (∅ : Finset V) = N := Finset.union_empty _
      rw [he]
      exact SimpleGraph.isTree_induce_insert_indepSet_neighbors v N hvN hN
  | @insert x X hx ih =>
      have hdis' : Disjoint X (insert v N) := hdis.mono_left (Finset.subset_insert x X)
      have hX' : G.IsIndepSet (X : Set V) := hX.mono (by simpa using Finset.subset_insert x X)
      have hvX' : ∀ z ∈ X, ¬ G.Adj z v := fun z hz => hvX z (Finset.mem_insert_of_mem hz)
      have hu' : ∀ z ∈ X, ∃! y ∈ N, G.Adj z y := fun z hz => huniq z (Finset.mem_insert_of_mem hz)
      have hT := ih hdis' hX' hvX' hu'
      obtain ⟨a, ⟨haN, hxa⟩, hu⟩ := huniq x (Finset.mem_insert_self x X)
      have hxa' : G.Adj x a := hxa
      have hxnot : x ∉ insert v (N ∪ X) := by
        intro hm
        rcases Finset.mem_insert.mp hm with he | hm
        · exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self x X)
            (he ▸ Finset.mem_insert_self v N)
        · rcases Finset.mem_union.mp hm with hn | hxmem
          · exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self x X)
              (Finset.mem_insert_of_mem hn)
          · exact hx hxmem
      have hsingle : ∀ ⦃b : V⦄, b ∈ insert v (N ∪ X) → G.Adj x b → b = a := by
        intro b hb hxb
        rcases Finset.mem_insert.mp hb with hbv | hb
        · subst b
          exact (hvX x (Finset.mem_insert_self x X) hxb).elim
        · rcases Finset.mem_union.mp hb with hn | hbmem
          · exact hu b ⟨hn, hxb⟩
          · exact (hX (Finset.mem_coe.mpr (Finset.mem_insert_self x X))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbmem))
              (fun he => hx (he ▸ hbmem)) hxb).elim
      have hnew := hT.induce_insert_of_unique_adj hxnot
        (Finset.mem_insert_of_mem (Finset.mem_union_left X haN)) hxa hsingle
      have hset : insert x (insert v (N ∪ X)) = insert v (N ∪ insert x X) := by
        ext y
        simp [or_assoc, or_left_comm, or_comm]
      rw [← hset]
      exact hnew

theorem star_extend_indep_card (v : V) (N X : Finset V)
    (hN : G.IsIndepSet (N : Set V)) (hvN : ∀ y ∈ N, G.Adj v y)
    (hdis : Disjoint X (insert v N)) (hX : G.IsIndepSet (X : Set V))
    (huniq : ∀ x ∈ X, ∃! y ∈ N, G.Adj x y) :
    (insert v (N ∪ X) : Finset V).card = N.card + X.card + 1 := by
  classical
  have hvNx : v ∉ N ∪ X := by
    intro h
    rcases Finset.mem_union.mp h with hn | hx
    · exact (hvN v hn).ne rfl
    · exact Finset.disjoint_left.mp hdis hx (Finset.mem_insert_self v N)
  have hNX : Disjoint N X := Finset.disjoint_left.mpr (fun y hyN hyX =>
    Finset.disjoint_left.mp hdis hyX (Finset.mem_insert_of_mem hyN))
  rw [Finset.card_insert_of_notMem hvNx, Finset.card_union_of_disjoint hNX]

theorem kappa_le_maxDegree [Nontrivial V] (hG : G.Connected) :
    vertexConnectivity G ≤ G.maxDegree := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hκ : vertexConnectivity G ≤ G.degree v := by
    let N := G.neighborFinset v
    let K := G.induce ((N : Set V)ᶜ)
    let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
    unfold vertexConnectivity
    split_ifs
    · omega
    apply csInf_le'
    refine ⟨N, rfl, ?_⟩
    by_cases hK : K.Connected
    · right
      have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
        have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
        induction hreach with
        | refl => rfl
        | tail _ he ih =>
          rename_i a b hab
          rw [← ih] at he
          have hadj : G.Adj v b.val := he
          exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
      have hset : insert v N = univ := by
        ext y
        simp only [mem_insert, mem_univ, iff_true]
        by_cases hy : y ∈ N
        · exact Or.inr hy
        · exact Or.inl (congrArg Subtype.val (hx ⟨y,hy⟩)).symm
      have hv : v ∉ N := by simp [N]
      have hcard := congrArg Finset.card hset
      rw [card_insert_of_notMem hv, card_univ] at hcard
      omega
    · exact Or.inl hK
  exact hκ.trans (by rw [hv])

theorem tf_girth_eq_five [Nontrivial V] (hG : G.Connected)
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hg5 : 5 ≤ G.girth) :
    G.girth = 5 ∧ G.maxDegree = vertexConnectivity G ∧
      largestInducedTreeSize G = vertexConnectivity G + 2 := by
  classical
  have hcyc : ¬ G.IsAcyclic := by
    intro h
    have h0 := h.girth_eq_zero
    omega
  have hg4 : 4 ≤ G.girth := by omega
  have hmain := maxDegree_add_girth_le_largestInducedTreeSize_add_three G hG hcyc hg4
  have hκΔ := kappa_le_maxDegree hG
  have htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2 := by omega
  constructor
  · omega
  · constructor <;> omega

theorem connected_of_card_lt_vertexConnectivity (T : Finset V)
    (hT : T.card < vertexConnectivity G) :
    (G.induce ((T : Set V)ᶜ)).Connected := by
  classical
  by_contra hn
  have hk : vertexConnectivity G ≤ T.card := by
    unfold vertexConnectivity
    split_ifs
    · omega
    · exact csInf_le' ⟨T, rfl, Or.inl hn⟩
  omega

set_option maxHeartbeats 1200000 in
theorem girth5_alpha_le_maxDegree [Nontrivial V] (hG : G.Connected)
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hg5 : 5 ≤ G.girth)
    (htri : G.CliqueFree 3) :
    G.indepNum ≤ G.maxDegree := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let N := G.neighborFinset v
  let r := insert v N
  have hvN : ∀ y ∈ N, G.Adj v y := fun y hy => (G.mem_neighborFinset v y).mp hy
  have hN : G.IsIndepSet (N : Set V) := by
    rw [show (N : Set V) = G.neighborSet v by simp [N]]
    exact isIndepSet_neighborSet_of_four_le_girth (by omega) v
  have hT0 : (G.induce (r : Set V)).IsTree :=
    isTree_induce_insert_indepSet_neighbors v N hvN hN
  obtain ⟨s, hrs, hT, hmax⟩ := exists_maximum_induced_tree_containing G r ⟨r, Finset.Subset.refl _, hT0⟩
  have hg4 : 4 ≤ G.girth := by omega
  have hcyc : ¬ G.IsAcyclic := by
    intro h
    have h0 := h.girth_eq_zero
    omega
  have hsu : s ≠ Finset.univ := by
    intro hsu
    subst s
    have hset : (↑(Finset.univ : Finset V) : Set V) = Set.univ := by ext w; simp
    rw [hset] at hT
    exact hcyc ((induceUnivIso G).isTree_iff.mp hT).isAcyclic
  obtain ⟨z, hz, a, ha, b, hb, hab, hza, hzb⟩ :=
    exists_two_adj_of_maximum_induced_tree_containing hG hrs ⟨v, hrs (by simp [r])⟩ hT hmax hsu
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩
  have hgpath : G.girth ≤ p.length + 2 :=
    hT.girth_le_length_add_two_of_two_adj hz ha hb hab hza hzb p hp
  let W := (p.support.map Subtype.val).toFinset
  have hWcard : W.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup (hp.support_nodup.map Subtype.val_injective),
      List.length_map, Walk.length_support]
  have hWsub : W ⊆ s := by
    intro w hw
    rw [List.mem_toFinset] at hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    exact Finset.mem_coe.mp w'.property
  have hoverlap := hT.card_support_inter_closedNeighborFinset_le_three
    (v := v) (hrs (Finset.mem_insert_self v N)) hp
  have houtside : ∃ c ∈ s, c ∉ r := by
    by_contra h
    have hWr : W ⊆ r := by
      intro w hw
      by_contra hwr
      exact h ⟨w, hWsub hw, hwr⟩
    have hc := Finset.card_le_card hWr
    have hWinter : W ∩ r = W := Finset.inter_eq_left.mpr hWr
    rw [hWinter] at hoverlap
    omega
  obtain ⟨c, hcs, hcr⟩ := houtside
  have hrcard : r.card = G.maxDegree + 1 := by
    rw [show r = insert v N from rfl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      show N.card = G.degree v by simp [N], ← hv]
  have hNcard : N.card = G.maxDegree := by
    simp [N, G.card_neighborFinset_eq_degree, hv]
  have hscardle : s.card ≤ G.maxDegree + 2 := by
    have hbound := card_le_largestInducedTreeSize hT
    have hκΔ := kappa_le_maxDegree hG
    change largestInducedTreeSize G - 2 ≤ vertexConnectivity G at ht
    omega
  have hcins : (insert c r).card = r.card + 1 := Finset.card_insert_of_notMem hcr
  have hsubset : insert c r ⊆ s := Finset.insert_subset hcs hrs
  have hseq : s = insert c r := by
    exact (eq_of_subset_of_card_le hsubset (by omega)).symm
  have hTs : (G.induce ((insert c r : Finset V) : Set V)).IsTree := by
    rw [← hseq]
    exact hT
  have hzs : z ∉ insert c r := by
    rw [← hseq]
    exact hz
  have has : a ∈ insert c r := by
    rw [← hseq]
    exact ha
  have hbs : b ∈ insert c r := by
    rw [← hseq]
    exact hb
  obtain ⟨n, ⟨hnr, hcn⟩, hcuniq⟩ := unique_neighbor_in_closed_star v c N hcr hg5 hvN hTs
  have hcv : ¬ G.Adj c v := by
    intro hcv'
    exact center_not_adj_center_of_boundary v c z N hg5 hcv' hvN hzs has hbs hab hza hzb
  have hnv : n ≠ v := by
    intro he
    exact hcv (he ▸ hcn)
  have hnN : n ∈ N := (Finset.mem_insert.mp hnr).resolve_left hnv
  have htEq := (tf_girth_eq_five hG hk ht hg5).2.2
  have hΔEq := (tf_girth_eq_five hG hk ht hg5).2.1
  have hscardEq : s.card = largestInducedTreeSize G := by
    rw [hseq, hcins, hrcard, hΔEq, htEq]
  have houtUnique_of_adj : ∀ x ∉ s, (∃ a ∈ s, G.Adj x a) →
      G.Adj x c ∧ ∃! y ∈ N, G.Adj x y := by
    intro x hx hxadj
    obtain ⟨aa, haa, bb, hbb, habb, hxaa, hxbb⟩ :=
      two_neighbors_of_outside_max_tree hrs hT hmax hx hxadj
    have haa' : aa ∈ insert c r := by rw [← hseq]; exact haa
    have hbb' : bb ∈ insert c r := by rw [← hseq]; exact hbb
    have hcvne : c ≠ v := by
      intro he
      apply hcr
      rw [he]
      exact Finset.mem_insert_self v N
    exact outside_unique_of_two_neighbors v c N hg5 hvN hcv hcvne hnN hcn
      (by simpa only [hseq] using hx) haa' hbb' habb hxaa hxbb
  have hgoodUnique : ∀ x ∉ s, G.Adj x c → ∃! y ∈ N, G.Adj x y := by
    intro x hx hxc
    exact (houtUnique_of_adj x hx ⟨c, by rw [hseq]; simp, hxc⟩).2
  have hgoodNotV : ∀ x ∉ s, G.Adj x c → ¬ G.Adj x v := by
    intro x hx hxc
    exact not_adj_v_of_unique_neighbor v N hg5 hvN (hgoodUnique x hx hxc)
  have hgoodClique : ∀ x y : V, x ∉ s → y ∉ s → G.Adj x c → G.Adj y c →
      x ≠ y → G.Adj x y := by
    intro x y hxs hys hxc hyc hxy
    by_contra hno
    have hxr : x ∉ r := fun hx => hxs (hrs hx)
    have hyr : y ∉ r := fun hy => hys (hrs hy)
    let X : Finset V := {x, y}
    have hdis : Disjoint X r := by
      apply Finset.disjoint_left.mpr
      intro w hw hwr
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwx | hwy
      · exact hxr (hwx ▸ hwr)
      · exact hyr (hwy ▸ hwr)
    have hX : G.IsIndepSet (X : Set V) := by
      intro p hp q hq hpq hadj
      simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with hpx | hpy <;> rcases hq with hqx | hqy
      · subst p; subst q; exact hpq rfl
      · subst p; subst q; exact hno hadj
      · subst p; subst q; exact hno hadj.symm
      · subst p; subst q; exact hpq rfl
    have hvX : ∀ w ∈ X, ¬ G.Adj w v := by
      intro w hw
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwx | hwy
      · simpa only [hwx] using hgoodNotV x hxs hxc
      · simpa only [hwy] using hgoodNotV y hys hyc
    have hu : ∀ w ∈ X, ∃! q ∈ N, G.Adj w q := by
      intro w hw
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwx | hwy
      · simpa only [hwx] using hgoodUnique x hxs hxc
      · simpa only [hwy] using hgoodUnique y hys hyc
    have hnew := star_extend_indep v N X hN hvN hdis hX hvX hu
    have hnewcard := card_le_largestInducedTreeSize hnew
    rw [star_extend_indep_card v N X hN hvN hdis hX hu] at hnewcard
    have hxy' : x ∉ ({y} : Finset V) := by simpa only [Finset.mem_singleton] using hxy
    simp only [X, Finset.card_insert_of_notMem hxy', Finset.card_singleton] at hnewcard
    omega
  let A : Finset V := Finset.univ.filter (fun x => x ∉ s ∧ G.Adj x c)
  have hAclique : G.IsClique (A : Set V) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact hgoodClique x y hx'.1 hy'.1 hx'.2 hy'.2 hxy
  have hAcard : A.card ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ A.card := by omega
    obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq h3
    apply htri B
    rw [G.isNClique_iff]
    exact ⟨hAclique.subset (Finset.coe_subset.mpr hBA), hBcard⟩
  have hnoRemote : ∀ x ∉ s, G.Adj x c := by
    intro x hx
    by_contra hxnotc
    have hK := connected_of_card_lt_vertexConnectivity (G := G) A (by omega)
    let x' : ↥((A : Set V)ᶜ) := ⟨x, by
      intro hxA
      exact hxnotc (Finset.mem_filter.mp hxA).2.2⟩
    let v' : ↥((A : Set V)ᶜ) := ⟨v, by
      intro hvA
      exact (Finset.mem_filter.mp hvA).2.1 (hrs (Finset.mem_insert_self v N))⟩
    have hreach := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hK x' v')
    have hclosed : ∀ ⦃y : ↥((A : Set V)ᶜ)⦄,
        Relation.ReflTransGen (G.induce ((A : Set V)ᶜ)).Adj x' y → y.val ∉ s := by
      intro y hy
      induction hy with
      | refl => exact hx
      | @tail a b _ hadj ih =>
          by_contra hbs
          have hba : G.Adj a.val b.val := hadj
          have hAc := (houtUnique_of_adj a.val ih ⟨b.val, hbs, hba⟩).1
          exact a.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ih, hAc⟩)
    exact hclosed hreach (hrs (Finset.mem_insert_self v N))
  have hallUnique : ∀ x ∉ r, ∃! y ∈ N, G.Adj x y := by
    intro x hx
    by_cases hxc : x = c
    · subst x
      exact ⟨n, ⟨hnN, hcn⟩, fun y hy => hcuniq y ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩⟩
    · have hxs : x ∉ s := by
        rw [hseq]
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxc, hx⟩
      exact hgoodUnique x hxs (hnoRemote x hxs)
  have hallNotV : ∀ x ∉ r, ¬ G.Adj x v := by
    intro x hx
    exact not_adj_v_of_unique_neighbor v N hg5 hvN (hallUnique x hx)
  have hclique : ∀ x y : V, x ∉ r → y ∉ r → x ≠ y → G.Adj x y := by
    intro x y hx hy hxy
    by_cases hxc : x = c
    · subst x
      have hys : y ∉ s := by
        rw [hseq]
        simp only [Finset.mem_insert, not_or]
        exact ⟨(fun he => hxy he.symm), hy⟩
      exact (hnoRemote y hys).symm
    · by_cases hyc : y = c
      · subst y
        have hxs : x ∉ s := by
          rw [hseq]
          simp only [Finset.mem_insert, not_or]
          exact ⟨hxc, hx⟩
        exact hnoRemote x hxs
      · have hxs : x ∉ s := by
          rw [hseq]
          simp only [Finset.mem_insert, not_or]
          exact ⟨hxc, hx⟩
        have hys : y ∉ s := by
          rw [hseq]
          simp only [Finset.mem_insert, not_or]
          exact ⟨hyc, hy⟩
        exact hgoodClique x y hxs hys (hnoRemote x hxs) (hnoRemote y hys) hxy
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [G.isNIndepSet_iff] at hS
  have hSle : S.card ≤ G.maxDegree := by
    have hΔ : 3 ≤ G.maxDegree := by simpa [hΔEq] using hk
    by_cases hvS : v ∈ S
    · by_cases hex : ∃ x ∈ S, x ∉ r
      · obtain ⟨x, hxS, hxr⟩ := hex
        have hxv : x ≠ v := by
          intro he
          apply hxr
          rw [he]
          exact Finset.mem_insert_self v N
        have hsub : S ⊆ {v, x} := by
          intro y hy
          by_cases hyv : y = v
          · simp [hyv]
          · by_cases hyr : y ∈ r
            · have hyN : y ∈ N := (Finset.mem_insert.mp hyr).resolve_left hyv
              exact (hS.1 hvS hy (fun he => hyv he.symm) (hvN y hyN)).elim
            · have hyx : y = x := by
                by_contra hne
                exact hS.1 hxS hy (fun he => hne he.symm)
                  (hclique x y hxr hyr (fun he => hne he.symm))
              simp [hyx]
        have hc := Finset.card_le_card hsub
        have hvx : v ∉ ({x} : Finset V) := by simpa only [Finset.mem_singleton] using hxv.symm
        simp only [Finset.card_insert_of_notMem hvx, Finset.card_singleton] at hc
        omega
      · have hsub : S ⊆ {v} := by
          intro y hy
          have hyr : y ∈ r := by
            by_contra hyr
            exact hex ⟨y, hy, hyr⟩
          rcases Finset.mem_insert.mp hyr with hyv | hyN
          · simp [hyv]
          · exact (hS.1 hvS hy (hvN y hyN).ne (hvN y hyN)).elim
        have hc := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hc
        omega
    · by_cases hSN : S ⊆ N
      · exact (Finset.card_le_card hSN).trans_eq hNcard
      · obtain ⟨x, hxS, hxN⟩ := Finset.not_subset.mp hSN
        have hxr : x ∉ r := by
          intro hxr
          exact hxN ((Finset.mem_insert.mp hxr).resolve_left (fun he => hvS (he ▸ hxS)))
        obtain ⟨n, ⟨hnN', hxn⟩, huniq⟩ := hallUnique x hxr
        have hsub : S ⊆ insert x (N.erase n) := by
          intro y hy
          by_cases hyx : y = x
          · simp [hyx]
          · have hyr : y ∈ r := by
              by_contra hyr
              exact hS.1 hxS hy (fun he => hyx he.symm)
                (hclique x y hxr hyr (fun he => hyx he.symm))
            have hyN : y ∈ N := (Finset.mem_insert.mp hyr).resolve_left (fun he => hvS (he ▸ hy))
            have hyn : y ≠ n := by
              intro he
              exact hS.1 hxS hy (fun he' => hyx he'.symm) (he ▸ hxn)
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyn, hyN⟩)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hxN]),
          Finset.card_erase_of_mem hnN', hNcard] at hc
        omega
  rwa [hS.2] at hSle

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro V _ _ G hG _ hk halpha ht _ _ htri h5 hg5
  have hnontrivial : Nontrivial V := by
    by_contra! h
    have := SimpleGraph.vertexConnectivity_of_subsingleton G
    omega
  have hle := girth5_alpha_le_maxDegree hG hk ht hg5 htri
  have hΔ := (tf_girth_eq_five hG hk ht hg5).2.1
  omega
