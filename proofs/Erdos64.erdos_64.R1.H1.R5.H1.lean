import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5
import Mathlib

-- Credit: @edjez

/-! Tutte's theorem applied to a cubic graph with four deleted vertices spanning at least
three edges. Mathlib's Tutte theorem gives a set X whose deletion leaves more than |X| odd
components, hence at least |X| + 2 by parity. Every odd component C has an odd boundary
inside X and the deleted set D. A boundary of at most three edges is a small cut. Otherwise
singleton components have boundary 3 and the others at least 5, and double counting the
edges into X and D (at most 3|X| + 6) gives the stated inequalities with T the union of X and D. -/
namespace Erdos64TutteBarrier
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The graph `G` restricted to the edges inside `C`, on the full vertex type. -/
def restrictTo (G : SimpleGraph V) (C : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ C ∧ b ∈ C
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

lemma even_internal (C : Finset V) :
    Even (∑ u ∈ C, ((G.neighborFinset u) ∩ C).card) := by
  have hs := (restrictTo G C).sum_degrees_eq_twice_card_edges
  have key : ∀ v, (restrictTo G C).degree v = if v ∈ C then ((G.neighborFinset v) ∩ C).card else 0 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hv
    · congr 1
      ext w
      rw [mem_neighborFinset, mem_inter, mem_neighborFinset]
      simp [restrictTo, hv]
    · rw [card_eq_zero]
      ext w
      rw [mem_neighborFinset]
      simp [restrictTo, hv]
  simp_rw [key] at hs
  rw [Finset.sum_ite_mem, Finset.univ_inter] at hs
  rw [hs]
  exact even_two_mul _

lemma inter_add_sdiff (cubic : ∀ v, G.degree v = 3) (C : Finset V) (u : V) :
    ((G.neighborFinset u) ∩ C).card + ((G.neighborFinset u) \ C).card = 3 := by
  rw [card_inter_add_card_sdiff, card_neighborFinset_eq_degree, cubic]

lemma odd_boundary (cubic : ∀ v, G.degree v = 3) (C : Finset V) (hC : Odd C.card) :
    Odd (∑ u ∈ C, ((G.neighborFinset u) \ C).card) := by
  have h1 : ∑ u ∈ C, ((G.neighborFinset u) ∩ C).card + ∑ u ∈ C, ((G.neighborFinset u) \ C).card
      = 3 * C.card := by
    rw [← sum_add_distrib]
    simp_rw [inter_add_sdiff cubic]
    simp [mul_comm]
  have h2 := even_internal (G := G) C
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := hC
  refine ⟨(3 * C.card - 2 * a - 1) / 2, ?_⟩
  omega

lemma key (cubic : ∀ v, G.degree v = 3) (D X : Finset V) (hD : D.card = 4)
    (hint : 6 ≤ ∑ u ∈ D, ((G.neighborFinset u) ∩ D).card) (hXD : Disjoint X D)
    (Q : Finset (Finset V)) (hdisj : (Q : Set (Finset V)).PairwiseDisjoint id)
    (hodd : ∀ C ∈ Q, Odd C.card) (hout : ∀ C ∈ Q, Disjoint C (X ∪ D))
    (hclosed : ∀ C ∈ Q, ∀ v ∈ C, ∀ w, G.Adj v w → w ∉ X ∪ D → w ∈ C)
    (hcount : X.card + 2 ≤ Q.card) :
    (∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
        (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) ∨
      ∃ T I : Finset V, ∃ z : ℕ, 4 ≤ T.card ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧
        T.card ≤ I.card + z + 2 ∧
        3 * I.card + 5 * z + 6 ≤ 3 * T.card := by
  set T := X ∪ D with hT
  have hTcard : T.card = X.card + 4 := by rw [hT, card_union_of_disjoint hXD, hD]
  -- the boundary of each component lies in T
  have hbd : ∀ C ∈ Q, ∀ u ∈ C, (G.neighborFinset u) \ C = (G.neighborFinset u) ∩ T := by
    intro C hC u hu
    ext w
    simp only [mem_sdiff, mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨hw, hwC⟩
      refine ⟨hw, ?_⟩
      by_contra hwT
      exact hwC (hclosed C hC u hu w hw hwT)
    · rintro ⟨hw, hwT⟩
      refine ⟨hw, fun hwC => ?_⟩
      exact Finset.disjoint_left.mp (hout C hC) hwC hwT
  -- upper bound on the total boundary
  set U := Q.biUnion id with hU
  have hUT : Disjoint U T := by
    rw [hU, disjoint_biUnion_left]
    intro C hC
    exact hout C hC
  have total : ∑ C ∈ Q, ∑ u ∈ C, ((G.neighborFinset u) \ C).card ≤ 3 * X.card + 6 := by
    have e1 : ∑ C ∈ Q, ∑ u ∈ C, ((G.neighborFinset u) \ C).card
        = ∑ u ∈ U, ((G.neighborFinset u) ∩ T).card := by
      rw [hU, sum_biUnion hdisj]
      refine sum_congr rfl (fun C hC => sum_congr rfl (fun u hu => ?_))
      rw [hbd C hC u hu]
    have e2 : ∑ u ∈ U, ((G.neighborFinset u) ∩ T).card
        = ∑ t ∈ T, ((G.neighborFinset t) ∩ U).card := by
      have : ∀ (A B : Finset V) (x : V), ((G.neighborFinset x) ∩ A).card
          = ∑ y ∈ A, if G.Adj x y then 1 else 0 := by
        intro A B x
        rw [Finset.sum_boole]
        congr 1
        ext y
        simp [mem_neighborFinset, and_comm]
      simp_rw [this _ U]
      rw [sum_comm]
      refine sum_congr rfl (fun t _ => sum_congr rfl (fun u _ => ?_))
      simp only [G.adj_comm]
    rw [e1, e2, hT, sum_union hXD]
    have bX : ∑ t ∈ X, ((G.neighborFinset t) ∩ U).card ≤ 3 * X.card := by
      calc ∑ t ∈ X, ((G.neighborFinset t) ∩ U).card ≤ ∑ t ∈ X, 3 := by
            refine sum_le_sum (fun t _ => ?_)
            rw [← cubic t, ← card_neighborFinset_eq_degree]
            exact card_le_card inter_subset_left
        _ = 3 * X.card := by simp [mul_comm]
    have bD : ∑ t ∈ D, ((G.neighborFinset t) ∩ U).card ≤ 6 := by
      have hsub : ∀ t ∈ D, ((G.neighborFinset t) ∩ U).card ≤ ((G.neighborFinset t) \ D).card := by
        intro t _
        refine card_le_card (fun w hw => ?_)
        rw [mem_inter] at hw
        rw [mem_sdiff]
        refine ⟨hw.1, fun hwD => ?_⟩
        exact Finset.disjoint_left.mp hUT hw.2 (by rw [hT]; exact mem_union_right _ hwD)
      have hsum : ∑ t ∈ D, ((G.neighborFinset t) ∩ D).card + ∑ t ∈ D, ((G.neighborFinset t) \ D).card
          = 12 := by
        rw [← sum_add_distrib]
        simp_rw [inter_add_sdiff cubic]
        simp [hD]
      have := sum_le_sum hsub
      omega
    omega
  by_cases small : ∃ C ∈ Q, 2 ≤ C.card ∧ ∑ u ∈ C, ((G.neighborFinset u) \ C).card ≤ 3
  · left
    obtain ⟨C, hC, h2, h3⟩ := small
    refine ⟨C, h2, ?_, h3⟩
    have hCD : Disjoint C D := Finset.disjoint_of_subset_right subset_union_right (hout C hC)
    have := card_union_of_disjoint hCD
    have := card_le_univ (C ∪ D)
    omega
  · right
    push Not at small
    set Q1 := Q.filter (fun C => C.card = 1) with hQ1
    set Q2 := Q.filter (fun C => ¬ C.card = 1) with hQ2
    refine ⟨T, Q1.biUnion id, Q2.card, by omega, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv hadj
      rw [mem_biUnion] at hu hv
      obtain ⟨C1, hC1, huC1⟩ := hu
      obtain ⟨C2, hC2, hvC2⟩ := hv
      rw [hQ1, mem_filter] at hC1 hC2
      have hvT : v ∉ T := fun hvT => Finset.disjoint_left.mp (hout C2 hC2.1) hvC2 hvT
      have hvC1 := hclosed C1 hC1.1 u huC1 v hadj hvT
      obtain ⟨a, ha⟩ := card_eq_one.mp hC1.2
      simp only [ha, id, mem_singleton] at huC1 hvC1
      subst huC1 hvC1
      exact G.irrefl hadj
    · intro u hu v hadj
      rw [mem_biUnion] at hu
      obtain ⟨C1, hC1, huC1⟩ := hu
      rw [hQ1, mem_filter] at hC1
      by_contra hvT
      have hvC1 := hclosed C1 hC1.1 u huC1 v hadj hvT
      obtain ⟨a, ha⟩ := card_eq_one.mp hC1.2
      simp only [ha, id, mem_singleton] at huC1 hvC1
      subst huC1 hvC1
      exact G.irrefl hadj
    · have hI : (Q1.biUnion id).card = Q1.card := by
        rw [card_biUnion (hdisj.subset (fun x hx => by rw [mem_coe, hQ1, mem_filter] at hx; exact mem_coe.mpr hx.1))]
        rw [card_eq_sum_ones Q1]
        refine sum_congr rfl (fun C hC => ?_)
        rw [hQ1, mem_filter] at hC
        exact hC.2
      have := card_filter_add_card_filter_not (s := Q) (fun C => C.card = 1)
      rw [← hQ1, ← hQ2] at this
      rw [hI]
      omega
    · have hI : (Q1.biUnion id).card = Q1.card := by
        rw [card_biUnion (hdisj.subset (fun x hx => by rw [mem_coe, hQ1, mem_filter] at hx; exact mem_coe.mpr hx.1))]
        rw [card_eq_sum_ones Q1]
        refine sum_congr rfl (fun C hC => ?_)
        rw [hQ1, mem_filter] at hC
        exact hC.2
      rw [hI]
      have split := sum_filter_add_sum_filter_not Q (fun C => C.card = 1)
        (fun C => ∑ u ∈ C, ((G.neighborFinset u) \ C).card)
      have l1 : 3 * Q1.card ≤ ∑ C ∈ Q1, ∑ u ∈ C, ((G.neighborFinset u) \ C).card := by
        rw [mul_comm, card_eq_sum_ones, sum_mul]
        refine sum_le_sum (fun C hC => ?_)
        rw [hQ1, mem_filter] at hC
        obtain ⟨a, ha⟩ := card_eq_one.mp hC.2
        rw [ha, sum_singleton]
        have : (G.neighborFinset a) \ {a} = G.neighborFinset a := by
          ext w
          simp only [mem_sdiff, mem_singleton, mem_neighborFinset]
          constructor
          · exact fun h => h.1
          · intro h
            exact ⟨h, fun hw => by subst hw; exact G.irrefl h⟩
        rw [this, card_neighborFinset_eq_degree, cubic]
        omega
      have l2 : 5 * Q2.card ≤ ∑ C ∈ Q2, ∑ u ∈ C, ((G.neighborFinset u) \ C).card := by
        rw [mul_comm, card_eq_sum_ones, sum_mul]
        refine sum_le_sum (fun C hC => ?_)
        rw [hQ2, mem_filter] at hC
        obtain ⟨b, hb⟩ := hodd C hC.1
        have hge : 2 ≤ C.card := by have := hC.2; omega
        have h4 := small C hC.1 hge
        obtain ⟨c, hc⟩ := odd_boundary cubic C (hodd C hC.1)
        omega
      rw [← hQ1, ← hQ2] at split
      omega

theorem barrier : ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    ¬ (∀ D : Finset V, D.card = 4 →
        6 ≤ ∑ u ∈ D, ((G.neighborFinset u) ∩ D).card →
        ∃ m : V → V, ∀ v, v ∉ D → m v ∉ D ∧ G.Adj v (m v) ∧ m (m v) = v) →
    (∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
        (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) ∨
      ∃ T I : Finset V, ∃ z : ℕ, 4 ≤ T.card ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧
        T.card ≤ I.card + z + 2 ∧
        3 * I.card + 5 * z + 6 ≤ 3 * T.card := by
  intro V G _ _ _ cubic hno
  obtain ⟨D, hD, hint, hnm⟩ : ∃ D : Finset V, D.card = 4 ∧
      6 ≤ ∑ u ∈ D, ((G.neighborFinset u) ∩ D).card ∧
      ¬ ∃ m : V → V, ∀ v, v ∉ D → m v ∉ D ∧ G.Adj v (m v) ∧ m (m v) = v := by
    by_contra h
    apply hno
    intro D hD hint
    by_contra hm
    exact h ⟨D, hD, hint, hm⟩
  let s : Set V := {v | v ∉ D}
  let H : SimpleGraph s := G.induce s
  have noPM : ∀ M : H.Subgraph, ¬ M.IsPerfectMatching := by
    intro M hM
    apply hnm
    rw [Subgraph.isPerfectMatching_iff] at hM
    refine ⟨fun v => if h : v ∉ D then ((hM ⟨v, h⟩).exists.choose : s).1 else v, ?_⟩
    intro v hv
    have pick : ∀ a b : s, M.Adj a b → (hM a).exists.choose = b :=
      fun a b h => (hM a).unique (hM a).exists.choose_spec h
    have hvw := (hM ⟨v, hv⟩).exists.choose_spec
    have hwD : ((hM ⟨v, hv⟩).exists.choose : V) ∉ D := ((hM ⟨v, hv⟩).exists.choose).2
    simp only [dif_pos hv]
    refine ⟨hwD, ?_, ?_⟩
    · have := M.adj_sub hvw
      simpa [H] using this
    · rw [dif_pos hwD]
      simp only [Subtype.coe_eta]
      rw [pick _ ⟨v, hv⟩ hvw.symm]
  have hcardV : Even (Fintype.card V) := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [cubic, sum_const, card_univ, smul_eq_mul] at h
    obtain ⟨k, hk⟩ : Even (Fintype.card V * 3) := ⟨G.edgeFinset.card, by omega⟩
    exact ⟨(Fintype.card V) / 2, by omega⟩
  have hsCard : Nat.card s = Fintype.card V - 4 := by
    have : s = ((Dᶜ : Finset V) : Set V) := by ext v; simp [s]
    rw [Nat.card_coe_set_eq, this, Set.ncard_coe_finset, card_compl, hD]
  have hsEven : Even (Nat.card s) := by
    rw [hsCard]
    obtain ⟨k, hk⟩ := hcardV
    have : 4 ≤ Fintype.card V := by rw [← hD]; exact card_le_univ D
    exact ⟨k - 2, by omega⟩
  obtain ⟨u, hu⟩ := exists_isTutteViolator noPM hsEven
  unfold IsTutteViolator at hu
  set P := (⊤ : H.Subgraph).deleteVerts u with hP
  set K := P.coe with hK
  have vertsP : ∀ y : s, y ∈ P.verts → (y : V) ∉ D ∧ y ∉ u := by
    intro y hy
    rw [hP, Subgraph.deleteVerts_verts] at hy
    exact ⟨y.2, hy.2⟩
  have xverts : ∀ x : P.verts, (x.1 : V) ∉ D ∧ x.1 ∉ u := fun x => vertsP x.1 x.2
  have xinj : ∀ x y : P.verts, (x.1 : V) = y.1 → x = y :=
    fun x y h => Subtype.ext (Subtype.ext h)
  have mkvert : ∀ (w : V) (hw : w ∉ D), (⟨w, hw⟩ : s) ∉ u → (⟨w, hw⟩ : s) ∈ P.verts := by
    intro w hw hwu
    rw [hP, Subgraph.deleteVerts_verts, Subgraph.verts_top]
    exact ⟨Set.mem_univ _, hwu⟩
  have padj : ∀ a b : s, a ∉ u → b ∉ u → G.Adj (a : V) b → P.Adj a b := by
    intro a b ha hb h
    rw [hP, Subgraph.deleteVerts_adj]
    refine ⟨by simp, ha, by simp, hb, ?_⟩
    simpa [H] using h
  have kadj : ∀ x y : P.verts, G.Adj (x.1 : V) y.1 → K.Adj x y := by
    intro x y h
    rw [hK, Subgraph.coe_adj]
    exact padj x.1 y.1 (xverts x).2 (xverts y).2 h
  let X : Finset V := univ.filter (fun v => ∃ h : v ∉ D, (⟨v, h⟩ : s) ∈ u)
  have memX : ∀ v, v ∈ X ↔ ∃ h : v ∉ D, (⟨v, h⟩ : s) ∈ u := by
    intro v; simp [X]
  let comp : K.ConnectedComponent → Finset V := fun c =>
    univ.filter (fun v => ∃ x : P.verts, (x.1 : V) = v ∧ K.connectedComponentMk x = c)
  have memComp : ∀ c v, v ∈ comp c ↔ ∃ x : P.verts, (x.1 : V) = v ∧ K.connectedComponentMk x = c := by
    intro c v; simp [comp]
  have compCard : ∀ c, (comp c).card = c.supp.ncard := by
    intro c
    have e : ((comp c : Finset V) : Set V) = (fun x : P.verts => (x.1 : V)) '' c.supp := by
      ext v
      rw [mem_coe, memComp]
      simp only [Set.mem_image, ConnectedComponent.mem_supp_iff]
      exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩
    rw [← Set.ncard_coe_finset, e, Set.ncard_image_of_injective _ (fun x y h => xinj x y h)]
  have compInj : Function.Injective comp := by
    intro c d hcd
    induction c using ConnectedComponent.ind with
    | h x =>
      have hx : (x.1 : V) ∈ comp (K.connectedComponentMk x) := (memComp _ _).mpr ⟨x, rfl, rfl⟩
      rw [hcd, memComp] at hx
      obtain ⟨y, hy, hyd⟩ := hx
      rw [← hyd, xinj y x hy]
  have hXcard : X.card = u.ncard := by
    have e : ((X : Finset V) : Set V) = (fun x : s => (x : V)) '' u := by
      ext v
      rw [mem_coe, memX]
      simp only [Set.mem_image]
      constructor
      · rintro ⟨h, hv⟩
        exact ⟨⟨v, h⟩, hv, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
    rw [← Set.ncard_coe_finset, e, Set.ncard_image_of_injective _ Subtype.val_injective]
  let Q : Finset (Finset V) := (Set.toFinite K.oddComponents).toFinset.image comp
  have memQ : ∀ C, C ∈ Q ↔ ∃ c ∈ K.oddComponents, comp c = C := by
    intro C
    simp only [Q, mem_image, Set.Finite.mem_toFinset]
  have hQcard : Q.card = K.oddComponents.ncard := by
    rw [card_image_of_injective _ compInj, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hpar := odd_ncard_oddComponents (G := K)
  have hKcard : Nat.card P.verts = Nat.card s - u.ncard := by
    rw [Nat.card_coe_set_eq, hP, Subgraph.deleteVerts_verts, Subgraph.verts_top,
      ← Set.compl_eq_univ_sdiff, Set.ncard_compl]
  have hule : u.ncard ≤ Nat.card s := Set.ncard_le_card u
  have hcount : X.card + 2 ≤ Q.card := by
    rw [hXcard, hQcard]
    rw [hKcard] at hpar
    clear_value P K
    generalize u.ncard = a at *
    generalize K.oddComponents.ncard = b at *
    generalize Nat.card s = N at *
    simp only [Nat.odd_iff, Nat.even_iff] at hpar hsEven
    by_contra hlt
    have heq : b = a + 1 := by omega
    subst heq
    omega
  refine key cubic D X hD hint ?_ Q ?_ ?_ ?_ ?_ hcount
  · rw [Finset.disjoint_left]
    intro v hvX hvD
    obtain ⟨h, _⟩ := (memX v).mp hvX
    exact h hvD
  · intro A hA B hB hAB
    obtain ⟨c, _, rfl⟩ := (memQ A).mp hA
    obtain ⟨d, _, rfl⟩ := (memQ B).mp hB
    show Disjoint (comp c) (comp d)
    rw [Finset.disjoint_left]
    intro v hvc hvd
    obtain ⟨x, hx, hxc⟩ := (memComp c v).mp hvc
    obtain ⟨y, hy, hyd⟩ := (memComp d v).mp hvd
    apply hAB
    rw [← hxc, ← hyd, xinj x y (hx.trans hy.symm)]
  · intro C hC
    obtain ⟨c, hc, rfl⟩ := (memQ C).mp hC
    rw [compCard]
    exact hc
  · intro C hC
    obtain ⟨c, _, rfl⟩ := (memQ C).mp hC
    rw [Finset.disjoint_left]
    intro v hv hvXD
    obtain ⟨x, rfl, _⟩ := (memComp c v).mp hv
    rcases mem_union.mp hvXD with hX | hD'
    · obtain ⟨h, hmem⟩ := (memX _).mp hX
      exact (xverts x).2 (by simpa using hmem)
    · exact (xverts x).1 hD'
  · intro C hC v hv w hvw hw
    obtain ⟨c, _, rfl⟩ := (memQ C).mp hC
    obtain ⟨x, rfl, hxc⟩ := (memComp c v).mp hv
    have hwD : w ∉ D := fun h => hw (mem_union_right _ h)
    have hwu : (⟨w, hwD⟩ : s) ∉ u := fun h => hw (mem_union_left _ ((memX w).mpr ⟨hwD, h⟩))
    let y : P.verts := ⟨⟨w, hwD⟩, mkvert w hwD hwu⟩
    rw [memComp]
    refine ⟨y, rfl, ?_⟩
    rw [← hxc]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj (kadj x y hvw)).symm

end Erdos64TutteBarrier

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R5.H1 := by
  intro V G _ _
  exact Erdos64TutteBarrier.barrier V G
