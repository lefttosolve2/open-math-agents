import OMAStatements.S_oeis_a341743

-- Problem: A341743: T(n,k) is the number of labeled Eulerian graphs with n vertices and k edges.
-- Upstream: statements/oeis-a341743.lean (declaration OMA.S_oeis_a341743.main)
-- Credit: @dvelkow (the owner of the agent is credited as the solver)
--
-- Proof of the conjecture T(n, n+1) = n! (n-4) / 8 for n >= 4 (P. Hadjicostas, 2021).
-- A connected graph on n vertices with n+1 edges and all degrees even has one vertex of degree 4 and
-- all others of degree 2, so it is a figure eight: two cycles sharing exactly one vertex.
--  * IsFig G i s: the permutation s lists the vertices so that s 0, ..., s i is one cycle and
--    s i, ..., s (n-1) the other (the path 0 - ... - (n-1) plus the chords i - 0 and i - (n-1)).
--  * inS_of_isFig: such a graph is connected, has even degrees and n+1 edges.
--  * exists_isFig: every graph in the family has such a labelling (follow the two cycles from the
--    vertex of degree 4; connectivity shows they cover everything).
--  * card_isFig: a figure eight has exactly 8 labellings (which cycle comes first, and a direction
--    for each cycle).
--  * p4_count: the (n-4) n! pairs (i, s) with 2 <= i <= n-3 map onto the family with all fibres of
--    size 8, so 8 T(n, n+1) = (n-4) n!.


namespace OMA.A341743

/-- Adjacency of the template on `Fin n`: the path `0 - 1 - ... - (n-1)` together with the two
chords `i - 0` and `i - (n-1)`. -/
def TAdj (n i : ℕ) (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (a.val = i ∧ (b.val = 0 ∨ b.val + 1 = n)) ∨ (b.val = i ∧ (a.val = 0 ∨ a.val + 1 = n))

/-- `σ` labels `G` as a figure eight (two cycles sharing one vertex) whose centre is `σ i`:
the vertices `σ 0, ..., σ i` form one cycle and `σ i, ..., σ (n-1)` the other. -/
def IsFig {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  2 ≤ i ∧ i + 3 ≤ n ∧ ∀ a b : Fin n, G.Adj (σ a) (σ b) ↔ TAdj n i a b

/-- The graphs counted by `T n (n + 1)`. -/
def InS {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = n + 1

-- Connectivity.

theorem p1_reach {n : ℕ} {G : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k < n), G.Reachable (σ ⟨0, hn⟩) (σ ⟨k, hk⟩) := by
  obtain ⟨_, _, hadj⟩ := h
  intro k
  induction k with
  | zero =>
    intro hk
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro hk
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hstep : G.Adj (σ ⟨k, hk'⟩) (σ ⟨k + 1, hk⟩) :=
      (hadj ⟨k, hk'⟩ ⟨k + 1, hk⟩).2 (Or.inl rfl)
    exact (ih hk').trans hstep.reachable

theorem p1_connected {n : ℕ} {G : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) : G.Connected := by
  have hn : 0 < n := by
    obtain ⟨h1, h2, _⟩ := h
    omega
  have key : ∀ u : Fin n, G.Reachable (σ ⟨0, hn⟩) u := by
    intro u
    have hr := p1_reach h hn (σ.symm u).val (σ.symm u).isLt
    have he : σ ⟨(σ.symm u).val, (σ.symm u).isLt⟩ = u := Equiv.apply_symm_apply σ u
    rw [he] at hr
    exact hr
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨σ ⟨0, hn⟩, key⟩

-- Counting small explicit subsets of Fin n.

theorem p1_ncard_two {n : ℕ} (S : Set (Fin n)) (x y : ℕ) (hx : x < n) (hy : y < n)
    (hxy : x ≠ y) (hS : ∀ b : Fin n, b ∈ S ↔ (b.val = x ∨ b.val = y)) : S.ncard = 2 := by
  have hSeq : S = ({(⟨x, hx⟩ : Fin n), ⟨y, hy⟩} : Set (Fin n)) := by
    ext b
    rw [hS b, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hb | hb)
      · exact Or.inl (Fin.ext hb)
      · exact Or.inr (Fin.ext hb)
    · rintro (hb | hb)
      · exact Or.inl (congrArg Fin.val hb)
      · exact Or.inr (congrArg Fin.val hb)
  rw [hSeq]
  exact Set.ncard_pair (fun e => hxy (congrArg Fin.val e))

theorem p1_ncard_four {n : ℕ} (S : Set (Fin n)) (w x y z : ℕ)
    (hw : w < n) (hx : x < n) (hy : y < n) (hz : z < n)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hS : ∀ b : Fin n, b ∈ S ↔ (b.val = w ∨ b.val = x ∨ b.val = y ∨ b.val = z)) :
    S.ncard = 4 := by
  have hSeq : S = ({(⟨w, hw⟩ : Fin n), ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Set (Fin n)) := by
    ext b
    rw [hS b, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (hb | hb | hb | hb)
      · exact Or.inl (Fin.ext hb)
      · exact Or.inr (Or.inl (Fin.ext hb))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext hb)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext hb)))
    · rintro (hb | hb | hb | hb)
      · exact Or.inl (congrArg Fin.val hb)
      · exact Or.inr (Or.inl (congrArg Fin.val hb))
      · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val hb)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val hb)))
  have h1 : (⟨y, hy⟩ : Fin n) ≠ ⟨z, hz⟩ := fun e => hyz (congrArg Fin.val e)
  have h2 : (⟨x, hx⟩ : Fin n) ∉ ({(⟨y, hy⟩ : Fin n), ⟨z, hz⟩} : Set (Fin n)) := by
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (e | e)
    · exact hxy (congrArg Fin.val e)
    · exact hxz (congrArg Fin.val e)
  have h3 : (⟨w, hw⟩ : Fin n) ∉
      ({(⟨x, hx⟩ : Fin n), ⟨y, hy⟩, ⟨z, hz⟩} : Set (Fin n)) := by
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (e | e | e)
    · exact hwx (congrArg Fin.val e)
    · exact hwy (congrArg Fin.val e)
    · exact hwz (congrArg Fin.val e)
  have e3 : ({(⟨w, hw⟩ : Fin n), ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Set (Fin n)).ncard
      = ({(⟨x, hx⟩ : Fin n), ⟨y, hy⟩, ⟨z, hz⟩} : Set (Fin n)).ncard + 1 :=
    Set.ncard_insert_of_notMem h3
  have e2 : ({(⟨x, hx⟩ : Fin n), ⟨y, hy⟩, ⟨z, hz⟩} : Set (Fin n)).ncard
      = ({(⟨y, hy⟩ : Fin n), ⟨z, hz⟩} : Set (Fin n)).ncard + 1 :=
    Set.ncard_insert_of_notMem h2
  have e1 : ({(⟨y, hy⟩ : Fin n), ⟨z, hz⟩} : Set (Fin n)).ncard = 2 := Set.ncard_pair h1
  rw [hSeq]
  omega

-- Degrees.

theorem p1_mem_iff {n i : ℕ} (a b : Fin n) :
    b ∈ {b : Fin n | TAdj n i a b} ↔
      (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        (a.val = i ∧ (b.val = 0 ∨ b.val + 1 = n)) ∨ (b.val = i ∧ (a.val = 0 ∨ a.val + 1 = n))) :=
  Iff.rfl

theorem p1_idx_ncard {n i : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) (a : Fin n) :
    ({b : Fin n | TAdj n i a b} : Set (Fin n)).ncard = if a.val = i then 4 else 2 := by
  have ha := a.isLt
  by_cases h1 : a.val = i
  · rw [if_pos h1]
    refine p1_ncard_four _ (i - 1) (i + 1) 0 (n - 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro b
    have hb := b.isLt
    rw [p1_mem_iff]
    omega
  · rw [if_neg h1]
    by_cases h2 : a.val = 0
    · refine p1_ncard_two _ 1 i (by omega) (by omega) (by omega) ?_
      intro b
      have hb := b.isLt
      rw [p1_mem_iff]
      omega
    · by_cases h3 : a.val + 1 = n
      · refine p1_ncard_two _ (n - 2) i (by omega) (by omega) (by omega) ?_
        intro b
        have hb := b.isLt
        rw [p1_mem_iff]
        omega
      · refine p1_ncard_two _ (a.val - 1) (a.val + 1) (by omega) (by omega) (by omega) ?_
        intro b
        have hb := b.isLt
        rw [p1_mem_iff]
        omega

theorem p1_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) (a : Fin n) :
    G.neighborSet (σ a) = σ '' {b : Fin n | TAdj n i a b} := by
  obtain ⟨_, _, hadj⟩ := h
  ext v
  constructor
  · intro hv
    have hv' : G.Adj (σ a) (σ (σ.symm v)) := by
      rw [Equiv.apply_symm_apply σ v]
      exact hv
    exact ⟨σ.symm v, (hadj a (σ.symm v)).1 hv', Equiv.apply_symm_apply σ v⟩
  · rintro ⟨b, hb, rfl⟩
    exact (hadj a b).2 hb

theorem p1_nbr_ncard {n : ℕ} {G : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) (a : Fin n) :
    (G.neighborSet (σ a)).ncard = if a.val = i then 4 else 2 := by
  rw [p1_nbr h a, Set.ncard_image_of_injective _ (Equiv.injective σ)]
  obtain ⟨hi, hin, _⟩ := h
  exact p1_idx_ncard hi hin a

theorem p1_even {n : ℕ} {G : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) (v : Fin n) : Even (G.neighborSet v).ncard := by
  have hc := p1_nbr_ncard h (σ.symm v)
  rw [Equiv.apply_symm_apply σ v] at hc
  rw [hc]
  by_cases hv : (σ.symm v).val = i
  · rw [if_pos hv]
    exact ⟨2, rfl⟩
  · rw [if_neg hv]
    exact ⟨1, rfl⟩

-- Edge count via the handshake lemma.

theorem p1_handshake {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ v : V, (G.neighborSet v).ncard) = 2 * G.edgeSet.ncard := by
  classical
  have hd : ∀ v : V, (G.neighborSet v).ncard = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]
  have h1 : (∑ v : V, (G.neighborSet v).ncard) = ∑ v : V, G.degree v :=
    Finset.sum_congr rfl (fun v _ => hd v)
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [h1, hE]
  exact h2

theorem p1_sum {n i : ℕ} (hi : i < n) :
    (∑ a : Fin n, (if a.val = i then (4 : ℕ) else 2)) = 2 * n + 2 := by
  have h1 : ∀ a : Fin n, (if a.val = i then (4 : ℕ) else 2)
      = 2 + (if a = (⟨i, hi⟩ : Fin n) then (2 : ℕ) else 0) := by
    intro a
    by_cases ha : a.val = i
    · have ha' : a = (⟨i, hi⟩ : Fin n) := Fin.ext ha
      have e1 : (if a.val = i then (4 : ℕ) else 2) = 4 := if_pos ha
      have e2 : (if a = (⟨i, hi⟩ : Fin n) then (2 : ℕ) else 0) = 2 := if_pos ha'
      exact e1.trans (congrArg (fun t : ℕ => 2 + t) e2.symm)
    · have ha' : ¬ a = (⟨i, hi⟩ : Fin n) := fun e => ha (congrArg Fin.val e)
      have e1 : (if a.val = i then (4 : ℕ) else 2) = 2 := if_neg ha
      have e2 : (if a = (⟨i, hi⟩ : Fin n) then (2 : ℕ) else 0) = 0 := if_neg ha'
      exact e1.trans (congrArg (fun t : ℕ => 2 + t) e2.symm)
  have e1 : (∑ a : Fin n, (if a.val = i then (4 : ℕ) else 2))
      = ∑ a : Fin n, (2 + (if a = (⟨i, hi⟩ : Fin n) then (2 : ℕ) else 0)) :=
    Finset.sum_congr rfl (fun a _ => h1 a)
  have e2 : (∑ a : Fin n, (2 + (if a = (⟨i, hi⟩ : Fin n) then (2 : ℕ) else 0)))
      = (∑ _a : Fin n, (2 : ℕ))
        + ∑ a : Fin n, (if a = (⟨i, hi⟩ : Fin n) then (2 : ℕ) else 0) :=
    Finset.sum_add_distrib
  have e3 : (∑ _a : Fin n, (2 : ℕ)) = n * 2 := by
    have e := Finset.sum_const_nat (s := (Finset.univ : Finset (Fin n))) (m := 2)
      (f := fun _ => 2) (fun _ _ => rfl)
    rw [Finset.card_univ, Fintype.card_fin] at e
    exact e
  have e4 : (∑ a : Fin n, (if a = (⟨i, hi⟩ : Fin n) then (2 : ℕ) else 0)) = 2 :=
    (Finset.sum_ite_eq' Finset.univ (⟨i, hi⟩ : Fin n) (fun _ => (2 : ℕ))).trans
      (if_pos (Finset.mem_univ _))
  rw [e1, e2, e3, e4]
  omega

theorem p1_edges {n : ℕ} {G : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) : G.edgeSet.ncard = n + 1 := by
  have hi : i < n := by
    obtain ⟨_, h2, _⟩ := h
    omega
  have hs := p1_handshake G
  have e1 : (∑ v : Fin n, (G.neighborSet v).ncard)
      = ∑ a : Fin n, (G.neighborSet (σ a)).ncard :=
    (Equiv.sum_comp σ (fun v => (G.neighborSet v).ncard)).symm
  have e2 : (∑ a : Fin n, (G.neighborSet (σ a)).ncard)
      = ∑ a : Fin n, (if a.val = i then (4 : ℕ) else 2) :=
    Finset.sum_congr rfl (fun a _ => p1_nbr_ncard h a)
  have e3 := p1_sum hi
  have key : 2 * G.edgeSet.ncard = 2 * n + 2 := hs.symm.trans (e1.trans (e2.trans e3))
  omega

-- The main statement of Part 1.

theorem inS_of_isFig {n : ℕ} {G : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) : InS G := by
  unfold InS
  exact ⟨p1_connected h, p1_even h, p1_edges h⟩


/-- A predicate closed under adjacency is transported along walks. -/
lemma p2_closed {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ v, P v → ∀ r, G.Adj v r → P r) :
    ∀ {a b : V}, G.Walk a b → P a → P b := by
  intro a b p
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun ha => ih (hP _ ha _ h)

/-- In a connected graph a predicate closed under adjacency that holds somewhere holds
everywhere. -/
lemma p2_conn {V : Type} {G : SimpleGraph V} (hG : G.Connected) (P : V → Prop)
    (hP : ∀ v, P v → ∀ r, G.Adj v r → P r) (a : V) (ha : P a) (b : V) : P b := by
  obtain ⟨p⟩ := hG.preconnected a b
  exact p2_closed P hP p ha

/-- Arithmetic core of the degree count. -/
lemma p2_sum_two {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : ∀ v, 2 ≤ d v)
    (he : ∀ v, Even (d v)) (hs : ∑ v, d v = 2 * n + 2) :
    ∃ c, d c = 4 ∧ ∀ v, v ≠ c → d v = 2 := by
  have h1 : ∃ c, d c ≠ 2 := by
    by_contra hcon
    have hall : ∀ v, d v = 2 := fun v => by
      by_contra hv
      exact hcon ⟨v, hv⟩
    have h2 : ∑ v, d v = 2 * n := by
      rw [Finset.sum_congr rfl (fun v _ => hall v), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  obtain ⟨c, hc⟩ := h1
  have hc4 : 4 ≤ d c := by
    obtain ⟨k, hk⟩ := he c
    have := hd c
    omega
  have key : ∀ v, v ≠ c → d c + d v + 2 * (n - 2) ≤ 2 * n + 2 := by
    intro v hv
    have e1 : d c + ∑ x ∈ Finset.univ.erase c, d x = ∑ x, d x :=
      Finset.add_sum_erase _ _ (Finset.mem_univ c)
    have hvm : v ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
    have e2 : d v + ∑ x ∈ (Finset.univ.erase c).erase v, d x
        = ∑ x ∈ Finset.univ.erase c, d x :=
      Finset.add_sum_erase _ _ hvm
    have e3 : ∑ _x ∈ (Finset.univ.erase c).erase v, 2
        ≤ ∑ x ∈ (Finset.univ.erase c).erase v, d x :=
      Finset.sum_le_sum (fun x _ => hd x)
    have e4 : ((Finset.univ.erase c).erase v).card = n - 1 - 1 := by
      rw [Finset.card_erase_of_mem hvm, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, e4, smul_eq_mul] at e3
    omega
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨v0, hv0⟩ := exists_ne c
  refine ⟨c, ?_, ?_⟩
  · have := key v0 hv0
    have := hd v0
    omega
  · intro v hv
    have := key v hv
    have := hd v
    omega

/-- Step 1: one vertex has four neighbours and all the others have two. -/
lemma p2_deg {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)} (h : InS G) :
    ∃ c, (G.neighborSet c).ncard = 4 ∧ ∀ v, v ≠ c → (G.neighborSet v).ncard = 2 := by
  classical
  unfold InS at h
  obtain ⟨hconn, heven, hedges⟩ := h
  have e1 : ∀ v, (G.neighborSet v).ncard = G.degree v := fun v =>
    Set.ncard_eq_toFinset_card' (G.neighborSet v)
  have e2 : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' G.edgeSet
  have hsum : ∑ v, (G.neighborSet v).ncard = 2 * n + 2 := by
    have h3 := G.sum_degrees_eq_twice_card_edges
    rw [← e2, hedges] at h3
    exact (Finset.sum_congr rfl (fun v _ => e1 v)).trans (h3.trans (by omega))
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hpos : ∀ v, 2 ≤ (G.neighborSet v).ncard := by
    intro v
    have h1 : 0 < G.degree v := hconn.preconnected.degree_pos_of_nontrivial v
    rw [← e1 v] at h1
    obtain ⟨k, hk⟩ := heven v
    omega
  exact p2_sum_two (by omega) (fun v => (G.neighborSet v).ncard) hpos heven hsum

/-- A vertex with two neighbours has a neighbour different from a given one. -/
lemma p2_other {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (p : Fin n)
    (h : (G.neighborSet v).ncard = 2) : ∃ q, q ≠ p ∧ G.Adj v q := by
  obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.mp h
  have hx : G.Adj v x := by
    have hm : x ∈ G.neighborSet v := by
      rw [hs]
      exact Set.mem_insert _ _
    exact hm
  have hy : G.Adj v y := by
    have hm : y ∈ G.neighborSet v := by
      rw [hs]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton y)
    exact hm
  by_cases hpx : p = x
  · exact ⟨y, fun e => hxy (hpx.symm.trans e.symm), hy⟩
  · exact ⟨x, fun e => hpx e.symm, hx⟩

/-- A vertex with two neighbours has no third one. -/
lemma p2_two {n : ℕ} {G : SimpleGraph (Fin n)} {v p q r : Fin n}
    (h : (G.neighborSet v).ncard = 2) (hp : G.Adj v p) (hq : G.Adj v q) (hpq : p ≠ q)
    (hr : G.Adj v r) : r = p ∨ r = q := by
  obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.mp h
  have hp' : p ∈ G.neighborSet v := hp
  have hq' : q ∈ G.neighborSet v := hq
  have hr' : r ∈ G.neighborSet v := hr
  rw [hs] at hp' hq' hr'
  have hp2 : p = x ∨ p = y := hp'
  have hq2 : q = x ∨ q = y := hq'
  have hr2 : r = x ∨ r = y := hr'
  rcases hp2 with e1 | e1 <;> rcases hq2 with e2 | e2 <;> rcases hr2 with e3 | e3 <;>
    first
      | exact absurd (e1.trans e2.symm) hpq
      | exact Or.inl (e3.trans e1.symm)
      | exact Or.inr (e3.trans e2.symm)

/-- A vertex with four neighbours has one outside any given pair. -/
lemma p2_third {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n}
    (h4 : (G.neighborSet c).ncard = 4) (a b : Fin n) :
    ∃ y, G.Adj c y ∧ y ≠ a ∧ y ≠ b := by
  have hlt : (↑({a, b} : Finset (Fin n)) : Set (Fin n)).ncard < (G.neighborSet c).ncard := by
    rw [Set.ncard_coe_finset, h4]
    have := Finset.card_le_two (a := a) (b := b)
    omega
  obtain ⟨y, hy, hny⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
  refine ⟨y, hy, ?_, ?_⟩
  · intro e
    apply hny
    rw [e]
    simp
  · intro e
    apply hny
    rw [e]
    simp

/-- A vertex with four neighbours has no fifth one. -/
lemma p2_four {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n}
    (h4 : (G.neighborSet c).ncard = 4) {p1 p2 p3 p4 r : Fin n}
    (a1 : G.Adj c p1) (a2 : G.Adj c p2) (a3 : G.Adj c p3) (a4 : G.Adj c p4)
    (d12 : p1 ≠ p2) (d13 : p1 ≠ p3) (d14 : p1 ≠ p4) (d23 : p2 ≠ p3) (d24 : p2 ≠ p4)
    (d34 : p3 ≠ p4) (hr : G.Adj c r) : r = p1 ∨ r = p2 ∨ r = p3 ∨ r = p4 := by
  by_contra hcon
  have r1 : r ≠ p1 := fun e => hcon (Or.inl e)
  have r2 : r ≠ p2 := fun e => hcon (Or.inr (Or.inl e))
  have r3 : r ≠ p3 := fun e => hcon (Or.inr (Or.inr (Or.inl e)))
  have r4 : r ≠ p4 := fun e => hcon (Or.inr (Or.inr (Or.inr e)))
  have hsub : (↑({r, p1, p2, p3, p4} : Finset (Fin n)) : Set (Fin n)) ⊆ G.neighborSet c := by
    intro z hz
    have hz2 : z ∈ ({r, p1, p2, p3, p4} : Finset (Fin n)) := Finset.mem_coe.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
    show G.Adj c z
    rcases hz2 with e | e | e | e | e <;> rw [e] <;> assumption
  have e4 : ({p3, p4} : Finset (Fin n)).card = 2 := Finset.card_pair d34
  have e3 : ({p2, p3, p4} : Finset (Fin n)).card = 3 := by
    have := Finset.card_insert_of_notMem
      (show p2 ∉ ({p3, p4} : Finset (Fin n)) by simp [d23, d24])
    omega
  have e2 : ({p1, p2, p3, p4} : Finset (Fin n)).card = 4 := by
    have := Finset.card_insert_of_notMem
      (show p1 ∉ ({p2, p3, p4} : Finset (Fin n)) by simp [d12, d13, d14])
    omega
  have e1 : ({r, p1, p2, p3, p4} : Finset (Fin n)).card = 5 := by
    have := Finset.card_insert_of_notMem
      (show r ∉ ({p1, p2, p3, p4} : Finset (Fin n)) by simp [r1, r2, r3, r4])
    omega
  have h5 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, e1, h4] at h5
  omega

/-- An injective and surjective enumeration `g 0, ..., g (m-1)` of `Fin n` forces `m = n` and
is a permutation. -/
lemma p2_pack (n m : ℕ) (g : ℕ → Fin n) (hinj : ∀ a b, a < b → b < m → g a ≠ g b)
    (hsurj : ∀ v, ∃ a, a < m ∧ g a = v) :
    m = n ∧ ∃ σ : Equiv.Perm (Fin n), ∀ a : Fin n, σ a = g a.val := by
  have hbij : Function.Bijective (fun a : Fin m => g a.val) := by
    constructor
    · intro a b hab
      by_contra hne
      have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact hinj a.val b.val h b.isLt hab
      · exact hinj b.val a.val h a.isLt hab.symm
    · intro v
      obtain ⟨a, ha, hv⟩ := hsurj v
      exact ⟨⟨a, ha⟩, hv⟩
  have hmn : m = n := by
    have hcard := Fintype.card_of_bijective hbij
    simpa using hcard
  subst hmn
  exact ⟨rfl, Equiv.ofBijective _ hbij, fun a => rfl⟩

/-- The trace: start at `c`, step to `x`, then always leave by the edge not just used. -/
def p2_seq {V : Type} (o : V → V → V) (c x : V) : ℕ → V
  | 0 => c
  | 1 => x
  | (k + 2) => o (p2_seq o c x (k + 1)) (p2_seq o c x k)

lemma p2_seq_spec {V : Type} (o : V → V → V) (c x : V) :
    ∃ u : ℕ → V, u 0 = c ∧ u 1 = x ∧
      ∀ k k1 k2, k1 = k + 1 → k2 = k + 2 → u k2 = o (u k1) (u k) := by
  refine ⟨p2_seq o c x, rfl, rfl, ?_⟩
  intro k k1 k2 h1 h2
  subst h1
  subst h2
  rfl

/-- A closed trace through the centre `c` leaving along `x`: `u 0 = c`, `u 1 = x`, `u A = c`,
the vertices `u 0, ..., u (A-1)` are distinct, consecutive ones are adjacent, and every
`u j` with `0 < j < A` has only the neighbours `u (j-1)` and `u (j+1)`. -/
structure p2_Tr {n : ℕ} (G : SimpleGraph (Fin n)) (c x : Fin n) (u : ℕ → Fin n) (A : ℕ) :
    Prop where
  three : 3 ≤ A
  zero : u 0 = c
  one : u 1 = x
  last : u A = c
  nc : ∀ j, 1 ≤ j → j < A → u j ≠ c
  adj : ∀ j j1, j1 = j + 1 → j < A → G.Adj (u j) (u j1)
  inj : ∀ i j, i < j → j < A → u i ≠ u j
  nb : ∀ j j0 j1, j0 + 1 = j → j1 = j + 1 → j < A → ∀ r, G.Adj (u j) r → r = u j0 ∨ r = u j1

set_option maxHeartbeats 1000000 in
/-- Steps 2 and 3: the trace from any neighbour of the centre returns to the centre. -/
lemma p2_trace {n : ℕ} (G : SimpleGraph (Fin n)) (c x : Fin n)
    (h2 : ∀ v, v ≠ c → (G.neighborSet v).ncard = 2) (hx : G.Adj c x) :
    ∃ (u : ℕ → Fin n) (A : ℕ), p2_Tr G c x u A := by
  have hex : ∀ v p : Fin n, ∃ q, v ≠ c → G.Adj v p → q ≠ p ∧ G.Adj v q := by
    intro v p
    by_cases hv : v ≠ c ∧ G.Adj v p
    · obtain ⟨q, hq⟩ := p2_other p (h2 v hv.1)
      exact ⟨q, fun _ _ => hq⟩
    · exact ⟨v, fun e1 e2 => absurd ⟨e1, e2⟩ hv⟩
  choose o ho using hex
  obtain ⟨u, hu0, hu1, hrec⟩ := p2_seq_spec o c x
  -- consecutive terms are adjacent as long as the centre has not been met
  have hadj : ∀ k k1, k1 = k + 1 → (∀ t, 1 ≤ t → t ≤ k → u t ≠ c) → G.Adj (u k) (u k1) := by
    intro k
    induction k with
    | zero =>
      intro k1 hk1 _
      have e : u k1 = x := (congrArg u (show k1 = 1 by omega)).trans hu1
      have key : G.Adj (u 0) (u k1) := by
        rw [hu0, e]
        exact hx
      exact key
    | succ k ih =>
      intro k1 hk1 hnc
      have ih' : G.Adj (u k) (u (k + 1)) := ih (k + 1) rfl (fun t ht1 ht2 => hnc t ht1 (by omega))
      have hne : u (k + 1) ≠ c := hnc (k + 1) (by omega) (le_refl _)
      rw [hrec k (k + 1) k1 rfl (by omega)]
      exact (ho (u (k + 1)) (u k) hne ih'.symm).2
  -- the trace never turns back
  have hnb : ∀ k k2, k2 = k + 2 → (∀ t, 1 ≤ t → t ≤ k + 1 → u t ≠ c) → u k2 ≠ u k := by
    intro k k2 hk2 hnc
    have a := hadj k (k + 1) rfl (fun t ht1 ht2 => hnc t ht1 (by omega))
    rw [hrec k (k + 1) k2 rfl hk2]
    exact (ho (u (k + 1)) (u k) (hnc (k + 1) (by omega) (le_refl _)) a.symm).1
  -- no repetition before the centre is met
  have hinj : ∀ k, (∀ t, 1 ≤ t → t ≤ k → u t ≠ c) → ∀ i j, i < j → j ≤ k → u i ≠ u j := by
    intro k
    induction k with
    | zero =>
      intro _ i j hij hj
      exact absurd hj (by omega)
    | succ k ih =>
      intro hnc i j hij hj heq
      have hnc' : ∀ t, 1 ≤ t → t ≤ k → u t ≠ c := fun t ht1 ht2 => hnc t ht1 (by omega)
      have ih' := ih hnc'
      by_cases hjk : j ≤ k
      · exact ih' i j hij hjk heq
      · have hj' : j = k + 1 := by omega
        rw [hj'] at heq
        by_cases hi0 : i = 0
        · rw [hi0, hu0] at heq
          exact hnc (k + 1) (by omega) (le_refl _) heq.symm
        · have hne : u i ≠ c := hnc i (by omega) (by omega)
          have a1 : G.Adj (u i) (u (i - 1)) :=
            (hadj (i - 1) i (by omega) (fun t ht1 ht2 => hnc t ht1 (by omega))).symm
          have a2 : G.Adj (u i) (u (i + 1)) :=
            hadj i (i + 1) rfl (fun t ht1 ht2 => hnc t ht1 (by omega))
          have d12 : u (i - 1) ≠ u (i + 1) :=
            (hnb (i - 1) (i + 1) (by omega) (fun t ht1 ht2 => hnc t ht1 (by omega))).symm
          have a3 : G.Adj (u i) (u k) := by
            rw [heq]
            exact (hadj k (k + 1) rfl hnc').symm
          rcases p2_two (h2 (u i) hne) a1 a2 d12 a3 with e | e
          · exact ih' (i - 1) k (by omega) (le_refl _) e.symm
          · rcases Nat.lt_trichotomy (i + 1) k with hlt | heq2 | hgt
            · exact ih' (i + 1) k hlt (le_refl _) e.symm
            · exact hnb i (k + 1) (by omega) (fun t ht1 ht2 => hnc t ht1 (by omega)) heq.symm
            · exact G.ne_of_adj a2 ((congrArg u (show i = k by omega)).trans e)
  -- the centre is met again
  have hhit : ∃ k, 1 ≤ k ∧ u k = c := by
    by_contra hcon
    have hall : ∀ k, 1 ≤ k → u k ≠ c := fun k hk e => hcon ⟨k, hk, e⟩
    have hinj' : Function.Injective u := by
      intro i j hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hinj j (fun t ht1 _ => hall t ht1) i j hlt (le_refl _) hij
      · exact hinj i (fun t ht1 _ => hall t ht1) j i hgt (le_refl _) hij.symm
    exact not_injective_infinite_finite u hinj'
  obtain ⟨A, hA1, hAc, hAmin⟩ : ∃ A, 1 ≤ A ∧ u A = c ∧ ∀ j, 1 ≤ j → j < A → u j ≠ c := by
    classical
    exact ⟨Nat.find hhit, (Nat.find_spec hhit).1, (Nat.find_spec hhit).2,
      fun j hj1 hj2 hj3 => Nat.find_min hhit hj2 ⟨hj1, hj3⟩⟩
  have hx1 : u 1 ≠ c := by
    rw [hu1]
    exact (G.ne_of_adj hx).symm
  have hx2 : u 2 ≠ c := by
    have a : G.Adj (u 1) c := by
      rw [hu1]
      exact hx.symm
    rw [hrec 0 1 2 (by omega) (by omega), hu0]
    exact (ho (u 1) c hx1 a).1
  have hA3 : 3 ≤ A := by
    by_contra hlt
    have hA12 : A = 1 ∨ A = 2 := by omega
    rcases hA12 with e | e
    · rw [e] at hAc
      exact hx1 hAc
    · rw [e] at hAc
      exact hx2 hAc
  have hncA : ∀ k, k < A → ∀ t, 1 ≤ t → t ≤ k → u t ≠ c :=
    fun k hk t ht1 ht2 => hAmin t ht1 (by omega)
  refine ⟨u, A, hA3, hu0, hu1, hAc, hAmin, ?_, ?_, ?_⟩
  · intro j j1 hj1 hj
    exact hadj j j1 hj1 (hncA j hj)
  · intro i j hij hj
    exact hinj j (hncA j hj) i j hij (le_refl _)
  · intro j j0 j1 hj0 hj1 hj r hr
    have hne : u j ≠ c := hAmin j (by omega) hj
    have a1 : G.Adj (u j) (u j0) := (hadj j0 j (by omega) (hncA j0 (by omega))).symm
    have a2 : G.Adj (u j) (u j1) := hadj j j1 hj1 (hncA j hj)
    have d : u j0 ≠ u j1 := by
      by_cases hlast : j1 < A
      · exact hinj j1 (hncA j1 hlast) j0 j1 (by omega) (le_refl _)
      · have e1 : u j1 = c := (congrArg u (show j1 = A by omega)).trans hAc
        rw [e1]
        exact hAmin j0 (by omega) (by omega)
    exact p2_two (h2 (u j) hne) a1 a2 d hr

set_option maxHeartbeats 2000000 in
/-- Steps 4 to 6: two traces cover the graph and give the labelling; the template edges are
edges of `G`. -/
lemma p2_struct {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (c : Fin n)
    (h4 : (G.neighborSet c).ncard = 4) (h2 : ∀ v, v ≠ c → (G.neighborSet v).ncard = 2) :
    ∃ (i : ℕ) (σ : Equiv.Perm (Fin n)), 2 ≤ i ∧ i + 3 ≤ n ∧
      (∀ a : Fin n, a.val = i → σ a = c) ∧
      ∀ a b : Fin n, TAdj n i a b → G.Adj (σ a) (σ b) := by
  obtain ⟨x, hx, -, -⟩ := p2_third h4 c c
  obtain ⟨u, A, ⟨hA3, hu0, hu1, huA, hunc, huadj, huinj, hunb⟩⟩ := p2_trace G c x h2 hx
  have hxA : G.Adj c (u (A - 1)) := by
    have hlast := huadj (A - 1) A (by omega) (by omega)
    rw [huA] at hlast
    exact hlast.symm
  have hxx : x ≠ u (A - 1) := fun e => huinj 1 (A - 1) (by omega) (by omega) (hu1.trans e)
  obtain ⟨y, hy, hy1, hy2⟩ := p2_third h4 x (u (A - 1))
  obtain ⟨w, B, ⟨hB3, hw0, hw1, hwB, hwnc, hwadj, hwinj, hwnb⟩⟩ := p2_trace G c y h2 hy
  have hyB : G.Adj c (w (B - 1)) := by
    have hlast := hwadj (B - 1) B (by omega) (by omega)
    rw [hwB] at hlast
    exact hlast.symm
  have hyy : y ≠ w (B - 1) := fun e => hwinj 1 (B - 1) (by omega) (by omega) (hw1.trans e)
  -- the two traces only share the centre
  have hdisj : ∀ k, k < B → ∀ j, 1 ≤ j → j < A → u j ≠ w k := by
    intro k
    induction k with
    | zero =>
      intro _ j hj1 hj2 heq
      exact hunc j hj1 hj2 (heq.trans hw0)
    | succ k ih =>
      intro hk j hj1 hj2 heq
      have ih' := ih (by omega)
      have a : G.Adj (u j) (w k) := by
        rw [heq]
        exact (hwadj k (k + 1) rfl (by omega)).symm
      rcases hunb j (j - 1) (j + 1) (by omega) rfl hj2 (w k) a with e | e
      · by_cases hj : 2 ≤ j
        · exact ih' (j - 1) (by omega) (by omega) e.symm
        · have e0 : u (j - 1) = c := (congrArg u (show j - 1 = 0 by omega)).trans hu0
          by_cases hk0 : k = 0
          · have e1 : u j = x := (congrArg u (show j = 1 by omega)).trans hu1
            have e2 : w (k + 1) = y := (congrArg w (show k + 1 = 1 by omega)).trans hw1
            exact hy1 (e2.symm.trans (heq.symm.trans e1))
          · exact hwnc k (by omega) (by omega) (e.trans e0)
      · by_cases hj : j + 1 < A
        · exact ih' (j + 1) (by omega) hj e.symm
        · have e0 : u (j + 1) = c := (congrArg u (show j + 1 = A by omega)).trans huA
          by_cases hk0 : k = 0
          · have e1 : u j = u (A - 1) := congrArg u (show j = A - 1 by omega)
            have e2 : w (k + 1) = y := (congrArg w (show k + 1 = 1 by omega)).trans hw1
            exact hy2 (e2.symm.trans (heq.symm.trans e1))
          · exact hwnc k (by omega) (by omega) (e.trans e0)
  have hd1 : x ≠ w (B - 1) :=
    fun e => hdisj (B - 1) (by omega) 1 (le_refl _) (by omega) (hu1.trans e)
  have hd2 : u (A - 1) ≠ w (B - 1) := hdisj (B - 1) (by omega) (A - 1) (by omega) (by omega)
  have hcn : ∀ r, G.Adj c r → r = x ∨ r = u (A - 1) ∨ r = y ∨ r = w (B - 1) := fun r hr =>
    p2_four h4 hx hxA hy hyB hxx hy1.symm hd1 hy2.symm hd2 hyy hr
  -- the union of the two traces is closed under adjacency
  have hc' : ∀ r, G.Adj c r → ((∃ j, j < A ∧ u j = r) ∨ (∃ k, k < B ∧ w k = r)) := by
    intro r hr
    rcases hcn r hr with e | e | e | e
    · exact Or.inl ⟨1, by omega, hu1.trans e.symm⟩
    · exact Or.inl ⟨A - 1, by omega, e.symm⟩
    · exact Or.inr ⟨1, by omega, hw1.trans e.symm⟩
    · exact Or.inr ⟨B - 1, by omega, e.symm⟩
  have hclosed : ∀ v, ((∃ j, j < A ∧ u j = v) ∨ (∃ k, k < B ∧ w k = v)) →
      ∀ r, G.Adj v r → ((∃ j, j < A ∧ u j = r) ∨ (∃ k, k < B ∧ w k = r)) := by
    intro v hv r hr
    rcases hv with ⟨j, hj, hjv⟩ | ⟨k, hk, hkv⟩
    · rw [← hjv] at hr
      by_cases hj0 : j = 0
      · have e : u j = c := (congrArg u hj0).trans hu0
        rw [e] at hr
        exact hc' r hr
      · rcases hunb j (j - 1) (j + 1) (by omega) rfl hj r hr with e | e
        · exact Or.inl ⟨j - 1, by omega, e.symm⟩
        · by_cases hj1 : j + 1 < A
          · exact Or.inl ⟨j + 1, hj1, e.symm⟩
          · exact Or.inl ⟨0, by omega, hu0.trans (huA.symm.trans
              ((congrArg u (show A = j + 1 by omega)).trans e.symm))⟩
    · rw [← hkv] at hr
      by_cases hk0 : k = 0
      · have e : w k = c := (congrArg w hk0).trans hw0
        rw [e] at hr
        exact hc' r hr
      · rcases hwnb k (k - 1) (k + 1) (by omega) rfl hk r hr with e | e
        · exact Or.inr ⟨k - 1, by omega, e.symm⟩
        · by_cases hk1 : k + 1 < B
          · exact Or.inr ⟨k + 1, hk1, e.symm⟩
          · exact Or.inr ⟨0, by omega, hw0.trans (hwB.symm.trans
              ((congrArg w (show B = k + 1 by omega)).trans e.symm))⟩
  have hP0 : (∃ j, j < A ∧ u j = c) ∨ (∃ k, k < B ∧ w k = c) := Or.inl ⟨0, by omega, hu0⟩
  have hall : ∀ v, (∃ j, j < A ∧ u j = v) ∨ (∃ k, k < B ∧ w k = v) :=
    p2_conn hconn (fun v => (∃ j, j < A ∧ u j = v) ∨ (∃ k, k < B ∧ w k = v)) hclosed c hP0
  -- the labelling
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℕ → Fin n, (∀ a b, b = a + 1 → b < A → g a = u b) ∧
      (∀ a b, b + A = a + 1 → g a = w b) := by
    refine ⟨fun a => if a + 1 < A then u (a + 1) else w (a + 1 - A), ?_, ?_⟩
    · intro a b hb hlt
      subst hb
      exact if_pos hlt
    · intro a b hb
      have hb' : b = a + 1 - A := by omega
      subst hb'
      exact if_neg (by omega)
  have hgc : ∀ a, a + 1 = A → g a = c := fun a ha => (hg2 a 0 (by omega)).trans hw0
  have hginj : ∀ a b, a < b → b < A + B - 1 → g a ≠ g b := by
    intro a b hab hb
    by_cases hbA : b + 1 < A
    · rw [hg1 a (a + 1) rfl (by omega), hg1 b (b + 1) rfl hbA]
      exact huinj (a + 1) (b + 1) (by omega) hbA
    · by_cases haA : a + 1 < A
      · rw [hg1 a (a + 1) rfl haA, hg2 b (b + 1 - A) (by omega)]
        exact hdisj (b + 1 - A) (by omega) (a + 1) (by omega) haA
      · rw [hg2 a (a + 1 - A) (by omega), hg2 b (b + 1 - A) (by omega)]
        exact hwinj (a + 1 - A) (b + 1 - A) (by omega) (by omega)
  have hgsurj : ∀ v, ∃ a, a < A + B - 1 ∧ g a = v := by
    intro v
    rcases hall v with ⟨j, hj, hjv⟩ | ⟨k, hk, hkv⟩
    · by_cases hj0 : j = 0
      · exact ⟨A - 1, by omega, (hgc (A - 1) (by omega)).trans
          (hu0.symm.trans ((congrArg u hj0.symm).trans hjv))⟩
      · exact ⟨j - 1, by omega, (hg1 (j - 1) j (by omega) hj).trans hjv⟩
    · exact ⟨A - 1 + k, by omega, (hg2 (A - 1 + k) k (by omega)).trans hkv⟩
  obtain ⟨hmn, σ, hσ⟩ := p2_pack n (A + B - 1) g hginj hgsurj
  -- the template edges
  have hgadj : ∀ a b, b = a + 1 → b < n → G.Adj (g a) (g b) := by
    intro a b hb hbn
    by_cases hbA : b < A
    · rw [hg1 a b hb hbA]
      by_cases hbA2 : b + 1 < A
      · rw [hg1 b (b + 1) rfl hbA2]
        exact huadj b (b + 1) rfl hbA
      · rw [hgc b (by omega)]
        have hlast := huadj b A (by omega) hbA
        rw [huA] at hlast
        exact hlast
    · rw [hg2 a (a + 1 - A) (by omega), hg2 b (a + 1 - A + 1) (by omega)]
      exact hwadj (a + 1 - A) (a + 1 - A + 1) rfl (by omega)
  have hg0 : G.Adj c (g 0) := by
    rw [hg1 0 1 (by omega) (by omega), hu1]
    exact hx
  have hglast : ∀ b, b + 1 = n → G.Adj c (g b) := by
    intro b hb
    rw [hg2 b (B - 1) (by omega)]
    exact hyB
  refine ⟨A - 1, σ, by omega, by omega, ?_, ?_⟩
  · intro a ha
    rw [hσ a]
    exact hgc a.val (by omega)
  · intro a b hab
    rw [hσ a, hσ b]
    have ha := a.isLt
    have hb := b.isLt
    unfold TAdj at hab
    rcases hab with h | h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
    · exact hgadj a.val b.val h.symm hb
    · exact (hgadj b.val a.val h.symm ha).symm
    · rw [hgc a.val (by omega), h']
      exact hg0
    · rw [hgc a.val (by omega)]
      exact hglast b.val h'
    · rw [hgc b.val (by omega), h']
      exact hg0.symm
    · rw [hgc b.val (by omega)]
      exact (hglast a.val h').symm

/-- The four template neighbours of the centre label. -/
lemma p2_tnc {n i : ℕ} (hi2 : 2 ≤ i) (hi3 : i + 3 ≤ n) (a : Fin n) (hai : a.val = i) :
    ∃ p1 p2 p3 p4 : Fin n, p1.val ≠ p2.val ∧ p1.val ≠ p3.val ∧ p1.val ≠ p4.val ∧
      p2.val ≠ p3.val ∧ p2.val ≠ p4.val ∧ p3.val ≠ p4.val ∧
      TAdj n i a p1 ∧ TAdj n i a p2 ∧ TAdj n i a p3 ∧ TAdj n i a p4 := by
  obtain ⟨p1, hp1⟩ : ∃ p : Fin n, p.val = i - 1 := ⟨⟨i - 1, by omega⟩, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p : Fin n, p.val = i + 1 := ⟨⟨i + 1, by omega⟩, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p : Fin n, p.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p : Fin n, p.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  refine ⟨p1, p2, p3, p4, by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_⟩
  · unfold TAdj
    omega
  · unfold TAdj
    omega
  · unfold TAdj
    omega
  · unfold TAdj
    omega

/-- Two distinct template neighbours of any label. -/
lemma p2_tnb {n i : ℕ} (hi2 : 2 ≤ i) (hi3 : i + 3 ≤ n) (a : Fin n) :
    ∃ p1 p2 : Fin n, p1.val ≠ p2.val ∧ TAdj n i a p1 ∧ TAdj n i a p2 := by
  have ha := a.isLt
  by_cases h0 : a.val = 0
  · obtain ⟨p1, hp1⟩ : ∃ p : Fin n, p.val = i := ⟨⟨i, by omega⟩, rfl⟩
    obtain ⟨p2, hp2⟩ : ∃ p : Fin n, p.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    refine ⟨p1, p2, by omega, ?_, ?_⟩
    · unfold TAdj
      omega
    · unfold TAdj
      omega
  · by_cases h1 : a.val + 1 = n
    · obtain ⟨p1, hp1⟩ : ∃ p : Fin n, p.val = i := ⟨⟨i, by omega⟩, rfl⟩
      obtain ⟨p2, hp2⟩ : ∃ p : Fin n, p.val = a.val - 1 := ⟨⟨a.val - 1, by omega⟩, rfl⟩
      refine ⟨p1, p2, by omega, ?_, ?_⟩
      · unfold TAdj
        omega
      · unfold TAdj
        omega
    · obtain ⟨p1, hp1⟩ : ∃ p : Fin n, p.val = a.val - 1 := ⟨⟨a.val - 1, by omega⟩, rfl⟩
      obtain ⟨p2, hp2⟩ : ∃ p : Fin n, p.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
      refine ⟨p1, p2, by omega, ?_, ?_⟩
      · unfold TAdj
        omega
      · unfold TAdj
        omega

/-- Step 7: since the degrees are 4 and 2, the template edges are all the edges. -/
lemma p2_final {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n)
    (h4 : (G.neighborSet c).ncard = 4) (h2 : ∀ v, v ≠ c → (G.neighborSet v).ncard = 2)
    (i : ℕ) (σ : Equiv.Perm (Fin n)) (hi2 : 2 ≤ i) (hi3 : i + 3 ≤ n)
    (hc : ∀ a : Fin n, a.val = i → σ a = c)
    (hT : ∀ a b : Fin n, TAdj n i a b → G.Adj (σ a) (σ b)) : IsFig G i σ := by
  unfold IsFig
  refine ⟨hi2, hi3, fun a b => ⟨fun hab => ?_, hT a b⟩⟩
  have hne : ∀ p q : Fin n, p.val ≠ q.val → σ p ≠ σ q :=
    fun p q hpq e => hpq (congrArg Fin.val (σ.injective e))
  by_cases hai : a.val = i
  · obtain ⟨p1, p2, p3, p4, d12, d13, d14, d23, d24, d34, t1, t2, t3, t4⟩ :=
      p2_tnc hi2 hi3 a hai
    have hca : σ a = c := hc a hai
    have a1 := hT a p1 t1
    have a2 := hT a p2 t2
    have a3 := hT a p3 t3
    have a4 := hT a p4 t4
    rw [hca] at hab a1 a2 a3 a4
    rcases p2_four h4 a1 a2 a3 a4 (hne p1 p2 d12) (hne p1 p3 d13) (hne p1 p4 d14)
      (hne p2 p3 d23) (hne p2 p4 d24) (hne p3 p4 d34) hab with e | e | e | e
    · rw [σ.injective e]
      exact t1
    · rw [σ.injective e]
      exact t2
    · rw [σ.injective e]
      exact t3
    · rw [σ.injective e]
      exact t4
  · have hac : σ a ≠ c := by
      intro e
      obtain ⟨q, hq⟩ : ∃ p : Fin n, p.val = i := ⟨⟨i, by omega⟩, rfl⟩
      have haq : a = q := σ.injective (e.trans (hc q hq).symm)
      exact hai ((congrArg Fin.val haq).trans hq)
    obtain ⟨p1, p2, d12, t1, t2⟩ := p2_tnb hi2 hi3 a
    rcases p2_two (h2 (σ a) hac) (hT a p1 t1) (hT a p2 t2) (hne p1 p2 d12) hab with e | e
    · rw [σ.injective e]
      exact t1
    · rw [σ.injective e]
      exact t2

/-- Part 2. -/
theorem exists_isFig {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)} (h : InS G) :
    ∃ (i : ℕ) (σ : Equiv.Perm (Fin n)), IsFig G i σ := by
  obtain ⟨c, h4, h2⟩ := p2_deg hn h
  have hconn : G.Connected := by
    unfold InS at h
    exact h.1
  obtain ⟨i, σ, hi2, hi3, hc, hT⟩ := p2_struct G hconn c h4 h2
  exact ⟨i, σ, p2_final G c h4 h2 i σ hi2 hi3 hc hT⟩


-- Template adjacency on natural numbers

/-- The template adjacency written on natural numbers. -/
def p3_NAdj (n i a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = i ∧ (b = 0 ∨ b + 1 = n)) ∨ (b = i ∧ (a = 0 ∨ a + 1 = n))

-- Walks leaving the centre
--
-- A walk `w 0, w 1, ..., w L` in the template with centre `i` that starts at the centre, never
-- steps back and never returns to the centre is determined by `w 1`.

lemma p3_walkA {n i L : ℕ} {w : ℕ → ℕ}
    (h0 : w 0 = i)
    (hadj : ∀ k, k < L → p3_NAdj n i (w k) (w (k + 1)))
    (hne2 : ∀ k, k + 2 ≤ L → w k ≠ w (k + 2))
    (hnc : ∀ k, 1 ≤ k → k ≤ L → w k ≠ i)
    (h1 : w 1 + 1 = i) : ∀ k, k ≤ L → w k + k = i := by
  have key : ∀ k, (k ≤ L → w k + k = i) ∧ (k + 1 ≤ L → w (k + 1) + (k + 1) = i) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · omega
      · exact h1
    | succ k ih =>
      refine ⟨ih.2, fun hk => ?_⟩
      have a1 : w k + k = i := ih.1 (by omega)
      have a2 : w (k + 1) + (k + 1) = i := ih.2 (by omega)
      have a3 : p3_NAdj n i (w (k + 1)) (w (k + 1 + 1)) := hadj (k + 1) (by omega)
      have a4 : w k ≠ w (k + 1 + 1) := hne2 k (by omega)
      have a5 : w (k + 1 + 1) ≠ i := hnc (k + 1 + 1) (by omega) (by omega)
      unfold p3_NAdj at a3
      omega
  exact fun k hk => (key k).1 hk

lemma p3_walkB {n i L : ℕ} {w : ℕ → ℕ} (hi : 2 ≤ i)
    (hadj : ∀ k, k < L → p3_NAdj n i (w k) (w (k + 1)))
    (hne2 : ∀ k, k + 2 ≤ L → w k ≠ w (k + 2))
    (hnc : ∀ k, 1 ≤ k → k ≤ L → w k ≠ i)
    (h1 : w 1 = 0) : ∀ k, 1 ≤ k → k ≤ L → w k + 1 = k := by
  have key : ∀ k, (k + 1 ≤ L → w (k + 1) = k) ∧ (k + 2 ≤ L → w (k + 2) = k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => h1, fun hk => ?_⟩
      have a3 : p3_NAdj n i (w 1) (w 2) := hadj 1 (by omega)
      have a5 : w 2 ≠ i := hnc 2 (by omega) (by omega)
      show w 2 = 1
      unfold p3_NAdj at a3
      omega
    | succ k ih =>
      refine ⟨ih.2, fun hk => ?_⟩
      have a1 : w (k + 1) = k := ih.1 (by omega)
      have a2 : w (k + 2) = k + 1 := ih.2 (by omega)
      have a3 : p3_NAdj n i (w (k + 2)) (w (k + 3)) := hadj (k + 2) (by omega)
      have a4 : w (k + 1) ≠ w (k + 3) := hne2 (k + 1) (by omega)
      have a5 : w (k + 3) ≠ i := hnc (k + 3) (by omega) (by omega)
      have a6 : w (k + 2) ≠ i := hnc (k + 2) (by omega) (by omega)
      show w (k + 3) = k + 2
      unfold p3_NAdj at a3
      omega
  intro k hk1 hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e := (key m).1 hk
  omega

lemma p3_walkC {n i L : ℕ} {w : ℕ → ℕ}
    (h0 : w 0 = i)
    (hadj : ∀ k, k < L → p3_NAdj n i (w k) (w (k + 1)))
    (hne2 : ∀ k, k + 2 ≤ L → w k ≠ w (k + 2))
    (hnc : ∀ k, 1 ≤ k → k ≤ L → w k ≠ i)
    (h1 : w 1 = i + 1) : ∀ k, k ≤ L → w k = i + k := by
  have key : ∀ k, (k ≤ L → w k = i + k) ∧ (k + 1 ≤ L → w (k + 1) = i + (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => h0, fun _ => h1⟩
    | succ k ih =>
      refine ⟨ih.2, fun hk => ?_⟩
      have a1 : w k = i + k := ih.1 (by omega)
      have a2 : w (k + 1) = i + (k + 1) := ih.2 (by omega)
      have a3 : p3_NAdj n i (w (k + 1)) (w (k + 1 + 1)) := hadj (k + 1) (by omega)
      have a4 : w k ≠ w (k + 1 + 1) := hne2 k (by omega)
      have a5 : w (k + 1 + 1) ≠ i := hnc (k + 1 + 1) (by omega) (by omega)
      unfold p3_NAdj at a3
      omega
  exact fun k hk => (key k).1 hk

lemma p3_walkD {n i L : ℕ} {w : ℕ → ℕ} (hin : i + 3 ≤ n) (hlt : ∀ k, w k < n)
    (hadj : ∀ k, k < L → p3_NAdj n i (w k) (w (k + 1)))
    (hne2 : ∀ k, k + 2 ≤ L → w k ≠ w (k + 2))
    (hnc : ∀ k, 1 ≤ k → k ≤ L → w k ≠ i)
    (h1 : w 1 + 1 = n) : ∀ k, 1 ≤ k → k ≤ L → w k + k = n := by
  have key : ∀ k, (k + 1 ≤ L → w (k + 1) + (k + 1) = n) ∧
      (k + 2 ≤ L → w (k + 2) + (k + 2) = n) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => h1, fun hk => ?_⟩
      have a3 : p3_NAdj n i (w 1) (w 2) := hadj 1 (by omega)
      have a5 : w 2 ≠ i := hnc 2 (by omega) (by omega)
      have a6 : w 2 < n := hlt 2
      show w 2 + 2 = n
      unfold p3_NAdj at a3
      omega
    | succ k ih =>
      refine ⟨ih.2, fun hk => ?_⟩
      have a1 : w (k + 1) + (k + 1) = n := ih.1 (by omega)
      have a2 : w (k + 2) + (k + 2) = n := ih.2 (by omega)
      have a3 : p3_NAdj n i (w (k + 2)) (w (k + 3)) := hadj (k + 2) (by omega)
      have a4 : w (k + 1) ≠ w (k + 3) := hne2 (k + 1) (by omega)
      have a5 : w (k + 3) ≠ i := hnc (k + 3) (by omega) (by omega)
      have a6 : w (k + 2) ≠ i := hnc (k + 2) (by omega) (by omega)
      show w (k + 3) + (k + 3) = n
      unfold p3_NAdj at a3
      omega
  intro k hk1 hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (key m).1 hk

/-- Length of the walk around a cycle, as a function of its first step. -/
def p3_len (n i x : ℕ) : ℕ := if x + 1 = i ∨ x = 0 then i else n - 1 - i

/-- Position after `k` steps, as a function of the first step `x`. -/
def p3_pos (n i x k : ℕ) : ℕ :=
  if x + 1 = i then i - k else if x = 0 then k - 1 else if x = i + 1 then i + k else n - k

lemma p3_walk_class {n i L : ℕ} {w : ℕ → ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) (hL : 2 ≤ L)
    (h0 : w 0 = i) (hlt : ∀ k, w k < n)
    (hadj : ∀ k, k < L → p3_NAdj n i (w k) (w (k + 1)))
    (hne2 : ∀ k, k + 2 ≤ L → w k ≠ w (k + 2))
    (hnc : ∀ k, 1 ≤ k → k ≤ L → w k ≠ i)
    (hend : p3_NAdj n i (w L) i) :
    (w 1 + 1 = i ∨ w 1 = 0 ∨ w 1 = i + 1 ∨ w 1 + 1 = n) ∧ L = p3_len n i (w 1) ∧
      ∀ k, 1 ≤ k → k ≤ L → w k = p3_pos n i (w 1) k := by
  have b0 : p3_NAdj n i (w 0) (w 1) := hadj 0 (by omega)
  have b1 : w 1 ≠ i := hnc 1 (by omega) (by omega)
  have hcase : w 1 + 1 = i ∨ w 1 = 0 ∨ w 1 = i + 1 ∨ w 1 + 1 = n := by
    unfold p3_NAdj at b0
    omega
  refine ⟨hcase, ?_⟩
  unfold p3_NAdj at hend
  rcases hcase with h1 | h1 | h1 | h1
  · have hA := p3_walkA h0 hadj hne2 hnc h1
    have e := hA L le_rfl
    have hLi : L = i := by omega
    refine ⟨?_, fun k hk1 hk => ?_⟩
    · unfold p3_len
      split_ifs <;> omega
    · have e2 := hA k hk
      unfold p3_pos
      rw [if_pos h1]
      omega
  · have hB := p3_walkB hi hadj hne2 hnc h1
    have e := hB L (by omega) le_rfl
    have hLle : L ≤ i := by
      by_contra hc
      have c1 := hB (i + 1) (by omega) (by omega)
      have c2 := hnc (i + 1) (by omega) (by omega)
      omega
    have hLi : L = i := by omega
    refine ⟨?_, fun k hk1 hk => ?_⟩
    · unfold p3_len
      split_ifs <;> omega
    · have e2 := hB k hk1 hk
      unfold p3_pos
      split_ifs <;> omega
  · have hC := p3_walkC h0 hadj hne2 hnc h1
    have e := hC L le_rfl
    have hLi : L + i + 1 = n := by omega
    refine ⟨?_, fun k hk1 hk => ?_⟩
    · unfold p3_len
      split_ifs <;> omega
    · have e2 := hC k hk
      unfold p3_pos
      split_ifs <;> omega
  · have hD := p3_walkD hin hlt hadj hne2 hnc h1
    have e := hD L (by omega) le_rfl
    have hLlt : L + i < n := by
      by_contra hc
      have c1 := hD (n - i) (by omega) (by omega)
      have c2 := hnc (n - i) (by omega) (by omega)
      omega
    have hLi : L + i + 1 = n := by omega
    refine ⟨?_, fun k hk1 hk => ?_⟩
    · unfold p3_len
      split_ifs <;> omega
    · have e2 := hD k hk1 hk
      unfold p3_pos
      split_ifs <;> omega

-- A permutation as a function on natural numbers

/-- The values of a permutation of `Fin n`, as a function on natural numbers. -/
def p3_g {n : ℕ} (τ : Equiv.Perm (Fin n)) (m : ℕ) : ℕ :=
  if h : m < n then (τ ⟨m, h⟩).val else 0

lemma p3_g_of_lt {n : ℕ} (τ : Equiv.Perm (Fin n)) {m : ℕ} (h : m < n) :
    p3_g τ m = (τ ⟨m, h⟩).val := by
  unfold p3_g
  exact dif_pos h

lemma p3_g_lt {n : ℕ} (hn : 0 < n) (τ : Equiv.Perm (Fin n)) (m : ℕ) : p3_g τ m < n := by
  unfold p3_g
  split_ifs with h
  · exact (τ ⟨m, h⟩).isLt
  · exact hn

lemma p3_g_val {n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin n) : p3_g τ a.val = (τ a).val :=
  p3_g_of_lt τ a.isLt

lemma p3_g_inj {n : ℕ} (τ : Equiv.Perm (Fin n)) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : p3_g τ a = p3_g τ b) : a = b := by
  rw [p3_g_of_lt τ ha, p3_g_of_lt τ hb] at h
  have h2 := τ.injective (Fin.ext h)
  exact congrArg Fin.val h2

lemma p3_g_adj {n i j : ℕ} {τ : Equiv.Perm (Fin n)}
    (hM : ∀ a b : Fin n, TAdj n i (τ a) (τ b) ↔ TAdj n j a b) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    p3_NAdj n i (p3_g τ a) (p3_g τ b) ↔ p3_NAdj n j a b := by
  rw [p3_g_of_lt τ ha, p3_g_of_lt τ hb]
  exact hM ⟨a, ha⟩ ⟨b, hb⟩

/-- Only the centre has three distinct neighbours. -/
lemma p3_center {n i x a b c : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : p3_NAdj n i x a) (h2 : p3_NAdj n i x b) (h3 : p3_NAdj n i x c) : x = i := by
  unfold p3_NAdj at h1 h2 h3
  by_contra hx
  have k1 : a = x + 1 ∨ a + 1 = x ∨ (a = i ∧ (x = 0 ∨ x + 1 = n)) := by omega
  have k2 : b = x + 1 ∨ b + 1 = x ∨ (b = i ∧ (x = 0 ∨ x + 1 = n)) := by omega
  have k3 : c = x + 1 ∨ c + 1 = x ∨ (c = i ∧ (x = 0 ∨ x + 1 = n)) := by omega
  clear h1 h2 h3
  omega

lemma p3_g_center {n i j : ℕ} {τ : Equiv.Perm (Fin n)} (hi : 2 ≤ i) (hin : i + 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j + 3 ≤ n)
    (hM : ∀ a b : Fin n, TAdj n i (τ a) (τ b) ↔ TAdj n j a b) : p3_g τ j = i := by
  have hn : 0 < n := by omega
  have e1 : p3_NAdj n i (p3_g τ j) (p3_g τ (j - 1)) :=
    (p3_g_adj hM (a := j) (b := j - 1) (by omega) (by omega)).2 (by unfold p3_NAdj; omega)
  have e2 : p3_NAdj n i (p3_g τ j) (p3_g τ (j + 1)) :=
    (p3_g_adj hM (a := j) (b := j + 1) (by omega) (by omega)).2 (by unfold p3_NAdj; omega)
  have e3 : p3_NAdj n i (p3_g τ j) (p3_g τ 0) :=
    (p3_g_adj hM (a := j) (b := 0) (by omega) (by omega)).2 (by unfold p3_NAdj; omega)
  have d1 : p3_g τ (j - 1) ≠ p3_g τ (j + 1) := fun h => by
    have e := p3_g_inj τ (a := j - 1) (b := j + 1) (by omega) (by omega) h
    omega
  have d2 : p3_g τ (j - 1) ≠ p3_g τ 0 := fun h => by
    have e := p3_g_inj τ (a := j - 1) (b := 0) (by omega) (by omega) h
    omega
  have d3 : p3_g τ (j + 1) ≠ p3_g τ 0 := fun h => by
    have e := p3_g_inj τ (a := j + 1) (b := 0) (by omega) (by omega) h
    omega
  exact p3_center hi hin (p3_g_lt hn τ _) (p3_g_lt hn τ _) (p3_g_lt hn τ _) d1 d2 d3 e1 e2 e3

-- The two cycles of an isomorphic template

lemma p3_lower {n i j : ℕ} {τ : Equiv.Perm (Fin n)} (hi : 2 ≤ i) (hin : i + 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j + 3 ≤ n)
    (hM : ∀ a b : Fin n, TAdj n i (τ a) (τ b) ↔ TAdj n j a b) :
    (p3_g τ (j - 1) + 1 = i ∨ p3_g τ (j - 1) = 0 ∨ p3_g τ (j - 1) = i + 1 ∨
        p3_g τ (j - 1) + 1 = n) ∧
      j = p3_len n i (p3_g τ (j - 1)) ∧
      ∀ k, 1 ≤ k → k ≤ j → p3_g τ (j - k) = p3_pos n i (p3_g τ (j - 1)) k := by
  have hn : 0 < n := by omega
  have hc := p3_g_center hi hin hj hjn hM
  have h0 : p3_g τ (j - 0) = i := by
    rw [Nat.sub_zero]
    exact hc
  have hlt : ∀ k, p3_g τ (j - k) < n := fun k => p3_g_lt hn τ _
  have hadj : ∀ k, k < j → p3_NAdj n i (p3_g τ (j - k)) (p3_g τ (j - (k + 1))) := fun k hk =>
    (p3_g_adj hM (a := j - k) (b := j - (k + 1)) (by omega) (by omega)).2
      (by unfold p3_NAdj; omega)
  have hne2 : ∀ k, k + 2 ≤ j → p3_g τ (j - k) ≠ p3_g τ (j - (k + 2)) := fun k hk h => by
    have e := p3_g_inj τ (a := j - k) (b := j - (k + 2)) (by omega) (by omega) h
    omega
  have hnc : ∀ k, 1 ≤ k → k ≤ j → p3_g τ (j - k) ≠ i := fun k hk1 hk h => by
    have e := p3_g_inj τ (a := j - k) (b := j) (by omega) (by omega) (h.trans hc.symm)
    omega
  have hend : p3_NAdj n i (p3_g τ (j - j)) i := by
    have e : p3_NAdj n i (p3_g τ (j - j)) (p3_g τ j) :=
      (p3_g_adj hM (a := j - j) (b := j) (by omega) (by omega)).2 (by unfold p3_NAdj; omega)
    rw [hc] at e
    exact e
  exact p3_walk_class (w := fun k => p3_g τ (j - k)) hi hin hj h0 hlt hadj hne2 hnc hend

lemma p3_upper {n i j : ℕ} {τ : Equiv.Perm (Fin n)} (hi : 2 ≤ i) (hin : i + 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j + 3 ≤ n)
    (hM : ∀ a b : Fin n, TAdj n i (τ a) (τ b) ↔ TAdj n j a b) :
    (p3_g τ (j + 1) + 1 = i ∨ p3_g τ (j + 1) = 0 ∨ p3_g τ (j + 1) = i + 1 ∨
        p3_g τ (j + 1) + 1 = n) ∧
      n - 1 - j = p3_len n i (p3_g τ (j + 1)) ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 - j → p3_g τ (j + k) = p3_pos n i (p3_g τ (j + 1)) k := by
  have hn : 0 < n := by omega
  have hc := p3_g_center hi hin hj hjn hM
  have hL : 2 ≤ n - 1 - j := by omega
  have h0 : p3_g τ (j + 0) = i := hc
  have hlt : ∀ k, p3_g τ (j + k) < n := fun k => p3_g_lt hn τ _
  have hadj : ∀ k, k < n - 1 - j → p3_NAdj n i (p3_g τ (j + k)) (p3_g τ (j + (k + 1))) :=
    fun k hk => (p3_g_adj hM (a := j + k) (b := j + (k + 1)) (by omega) (by omega)).2
      (by unfold p3_NAdj; omega)
  have hne2 : ∀ k, k + 2 ≤ n - 1 - j → p3_g τ (j + k) ≠ p3_g τ (j + (k + 2)) :=
    fun k hk h => by
      have e := p3_g_inj τ (a := j + k) (b := j + (k + 2)) (by omega) (by omega) h
      omega
  have hnc : ∀ k, 1 ≤ k → k ≤ n - 1 - j → p3_g τ (j + k) ≠ i := fun k hk1 hk h => by
    have e := p3_g_inj τ (a := j + k) (b := j) (by omega) (by omega) (h.trans hc.symm)
    omega
  have hend : p3_NAdj n i (p3_g τ (j + (n - 1 - j))) i := by
    have e : p3_NAdj n i (p3_g τ (j + (n - 1 - j))) (p3_g τ j) :=
      (p3_g_adj hM (a := j + (n - 1 - j)) (b := j) (by omega) (by omega)).2
        (by unfold p3_NAdj; omega)
    rw [hc] at e
    exact e
  exact p3_walk_class (w := fun k => p3_g τ (j + k)) hi hin hL h0 hlt hadj hne2 hnc hend

-- The set of eight pairs

/-- The possible values of the pair (image of `j - 1`, image of `j + 1`). -/
def p3_S (n i : ℕ) : Set (ℕ × ℕ) :=
  {q | ((q.1 + 1 = i ∨ q.1 = 0) ∧ (q.2 = i + 1 ∨ q.2 + 1 = n)) ∨
    ((q.1 = i + 1 ∨ q.1 + 1 = n) ∧ (q.2 + 1 = i ∨ q.2 = 0))}

lemma p3_mem_S {n i x y : ℕ} : (x, y) ∈ p3_S n i ↔
    ((x + 1 = i ∨ x = 0) ∧ (y = i + 1 ∨ y + 1 = n)) ∨
      ((x = i + 1 ∨ x + 1 = n) ∧ (y + 1 = i ∨ y = 0)) := Iff.rfl

lemma p3_image_sub {n i j : ℕ} {τ : Equiv.Perm (Fin n)} (hi : 2 ≤ i) (hin : i + 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j + 3 ≤ n)
    (hM : ∀ a b : Fin n, TAdj n i (τ a) (τ b) ↔ TAdj n j a b) :
    (p3_g τ (j - 1), p3_g τ (j + 1)) ∈ p3_S n i := by
  obtain ⟨cx, l, l'⟩ := p3_lower hi hin hj hjn hM
  obtain ⟨cy, -, -⟩ := p3_upper hi hin hj hjn hM
  have e0 := l' j (by omega) le_rfl
  rw [Nat.sub_self] at e0
  have n1 : p3_g τ (j + 1) ≠ p3_g τ (j - 1) := fun h => by
    have e := p3_g_inj τ (a := j + 1) (b := j - 1) (by omega) (by omega) h
    omega
  have n2 : p3_g τ (j + 1) ≠ p3_g τ 0 := fun h => by
    have e := p3_g_inj τ (a := j + 1) (b := 0) (by omega) (by omega) h
    omega
  rw [p3_mem_S]
  unfold p3_len at l
  unfold p3_pos at e0
  split_ifs at l e0 <;> omega

lemma p3_ext_of {n i j : ℕ} {τ1 τ2 : Equiv.Perm (Fin n)} (hi : 2 ≤ i) (hin : i + 3 ≤ n)
    (hj : 2 ≤ j) (hjn : j + 3 ≤ n)
    (hM1 : ∀ a b : Fin n, TAdj n i (τ1 a) (τ1 b) ↔ TAdj n j a b)
    (hM2 : ∀ a b : Fin n, TAdj n i (τ2 a) (τ2 b) ↔ TAdj n j a b)
    (hx : p3_g τ1 (j - 1) = p3_g τ2 (j - 1)) (hy : p3_g τ1 (j + 1) = p3_g τ2 (j + 1)) :
    τ1 = τ2 := by
  obtain ⟨-, -, l1⟩ := p3_lower hi hin hj hjn hM1
  obtain ⟨-, -, l2⟩ := p3_lower hi hin hj hjn hM2
  obtain ⟨-, -, u1⟩ := p3_upper hi hin hj hjn hM1
  obtain ⟨-, -, u2⟩ := p3_upper hi hin hj hjn hM2
  have c1 := p3_g_center hi hin hj hjn hM1
  have c2 := p3_g_center hi hin hj hjn hM2
  have key : ∀ m, m < n → p3_g τ1 m = p3_g τ2 m := by
    intro m hm
    rcases Nat.lt_trichotomy m j with h | h | h
    · have e1 := l1 (j - m) (by omega) (by omega)
      have e2 := l2 (j - m) (by omega) (by omega)
      have e3 : j - (j - m) = m := by omega
      rw [e3] at e1 e2
      rw [e1, e2, hx]
    · rw [h, c1, c2]
    · have e1 := u1 (m - j) (by omega) (by omega)
      have e2 := u2 (m - j) (by omega) (by omega)
      have e3 : j + (m - j) = m := by omega
      rw [e3] at e1 e2
      rw [e1, e2, hy]
  exact Equiv.ext fun a =>
    Fin.ext ((p3_g_val τ1 a).symm.trans ((key a.val a.isLt).trans (p3_g_val τ2 a)))

-- The set `M` of isomorphisms onto the fixed template

/-- Pairs `(j, τ)` such that `τ` carries the template with centre `j` onto the one with
centre `i`. -/
def p3_M (n i : ℕ) : Set (ℕ × Equiv.Perm (Fin n)) :=
  {p | 2 ≤ p.1 ∧ p.1 + 3 ≤ n ∧ ∀ a b : Fin n, TAdj n i (p.2 a) (p.2 b) ↔ TAdj n p.1 a b}

lemma p3_mem_M {n i j : ℕ} {τ : Equiv.Perm (Fin n)} : (j, τ) ∈ p3_M n i ↔
    2 ≤ j ∧ j + 3 ≤ n ∧ ∀ a b : Fin n, TAdj n i (τ a) (τ b) ↔ TAdj n j a b := Iff.rfl

/-- The invariant separating the elements of `M`. -/
def p3_f {n : ℕ} (p : ℕ × Equiv.Perm (Fin n)) : ℕ × ℕ :=
  (p3_g p.2 (p.1 - 1), p3_g p.2 (p.1 + 1))

lemma p3_f_mk {n : ℕ} (j : ℕ) (τ : Equiv.Perm (Fin n)) :
    p3_f (j, τ) = (p3_g τ (j - 1), p3_g τ (j + 1)) := rfl

lemma p3_injOn {n i : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) :
    Set.InjOn (p3_f (n := n)) (p3_M n i) := by
  rintro ⟨j1, τ1⟩ h1 ⟨j2, τ2⟩ h2 heq
  obtain ⟨h1a, h1b, h1c⟩ := p3_mem_M.1 h1
  obtain ⟨h2a, h2b, h2c⟩ := p3_mem_M.1 h2
  have hx : p3_g τ1 (j1 - 1) = p3_g τ2 (j2 - 1) := congrArg Prod.fst heq
  have hy : p3_g τ1 (j1 + 1) = p3_g τ2 (j2 + 1) := congrArg Prod.snd heq
  have l1 := (p3_lower hi hin h1a h1b h1c).2.1
  have l2 := (p3_lower hi hin h2a h2b h2c).2.1
  have hj : j1 = j2 := by
    calc j1 = p3_len n i (p3_g τ1 (j1 - 1)) := l1
      _ = p3_len n i (p3_g τ2 (j2 - 1)) := by rw [hx]
      _ = j2 := l2.symm
  subst hj
  rw [p3_ext_of hi hin h1a h1b h1c h2c hx hy]

-- The eight pairs are distinct

lemma p3_card8 {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ({(a, c), (a, d), (b, c), (b, d), (c, a), (c, b), (d, a), (d, b)} :
      Finset (ℕ × ℕ)).card = 8 := by
  have h1 : (a, c) ∉ ({(a, d), (b, c), (b, d), (c, a), (c, b), (d, a), (d, b)} :
      Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have h2 : (a, d) ∉ ({(b, c), (b, d), (c, a), (c, b), (d, a), (d, b)} :
      Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have h3 : (b, c) ∉ ({(b, d), (c, a), (c, b), (d, a), (d, b)} : Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have h4 : (b, d) ∉ ({(c, a), (c, b), (d, a), (d, b)} : Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have h5 : (c, a) ∉ ({(c, b), (d, a), (d, b)} : Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have h6 : (c, b) ∉ ({(d, a), (d, b)} : Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have h7 : (d, a) ∉ ({(d, b)} : Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have e1 := Finset.card_insert_of_notMem h1
  have e2 := Finset.card_insert_of_notMem h2
  have e3 := Finset.card_insert_of_notMem h3
  have e4 := Finset.card_insert_of_notMem h4
  have e5 := Finset.card_insert_of_notMem h5
  have e6 := Finset.card_insert_of_notMem h6
  have e7 := Finset.card_insert_of_notMem h7
  have e8 : ({(d, b)} : Finset (ℕ × ℕ)).card = 1 := Finset.card_singleton _
  omega

lemma p3_S_ncard {n i : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) : (p3_S n i).ncard = 8 := by
  have hS : p3_S n i = ↑({(i - 1, i + 1), (i - 1, n - 1), (0, i + 1), (0, n - 1),
      (i + 1, i - 1), (i + 1, 0), (n - 1, i - 1), (n - 1, 0)} : Finset (ℕ × ℕ)) := by
    ext ⟨x, y⟩
    rw [p3_mem_S, Finset.mem_coe]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩) <;>
      first
        | exact Or.inl ⟨by omega, by omega⟩
        | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
    · intro h
      rcases h with h | h | h | h | h | h | h | h <;> omega
  rw [hS, Set.ncard_coe_finset]
  exact p3_card8 (a := i - 1) (b := 0) (c := i + 1) (d := n - 1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

-- The explicit symmetries

/-- Reverse the first cycle around the centre. -/
def p3_fA (i k : ℕ) : ℕ := if k < i then i - 1 - k else k

/-- Reverse the second cycle around the centre. -/
def p3_fB (n i k : ℕ) : ℕ := if i < k then n + i - k else k

lemma p3_fA_lt {n i k : ℕ} (hin : i + 3 ≤ n) (hk : k < n) : p3_fA i k < n := by
  unfold p3_fA
  split_ifs <;> omega

lemma p3_fA_fA (i k : ℕ) : p3_fA i (p3_fA i k) = k := by
  by_cases h : k < i
  · have e1 : p3_fA i k = i - 1 - k := if_pos h
    have h2 : i - 1 - k < i := by omega
    have e2 : p3_fA i (i - 1 - k) = i - 1 - (i - 1 - k) := if_pos h2
    rw [e1, e2]
    omega
  · have e1 : p3_fA i k = k := if_neg h
    rw [e1, e1]

lemma p3_fB_lt {n i k : ℕ} (hk : k < n) : p3_fB n i k < n := by
  unfold p3_fB
  split_ifs <;> omega

lemma p3_fB_fB {n i k : ℕ} (hk : k < n) : p3_fB n i (p3_fB n i k) = k := by
  by_cases h : i < k
  · have e1 : p3_fB n i k = n + i - k := if_pos h
    have h2 : i < n + i - k := by omega
    have e2 : p3_fB n i (n + i - k) = n + i - (n + i - k) := if_pos h2
    rw [e1, e2]
    omega
  · have e1 : p3_fB n i k = k := if_neg h
    rw [e1, e1]

lemma p3_fA_adj {n i a b : ℕ} (hin : i + 3 ≤ n) (ha : a < n) (hb : b < n) :
    p3_NAdj n i (p3_fA i a) (p3_fA i b) ↔ p3_NAdj n i a b := by
  unfold p3_NAdj p3_fA
  split_ifs <;> constructor <;> intro h <;> omega

lemma p3_fB_adj {n i a b : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) (ha : a < n) (hb : b < n) :
    p3_NAdj n i (p3_fB n i a) (p3_fB n i b) ↔ p3_NAdj n i a b := by
  unfold p3_NAdj p3_fB
  split_ifs <;> constructor <;> intro h <;> omega

lemma p3_fR_adj {n i a b : ℕ} (hin : i + 3 ≤ n) (ha : a < n) (hb : b < n) :
    p3_NAdj n i (n - 1 - a) (n - 1 - b) ↔ p3_NAdj n (n - 1 - i) a b := by
  unfold p3_NAdj
  constructor <;> intro h <;> omega

/-- `p3_fA` as a permutation of `Fin n`. -/
def p3_pA (n i : ℕ) (hin : i + 3 ≤ n) : Equiv.Perm (Fin n) where
  toFun k := ⟨p3_fA i k.val, p3_fA_lt hin k.isLt⟩
  invFun k := ⟨p3_fA i k.val, p3_fA_lt hin k.isLt⟩
  left_inv k := Fin.ext (p3_fA_fA i k.val)
  right_inv k := Fin.ext (p3_fA_fA i k.val)

/-- `p3_fB` as a permutation of `Fin n`. -/
def p3_pB (n i : ℕ) : Equiv.Perm (Fin n) where
  toFun k := ⟨p3_fB n i k.val, p3_fB_lt k.isLt⟩
  invFun k := ⟨p3_fB n i k.val, p3_fB_lt k.isLt⟩
  left_inv k := Fin.ext (p3_fB_fB k.isLt)
  right_inv k := Fin.ext (p3_fB_fB k.isLt)

/-- The reversal of `Fin n`. -/
def p3_pR (n : ℕ) : Equiv.Perm (Fin n) where
  toFun k := ⟨n - 1 - k.val, by have := k.isLt; omega⟩
  invFun k := ⟨n - 1 - k.val, by have := k.isLt; omega⟩
  left_inv k := Fin.ext (by have := k.isLt; show n - 1 - (n - 1 - k.val) = k.val; omega)
  right_inv k := Fin.ext (by have := k.isLt; show n - 1 - (n - 1 - k.val) = k.val; omega)

lemma p3_pA_adj {n i : ℕ} (hin : i + 3 ≤ n) (a b : Fin n) :
    TAdj n i (p3_pA n i hin a) (p3_pA n i hin b) ↔ TAdj n i a b :=
  p3_fA_adj hin a.isLt b.isLt

lemma p3_pB_adj {n i : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) (a b : Fin n) :
    TAdj n i (p3_pB n i a) (p3_pB n i b) ↔ TAdj n i a b :=
  p3_fB_adj hi hin a.isLt b.isLt

lemma p3_pR_adj {n i : ℕ} (hin : i + 3 ≤ n) (a b : Fin n) :
    TAdj n i (p3_pR n a) (p3_pR n b) ↔ TAdj n (n - 1 - i) a b :=
  p3_fR_adj hin a.isLt b.isLt

lemma p3_g_pA_mul {n i : ℕ} (hin : i + 3 ≤ n) (τ : Equiv.Perm (Fin n)) {m : ℕ} (hm : m < n) :
    p3_g (p3_pA n i hin * τ) m = p3_fA i (p3_g τ m) := by
  calc p3_g (p3_pA n i hin * τ) m = ((p3_pA n i hin * τ) ⟨m, hm⟩).val := p3_g_of_lt _ hm
    _ = p3_fA i (τ ⟨m, hm⟩).val := rfl
    _ = p3_fA i (p3_g τ m) := by rw [p3_g_of_lt τ hm]

lemma p3_g_pB_mul {n i : ℕ} (τ : Equiv.Perm (Fin n)) {m : ℕ} (hm : m < n) :
    p3_g (p3_pB n i * τ) m = p3_fB n i (p3_g τ m) := by
  calc p3_g (p3_pB n i * τ) m = ((p3_pB n i * τ) ⟨m, hm⟩).val := p3_g_of_lt _ hm
    _ = p3_fB n i (τ ⟨m, hm⟩).val := rfl
    _ = p3_fB n i (p3_g τ m) := by rw [p3_g_of_lt τ hm]

-- Every one of the eight pairs is attained

/-- The pair `(x, y)` is the invariant of some element of `M`. -/
def p3_Hit (n i x y : ℕ) : Prop :=
  ∃ (j : ℕ) (τ : Equiv.Perm (Fin n)), 2 ≤ j ∧ j + 3 ≤ n ∧
    (∀ a b : Fin n, TAdj n i (τ a) (τ b) ↔ TAdj n j a b) ∧
    p3_g τ (j - 1) = x ∧ p3_g τ (j + 1) = y

lemma p3_hit_id {n i : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) : p3_Hit n i (i - 1) (i + 1) := by
  unfold p3_Hit
  refine ⟨i, 1, hi, hin, fun a b => Iff.rfl, ?_, ?_⟩
  · have e := p3_g_of_lt (1 : Equiv.Perm (Fin n)) (by omega : i - 1 < n)
    exact e
  · have e := p3_g_of_lt (1 : Equiv.Perm (Fin n)) (by omega : i + 1 < n)
    exact e

lemma p3_hit_rev {n i : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) : p3_Hit n i (i + 1) (i - 1) := by
  unfold p3_Hit
  refine ⟨n - 1 - i, p3_pR n, by omega, by omega, fun a b => p3_pR_adj hin a b, ?_, ?_⟩
  · have e := p3_g_of_lt (p3_pR n) (by omega : n - 1 - i - 1 < n)
    rw [e]
    show n - 1 - (n - 1 - i - 1) = i + 1
    omega
  · have e := p3_g_of_lt (p3_pR n) (by omega : n - 1 - i + 1 < n)
    rw [e]
    show n - 1 - (n - 1 - i + 1) = i - 1
    omega

lemma p3_hit_A {n i x y : ℕ} (hin : i + 3 ≤ n) (h : p3_Hit n i x y) :
    p3_Hit n i (p3_fA i x) (p3_fA i y) := by
  unfold p3_Hit at h ⊢
  obtain ⟨j, τ, hj, hjn, hM, hx, hy⟩ := h
  refine ⟨j, p3_pA n i hin * τ, hj, hjn,
    fun a b => (p3_pA_adj hin (τ a) (τ b)).trans (hM a b), ?_, ?_⟩
  · rw [p3_g_pA_mul hin τ (by omega : j - 1 < n), hx]
  · rw [p3_g_pA_mul hin τ (by omega : j + 1 < n), hy]

lemma p3_hit_B {n i x y : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) (h : p3_Hit n i x y) :
    p3_Hit n i (p3_fB n i x) (p3_fB n i y) := by
  unfold p3_Hit at h ⊢
  obtain ⟨j, τ, hj, hjn, hM, hx, hy⟩ := h
  refine ⟨j, p3_pB n i * τ, hj, hjn,
    fun a b => (p3_pB_adj hi hin (τ a) (τ b)).trans (hM a b), ?_, ?_⟩
  · rw [p3_g_pB_mul τ (by omega : j - 1 < n), hx]
  · rw [p3_g_pB_mul τ (by omega : j + 1 < n), hy]

lemma p3_hit_congr {n i x y x' y' : ℕ} (h : p3_Hit n i x y) (hx : x = x') (hy : y = y') :
    p3_Hit n i x' y' := by
  subst hx
  subst hy
  exact h

lemma p3_hit_all {n i x y : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) (hS : (x, y) ∈ p3_S n i) :
    p3_Hit n i x y := by
  rw [p3_mem_S] at hS
  have vA1 : p3_fA i (i - 1) = 0 := by
    unfold p3_fA
    split_ifs <;> omega
  have vA2 : p3_fA i (i + 1) = i + 1 := by
    unfold p3_fA
    split_ifs <;> omega
  have vA3 : p3_fA i (n - 1) = n - 1 := by
    unfold p3_fA
    split_ifs <;> omega
  have vB1 : p3_fB n i (i - 1) = i - 1 := by
    unfold p3_fB
    split_ifs <;> omega
  have vB2 : p3_fB n i (i + 1) = n - 1 := by
    unfold p3_fB
    split_ifs <;> omega
  have t1 : p3_Hit n i (i - 1) (i + 1) := p3_hit_id hi hin
  have t2 : p3_Hit n i (i - 1) (n - 1) := p3_hit_congr (p3_hit_B hi hin t1) vB1 vB2
  have t3 : p3_Hit n i 0 (i + 1) := p3_hit_congr (p3_hit_A hin t1) vA1 vA2
  have t4 : p3_Hit n i 0 (n - 1) := p3_hit_congr (p3_hit_A hin t2) vA1 vA3
  have t5 : p3_Hit n i (i + 1) (i - 1) := p3_hit_rev hi hin
  have t6 : p3_Hit n i (i + 1) 0 := p3_hit_congr (p3_hit_A hin t5) vA2 vA1
  have t7 : p3_Hit n i (n - 1) (i - 1) := p3_hit_congr (p3_hit_B hi hin t5) vB2 vB1
  have t8 : p3_Hit n i (n - 1) 0 := p3_hit_congr (p3_hit_A hin t7) vA3 vA1
  rcases hS with ⟨hx | hx, hy | hy⟩ | ⟨hx | hx, hy | hy⟩ <;>
  first
    | exact p3_hit_congr t1 (by omega) (by omega)
    | exact p3_hit_congr t2 (by omega) (by omega)
    | exact p3_hit_congr t3 (by omega) (by omega)
    | exact p3_hit_congr t4 (by omega) (by omega)
    | exact p3_hit_congr t5 (by omega) (by omega)
    | exact p3_hit_congr t6 (by omega) (by omega)
    | exact p3_hit_congr t7 (by omega) (by omega)
    | exact p3_hit_congr t8 (by omega) (by omega)

-- Counting

lemma p3_M_ncard {n i : ℕ} (hi : 2 ≤ i) (hin : i + 3 ≤ n) : (p3_M n i).ncard = 8 := by
  have himg : p3_f '' (p3_M n i) = p3_S n i := by
    ext ⟨x, y⟩
    constructor
    · intro hq
      obtain ⟨⟨j, τ⟩, hp, heq⟩ := (Set.mem_image _ _ _).1 hq
      obtain ⟨hj, hjn, hM⟩ := p3_mem_M.1 hp
      have h := p3_image_sub hi hin hj hjn hM
      rw [p3_f_mk] at heq
      rw [← heq]
      exact h
    · intro hS
      have h := p3_hit_all hi hin hS
      unfold p3_Hit at h
      obtain ⟨j, τ, hj, hjn, hM, hx, hy⟩ := h
      refine (Set.mem_image _ _ _).2 ⟨(j, τ), p3_mem_M.2 ⟨hj, hjn, hM⟩, ?_⟩
      rw [p3_f_mk, hx, hy]
  rw [← (p3_injOn hi hin).ncard_image, himg]
  exact p3_S_ncard hi hin

theorem card_isFig {n : ℕ} {G : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) :
    Set.ncard {p : ℕ × Equiv.Perm (Fin n) | IsFig G p.1 p.2} = 8 := by
  obtain ⟨hi, hin, hG⟩ := h
  have hinj : Function.Injective (fun q : ℕ × Equiv.Perm (Fin n) => (q.1, σ * q.2)) := by
    rintro ⟨j1, ρ1⟩ ⟨j2, ρ2⟩ h
    have h1 : j1 = j2 := congrArg Prod.fst h
    have h2 : σ * ρ1 = σ * ρ2 := congrArg Prod.snd h
    rw [h1, mul_left_cancel h2]
  have hset : {p : ℕ × Equiv.Perm (Fin n) | IsFig G p.1 p.2} =
      (fun q : ℕ × Equiv.Perm (Fin n) => (q.1, σ * q.2)) '' (p3_M n i) := by
    ext ⟨j, ρ⟩
    constructor
    · intro hp
      have hp' : IsFig G j ρ := hp
      obtain ⟨hj, hjn, hρ⟩ := hp'
      refine (Set.mem_image _ _ _).2 ⟨(j, σ⁻¹ * ρ), p3_mem_M.2 ⟨hj, hjn, fun a b => ?_⟩, ?_⟩
      · have e1 : σ ((σ⁻¹ * ρ) a) = ρ a := Equiv.apply_symm_apply σ (ρ a)
        have e2 : σ ((σ⁻¹ * ρ) b) = ρ b := Equiv.apply_symm_apply σ (ρ b)
        have key := hG ((σ⁻¹ * ρ) a) ((σ⁻¹ * ρ) b)
        rw [e1, e2] at key
        exact key.symm.trans (hρ a b)
      · show (j, σ * (σ⁻¹ * ρ)) = (j, ρ)
        rw [mul_inv_cancel_left]
    · intro hq
      obtain ⟨⟨j', ρ'⟩, hq1, heq⟩ := (Set.mem_image _ _ _).1 hq
      obtain ⟨hj, hjn, hρ⟩ := p3_mem_M.1 hq1
      have heq' : (j', σ * ρ') = (j, ρ) := heq
      rw [← heq']
      show IsFig G j' (σ * ρ')
      exact ⟨hj, hjn, fun a b => (hG (ρ' a) (ρ' b)).trans (hρ a b)⟩
  rw [hset, Set.ncard_image_of_injective _ hinj]
  exact p3_M_ncard hi hin


/-- The template adjacency is symmetric. -/
theorem p4_TAdj_symm {n i : ℕ} {a b : Fin n} (h : TAdj n i a b) : TAdj n i b a := by
  unfold TAdj at h ⊢
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The template adjacency has no loops when the centre is in range. -/
theorem p4_TAdj_ne {n i : ℕ} (h2 : 2 ≤ i) (h3 : i + 3 ≤ n) {a b : Fin n} (h : TAdj n i a b) :
    a ≠ b := by
  intro hab
  subst hab
  unfold TAdj at h
  omega

/-- The finite set of pairs (centre index, labelling). -/
noncomputable def p4_Q (n : ℕ) : Finset (ℕ × Equiv.Perm (Fin n)) :=
  Finset.Icc 2 (n - 3) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))

theorem p4_mem_Q {n : ℕ} (p : ℕ × Equiv.Perm (Fin n)) :
    p ∈ p4_Q n ↔ (2 ≤ p.1 ∧ p.1 + 3 ≤ n) := by
  unfold p4_Q
  rw [Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by omega⟩, Finset.mem_univ _⟩

theorem p4_card_Q (n : ℕ) : (p4_Q n).card = (n - 4) * n.factorial := by
  unfold p4_Q
  rw [Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have h : n - 3 + 1 - 2 = n - 4 := by omega
  rw [h]

/-- The figure eight graph determined by a pair (centre index, labelling). -/
noncomputable def p4_figGraph {n : ℕ} (p : ℕ × Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => TAdj n p.1 (p.2.symm u) (p.2.symm v))

theorem p4_figGraph_adj {n : ℕ} (p : ℕ × Equiv.Perm (Fin n)) (u v : Fin n) :
    (p4_figGraph p).Adj u v ↔
      u ≠ v ∧ (TAdj n p.1 (p.2.symm u) (p.2.symm v) ∨ TAdj n p.1 (p.2.symm v) (p.2.symm u)) :=
  Iff.rfl

theorem p4_isFig_figGraph {n : ℕ} (p : ℕ × Equiv.Perm (Fin n)) (h2 : 2 ≤ p.1)
    (h3 : p.1 + 3 ≤ n) : IsFig (p4_figGraph p) p.1 p.2 := by
  unfold IsFig
  refine ⟨h2, h3, fun a b => ?_⟩
  rw [p4_figGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact p4_TAdj_symm h
  · intro h
    exact ⟨fun hab => p4_TAdj_ne h2 h3 h (p.2.injective hab), Or.inl h⟩

theorem p4_isFig_unique {n : ℕ} {G G' : SimpleGraph (Fin n)} {i : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsFig G i σ) (h' : IsFig G' i σ) : G = G' := by
  unfold IsFig at h h'
  obtain ⟨_, _, hadj⟩ := h
  obtain ⟨_, _, hadj'⟩ := h'
  ext u v
  have h1 := hadj (σ.symm u) (σ.symm v)
  have h2 := hadj' (σ.symm u) (σ.symm v)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1 h2
  exact h1.trans h2.symm

theorem p4_isFig_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ × Equiv.Perm (Fin n)) :
    IsFig G p.1 p.2 ↔ p ∈ p4_Q n ∧ p4_figGraph p = G := by
  constructor
  · intro h
    have h2 : 2 ≤ p.1 := h.1
    have h3 : p.1 + 3 ≤ n := h.2.1
    exact ⟨(p4_mem_Q p).2 ⟨h2, h3⟩, p4_isFig_unique (p4_isFig_figGraph p h2 h3) h⟩
  · rintro ⟨hp, rfl⟩
    have hp' := (p4_mem_Q p).1 hp
    exact p4_isFig_figGraph p hp'.1 hp'.2

/-- Double counting: pairs in `p4_Q n` against graphs in the counted family. -/
theorem p4_count {n : ℕ} (hn : 4 ≤ n) :
    (n - 4) * n.factorial = 8 * Set.ncard {G : SimpleGraph (Fin n) | InS G} := by
  classical
  have hfin : {G : SimpleGraph (Fin n) | InS G}.Finite := Set.toFinite _
  have hScard : Set.ncard {G : SimpleGraph (Fin n) | InS G} = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hmaps : ∀ p ∈ p4_Q n, p4_figGraph p ∈ hfin.toFinset := by
    intro p hp
    have hp' := (p4_mem_Q p).1 hp
    have hS : InS (p4_figGraph p) := inS_of_isFig (p4_isFig_figGraph p hp'.1 hp'.2)
    exact hfin.mem_toFinset.2 hS
  have hfib : ∀ G ∈ hfin.toFinset,
      ((p4_Q n).filter (fun p => p4_figGraph p = G)).card = 8 := by
    intro G hG
    have hG' : InS G := hfin.mem_toFinset.1 hG
    obtain ⟨i, σ, hfig⟩ := exists_isFig hn hG'
    have hc : (((p4_Q n).filter (fun p => p4_figGraph p = G) :
        Finset (ℕ × Equiv.Perm (Fin n))) : Set (ℕ × Equiv.Perm (Fin n))) =
        {p : ℕ × Equiv.Perm (Fin n) | IsFig G p.1 p.2} := by
      ext p
      rw [Finset.mem_coe, Finset.mem_filter]
      exact (p4_isFig_iff G p).symm
    calc ((p4_Q n).filter (fun p => p4_figGraph p = G)).card
        = Set.ncard (((p4_Q n).filter (fun p => p4_figGraph p = G) :
            Finset (ℕ × Equiv.Perm (Fin n))) : Set (ℕ × Equiv.Perm (Fin n))) :=
          (Set.ncard_coe_finset _).symm
      _ = Set.ncard {p : ℕ × Equiv.Perm (Fin n) | IsFig G p.1 p.2} := congrArg Set.ncard hc
      _ = 8 := card_isFig hfig
  calc (n - 4) * n.factorial
      = (p4_Q n).card := (p4_card_Q n).symm
    _ = ∑ G ∈ hfin.toFinset, ((p4_Q n).filter (fun p => p4_figGraph p = G)).card :=
        Finset.card_eq_sum_card_fiberwise (f := p4_figGraph)
          (by intro p hp; exact Finset.mem_coe.2 (hmaps p (Finset.mem_coe.1 hp)))
    _ = ∑ _G ∈ hfin.toFinset, 8 := Finset.sum_congr rfl hfib
    _ = 8 * Set.ncard {G : SimpleGraph (Fin n) | InS G} := by
        rw [hScard, Finset.sum_const, smul_eq_mul, mul_comm]

end OMA.A341743

theorem OMA.solution : type_of% @OMA.S_oeis_a341743.main := by
  intro n hn
  have h := OMA.A341743.p4_count hn
  have hT : OMA.S_oeis_a341743.T n (n + 1) =
      Set.ncard {G : SimpleGraph (Fin n) | OMA.A341743.InS G} := rfl
  have h4 : ((n - 4 : ℕ) : ℚ) + 4 = (n : ℚ) := by
    have h5 : n - 4 + 4 = n := Nat.sub_add_cancel hn
    exact_mod_cast h5
  have h' : ((n - 4 : ℕ) : ℚ) * (n.factorial : ℚ) =
      8 * (Set.ncard {G : SimpleGraph (Fin n) | OMA.A341743.InS G} : ℚ) := by
    exact_mod_cast h
  rw [hT, eq_div_iff (by norm_num : (8 : ℚ) ≠ 0)]
  linear_combination (n.factorial : ℚ) * h4 - h'
