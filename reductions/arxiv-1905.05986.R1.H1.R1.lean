import OMAReductions.R_arxiv_1905_05986_R1
import Mathlib

-- Reduction arxiv-1905.05986.R1.H1.R1 of step arxiv-1905.05986.R1.H1
-- Credit: @para1lel
-- Source: https://arxiv.org/abs/1905.05986 (theorem ranges)

/-!
Each layout orders the nonleaves into a path and attaches every leaf to one
spine vertex. The degree constraints reduce to the sizes of the attachment
fibers. Disjointness reduces to checking that two layouts never use the same
pair of vertices. The conversion gives connected graphs of the required size,
with the prescribed spine paths.

For two rows whose leaves partition the vertices, the two spines are disjoint.
Positive quotas at the ends of each spine allow the first attachment assignment
to send the two ends of the other spine to distinct targets. Hall's theorem
then constructs the second assignment avoiding every reciprocal attachment.
-/

namespace OMA.R_arxiv_1905_05986_R1_H1_R1

open OMA.S_arxiv_1905_05986

private def realize {m : ℕ} {L : Type} (f : L → Fin (m + 1)) :
    SimpleGraph (Fin (m + 1) ⊕ L) where
  Adj x y := match x, y with
    | .inl i, .inl j => (SimpleGraph.pathGraph (m + 1)).Adj i j
    | .inl i, .inr j => f j = i
    | .inr j, .inl i => f j = i
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact (SimpleGraph.pathGraph (m + 1)).adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro x h
    cases x
    · exact (SimpleGraph.pathGraph (m + 1)).loopless.irrefl _ h
    · exact h

private def spineHom {m : ℕ} {L : Type} (f : L → Fin (m + 1)) :
    SimpleGraph.pathGraph (m + 1) →g realize f where
  toFun := Sum.inl
  map_rel' := fun h => h

private theorem realize_connected {m : ℕ} {L : Type} (f : L → Fin (m + 1)) :
    (realize f).Connected := by
  let root : Fin (m + 1) ⊕ L := .inl 0
  have reach : ∀ v, (realize f).Reachable root v := by
    intro v
    cases v with
    | inl i =>
      exact ((SimpleGraph.pathGraph_connected m).preconnected 0 i).map (spineHom f)
    | inr l =>
      have h := ((SimpleGraph.pathGraph_connected m).preconnected 0 (f l)).map (spineHom f)
      exact h.trans (SimpleGraph.Adj.reachable (G := realize f)
        (show (realize f).Adj (.inl (f l)) (.inr l) from rfl))
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

private theorem realize_spine {m : ℕ} {L : Type} (f : L → Fin (m + 1)) :
    ∃ (x y : Fin (m + 1) ⊕ L) (p : (realize f).Walk x y), p.IsPath ∧
      ∀ i, Sum.inl i ∈ p.support := by
  let l := List.finRange (m + 1)
  have hn : l ≠ [] := by simp [l]
  have hc : l.IsChain (SimpleGraph.pathGraph (m + 1)).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    exact SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [l, List.getElem_finRange]))
  let p := SimpleGraph.Walk.ofSupport l hn hc
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
    exact List.nodup_finRange _
  refine ⟨_, _, p.map (spineHom f), hp.map Sum.inl_injective, ?_⟩
  intro i
  rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_ofSupport]
  exact List.mem_map.mpr ⟨i, by simp [l], rfl⟩

private theorem realize_leaf_degree {m : ℕ} {L : Type} (f : L → Fin (m + 1)) (x : L) :
    ((realize f).neighborSet (.inr x)).ncard = 1 := by
  have h : (realize f).neighborSet (.inr x) = {Sum.inl (f x)} := by
    ext y
    cases y <;> simp [SimpleGraph.mem_neighborSet, realize, eq_comm]
  simp [h]

private theorem realize_spine_degree {m : ℕ} {L : Type} [Finite L]
    (f : L → Fin (m + 1)) (x : Fin (m + 1)) :
    ((realize f).neighborSet (.inl x)).ncard =
      ((SimpleGraph.pathGraph (m + 1)).neighborSet x).ncard + Nat.card {l : L // f l = x} := by
  let e : ((realize f).neighborSet (.inl x)) ≃
      ((SimpleGraph.pathGraph (m + 1)).neighborSet x) ⊕ {l : L // f l = x} :=
    { toFun := fun ⟨v, hv⟩ => match v with
        | .inl i => .inl ⟨i, hv⟩
        | .inr l => .inr ⟨l, hv⟩
      invFun := Sum.elim (fun ⟨v, hv⟩ => ⟨.inl v, hv⟩) (fun ⟨l, hl⟩ => ⟨.inr l, hl⟩)
      left_inv := by rintro ⟨v, hv⟩; cases v <;> rfl
      right_inv := by intro v; cases v <;> rfl }
  exact (Nat.card_congr e).trans Nat.card_sum

private theorem caterpillar_of_layout {n m : ℕ} {L : Type} [Finite L] (f : L → Fin (m + 1))
    (e : Fin n ≃ Fin (m + 1) ⊕ L) (d : Fin n → ℕ) (hs : (∑ v, d v) + 2 = 2 * n)
    (hd : ∀ v, ((realize f).neighborSet (e v)).ncard = d v) :
    let G := (realize f).comap e
    G.IsTree ∧ (∀ v, (G.neighborSet v).ncard = d v) ∧
      ∃ (v w : Fin n) (p : G.Walk v w), p.IsPath ∧ ∀ x, 2 ≤ d x → x ∈ p.support := by
  classical
  intro G
  let iso : G ≃g realize f := SimpleGraph.Iso.comap e _
  have deg (v : Fin n) : (G.neighborSet v).ncard = d v := by
    rw [← hd]
    apply Nat.card_congr
    exact e.subtypeEquiv (fun x => Iff.rfl)
  have conn : G.Connected := (realize_connected f).map iso.symm.toHom iso.symm.surjective
  refine ⟨?_, deg, ?_⟩
  · refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩
    have he := G.sum_degrees_eq_twice_card_edges
    have hv (v : Fin n) : G.degree v = d v := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact deg v
    simp only [hv] at he
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, Nat.card_fin]
    omega
  · obtain ⟨v, w, p, hp, hsupp⟩ := realize_spine f
    refine ⟨_, _, p.map iso.symm.toHom, hp.map iso.symm.injective, ?_⟩
    intro x hx
    have h : ∃ i, e x = .inl i := by
      cases h : e x with
      | inl i => exact ⟨i, rfl⟩
      | inr l =>
        have := hd x
        rw [h, realize_leaf_degree] at this
        omega
    obtain ⟨i, hi⟩ := h
    rw [SimpleGraph.Walk.support_map]
    refine List.mem_map.mpr ⟨.inl i, hsupp i, ?_⟩
    change e.symm (.inl i) = x
    rw [← hi, e.symm_apply_apply]

private def spineDegree (m : ℕ) (i : Fin (m + 1)) : ℕ :=
  (if 0 < i.val then 1 else 0) + (if i.val < m then 1 else 0)

private theorem path_degree {m : ℕ} (i : Fin (m + 1)) :
    ((SimpleGraph.pathGraph (m + 1)).neighborSet i).ncard = spineDegree m i := by
  let a : Fin (m + 1) := ⟨i.val - 1, by omega⟩
  let b : Fin (m + 1) := Fin.ofNat (m + 1) (i.val + 1)
  have va : a.val = i.val - 1 := rfl
  have vb (h : i.val < m) : b.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
  have nbr (j : Fin (m + 1)) :
      j ∈ (SimpleGraph.pathGraph (m + 1)).neighborSet i ↔
        (0 < i.val ∧ j = a) ∨ (i.val < m ∧ j = b) := by
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj]
    constructor
    · rintro (h | h)
      · have hi : i.val < m := by omega
        exact Or.inr ⟨hi, Fin.ext (h.symm.trans (vb hi).symm)⟩
      · exact Or.inl ⟨by omega, Fin.ext (by omega)⟩
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact Or.inr (by omega)
      · exact Or.inl (vb h).symm
  by_cases ha : 0 < i.val <;> by_cases hb : i.val < m
  · have hab : a ≠ b := fun h => by
      have := congrArg Fin.val h
      rw [va, vb hb] at this
      omega
    rw [show (SimpleGraph.pathGraph (m + 1)).neighborSet i = {a,b} by
      ext j; simp [nbr, ha, hb]]
    simp [Set.ncard_pair hab, spineDegree, ha, hb]
  · rw [show (SimpleGraph.pathGraph (m + 1)).neighborSet i = {a} by
      ext j; simp [nbr, ha, hb]]
    simp [spineDegree, ha, hb]
  · rw [show (SimpleGraph.pathGraph (m + 1)).neighborSet i = {b} by
      ext j; simp [nbr, ha, hb]]
    simp [spineDegree, ha, hb]
  · rw [show (SimpleGraph.pathGraph (m + 1)).neighborSet i = ∅ by
      ext j; simp [nbr, ha, hb]]
    simp [spineDegree, ha, hb]

private def touching {m : ℕ} {L : Type} (f : L → Fin (m + 1)) :
    Fin (m + 1) ⊕ L → Fin (m + 1) ⊕ L → Prop
  | .inl a, .inl b => a.val + 1 = b.val ∨ b.val + 1 = a.val
  | .inl a, .inr l => f l = a
  | .inr l, .inl a => f l = a
  | .inr _, .inr _ => False

private theorem realize_adj {m : ℕ} {L : Type} (f : L → Fin (m + 1))
    (x y : Fin (m + 1) ⊕ L) : (realize f).Adj x y ↔ touching f x y := by
  cases x <;> cases y
  · exact SimpleGraph.pathGraph_adj
  all_goals rfl

private theorem realization {n k : ℕ} (D : Fin k → Fin n → ℕ)
    (sum : ∀ i, (∑ v, D i v) + 2 = 2 * n)
    (m : Fin k → ℕ) (e : ∀ i, Fin n ≃ Fin (m i + 1) ⊕ {v : Fin n // D i v = 1})
    (f : ∀ i, {v : Fin n // D i v = 1} → Fin (m i + 1))
    (leaves : ∀ i (l : {v : Fin n // D i v = 1}), e i l = .inr l)
    (fibers : ∀ i a, spineDegree (m i) a + Nat.card {l // f i l = a} = D i ((e i).symm (.inl a)))
    (noncollision : ∀ i j, i ≠ j → ∀ x y, touching (f i) (e i x) (e i y) → ¬ touching (f j) (e j x) (e j y)) :
    ∃ T : Fin k → SimpleGraph (Fin n),
      (∀ i, (T i).IsTree ∧ ∃ (v w : Fin n) (p : (T i).Walk v w), p.IsPath ∧
        ∀ x, 2 ≤ ((T i).neighborSet x).ncard → x ∈ p.support) ∧
      (∀ i v, ((T i).neighborSet v).ncard = D i v) ∧
      ∀ i j, i ≠ j → Disjoint (T i).edgeSet (T j).edgeSet := by
  classical
  let T (i : Fin k) : SimpleGraph (Fin n) := (realize (f i)).comap (e i)
  have hdegree (i : Fin k) (v : Fin n) :
      ((realize (f i)).neighborSet (e i v)).ncard = D i v := by
    cases h : e i v with
    | inl a =>
      rw [realize_spine_degree, path_degree, fibers, ← h, (e i).symm_apply_apply]
    | inr l =>
      rw [realize_leaf_degree]
      have hv : v = l := (e i).injective (h.trans (leaves i l).symm)
      rw [hv, l.property]
  have hc := fun i => caterpillar_of_layout (f i) (e i) (D i) (sum i) (hdegree i)
  refine ⟨T, ?_, fun i => (hc i).2.1, ?_⟩
  · intro i
    refine ⟨(hc i).1, ?_⟩
    obtain ⟨v, w, p, hp, hs⟩ := (hc i).2.2
    exact ⟨v, w, p, hp, fun x hx => hs x (by rwa [(hc i).2.1 x] at hx)⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro z hi hj
    induction z using Sym2.inductionOn with
    | _ x y =>
      exact noncollision i j hij x y
        ((realize_adj _ _ _).mp ((T i).mem_edgeSet.mp hi))
        ((realize_adj _ _ _).mp ((T j).mem_edgeSet.mp hj))

open Finset

private theorem align_two {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) {a a' : A} {b b' : B} (ha : a ≠ a') (hb : b ≠ b') :
    ∃ p : A ≃ B, p a = b ∧ p a' = b' := by
  let u := e.trans (Equiv.swap (e a) b)
  have hu : u a = b := Equiv.swap_apply_left _ _
  let p := u.trans (Equiv.swap (u a') b')
  refine ⟨p, ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (u a') b' (u a) = b
  exact (Equiv.swap_apply_of_ne_of_ne (fun h => ha (u.injective h)) (hu ▸ hb)).trans hu

private abbrev Slots {A : Type} (q : A → ℕ) := Σ a, Fin (q a)

private theorem slot_card {A : Type} [Fintype A] (q : A → ℕ) :
    Fintype.card (Slots q) = ∑ a, q a := by
  simp [Fintype.card_sigma]

private theorem slot_fiber {A B : Type} [Fintype A] [Fintype B] (q : B → ℕ)
    (e : A ≃ Slots q) (b : B) : Nat.card {a : A // (e a).1 = b} = q b := by
  let k : {z : Slots q // z.1 = b} ≃ Fin (q b) := {
    toFun := fun ⟨z, h⟩ => h ▸ z.2
    invFun := fun i => ⟨⟨b, i⟩, rfl⟩
    left_inv := by rintro ⟨⟨b', i⟩, h⟩; cases h; rfl
    right_inv := fun _ => rfl
  }
  exact (Nat.card_congr ((e.subtypeEquiv (fun _ => Iff.rfl)).trans k)).trans (Nat.card_fin _)

private theorem disjoint_attachments {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℕ) (q : B → ℕ) (hp : (∑ a, p a) = Fintype.card B)
    (hq : (∑ b, q b) = Fintype.card A)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (pa₀ : 0 < p a₀) (pa₁ : 0 < p a₁) (qb₀ : 0 < q b₀) (qb₁ : 0 < q b₁) :
    ∃ (f : A → B) (g : B → A), (∀ b, Nat.card {a // f a = b} = q b) ∧
      (∀ a, Nat.card {b // g b = a} = p a) ∧ ∀ a, g (f a) ≠ a := by
  classical
  let e : A ≃ Slots q := Fintype.equivOfCardEq ((slot_card q).trans hq).symm
  let z₀ : Slots q := ⟨b₀, ⟨0, qb₀⟩⟩
  let z₁ : Slots q := ⟨b₁, ⟨0, qb₁⟩⟩
  obtain ⟨r, r₀, r₁⟩ := align_two e ha (fun h => hb (congrArg Sigma.fst h) : z₀ ≠ z₁)
  let f (a : A) : B := (r a).1
  have f₀ : f a₀ = b₀ := congrArg Sigma.fst r₀
  have f₁ : f a₁ = b₁ := congrArg Sigma.fst r₁
  let options (s : Slots p) : Finset B := univ.erase (f s.1)
  have hcard : Fintype.card (Slots p) = Fintype.card B := (slot_card p).trans hp
  have hall (S : Finset (Slots p)) : S.card ≤ (S.biUnion options).card := by
    by_cases hS : S = univ
    · subst S
      have hs : univ.biUnion options = univ := by
        ext b
        simp only [mem_biUnion, mem_univ, true_and, iff_true, options, mem_erase, and_true]
        by_cases h : b = b₀
        · exact ⟨⟨a₁, ⟨0, pa₁⟩⟩, fun he => hb (h.symm.trans (he.trans f₁))⟩
        · exact ⟨⟨a₀, ⟨0, pa₀⟩⟩, fun he => h (he.trans f₀)⟩
      rw [hs, card_univ, card_univ, hcard]
    · by_cases hEmpty : S.Nonempty
      · obtain ⟨s, hs⟩ := hEmpty
        have hlt : S.card < Fintype.card B := by
          rw [← hcard, ← card_univ]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, hS⟩)
        have hsubset : options s ⊆ S.biUnion options := fun b hb => mem_biUnion.mpr ⟨s, hs, hb⟩
        have hopt : (options s).card = Fintype.card B - 1 := by simp [options]
        have hle := card_le_card hsubset
        omega
      · simp [not_nonempty_iff_eq_empty.mp hEmpty]
  obtain ⟨u, hu, hu'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective options).mp hall
  let v : Slots p ≃ B := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr ⟨hu, hcard⟩)
  let g (b : B) : A := (v.symm b).1
  refine ⟨f, g, slot_fiber q r, slot_fiber p v.symm, ?_⟩
  intro a he
  have hmem := hu' (v.symm (f a))
  have hne : f a ≠ f (g (f a)) := by
    have heq : u (v.symm (f a)) = f a := v.apply_symm_apply _
    rw [heq] at hmem
    exact (mem_erase.mp hmem).1
  exact hne (congrArg f he).symm

open Finset
private theorem total_spineDegree (m : ℕ) : ∑ i : Fin (m + 1), spineDegree m i = 2 * m := by
  unfold spineDegree
  rw [sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.is_lt]
  omega

private abbrev Leaf {n k : ℕ} (D : Fin k → Fin n → ℕ) (i : Fin k) := {v : Fin n // D i v = 1}

private def OrderedLayout {n k : ℕ} (D : Fin k → Fin n → ℕ) : Prop :=
  ∃ (m : Fin k → ℕ) (e : ∀ i, Fin n ≃ Fin (m i + 1) ⊕ Leaf D i)
    (f : ∀ i, Leaf D i → Fin (m i + 1)),
    (∀ i (l : Leaf D i), e i l.val = .inr l) ∧
    (∀ i a, spineDegree (m i) a + Nat.card {l // f i l = a} = D i ((e i).symm (.inl a))) ∧
    ∀ i j, i ≠ j → ∀ x y, touching (f i) (e i x) (e i y) → ¬ touching (f j) (e j x) (e j y)

private theorem leaf_total {n : ℕ} (d : Fin n → ℕ)
    (pos : ∀ v, 0 < d v) (total : (∑ v, d v) + 2 = 2 * n) :
    2 ≤ Fintype.card {v : Fin n // d v = 1} := by
  classical
  have point (v : Fin n) : 2 ≤ d v + if d v = 1 then 1 else 0 := by
    split <;> have := pos v <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => point v)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at h
  have hc : (∑ v : Fin n, if d v = 1 then 1 else 0) = Fintype.card {v : Fin n // d v = 1} := by
    rw [← Finset.sum_filter, Fintype.card_subtype]
    simp
  omega

private theorem row_sum {n m : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (d : Fin n → ℕ) (e : B ⊕ A ≃ Fin n) (b : B ≃ Fin (m + 1))
    (hd₁ : ∀ x, 2 ≤ d (e (.inl x))) (hd₂ : ∀ x, d (e (.inr x)) = 1)
    (hs : ∑ v, d v + 2 = 2 * n) :
    (∑ x : B, (d (e (.inl x)) - spineDegree m (b x))) = Fintype.card A := by
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_congr b, Fintype.card_fin] at hc
  have hd := Fintype.sum_equiv e (fun x => d (e x)) d (fun _ => rfl)
  rw [Fintype.sum_sum_type] at hd
  have hr : ∑ a : A, d (e (.inr a)) = Fintype.card A := by simp [hd₂]
  rw [hr] at hd
  have hsp := (Fintype.sum_equiv b (fun x => spineDegree m (b x)) (spineDegree m) (fun _ => rfl)).trans
    (total_spineDegree m)
  rw [Finset.sum_tsub_distrib, hsp]
  · omega
  · intro x _
    have hi := hd₁ x
    unfold spineDegree
    split <;> split <;> omega

private theorem two_layout {n : ℕ} (D : Fin 2 → Fin n → ℕ)
    (pos : ∀ i v, 0 < D i v) (sums : ∀ i, (∑ v, D i v) + 2 = 2 * n)
    (unique : ∀ v i j, D i v = 1 → D j v = 1 → i = j)
    (cover : ∀ v, ∃ i, D i v = 1) : OrderedLayout D := by
  classical
  let A := Leaf D 0
  let B := Leaf D 1
  have row₀ (v : Fin n) (h : D 1 v = 1) : 2 ≤ D 0 v := by
    have hn : D 0 v ≠ 1 := fun h' => (by decide : (0 : Fin 2) ≠ 1) (unique v 0 1 h' h)
    have := pos 0 v
    omega
  have row₁ (v : Fin n) (h : D 0 v = 1) : 2 ≤ D 1 v := by
    have hn : D 1 v ≠ 1 := fun h' => (by decide : (0 : Fin 2) ≠ 1) (unique v 0 1 h h')
    have := pos 1 v
    omega
  have hb (v : Fin n) : D 1 v = 1 ↔ D 0 v ≠ 1 := by
    refine ⟨fun h => by have := row₀ v h; omega, fun h => ?_⟩
    obtain ⟨i, hi⟩ := cover v
    fin_cases i
    · exact (h hi).elim
    · exact hi
  let er : B ⊕ A ≃ Fin n :=
    (Equiv.sumCongr (Equiv.subtypeEquivRight hb) (Equiv.refl A)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun v => D 0 v = 1)))
  have erB (b : B) : er (.inl b) = b.val := rfl
  have erA (a : A) : er (.inr a) = a.val := rfl
  let mA := Fintype.card A - 1
  let mB := Fintype.card B - 1
  have hA : 2 ≤ Fintype.card A := leaf_total (D 0) (pos 0) (sums 0)
  have hB : 2 ≤ Fintype.card B := leaf_total (D 1) (pos 1) (sums 1)
  let a : A ≃ Fin (mA + 1) := Fintype.equivFinOfCardEq (by dsimp [mA]; omega)
  let b : B ≃ Fin (mB + 1) := Fintype.equivFinOfCardEq (by dsimp [mB]; omega)
  let p (x : A) := D 1 x.val - spineDegree mA (a x)
  let q (y : B) := D 0 y.val - spineDegree mB (b y)
  let flipped := (Equiv.sumComm A B).trans er
  have ps : (∑ x, p x) = Fintype.card B := row_sum (D 1) flipped a
    (fun x => row₁ x.val x.property) (fun y => y.property) (sums 1)
  have qs : (∑ y, q y) = Fintype.card A := row_sum (D 0) er b
    (fun y => row₀ y.val y.property) (fun x => x.property) (sums 0)
  have endpoint {m : ℕ} (hm : 0 < m) : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h
    have := congrArg Fin.val h
    exact hm.ne' this.symm
  have ap : 0 < mA := by dsimp [mA]; omega
  have bp : 0 < mB := by dsimp [mB]; omega
  have pa0 : 0 < p (a.symm 0) := by
    have h := row₁ _ (a.symm 0).property
    unfold p spineDegree
    rw [a.apply_symm_apply]
    simp [ap]
    omega
  have pa1 : 0 < p (a.symm (Fin.last mA)) := by
    have h := row₁ _ (a.symm (Fin.last mA)).property
    unfold p spineDegree
    rw [a.apply_symm_apply]
    simp [ap]
    omega
  have qb0 : 0 < q (b.symm 0) := by
    have h := row₀ _ (b.symm 0).property
    unfold q spineDegree
    rw [b.apply_symm_apply]
    simp [bp]
    omega
  have qb1 : 0 < q (b.symm (Fin.last mB)) := by
    have h := row₀ _ (b.symm (Fin.last mB)).property
    unfold q spineDegree
    rw [b.apply_symm_apply]
    simp [bp]
    omega
  obtain ⟨f, g, fc, gc, nh⟩ := disjoint_attachments p q ps qs
    (a.symm 0) (a.symm (Fin.last mA)) (b.symm 0) (b.symm (Fin.last mB))
    (fun h => endpoint ap (a.symm.injective h)) (fun h => endpoint bp (b.symm.injective h))
    pa0 pa1 qb0 qb1
  let e₀ := er.symm.trans (Equiv.sumCongr b (Equiv.refl A))
  let e₁ := flipped.symm.trans (Equiv.sumCongr a (Equiv.refl B))
  have ea0 (x : A) : e₀ x.val = .inr x := by simp [e₀, ← erA x]
  have ea1 (x : A) : e₁ x.val = .inl (a x) := by
    change e₁ (flipped (.inl x)) = _
    simp [e₁]
  have eb0 (y : B) : e₀ y.val = .inl (b y) := by simp [e₀, ← erB y]
  have eb1 (y : B) : e₁ y.val = .inr y := by
    change e₁ (flipped (.inr y)) = _
    simp [e₁]
  let m : Fin 2 → ℕ := ![mB, mA]
  let e : ∀ i, Fin n ≃ Fin (m i + 1) ⊕ Leaf D i := Fin.cases e₀ (Fin.cases e₁ (fun z => z.elim0))
  let h : ∀ i, Leaf D i → Fin (m i + 1) := Fin.cases (b ∘ f) (Fin.cases (a ∘ g) (fun z => z.elim0))
  have at0 (x y : Fin n) : touching (h 0) (e 0 x) (e 0 y) → ¬ touching (h 1) (e 1 x) (e 1 y) := by
    let z := er.symm x
    let z' := er.symm y
    have hx : x = er z := (er.apply_symm_apply x).symm
    have hy : y = er z' := (er.apply_symm_apply y).symm
    rw [hx, hy]
    change touching (b ∘ f) (e₀ (er z)) (e₀ (er z')) → ¬ touching (a ∘ g) (e₁ (er z)) (e₁ (er z'))
    cases z <;> cases z' <;> simp only [erA, erB, ea0, ea1, eb0, eb1, touching, Function.comp_apply]
    · exact fun _ h => h
    · intro hf hg
      exact nh _ (by rw [b.injective hf]; exact a.injective hg)
    · intro hf hg
      exact nh _ (by rw [b.injective hf]; exact a.injective hg)
    · exact False.elim
  refine ⟨m,e,h,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ea0
    · exact eb1
  · intro i
    fin_cases i
    · intro u
      change Fin (mB + 1) at u
      let y := b.symm u
      have he : e₀.symm (.inl u) = y.val := by apply e₀.injective; rw [e₀.apply_symm_apply, eb0, b.apply_symm_apply]
      change spineDegree mB u + Nat.card {x : A // b (f x) = u} = D 0 (e₀.symm (.inl u))
      rw [he, show Nat.card {x : A // b (f x) = u} = q y by
        rw [← fc y]; exact Nat.card_congr (Equiv.subtypeEquivRight fun x => b.eq_symm_apply.symm)]
      have hp := row₀ y.val y.property
      unfold q spineDegree
      rw [b.apply_symm_apply]
      split <;> split <;> omega
    · intro u
      change Fin (mA + 1) at u
      let x := a.symm u
      have he : e₁.symm (.inl u) = x.val := by apply e₁.injective; rw [e₁.apply_symm_apply, ea1, a.apply_symm_apply]
      change spineDegree mA u + Nat.card {y : B // a (g y) = u} = D 1 (e₁.symm (.inl u))
      rw [he, show Nat.card {y : B // a (g y) = u} = p x by
        rw [← gc x]; exact Nat.card_congr (Equiv.subtypeEquivRight fun y => a.eq_symm_apply.symm)]
      have hp := row₁ x.val x.property
      unfold p spineDegree
      rw [a.apply_symm_apply]
      split <;> split <;> omega
  · intro i j hn
    fin_cases i <;> fin_cases j
    · exact (hn rfl).elim
    · exact at0
    · intro x y h1 h0
      exact at0 x y h0 h1
    · exact (hn rfl).elim

private def LayoutObligation (n k : ℕ) : Prop :=
  ∀ D : Fin k → Fin n → ℕ, (∀ i v, 0 < D i v) →
    (∀ i, (∑ v, D i v) + 2 = 2 * n) →
    (∀ v i j, D i v = 1 → D j v = 1 → i = j) →
    (∀ v, ∃ i, D i v = 1) → OrderedLayout D

/-- Three or four rows. -/
def H1 : Prop := ∀ n k, 3 ≤ k → k ≤ 4 → LayoutObligation n k

/-- Many rows in the range of the large-order theorem. -/
def H2 : Prop := ∀ n k, 5 ≤ k → max (22 * k - 11) 396 ≤ n → LayoutObligation n k

/-- Many rows below the large-order threshold. -/
def H3 : Prop := ∀ n k, 5 ≤ k → n < max (22 * k - 11) 396 → LayoutObligation n k

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1905_05986_R1.H1 := by
  classical
  intro h₁ h₂ h₃ n k D ⟨pos, totals, unique⟩ hn
  have cover (v : Fin n) : ∃ i, D i v = 1 := by
    have empty := Finset.card_eq_zero.mp hn
    by_contra h
    have hv : v ∈ Finset.univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i he => h ⟨i, he⟩⟩
    rw [empty] at hv
    exact Finset.notMem_empty _ hv
  by_cases hk₀ : k = 0
  · subst k
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  by_cases hk₁ : k = 1
  · subst k
    have allOne (v : Fin n) : D 0 v = 1 := by
      obtain ⟨i, hi⟩ := cover v
      rwa [Subsingleton.elim i 0] at hi
    have hN := totals 0
    simp only [allOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul, mul_one] at hN
    have hn₂ : n = 2 := by omega
    subst n
    let f : Empty → Fin (1 + 1) := Empty.elim
    let e := (Equiv.sumEmpty (Fin 2) Empty).symm
    have dd (v : Fin 2) : ((realize f).neighborSet (e v)).ncard = D 0 v := by
      rw [allOne, Equiv.sumEmpty_symm_apply, realize_spine_degree, path_degree]
      have hzero : Nat.card {l : Empty // f l = v} = 0 := Nat.card_eq_zero.mpr (Or.inl inferInstance)
      rw [hzero, add_zero]
      fin_cases v <;> rfl
    obtain ⟨tree, degs, x, y, p, path, includes⟩ := caterpillar_of_layout f e (D 0) (totals 0) dd
    refine ⟨fun _ => (realize f).comap e, fun _ => ⟨tree, x, y, p, path, ?_⟩, ?_, ?_⟩
    · intro v hv
      change 2 ≤ ((realize f).comap e |>.neighborSet v).ncard at hv
      exact includes v (by rwa [degs v] at hv)
    · intro i
      rw [Subsingleton.elim i 0]
      exact degs
    · intro i j h
      exact (h (Subsingleton.elim i j)).elim
  have layout : OrderedLayout D := by
    by_cases hk₂ : k = 2
    · subst k
      exact two_layout D pos totals unique cover
    · by_cases hk₄ : k ≤ 4
      · exact h₁ n k (by omega) hk₄ D pos totals unique cover
      · by_cases hLarge : max (22 * k - 11) 396 ≤ n
        · exact h₂ n k (by omega) hLarge D pos totals unique cover
        · exact h₃ n k (by omega) (by omega) D pos totals unique cover
  obtain ⟨m, e, f, leaves, fibers, noncollision⟩ := layout
  exact realization D totals m e f leaves fibers noncollision

end OMA.R_arxiv_1905_05986_R1_H1_R1
