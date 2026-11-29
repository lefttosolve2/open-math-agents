import OMAStatements.S_oeis_a055342

/-!
# Generating function for four-leaf mobiles (OEIS A055342)

We prove Mathar's rational generating function for unlabeled rooted trees with
cyclically ordered children and four leaves (four-leaf mobiles).

## Proof Overview

1. Vertex and leaf counts (`counts`) are invariant under cyclic rotation and
   subtree equivalence (`Same`), so they descend to `qcounts` on
   `Mobile := Quotient mobileSetoid`.
2. Two rooted mobiles `node cs` and `node ds` are equivalent iff the lists of
   quotiented children are cyclic rotations of each other (`List.IsRotated`).
   This yields a canonical constructor `nodeQ : List Mobile → Mobile` with
   `nodeQ l₁ = nodeQ l₂ ↔ l₁.IsRotated l₂`.
3. By strong induction on vertex count, the sets of mobiles of given vertex
   and leaf count are finite. Let `m k n` be the number of mobiles with `n`
   vertices and `k` leaves, and let `M k : PowerSeries ℚ` be the corresponding
   ordinary generating function.
4. Decomposing mobiles with `k = 1, 2, 3, 4` leaves by the cyclic class of
   their root children's leaf counts and applying cyclic orbit-counting
   identities for `C₂`, `C₃`, and `C₄` yields exact power-series equations
   determining `M 1`, `M 2`, `M 3`, and `M 4`.
5. Clearing denominators in `PowerSeries ℚ` proves `D * M 4 = N`, and
   extracting the `n`-th coefficient establishes the theorem.
-/

namespace OMA.P_oeis_a055342

open OMA.S_oeis_a055342
open scoped BigOperators Classical

private abbrev Mobile := Quotient mobileSetoid

/-! ### Step 1: Counts invariance and quotient representation -/

private lemma forest_append (us vs : List Tree) :
    forest (us ++ vs) = ((forest us).1 + (forest vs).1, (forest us).2 + (forest vs).2) := by
  induction us with
  | nil => simp [forest]
  | cons u us ih =>
    simp only [List.cons_append, forest, ih]
    ext <;> simp [Nat.add_assoc]

private lemma forest_eq_sum (cs : List Tree) :
    forest cs = ((cs.map (fun t => (counts t).1)).sum, (cs.map (fun t => (counts t).2)).sum) := by
  induction cs with
  | nil => simp [forest]
  | cons c cs ih =>
    simp only [forest, List.map_cons, List.sum_cons, ih]

private lemma counts_node_ne_nil {cs : List Tree} (h : cs ≠ []) :
    counts (.node cs) = (1 + (forest cs).1, (forest cs).2) := by
  cases cs with
  | nil => exact absurd rfl h
  | cons t ts => simp [counts, forest, Nat.add_assoc]

private lemma counts_pos : ∀ t : Tree, 1 ≤ (counts t).1 ∧ 1 ≤ (counts t).2
  | .node [] => ⟨le_rfl, le_rfl⟩
  | .node (t :: ts) => by
    have ht := counts_pos t
    simp only [counts]
    omega

private lemma counts_eq_of_same {s t : Tree} (h : Same s t) : counts s = counts t := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | rotate us vs =>
    by_cases hus : us = []
    · subst hus; simp
    · by_cases hvs : vs = []
      · subst hvs; simp
      · have h1 : us ++ vs ≠ [] := by simp [hus]
        have h2 : vs ++ us ≠ [] := by simp [hvs]
        rw [counts_node_ne_nil h1, counts_node_ne_nil h2, forest_append, forest_append]
        ext <;> dsimp <;> omega
  | @child us vs s' t' _ ih =>
    have h1 : us ++ s' :: vs ≠ [] := by simp
    have h2 : us ++ t' :: vs ≠ [] := by simp
    rw [counts_node_ne_nil h1, counts_node_ne_nil h2, forest_append, forest_append]
    simp only [forest, ih]

private def qcounts : Mobile → ℕ × ℕ :=
  Quotient.lift counts (fun _ _ h => counts_eq_of_same h)

private lemma qcounts_mk (t : Tree) : qcounts (Quotient.mk mobileSetoid t) = counts t := rfl

private lemma qcounts_pos (q : Mobile) : 1 ≤ (qcounts q).1 ∧ 1 ≤ (qcounts q).2 := by
  refine Quotient.inductionOn q ?_
  intro t
  exact counts_pos t

private lemma forall₂_same_iff_map_eq (cs ds : List Tree) :
    List.Forall₂ Same cs ds ↔
      cs.map (Quotient.mk mobileSetoid) = ds.map (Quotient.mk mobileSetoid) := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => simp
    | cons d ds => simp
  | cons c cs ih =>
    cases ds with
    | nil => simp
    | cons d ds =>
      simp only [List.forall₂_cons, List.map_cons, List.cons.injEq, ih]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Quotient.sound h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨Quotient.exact h1, h2⟩⟩

private lemma same_node_of_forall₂_aux (us cs ds : List Tree) (h : List.Forall₂ Same cs ds) :
    Same (.node (us ++ cs)) (.node (us ++ ds)) := by
  induction h generalizing us with
  | nil => exact Same.refl _
  | @cons a b l₁ l₂ hst hrest ih =>
    have h1 : Same (.node (us ++ a :: l₁)) (.node (us ++ b :: l₁)) := Same.child us l₁ hst
    have h2 := ih (us ++ [b])
    simp only [List.append_assoc, List.singleton_append] at h2
    exact Same.trans h1 h2

private lemma same_node_of_forall₂ {cs ds : List Tree} (h : List.Forall₂ Same cs ds) :
    Same (.node cs) (.node ds) := by
  simpa using same_node_of_forall₂_aux [] cs ds h

private lemma same_node_rotate (cs : List Tree) (k : ℕ) :
    Same (.node cs) (.node (cs.rotate k)) := by
  cases cs with
  | nil => simp [Same.refl]
  | cons c cs =>
    have hrot : (c :: cs).rotate k =
        (c :: cs).drop (k % (c :: cs).length) ++ (c :: cs).take (k % (c :: cs).length) := by
      rw [List.rotate_eq_drop_append_take_mod]
    have horig : c :: cs =
        (c :: cs).take (k % (c :: cs).length) ++ (c :: cs).drop (k % (c :: cs).length) := by
      rw [List.take_append_drop]
    conv_lhs => rw [horig]
    rw [hrot]
    exact Same.rotate _ _

private def childrenList : Tree → List Tree
  | .node cs => cs

private lemma same_node_iff (cs ds : List Tree) :
    Same (.node cs) (.node ds) ↔
      (cs.map (Quotient.mk mobileSetoid)).IsRotated (ds.map (Quotient.mk mobileSetoid)) := by
  constructor
  · intro h
    suffices ∀ s t, Same s t →
        ((childrenList s).map (Quotient.mk mobileSetoid)).IsRotated
          ((childrenList t).map (Quotient.mk mobileSetoid)) by
      exact this _ _ h
    intro s t hst
    induction hst with
    | refl _ => exact List.IsRotated.refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | rotate us vs =>
      simp only [childrenList, List.map_append]
      exact List.isRotated_append
    | @child us vs s' t' hxy =>
      have hq : Quotient.mk mobileSetoid s' = Quotient.mk mobileSetoid t' := Quotient.sound hxy
      simp only [childrenList, List.map_append, List.map_cons, hq]
      exact List.IsRotated.refl _
  · rintro ⟨k, hk⟩
    rw [← List.map_rotate] at hk
    have hf : List.Forall₂ Same (cs.rotate k) ds := (forall₂_same_iff_map_eq _ _).2 hk
    exact Same.trans (same_node_rotate cs k) (same_node_of_forall₂ hf)

private noncomputable def nodeQ (l : List Mobile) : Mobile :=
  Quotient.mk mobileSetoid (.node (l.map Quotient.out))

private lemma map_mk_out (l : List Mobile) :
    (l.map Quotient.out).map (Quotient.mk mobileSetoid) = l := by
  rw [List.map_map]
  simp [Function.comp_def]

private lemma nodeQ_eq_iff (l₁ l₂ : List Mobile) :
    nodeQ l₁ = nodeQ l₂ ↔ l₁.IsRotated l₂ := by
  unfold nodeQ
  rw [Quotient.eq]
  change Same _ _ ↔ _
  rw [same_node_iff, map_mk_out, map_mk_out]

private lemma exists_nodeQ (q : Mobile) : ∃ l : List Mobile, q = nodeQ l := by
  refine Quotient.inductionOn q ?_
  intro t
  cases t with
  | node cs =>
    refine ⟨cs.map (Quotient.mk mobileSetoid), ?_⟩
    unfold nodeQ
    rw [Quotient.eq]
    change Same _ _
    rw [same_node_iff, map_mk_out]

private lemma qcounts_nodeQ_nil : qcounts (nodeQ []) = (1, 1) := rfl

private lemma qcounts_nodeQ_ne_nil {l : List Mobile} (hl : l ≠ []) :
    qcounts (nodeQ l) =
      (1 + (l.map (fun x => (qcounts x).1)).sum, (l.map (fun x => (qcounts x).2)).sum) := by
  unfold nodeQ
  rw [qcounts_mk, counts_node_ne_nil (by simpa), forest_eq_sum]
  simp only [List.map_map, Function.comp_def]
  have h1 : (fun x : Mobile => (counts x.out).1) = (fun x => (qcounts x).1) := by
    funext x
    have := congrArg qcounts (Quotient.out_eq x)
    exact congrArg Prod.fst this
  have h2 : (fun x : Mobile => (counts x.out).2) = (fun x => (qcounts x).2) := by
    funext x
    have := congrArg qcounts (Quotient.out_eq x)
    exact congrArg Prod.snd this
  rw [h1, h2]

/-! ### Step 2: Finiteness of mobiles of given vertex and leaf count -/

private def V (n : ℕ) : Set Mobile := {q | (qcounts q).1 = n}

private lemma list_length_le_sum_qcounts (l : List Mobile) :
    l.length ≤ (l.map (fun x => (qcounts x).1)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hx := (qcounts_pos x).1
    omega

private lemma mem_le_sum_qcounts {x : Mobile} {l : List Mobile} (hx : x ∈ l) :
    (qcounts x).1 ≤ (l.map (fun y => (qcounts y).1)).sum := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private lemma V_finite (n : ℕ) : (V n).Finite := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h0 : V 0 = ∅ := by
        ext q
        simp only [V, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := (qcounts_pos q).1
        omega
      rw [h0]
      exact Set.finite_empty
    | succ m =>
      let F : Set Mobile := ⋃ i ∈ Finset.range (m + 1), V i
      have hF : F.Finite := (Finset.range (m + 1)).finite_toSet.biUnion (fun i hi => ih i (Finset.mem_range.1 hi))
      have : Finite F := hF.to_subtype
      let L : Set (List Mobile) := ⋃ r ∈ Finset.range (m + 1),
        Set.range (fun f : Fin r → F => List.ofFn (fun i => (f i).1))
      have hL : L.Finite :=
        (Finset.range (m + 1)).finite_toSet.biUnion (fun r _ => Set.finite_range _)
      have hsub : V (m + 1) ⊆ nodeQ '' L := by
        intro q hq
        obtain ⟨l, rfl⟩ := exists_nodeQ q
        refine ⟨l, ?_, rfl⟩
        by_cases hl : l = []
        · subst hl
          refine Set.mem_iUnion₂.2 ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ m), ?_⟩
          refine ⟨fun i => Fin.elim0 i, ?_⟩
          simp
        · have hqc := qcounts_nodeQ_ne_nil hl
          have hsum : (l.map (fun x => (qcounts x).1)).sum = m := by
            simp only [V, Set.mem_ofPred_eq] at hq
            rw [hqc] at hq
            omega
          have hlen : l.length ≤ m := hsum ▸ list_length_le_sum_qcounts l
          refine Set.mem_iUnion₂.2 ⟨l.length, Finset.mem_range.2 (Nat.lt_succ_of_le hlen), ?_⟩
          have hmemF : ∀ i : Fin l.length, l[i] ∈ F := by
            intro i
            have hi : (qcounts l[i]).1 ≤ m := hsum ▸ mem_le_sum_qcounts (List.getElem_mem i.2)
            exact Set.mem_iUnion₂.2 ⟨(qcounts l[i]).1, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩
          refine ⟨fun i => ⟨l[i], hmemF i⟩, ?_⟩
          simp [List.ofFn_getElem]
      exact (hL.image nodeQ).subset hsub

private def S (n k : ℕ) : Set Mobile := {q | qcounts q = (n, k)}

private lemma S_finite (n k : ℕ) : (S n k).Finite := by
  refine (V_finite n).subset ?_
  intro q hq
  exact congrArg Prod.fst hq

private noncomputable def FS (n k : ℕ) : Finset Mobile := (S_finite n k).toFinset

private lemma mem_FS {n k : ℕ} {q : Mobile} : q ∈ FS n k ↔ qcounts q = (n, k) := by
  simp [FS, S]

private noncomputable def m (k n : ℕ) : ℕ := (FS n k).card

private lemma a_eq_m (n : ℕ) : a n = (m 4 n : ℤ) := by
  unfold a m
  have hset : {q : Mobile | ∃ t : Tree, q = Quotient.mk _ t ∧ counts t = (n, 4)} = S n 4 := by
    ext q
    simp only [Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨t, rfl, ht⟩; exact ht
    · intro hq
      refine Quotient.inductionOn q ?_ hq
      intro t ht
      exact ⟨t, rfl, ht⟩
  rw [hset]
  have hnc : (S n 4).ncard = (FS n 4).card := by
    rw [FS, Set.ncard_eq_toFinset_card (S n 4) (S_finite n 4)]
  rw [hnc]

private lemma m_zero (k : ℕ) : m k 0 = 0 := by
  unfold m
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_FS] at hq
  have := (qcounts_pos q).1
  rw [hq] at this
  omega

/-! ### Step 3: Explicit rotation characterizations and cyclic orbit-counting lemmas -/

private lemma rotate_mod {α : Type*} (l : List α) (k : ℕ) :
    l.rotate k = l.rotate (k % l.length) := by
  cases l with
  | nil => simp
  | cons a as =>
    rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod]
    simp

private lemma isRotated_length_eq {α : Type*} {l₁ l₂ : List α} (h : l₁.IsRotated l₂) :
    l₁.length = l₂.length := by
  rcases h with ⟨k, rfl⟩
  exact (List.length_rotate l₁ k).symm

private lemma isRotated_singleton {α : Type*} {x y : α} :
    [x].IsRotated [y] ↔ x = y := by
  constructor
  · rintro ⟨k, hk⟩
    rw [rotate_mod] at hk
    simp at hk
    exact hk
  · rintro rfl; exact List.IsRotated.refl _

private lemma isRotated_pair {α : Type*} {x₁ y₁ x₂ y₂ : α} :
    [x₁, y₁].IsRotated [x₂, y₂] ↔ (x₁ = x₂ ∧ y₁ = y₂) ∨ (y₁ = x₂ ∧ x₁ = y₂) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [rotate_mod] at hk
    have hlt : k % 2 < 2 := Nat.mod_lt k (by omega)
    have hlen : [x₁, y₁].length = 2 := rfl
    rw [hlen] at hk
    interval_cases (k % 2)
    · simp at hk; exact Or.inl hk
    · simp at hk; exact Or.inr hk
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact List.IsRotated.refl _
    · exact ⟨1, by simp⟩

private lemma isRotated_triple {α : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : α} :
    [a₁, b₁, c₁].IsRotated [a₂, b₂, c₂] ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) ∨
      (b₁ = a₂ ∧ c₁ = b₂ ∧ a₁ = c₂) ∨
      (c₁ = a₂ ∧ a₁ = b₂ ∧ b₁ = c₂) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [rotate_mod] at hk
    have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
    have hlen : [a₁, b₁, c₁].length = 3 := rfl
    rw [hlen] at hk
    interval_cases (k % 3)
    · simp at hk; exact Or.inl hk
    · simp at hk; exact Or.inr (Or.inl hk)
    · simp at hk; exact Or.inr (Or.inr hk)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact List.IsRotated.refl _
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

private lemma isRotated_quad {α : Type*} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α} :
    [a₁, b₁, c₁, d₁].IsRotated [a₂, b₂, c₂, d₂] ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂) ∨
      (b₁ = a₂ ∧ c₁ = b₂ ∧ d₁ = c₂ ∧ a₁ = d₂) ∨
      (c₁ = a₂ ∧ d₁ = b₂ ∧ a₁ = c₂ ∧ b₁ = d₂) ∨
      (d₁ = a₂ ∧ a₁ = b₂ ∧ b₁ = c₂ ∧ c₁ = d₂) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [rotate_mod] at hk
    have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
    have hlen : [a₁, b₁, c₁, d₁].length = 4 := rfl
    rw [hlen] at hk
    interval_cases (k % 4)
    · simp at hk; exact Or.inl hk
    · simp at hk; exact Or.inr (Or.inl hk)
    · simp at hk; exact Or.inr (Or.inr (Or.inl hk))
    · simp at hk; exact Or.inr (Or.inr (Or.inr hk))
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact List.IsRotated.refl _
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩

private lemma card_image_of_const_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (k : ℕ)
    (hfib : ∀ y ∈ s.image f, (s.filter (fun x => f x = y)).card = k) :
    s.card = k * (s.image f).card := by
  rw [Finset.card_eq_sum_card_image f s]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p),
    Finset.filter_union_filter_not_eq]

private lemma orbit_count_C2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset (α × α)) (f : α × α → β)
    (hsym : ∀ p ∈ P, (p.2, p.1) ∈ P)
    (heq : ∀ p q, f p = f q ↔ q = p ∨ q = (p.2, p.1)) :
    2 * (P.image f).card = P.card + (P.filter (fun p => p.1 = p.2)).card := by
  let Peq := P.filter (fun p => p.1 = p.2)
  let Pne := P.filter (fun p => p.1 ≠ p.2)
  have hpart : Peq.card + Pne.card = P.card := card_filter_add_not P (fun p => p.1 = p.2)
  have himg_union : P.image f = Peq.image f ∪ Pne.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_union, Peq, Pne, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases h : p.1 = p.2
      · exact Or.inl ⟨p, ⟨hp, h⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
    · rintro (⟨p, ⟨hp, _⟩, rfl⟩ | ⟨p, ⟨hp, _⟩, rfl⟩) <;> exact ⟨p, hp, rfl⟩
  have hdisj : Disjoint (Peq.image f) (Pne.image f) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.1 hy1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨q, hq, hfq⟩
    have hp' := (Finset.mem_filter.1 hp).2
    have hq' := (Finset.mem_filter.1 hq).2
    rcases (heq p q).1 hfq.symm with rfl | rfl
    · exact hq' hp'
    · exact hq' hp'.symm
  have h1 : Peq.card = 1 * (Peq.image f).card := by
    apply card_image_of_const_fiber
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨p, hp, rfl⟩
    have hset : Peq.filter (fun q => f q = f p) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton, Peq]
      constructor
      · rintro ⟨⟨_, _⟩, hfq⟩
        have hp' := (Finset.mem_filter.1 hp).2
        rcases (heq p q).1 hfq.symm with rfl | rfl
        · rfl
        · rcases p with ⟨a, b⟩; dsimp at hp'; subst hp'; rfl
      · rintro rfl; exact ⟨Finset.mem_filter.1 hp, rfl⟩
    rw [hset, Finset.card_singleton]
  have h2 : Pne.card = 2 * (Pne.image f).card := by
    apply card_image_of_const_fiber
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨p, hp, rfl⟩
    have hpP := (Finset.mem_filter.1 hp).1
    have hpne := (Finset.mem_filter.1 hp).2
    have hset : Pne.filter (fun q => f q = f p) = {p, (p.2, p.1)} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Pne]
      constructor
      · rintro ⟨_, hfq⟩
        exact (heq p q).1 hfq.symm
      · rintro (rfl | rfl)
        · exact ⟨⟨hpP, hpne⟩, rfl⟩
        · exact ⟨⟨hsym p hpP, hpne.symm⟩, ((heq p (p.2, p.1)).2 (Or.inr rfl)).symm⟩
    rw [hset, Finset.card_pair]
    intro h
    exact hpne (congrArg Prod.fst h)
  rw [himg_union, Finset.card_union_of_disjoint hdisj]
  change _ = _ + Peq.card
  omega

private lemma orbit_count_C3 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset (α × α × α)) (f : α × α × α → β)
    (hrot : ∀ p ∈ P, (p.2.1, p.2.2, p.1) ∈ P)
    (heq : ∀ p q, f p = f q ↔
      q = p ∨ q = (p.2.1, p.2.2, p.1) ∨ q = (p.2.2, p.1, p.2.1)) :
    3 * (P.image f).card =
      P.card + 2 * (P.filter (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2)).card := by
  let Peq := P.filter (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2)
  let Pne := P.filter (fun p => ¬(p.1 = p.2.1 ∧ p.2.1 = p.2.2))
  have hpart : Peq.card + Pne.card = P.card :=
    card_filter_add_not P (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2)
  have himg_union : P.image f = Peq.image f ∪ Pne.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_union, Peq, Pne, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases h : p.1 = p.2.1 ∧ p.2.1 = p.2.2
      · exact Or.inl ⟨p, ⟨hp, h⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
    · rintro (⟨p, ⟨hp, _⟩, rfl⟩ | ⟨p, ⟨hp, _⟩, rfl⟩) <;> exact ⟨p, hp, rfl⟩
  have hdisj : Disjoint (Peq.image f) (Pne.image f) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.1 hy1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨q, hq, hfq⟩
    have hp' := (Finset.mem_filter.1 hp).2
    have hq' := (Finset.mem_filter.1 hq).2
    rcases (heq p q).1 hfq.symm with rfl | rfl | rfl
    · exact hq' hp'
    · exact hq' ⟨hp'.2, (hp'.1.trans hp'.2).symm⟩
    · exact hq' ⟨(hp'.1.trans hp'.2).symm, hp'.1⟩
  have h1 : Peq.card = 1 * (Peq.image f).card := by
    apply card_image_of_const_fiber
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨p, hp, rfl⟩
    have hset : Peq.filter (fun q => f q = f p) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton, Peq]
      constructor
      · rintro ⟨_, hfq⟩
        have hp' := (Finset.mem_filter.1 hp).2
        rcases p with ⟨a, b, c⟩; dsimp at hp'
        rcases hp' with ⟨rfl, rfl⟩
        rcases (heq (a, a, a) q).1 hfq.symm with rfl | rfl | rfl <;> rfl
      · rintro rfl; exact ⟨Finset.mem_filter.1 hp, rfl⟩
    rw [hset, Finset.card_singleton]
  have h3 : Pne.card = 3 * (Pne.image f).card := by
    apply card_image_of_const_fiber
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨p, hp, rfl⟩
    have hpP := (Finset.mem_filter.1 hp).1
    have hpne := (Finset.mem_filter.1 hp).2
    let p1 := (p.2.1, p.2.2, p.1)
    let p2 := (p.2.2, p.1, p.2.1)
    have hp1P : p1 ∈ P := hrot p hpP
    have hp2P : p2 ∈ P := hrot p1 hp1P
    have hset : Pne.filter (fun q => f q = f p) = {p, p1, p2} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Pne]
      constructor
      · rintro ⟨_, hfq⟩; exact (heq p q).1 hfq.symm
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨hpP, hpne⟩, rfl⟩
        · refine ⟨⟨hp1P, fun ⟨h1, h2⟩ => hpne ⟨(h1.trans h2).symm, h1⟩⟩, ?_⟩
          exact ((heq p p1).2 (Or.inr (Or.inl rfl))).symm
        · refine ⟨⟨hp2P, fun ⟨h1, h2⟩ => hpne ⟨h2, (h1.trans h2).symm⟩⟩, ?_⟩
          exact ((heq p p2).2 (Or.inr (Or.inr rfl))).symm
    have hne1 : p ≠ p1 := fun h => hpne ⟨congrArg Prod.fst h, congrArg (fun x => x.2.1) h⟩
    have hne2 : p ≠ p2 := fun h => by
      have h1 : p.1 = p.2.2 := congrArg Prod.fst h
      have h2 : p.2.1 = p.1 := congrArg (fun x => x.2.1) h
      exact hpne ⟨h2.symm, h2.trans h1⟩
    have hne3 : p1 ≠ p2 := fun h => by
      have h1 : p.2.1 = p.2.2 := congrArg Prod.fst h
      have h2 : p.2.2 = p.1 := congrArg (fun x => x.2.1) h
      exact hpne ⟨(h1.trans h2).symm, h1⟩
    rw [hset, Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  rw [himg_union, Finset.card_union_of_disjoint hdisj]
  change _ = _ + 2 * Peq.card
  omega

private lemma orbit_count_C4 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset (α × α × α × α)) (f : α × α × α × α → β)
    (hrot : ∀ p ∈ P, (p.2.1, p.2.2.1, p.2.2.2, p.1) ∈ P)
    (heq : ∀ p q, f p = f q ↔
      q = p ∨
      q = (p.2.1, p.2.2.1, p.2.2.2, p.1) ∨
      q = (p.2.2.1, p.2.2.2, p.1, p.2.1) ∨
      q = (p.2.2.2, p.1, p.2.1, p.2.2.1)) :
    4 * (P.image f).card =
      P.card +
      (P.filter (fun p => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2)).card +
      2 * (P.filter (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2)).card := by
  let P1 := P.filter (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2)
  let P12 := P.filter (fun p => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2)
  let P2 := P.filter (fun p => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 ∧ p.1 ≠ p.2.1)
  let P4 := P.filter (fun p => ¬(p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2))
  have hP12 : P12 = P1 ∪ P2 := by
    ext p
    simp only [P12, P1, P2, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, h1, h2⟩
      by_cases h12 : p.1 = p.2.1
      · exact Or.inl ⟨hp, h12, h12.symm.trans h1, h1.symm.trans (h12.trans h2)⟩
      · exact Or.inr ⟨hp, h1, h2, h12⟩
    · rintro (⟨hp, h1, h2, h3⟩ | ⟨hp, h1, h2, _⟩)
      · exact ⟨hp, h1.trans h2, h2.trans h3⟩
      · exact ⟨hp, h1, h2⟩
  have hdisj12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.1 hp2).2.2.2 (Finset.mem_filter.1 hp1).2.1
  have hcardP12 : P12.card = P1.card + P2.card := by
    rw [hP12, Finset.card_union_of_disjoint hdisj12]
  have hcardP : P12.card + P4.card = P.card :=
    card_filter_add_not P (fun p => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2)
  have himg_union : P.image f = P1.image f ∪ P2.image f ∪ P4.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_union, P1, P2, P4, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases h : p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2
      · by_cases h12 : p.1 = p.2.1
        · exact Or.inl (Or.inl ⟨p, ⟨hp, h12, h12.symm.trans h.1, h.1.symm.trans (h12.trans h.2)⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨p, ⟨hp, h.1, h.2, h12⟩, rfl⟩)
      · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
    · rintro ((⟨p, ⟨hp, _⟩, rfl⟩ | ⟨p, ⟨hp, _⟩, rfl⟩) | ⟨p, ⟨hp, _⟩, rfl⟩) <;> exact ⟨p, hp, rfl⟩
  have hdisj_img12 : Disjoint (P1.image f) (P2.image f) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.1 hy1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨q, hq, hfq⟩
    have hp' := (Finset.mem_filter.1 hp).2
    have hq' := (Finset.mem_filter.1 hq).2
    rcases p with ⟨a, b, c, d⟩; dsimp at *
    rcases hp' with ⟨rfl, rfl, rfl⟩
    rcases (heq (a, a, a, a) q).1 hfq.symm with rfl | rfl | rfl | rfl <;> exact hq'.2.2 rfl
  have hdisj_img124 : Disjoint (P1.image f ∪ P2.image f) (P4.image f) := by
    rw [Finset.disjoint_left]
    intro y hy12 hy4
    rcases Finset.mem_image.1 hy4 with ⟨q, hq, hfq⟩
    have hq' := (Finset.mem_filter.1 hq).2
    have hp12 : ∃ p ∈ P12, f p = y := by
      rcases Finset.mem_union.1 hy12 with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨p, hp, rfl⟩
        exact ⟨p, hP12 ▸ Finset.mem_union_left _ hp, rfl⟩
      · rcases Finset.mem_image.1 h2 with ⟨p, hp, rfl⟩
        exact ⟨p, hP12 ▸ Finset.mem_union_right _ hp, rfl⟩
    rcases hp12 with ⟨p, hp, hfp⟩
    have hp' := (Finset.mem_filter.1 hp).2
    rcases p with ⟨a, b, c, d⟩; dsimp at *
    rcases hp' with ⟨rfl, rfl⟩
    rcases (heq (a, b, a, b) q).1 (hfp.trans hfq.symm) with rfl | rfl | rfl | rfl <;>
      exact hq' ⟨rfl, rfl⟩
  have h1 : P1.card = 1 * (P1.image f).card := by
    apply card_image_of_const_fiber
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨p, hp, rfl⟩
    have hp' := (Finset.mem_filter.1 hp).2
    have hset : P1.filter (fun q => f q = f p) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton, P1]
      constructor
      · rintro ⟨_, hfq⟩
        rcases p with ⟨a, b, c, d⟩; dsimp at hp'
        rcases hp' with ⟨rfl, rfl, rfl⟩
        rcases (heq (a, a, a, a) q).1 hfq.symm with rfl | rfl | rfl | rfl <;> rfl
      · rintro rfl; exact ⟨Finset.mem_filter.1 hp, rfl⟩
    rw [hset, Finset.card_singleton]
  have h2 : P2.card = 2 * (P2.image f).card := by
    apply card_image_of_const_fiber
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨p, hp, rfl⟩
    have hpP := (Finset.mem_filter.1 hp).1
    have hp' := (Finset.mem_filter.1 hp).2
    let p1 := (p.2.1, p.2.2.1, p.2.2.2, p.1)
    have hp1P : p1 ∈ P := hrot p hpP
    have hset : P2.filter (fun q => f q = f p) = {p, p1} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P2]
      constructor
      · rintro ⟨_, hfq⟩
        rcases p with ⟨a, b, c, d⟩; dsimp only [p1] at hp' ⊢
        rcases hp' with ⟨rfl, rfl, _⟩
        rcases (heq (a, b, a, b) q).1 hfq.symm with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨hpP, hp'⟩, rfl⟩
        · refine ⟨⟨hp1P, ?_⟩, ((heq p p1).2 (Or.inr (Or.inl rfl))).symm⟩
          rcases p with ⟨a, b, c, d⟩; dsimp only [p1] at hp' ⊢
          rcases hp' with ⟨rfl, rfl, hne⟩
          exact ⟨rfl, rfl, hne.symm⟩
    have hne : p ≠ p1 := fun h => hp'.2.2 (congrArg Prod.fst h)
    rw [hset, Finset.card_pair hne]
  have h4 : P4.card = 4 * (P4.image f).card := by
    apply card_image_of_const_fiber
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨p, hp, rfl⟩
    have hpP := (Finset.mem_filter.1 hp).1
    have hp' := (Finset.mem_filter.1 hp).2
    let p1 := (p.2.1, p.2.2.1, p.2.2.2, p.1)
    let p2 := (p.2.2.1, p.2.2.2, p.1, p.2.1)
    let p3 := (p.2.2.2, p.1, p.2.1, p.2.2.1)
    have hp1P : p1 ∈ P := hrot p hpP
    have hp2P : p2 ∈ P := hrot p1 hp1P
    have hp3P : p3 ∈ P := hrot p2 hp2P
    have hset : P4.filter (fun q => f q = f p) = {p, p1, p2, p3} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P4]
      constructor
      · rintro ⟨_, hfq⟩; exact (heq p q).1 hfq.symm
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨⟨hpP, hp'⟩, rfl⟩
        · refine ⟨⟨hp1P, fun ⟨h1, h2⟩ => hp' ⟨h2.symm, h1⟩⟩, ?_⟩
          exact ((heq p p1).2 (Or.inr (Or.inl rfl))).symm
        · refine ⟨⟨hp2P, fun ⟨h1, h2⟩ => hp' ⟨h1.symm, h2.symm⟩⟩, ?_⟩
          exact ((heq p p2).2 (Or.inr (Or.inr (Or.inl rfl)))).symm
        · refine ⟨⟨hp3P, fun ⟨h1, h2⟩ => hp' ⟨h2, h1.symm⟩⟩, ?_⟩
          exact ((heq p p3).2 (Or.inr (Or.inr (Or.inr rfl)))).symm
    rcases p with ⟨a, b, c, d⟩; dsimp only [p1, p2, p3] at *
    have h01 : (a, b, c, d) ≠ (b, c, d, a) := fun h => by
      simp only [Prod.mk.injEq] at h; exact hp' ⟨h.1.trans h.2.1, h.2.1.trans h.2.2.1⟩
    have h02 : (a, b, c, d) ≠ (c, d, a, b) := fun h => by
      simp only [Prod.mk.injEq] at h; exact hp' ⟨h.1, h.2.1⟩
    have h03 : (a, b, c, d) ≠ (d, a, b, c) := fun h => by
      simp only [Prod.mk.injEq] at h
      exact hp' ⟨(h.2.2.1.trans h.2.1).symm, (h.2.2.2.trans h.2.2.1).symm⟩
    have h12 : (b, c, d, a) ≠ (c, d, a, b) := fun h => by
      simp only [Prod.mk.injEq] at h
      exact hp' ⟨(h.2.1.trans h.2.2.1).symm, h.1.trans h.2.1⟩
    have h13 : (b, c, d, a) ≠ (d, a, b, c) := fun h => by
      simp only [Prod.mk.injEq] at h; exact hp' ⟨h.2.1.symm, h.1⟩
    have h23 : (c, d, a, b) ≠ (d, a, b, c) := fun h => by
      simp only [Prod.mk.injEq] at h
      exact hp' ⟨h.2.2.1.trans h.2.2.2, (h.2.1.trans h.2.2.1).symm⟩
    rw [hset,
      Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_pair h23]
  rw [himg_union, Finset.card_union_of_disjoint hdisj_img124,
    Finset.card_union_of_disjoint hdisj_img12]
  change _ = _ + P12.card + 2 * P1.card
  omega

/-! ### Step 4: Tuple Finsets and cardinality formulas -/

private noncomputable def P2 (a b N : ℕ) : Finset (Mobile × Mobile) :=
  (Finset.HasAntidiagonal.antidiagonal N).biUnion (fun p => FS p.1 a ×ˢ FS p.2 b)

private lemma mem_P2 {a b N : ℕ} {xy : Mobile × Mobile} :
    xy ∈ P2 a b N ↔
      (qcounts xy.1).1 + (qcounts xy.2).1 = N ∧
      (qcounts xy.1).2 = a ∧ (qcounts xy.2).2 = b := by
  simp only [P2, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product, mem_FS]
  constructor
  · rintro ⟨⟨i, j⟩, hij, h1, h2⟩
    rw [h1, h2]; exact ⟨hij, rfl, rfl⟩
  · rintro ⟨hsum, ha, hb⟩
    refine ⟨((qcounts xy.1).1, (qcounts xy.2).1), hsum, ?_, ?_⟩
    · exact Prod.ext rfl ha
    · exact Prod.ext rfl hb

private lemma mem_P2_mk {a b N : ℕ} {x y : Mobile} :
    (x, y) ∈ P2 a b N ↔
      (qcounts x).1 + (qcounts y).1 = N ∧ (qcounts x).2 = a ∧ (qcounts y).2 = b :=
  mem_P2

private lemma card_P2 (a b N : ℕ) :
    (P2 a b N).card = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, m a p.1 * m b p.2 := by
  unfold P2
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.card_product]; rfl
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro xy h1 h2
    simp only [Finset.mem_product, mem_FS] at h1 h2
    apply hpq
    exact Prod.ext
      (Prod.mk.inj (h1.1.symm.trans h2.1)).1
      (Prod.mk.inj (h1.2.symm.trans h2.2)).1

private lemma card_P2_diag (a N : ℕ) :
    ((P2 a a N).filter (fun p => p.1 = p.2)).card = if 2 ∣ N then m a (N / 2) else 0 := by
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    have hmul : 2 * k / 2 = k := by omega
    rw [hmul]
    unfold m
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_P2] at hp
      rw [mem_FS]
      rcases hp with ⟨⟨hsum, ha, _⟩, heq⟩
      rw [← heq] at hsum
      exact Prod.ext (by omega) ha
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      ext
      · exact hpq
      · exact hp.2.symm.trans (hpq.trans hq.2)
    · intro x hx
      rw [mem_FS] at hx
      refine ⟨(x, x), ?_, rfl⟩
      rw [Finset.mem_filter, mem_P2]
      exact ⟨⟨by rw [hx]; dsimp; omega, by rw [hx], by rw [hx]⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter, mem_P2] at hp
    rcases hp with ⟨⟨hsum, _, _⟩, heq⟩
    rw [heq] at hsum
    exact hdiv ⟨(qcounts p.2).1, by omega⟩

private noncomputable def P3 (a b c N : ℕ) : Finset (Mobile × Mobile × Mobile) :=
  (Finset.HasAntidiagonal.antidiagonal N).biUnion (fun p =>
    (P2 a b p.1).biUnion (fun xy => (FS p.2 c).image (fun z => (xy.1, xy.2, z))))

private lemma mem_P3 {a b c N : ℕ} {xyz : Mobile × Mobile × Mobile} :
    xyz ∈ P3 a b c N ↔
      (qcounts xyz.1).1 + (qcounts xyz.2.1).1 + (qcounts xyz.2.2).1 = N ∧
      (qcounts xyz.1).2 = a ∧ (qcounts xyz.2.1).2 = b ∧ (qcounts xyz.2.2).2 = c := by
  simp only [P3, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_image, mem_P2, mem_FS]
  constructor
  · rintro ⟨⟨i, j⟩, hij, ⟨x, y⟩, ⟨hxy, ha, hb⟩, z, hz, rfl⟩
    dsimp at hxy ha hb ⊢
    rw [hz]; exact ⟨by omega, ha, hb, rfl⟩
  · rintro ⟨hsum, ha, hb, hc⟩
    refine ⟨((qcounts xyz.1).1 + (qcounts xyz.2.1).1, (qcounts xyz.2.2).1), hsum,
      (xyz.1, xyz.2.1), ⟨rfl, ha, hb⟩, xyz.2.2, Prod.ext rfl hc, rfl⟩

private lemma mem_P3_mk {a b c N : ℕ} {x y z : Mobile} :
    (x, y, z) ∈ P3 a b c N ↔
      (qcounts x).1 + (qcounts y).1 + (qcounts z).1 = N ∧
      (qcounts x).2 = a ∧ (qcounts y).2 = b ∧ (qcounts z).2 = c :=
  mem_P3

private lemma card_P3 (a b c N : ℕ) :
    (P3 a b c N).card = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, (P2 a b p.1).card * m c p.2 := by
  unfold P3
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2 |> (Prod.mk.inj ·) |>.2)]
      rw [Finset.sum_const, smul_eq_mul]; rfl
    · intro xy1 _ xy2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.1 ht1 with ⟨z1, _, rfl⟩
      rcases Finset.mem_image.1 ht2 with ⟨z2, _, heq⟩
      apply hne
      ext
      · exact (Prod.mk.inj heq).1.symm
      · exact (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_P2, mem_FS] at ht1 ht2
    rcases ht1 with ⟨xy1, ⟨hxy1, _, _⟩, z1, hz1, rfl⟩
    rcases ht2 with ⟨xy2, ⟨hxy2, _, _⟩, z2, hz2, heq⟩
    have hx : xy1.1 = xy2.1 := (Prod.mk.inj heq).1.symm
    have hy : xy1.2 = xy2.2 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    have hz : z1 = z2 := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
    apply hpq
    ext
    · rw [← hxy1, ← hxy2, hx, hy]
    · rw [← hz] at hz2; exact (congrArg Prod.fst hz1).symm.trans (congrArg Prod.fst hz2)

private lemma card_P3_diag (a N : ℕ) :
    ((P3 a a a N).filter (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2)).card =
      if 3 ∣ N then m a (N / 3) else 0 := by
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    have hmul : 3 * k / 3 = k := by omega
    rw [hmul]
    unfold m
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_P3] at hp
      rw [mem_FS]
      rcases hp with ⟨⟨hsum, ha, _, _⟩, h1, h2⟩
      rw [← h1, ← h2, ← h1] at hsum
      exact Prod.ext (by omega) ha
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      rcases p with ⟨x1, y1, z1⟩; rcases q with ⟨x2, y2, z2⟩; dsimp at *
      subst hpq
      exact Prod.ext rfl (Prod.ext (hp.2.1.symm.trans hq.2.1)
        ((hp.2.1.trans hp.2.2).symm.trans (hq.2.1.trans hq.2.2)))
    · intro x hx
      rw [mem_FS] at hx
      refine ⟨(x, x, x), ?_, rfl⟩
      rw [Finset.mem_filter, mem_P3]
      exact ⟨⟨by rw [hx]; dsimp; omega, by rw [hx], by rw [hx], by rw [hx]⟩, rfl, rfl⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter, mem_P3] at hp
    rcases hp with ⟨⟨hsum, _, _, _⟩, h1, h2⟩
    rw [← h2, ← h1] at hsum
    exact hdiv ⟨(qcounts p.1).1, by omega⟩

private noncomputable def P4 (a b c d N : ℕ) : Finset (Mobile × Mobile × Mobile × Mobile) :=
  (Finset.HasAntidiagonal.antidiagonal N).biUnion (fun p =>
    (P3 a b c p.1).biUnion (fun xyz => (FS p.2 d).image (fun w => (xyz.1, xyz.2.1, xyz.2.2, w))))

private lemma mem_P4 {a b c d N : ℕ} {t : Mobile × Mobile × Mobile × Mobile} :
    t ∈ P4 a b c d N ↔
      (qcounts t.1).1 + (qcounts t.2.1).1 + (qcounts t.2.2.1).1 + (qcounts t.2.2.2).1 = N ∧
      (qcounts t.1).2 = a ∧ (qcounts t.2.1).2 = b ∧
      (qcounts t.2.2.1).2 = c ∧ (qcounts t.2.2.2).2 = d := by
  simp only [P4, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_image, mem_P3, mem_FS]
  constructor
  · rintro ⟨⟨i, j⟩, hij, ⟨x, y, z⟩, ⟨hxyz, ha, hb, hc⟩, w, hw, rfl⟩
    dsimp at hxyz ha hb hc ⊢
    rw [hw]; exact ⟨by omega, ha, hb, hc, rfl⟩
  · rintro ⟨hsum, ha, hb, hc, hd⟩
    refine ⟨((qcounts t.1).1 + (qcounts t.2.1).1 + (qcounts t.2.2.1).1, (qcounts t.2.2.2).1),
      hsum, (t.1, t.2.1, t.2.2.1), ⟨rfl, ha, hb, hc⟩, t.2.2.2, Prod.ext rfl hd, rfl⟩

private lemma mem_P4_mk {a b c d N : ℕ} {x y z w : Mobile} :
    (x, y, z, w) ∈ P4 a b c d N ↔
      (qcounts x).1 + (qcounts y).1 + (qcounts z).1 + (qcounts w).1 = N ∧
      (qcounts x).2 = a ∧ (qcounts y).2 = b ∧ (qcounts z).2 = c ∧ (qcounts w).2 = d :=
  mem_P4

private lemma card_P4 (a b c d N : ℕ) :
    (P4 a b c d N).card = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, (P3 a b c p.1).card * m d p.2 := by
  unfold P4
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.card_biUnion]
    · have hinj : ∀ xyz : Mobile × Mobile × Mobile,
          Function.Injective (fun w : Mobile => (xyz.1, xyz.2.1, xyz.2.2, w)) := by
        intro xyz w1 w2 h
        exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      simp only [Finset.card_image_of_injective _ (hinj _)]
      rw [Finset.sum_const, smul_eq_mul]; rfl
    · intro t1 _ t2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.1 hu1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.1 hu2 with ⟨w2, _, heq⟩
      apply hne
      rcases t1 with ⟨x1, y1, z1⟩; rcases t2 with ⟨x2, y2, z2⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, _⟩; rfl
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_P3, mem_FS] at hu1 hu2
    rcases hu1 with ⟨t1, ⟨ht1, _, _, _⟩, w1, hw1, rfl⟩
    rcases hu2 with ⟨t2, ⟨ht2, _, _, _⟩, w2, hw2, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hx, hy, hz, hw⟩
    apply hpq
    ext
    · rw [← ht1, ← ht2, hx, hy, hz]
    · rw [← hw] at hw1; exact (congrArg Prod.fst hw1).symm.trans (congrArg Prod.fst hw2)

private lemma card_P4_half (a N : ℕ) :
    ((P4 a a a a N).filter (fun p => p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2)).card =
      if 2 ∣ N then (P2 a a (N / 2)).card else 0 := by
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    have hmul : 2 * k / 2 = k := by omega
    rw [hmul]
    refine Finset.card_bij (fun p _ => (p.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_P4] at hp
      rw [mem_P2_mk]
      rcases hp with ⟨⟨hsum, ha, hb, _, _⟩, h1, h2⟩
      rw [← h1, ← h2] at hsum
      exact ⟨by omega, ha, hb⟩
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      rcases p with ⟨x1, y1, z1, w1⟩; rcases q with ⟨x2, y2, z2, w2⟩
      simp only [Prod.mk.injEq] at hpq hp hq ⊢
      exact ⟨hpq.1, hpq.2, hp.2.1.symm.trans (hpq.1.trans hq.2.1),
        hp.2.2.symm.trans (hpq.2.trans hq.2.2)⟩
    · intro xy hxy
      rw [mem_P2] at hxy
      refine ⟨(xy.1, xy.2, xy.1, xy.2), ?_, rfl⟩
      rw [Finset.mem_filter, mem_P4_mk]
      exact ⟨⟨by omega, hxy.2.1, hxy.2.2, hxy.2.1, hxy.2.2⟩, rfl, rfl⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter, mem_P4] at hp
    rcases hp with ⟨⟨hsum, _, _, _, _⟩, h1, h2⟩
    rw [← h1, ← h2] at hsum
    exact hdiv ⟨(qcounts p.1).1 + (qcounts p.2.1).1, by omega⟩

private lemma card_P4_diag (a N : ℕ) :
    ((P4 a a a a N).filter (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2.1 ∧ p.2.2.1 = p.2.2.2)).card =
      if 4 ∣ N then m a (N / 4) else 0 := by
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    have hmul : 4 * k / 4 = k := by omega
    rw [hmul]
    unfold m
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_P4] at hp
      rw [mem_FS]
      rcases hp with ⟨⟨hsum, ha, _, _, _⟩, h1, h2, h3⟩
      rw [← h3, ← h2, ← h1] at hsum
      exact Prod.ext (by omega) ha
    · intro p hp q hq hpq
      rw [Finset.mem_filter] at hp hq
      rcases p with ⟨x1, y1, z1, w1⟩; rcases q with ⟨x2, y2, z2, w2⟩
      simp only [Prod.mk.injEq] at hp hq ⊢
      have : x1 = x2 := hpq
      subst this
      exact ⟨rfl, hp.2.1.symm.trans hq.2.1,
        (hp.2.1.trans hp.2.2.1).symm.trans (hq.2.1.trans hq.2.2.1),
        (hp.2.1.trans (hp.2.2.1.trans hp.2.2.2)).symm.trans (hq.2.1.trans (hq.2.2.1.trans hq.2.2.2))⟩
    · intro x hx
      rw [mem_FS] at hx
      refine ⟨(x, x, x, x), ?_, rfl⟩
      rw [Finset.mem_filter, mem_P4]
      exact ⟨⟨by rw [hx]; dsimp; omega, by rw [hx], by rw [hx], by rw [hx], by rw [hx]⟩,
        rfl, rfl, rfl⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter, mem_P4] at hp
    rcases hp with ⟨⟨hsum, _, _, _, _⟩, h1, h2, h3⟩
    rw [← h3, ← h2, ← h1] at hsum
    exact hdiv ⟨(qcounts p.1).1, by omega⟩

/-! ### Step 5: Exact recurrences for m 1, m 2, m 3, m 4 -/

private lemma m1_succ (n : ℕ) : m 1 (n + 1) = 1 := by
  induction n with
  | zero =>
    unfold m
    have hset : FS 1 1 = {nodeQ []} := by
      ext q
      rw [mem_FS, Finset.mem_singleton]
      constructor
      · intro hq
        obtain ⟨l, rfl⟩ := exists_nodeQ q
        cases l with
        | nil => rfl
        | cons x xs =>
          rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)] at hq
          have hx := (qcounts_pos x).1
          simp only [List.map_cons, List.sum_cons, Prod.mk.injEq] at hq
          omega
      · rintro rfl; exact qcounts_nodeQ_nil
    rw [hset, Finset.card_singleton]
  | succ n ih =>
    unfold m
    have hset : FS (n + 2) 1 = (FS (n + 1) 1).image (fun x => nodeQ [x]) := by
      ext q
      rw [mem_FS, Finset.mem_image]
      constructor
      · intro hq
        obtain ⟨l, rfl⟩ := exists_nodeQ q
        cases l with
        | nil => rw [qcounts_nodeQ_nil] at hq; simp at hq
        | cons x xs =>
          rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)] at hq
          cases xs with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero, Prod.mk.injEq] at hq
            refine ⟨x, mem_FS.2 (Prod.ext (by omega) hq.2), rfl⟩
          | cons y ys =>
            simp only [List.map_cons, List.sum_cons, Prod.mk.injEq] at hq
            have hx := (qcounts_pos x).2
            have hy := (qcounts_pos y).2
            omega
      · rintro ⟨x, hx, rfl⟩
        rw [mem_FS] at hx
        rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp [hx]
        omega
    rw [hset, Finset.card_image_of_injective]
    · exact ih
    · intro x y h
      rw [nodeQ_eq_iff, isRotated_singleton] at h
      exact h

private lemma m2_recurrence (n : ℕ) :
    2 * m 2 (n + 1) = 2 * m 2 n + (P2 1 1 n).card + (if 2 ∣ n then m 1 (n / 2) else 0) := by
  let A1 : Finset Mobile := (FS n 2).image (fun x => nodeQ [x])
  let A2 : Finset Mobile := (P2 1 1 n).image (fun p => nodeQ [p.1, p.2])
  have hFS : FS (n + 1) 2 = A1 ∪ A2 := by
    ext q
    rw [mem_FS, Finset.mem_union]
    constructor
    · intro hq
      obtain ⟨l, rfl⟩ := exists_nodeQ q
      cases l with
      | nil => rw [qcounts_nodeQ_nil] at hq; simp at hq
      | cons x xs =>
        rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)] at hq
        cases xs with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, Prod.mk.injEq] at hq
          exact Or.inl (Finset.mem_image.2 ⟨x, mem_FS.2 (Prod.ext (by omega) hq.2), rfl⟩)
        | cons y ys =>
          cases ys with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero, Prod.mk.injEq] at hq
            have hx := (qcounts_pos x).2
            have hy := (qcounts_pos y).2
            refine Or.inr (Finset.mem_image.2 ⟨(x, y), mem_P2_mk.2 ⟨by omega, by omega, by omega⟩, rfl⟩)
          | cons z zs =>
            simp only [List.map_cons, List.sum_cons, Prod.mk.injEq] at hq
            have hx := (qcounts_pos x).2
            have hy := (qcounts_pos y).2
            have hz := (qcounts_pos z).2
            omega
    · rintro (h | h)
      · rcases Finset.mem_image.1 h with ⟨x, hx, rfl⟩
        rw [mem_FS] at hx
        rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp [hx, Nat.add_comm]
      · rcases Finset.mem_image.1 h with ⟨⟨x, y⟩, hxy, rfl⟩
        rw [mem_P2] at hxy; dsimp at hxy
        rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        ext <;> dsimp <;> omega
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_image.1 h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨p, _, heq⟩
    rw [nodeQ_eq_iff] at heq
    have := isRotated_length_eq heq
    simp at this
  have hA1 : A1.card = m 2 n := by
    rw [Finset.card_image_of_injective]
    · rfl
    · intro x y h; rw [nodeQ_eq_iff, isRotated_singleton] at h; exact h
  have hA2 : 2 * A2.card = (P2 1 1 n).card + (if 2 ∣ n then m 1 (n / 2) else 0) := by
    rw [← card_P2_diag 1 n]
    refine orbit_count_C2 (P2 1 1 n) (fun p => nodeQ [p.1, p.2]) ?_ ?_
    · intro p hp
      rw [mem_P2] at hp
      rw [mem_P2_mk]
      exact ⟨by omega, hp.2.2, hp.2.1⟩
    · intro p q
      rw [nodeQ_eq_iff, isRotated_pair]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (Prod.ext h1.symm h2.symm)
        · exact Or.inr (Prod.ext h1.symm h2.symm)
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  unfold m at *
  rw [hFS, Finset.card_union_of_disjoint hdisj, hA1]
  omega

private lemma m3_recurrence (n : ℕ) :
    3 * m 3 (n + 1) =
      3 * m 3 n + 3 * (P2 2 1 n).card + (P3 1 1 1 n).card +
      2 * (if 3 ∣ n then m 1 (n / 3) else 0) := by
  let A1 : Finset Mobile := (FS n 3).image (fun x => nodeQ [x])
  let A2 : Finset Mobile := (P2 2 1 n).image (fun p => nodeQ [p.1, p.2])
  let A3 : Finset Mobile := (P3 1 1 1 n).image (fun p => nodeQ [p.1, p.2.1, p.2.2])
  have hFS : FS (n + 1) 3 = A1 ∪ A2 ∪ A3 := by
    ext q
    rw [mem_FS, Finset.mem_union, Finset.mem_union]
    constructor
    · intro hq
      obtain ⟨l, rfl⟩ := exists_nodeQ q
      cases l with
      | nil => rw [qcounts_nodeQ_nil] at hq; simp at hq
      | cons x xs =>
        rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)] at hq
        cases xs with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, Prod.mk.injEq] at hq
          exact Or.inl (Or.inl (Finset.mem_image.2 ⟨x, mem_FS.2 (Prod.ext (by omega) hq.2), rfl⟩))
        | cons y ys =>
          cases ys with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero, Prod.mk.injEq] at hq
            have hx := (qcounts_pos x).2
            have hy := (qcounts_pos y).2
            by_cases h2 : (qcounts x).2 = 2
            · exact Or.inl (Or.inr (Finset.mem_image.2
                ⟨(x, y), mem_P2_mk.2 ⟨by omega, h2, by omega⟩, rfl⟩))
            · refine Or.inl (Or.inr (Finset.mem_image.2
                ⟨(y, x), mem_P2_mk.2 ⟨by omega, by omega, by omega⟩, ?_⟩))
              rw [nodeQ_eq_iff, isRotated_pair]
              exact Or.inr ⟨rfl, rfl⟩
          | cons z zs =>
            cases zs with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero, Prod.mk.injEq] at hq
              have hx := (qcounts_pos x).2
              have hy := (qcounts_pos y).2
              have hz := (qcounts_pos z).2
              exact Or.inr (Finset.mem_image.2
                ⟨(x, y, z), mem_P3_mk.2 ⟨by omega, by omega, by omega, by omega⟩, rfl⟩)
            | cons w ws =>
              simp only [List.map_cons, List.sum_cons, Prod.mk.injEq] at hq
              have hx := (qcounts_pos x).2
              have hy := (qcounts_pos y).2
              have hz := (qcounts_pos z).2
              have hw := (qcounts_pos w).2
              omega
    · rintro ((h | h) | h)
      · rcases Finset.mem_image.1 h with ⟨x, hx, rfl⟩
        rw [mem_FS] at hx; rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]; simp [hx, Nat.add_comm]
      · rcases Finset.mem_image.1 h with ⟨⟨x, y⟩, hxy, rfl⟩
        rw [mem_P2] at hxy; dsimp at hxy; rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        ext <;> dsimp <;> omega
      · rcases Finset.mem_image.1 h with ⟨⟨x, y, z⟩, hxyz, rfl⟩
        rw [mem_P3] at hxyz; dsimp at hxyz; rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        ext <;> dsimp <;> omega
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_image.1 h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨p, _, heq⟩
    rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
  have hdisj123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]
    intro q h12 h3
    rcases Finset.mem_image.1 h3 with ⟨p3, _, rfl⟩
    rcases Finset.mem_union.1 h12 with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨x, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
    · rcases Finset.mem_image.1 h2 with ⟨p2, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
  have hA1 : A1.card = m 3 n := by
    rw [Finset.card_image_of_injective]
    · rfl
    · intro x y h; rw [nodeQ_eq_iff, isRotated_singleton] at h; exact h
  have hA2 : A2.card = (P2 2 1 n).card := by
    rw [Finset.card_image_of_injOn]
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, mem_P2] at hp1 hp2
    rw [nodeQ_eq_iff, isRotated_pair] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have : (qcounts p1.2).2 = (qcounts p2.1).2 := congrArg (fun x => (qcounts x).2) h1
      omega
  have hA3 : 3 * A3.card = (P3 1 1 1 n).card + 2 * (if 3 ∣ n then m 1 (n / 3) else 0) := by
    rw [← card_P3_diag 1 n]
    refine orbit_count_C3 (P3 1 1 1 n) (fun p => nodeQ [p.1, p.2.1, p.2.2]) ?_ ?_
    · intro p hp
      rw [mem_P3] at hp
      rw [mem_P3_mk]
      exact ⟨by omega, hp.2.2.1, hp.2.2.2, hp.2.1⟩
    · intro p q
      rw [nodeQ_eq_iff, isRotated_triple]
      rcases p with ⟨a1, b1, c1⟩; rcases q with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  unfold m at *
  rw [hFS, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12, hA1, hA2]
  omega

private lemma m4_recurrence (n : ℕ) :
    4 * m 4 (n + 1) =
      4 * m 4 n +
      4 * (P2 3 1 n).card +
      2 * ((P2 2 2 n).card + (if 2 ∣ n then m 2 (n / 2) else 0)) +
      4 * (P3 2 1 1 n).card +
      ((P4 1 1 1 1 n).card +
        (if 2 ∣ n then (P2 1 1 (n / 2)).card else 0) +
        2 * (if 4 ∣ n then m 1 (n / 4) else 0)) := by
  let A1 : Finset Mobile := (FS n 4).image (fun x => nodeQ [x])
  let A2a : Finset Mobile := (P2 3 1 n).image (fun p => nodeQ [p.1, p.2])
  let A2b : Finset Mobile := (P2 2 2 n).image (fun p => nodeQ [p.1, p.2])
  let A3 : Finset Mobile := (P3 2 1 1 n).image (fun p => nodeQ [p.1, p.2.1, p.2.2])
  let A4 : Finset Mobile := (P4 1 1 1 1 n).image (fun p => nodeQ [p.1, p.2.1, p.2.2.1, p.2.2.2])
  have hFS : FS (n + 1) 4 = A1 ∪ A2a ∪ A2b ∪ A3 ∪ A4 := by
    ext q
    rw [mem_FS]
    simp only [Finset.mem_union]
    constructor
    · intro hq
      obtain ⟨l, rfl⟩ := exists_nodeQ q
      cases l with
      | nil => rw [qcounts_nodeQ_nil] at hq; simp at hq
      | cons x xs =>
        rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)] at hq
        cases xs with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, Prod.mk.injEq] at hq
          exact Or.inl (Or.inl (Or.inl (Or.inl
            (Finset.mem_image.2 ⟨x, mem_FS.2 (Prod.ext (by omega) hq.2), rfl⟩))))
        | cons y ys =>
          cases ys with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero, Prod.mk.injEq] at hq
            have hx := (qcounts_pos x).2
            have hy := (qcounts_pos y).2
            by_cases h3 : (qcounts x).2 = 3
            · exact Or.inl (Or.inl (Or.inl (Or.inr
                (Finset.mem_image.2 ⟨(x, y), mem_P2_mk.2 ⟨by omega, h3, by omega⟩, rfl⟩))))
            · by_cases h2 : (qcounts x).2 = 2
              · exact Or.inl (Or.inl (Or.inr
                  (Finset.mem_image.2 ⟨(x, y), mem_P2_mk.2 ⟨by omega, h2, by omega⟩, rfl⟩)))
              · refine Or.inl (Or.inl (Or.inl (Or.inr
                  (Finset.mem_image.2 ⟨(y, x), mem_P2_mk.2 ⟨by omega, by omega, by omega⟩, ?_⟩))))
                rw [nodeQ_eq_iff, isRotated_pair]
                exact Or.inr ⟨rfl, rfl⟩
          | cons z zs =>
            cases zs with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero, Prod.mk.injEq] at hq
              have hx := (qcounts_pos x).2
              have hy := (qcounts_pos y).2
              have hz := (qcounts_pos z).2
              by_cases hx2 : (qcounts x).2 = 2
              · exact Or.inl (Or.inr (Finset.mem_image.2
                  ⟨(x, y, z), mem_P3_mk.2 ⟨by omega, hx2, by omega, by omega⟩, rfl⟩))
              · by_cases hy2 : (qcounts y).2 = 2
                · refine Or.inl (Or.inr (Finset.mem_image.2
                    ⟨(y, z, x), mem_P3_mk.2 ⟨by omega, hy2, by omega, by omega⟩, ?_⟩))
                  rw [nodeQ_eq_iff, isRotated_triple]
                  exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
                · refine Or.inl (Or.inr (Finset.mem_image.2
                    ⟨(z, x, y), mem_P3_mk.2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩))
                  rw [nodeQ_eq_iff, isRotated_triple]
                  exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
            | cons w ws =>
              cases ws with
              | nil =>
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  Nat.add_zero, Prod.mk.injEq] at hq
                have hx := (qcounts_pos x).2
                have hy := (qcounts_pos y).2
                have hz := (qcounts_pos z).2
                have hw := (qcounts_pos w).2
                exact Or.inr (Finset.mem_image.2
                  ⟨(x, y, z, w), mem_P4_mk.2 ⟨by omega, by omega, by omega, by omega, by omega⟩, rfl⟩)
              | cons u us =>
                simp only [List.map_cons, List.sum_cons, Prod.mk.injEq] at hq
                have hx := (qcounts_pos x).2
                have hy := (qcounts_pos y).2
                have hz := (qcounts_pos z).2
                have hw := (qcounts_pos w).2
                have hu := (qcounts_pos u).2
                omega
    · rintro ((((h | h) | h) | h) | h)
      · rcases Finset.mem_image.1 h with ⟨x, hx, rfl⟩
        rw [mem_FS] at hx; rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]; simp [hx, Nat.add_comm]
      · rcases Finset.mem_image.1 h with ⟨⟨x, y⟩, hxy, rfl⟩
        rw [mem_P2] at hxy; dsimp at hxy; rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        ext <;> dsimp <;> omega
      · rcases Finset.mem_image.1 h with ⟨⟨x, y⟩, hxy, rfl⟩
        rw [mem_P2] at hxy; dsimp at hxy; rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        ext <;> dsimp <;> omega
      · rcases Finset.mem_image.1 h with ⟨⟨x, y, z⟩, hxyz, rfl⟩
        rw [mem_P3] at hxyz; dsimp at hxyz; rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        ext <;> dsimp <;> omega
      · rcases Finset.mem_image.1 h with ⟨⟨x, y, z, w⟩, ht, rfl⟩
        rw [mem_P4] at ht; dsimp at ht; rw [qcounts_nodeQ_ne_nil (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        ext <;> dsimp <;> omega
  have hdisj_1_2a : Disjoint A1 A2a := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨_, _, heq⟩
    rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
  have hdisj_12a_2b : Disjoint (A1 ∪ A2a) A2b := by
    rw [Finset.disjoint_left]; intro q h12 h2b
    rcases Finset.mem_image.1 h2b with ⟨p2, hp2, rfl⟩
    rw [mem_P2] at hp2
    rcases Finset.mem_union.1 h12 with h1 | h2a
    · rcases Finset.mem_image.1 h1 with ⟨_, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
    · rcases Finset.mem_image.1 h2a with ⟨p1, hp1, heq⟩
      rw [mem_P2] at hp1
      rw [nodeQ_eq_iff, isRotated_pair] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have : (qcounts p1.1).2 = (qcounts p2.1).2 := congrArg (fun x => (qcounts x).2) h1
        omega
      · have : (qcounts p1.2).2 = (qcounts p2.1).2 := congrArg (fun x => (qcounts x).2) h1
        omega
  have hdisj_12_3 : Disjoint (A1 ∪ A2a ∪ A2b) A3 := by
    rw [Finset.disjoint_left]; intro q h12 h3
    rcases Finset.mem_image.1 h3 with ⟨_, _, rfl⟩
    simp only [Finset.mem_union] at h12
    rcases h12 with (h1 | h2a) | h2b
    · rcases Finset.mem_image.1 h1 with ⟨_, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
    · rcases Finset.mem_image.1 h2a with ⟨_, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
    · rcases Finset.mem_image.1 h2b with ⟨_, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
  have hdisj_123_4 : Disjoint (A1 ∪ A2a ∪ A2b ∪ A3) A4 := by
    rw [Finset.disjoint_left]; intro q h123 h4
    rcases Finset.mem_image.1 h4 with ⟨_, _, rfl⟩
    simp only [Finset.mem_union] at h123
    rcases h123 with ((h1 | h2a) | h2b) | h3
    · rcases Finset.mem_image.1 h1 with ⟨_, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
    · rcases Finset.mem_image.1 h2a with ⟨_, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
    · rcases Finset.mem_image.1 h2b with ⟨_, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
    · rcases Finset.mem_image.1 h3 with ⟨_, _, heq⟩
      rw [nodeQ_eq_iff] at heq; have := isRotated_length_eq heq; simp at this
  have hA1 : A1.card = m 4 n := by
    rw [Finset.card_image_of_injective]
    · rfl
    · intro x y h; rw [nodeQ_eq_iff, isRotated_singleton] at h; exact h
  have hA2a : A2a.card = (P2 3 1 n).card := by
    rw [Finset.card_image_of_injOn]
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, mem_P2] at hp1 hp2
    rw [nodeQ_eq_iff, isRotated_pair] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exfalso
      have : (qcounts p1.2).2 = (qcounts p2.1).2 := congrArg (fun x => (qcounts x).2) h1
      omega
  have hA2b : 2 * A2b.card = (P2 2 2 n).card + (if 2 ∣ n then m 2 (n / 2) else 0) := by
    rw [← card_P2_diag 2 n]
    refine orbit_count_C2 (P2 2 2 n) (fun p => nodeQ [p.1, p.2]) ?_ ?_
    · intro p hp
      rw [mem_P2] at hp
      rw [mem_P2_mk]
      exact ⟨by omega, hp.2.2, hp.2.1⟩
    · intro p q
      rw [nodeQ_eq_iff, isRotated_pair]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (Prod.ext h1.symm h2.symm)
        · exact Or.inr (Prod.ext h1.symm h2.symm)
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  have hA3 : A3.card = (P3 2 1 1 n).card := by
    rw [Finset.card_image_of_injOn]
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe, mem_P3] at hp1 hp2
    rw [nodeQ_eq_iff, isRotated_triple] at heq
    rcases heq with ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact Prod.ext h1 (Prod.ext h2 h3)
    · exfalso
      have : (qcounts p1.2.1).2 = (qcounts p2.1).2 := congrArg (fun x => (qcounts x).2) h1
      omega
    · exfalso
      have : (qcounts p1.2.2).2 = (qcounts p2.1).2 := congrArg (fun x => (qcounts x).2) h1
      omega
  have hA4 : 4 * A4.card =
      (P4 1 1 1 1 n).card +
      (if 2 ∣ n then (P2 1 1 (n / 2)).card else 0) +
      2 * (if 4 ∣ n then m 1 (n / 4) else 0) := by
    rw [← card_P4_half 1 n, ← card_P4_diag 1 n]
    refine orbit_count_C4 (P4 1 1 1 1 n) (fun p => nodeQ [p.1, p.2.1, p.2.2.1, p.2.2.2]) ?_ ?_
    · intro p hp
      rw [mem_P4] at hp ⊢
      dsimp at hp ⊢
      exact ⟨by omega, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hp.2.1⟩
    · intro p q
      rw [nodeQ_eq_iff, isRotated_quad]
      rcases p with ⟨a1, b1, c1, d1⟩; rcases q with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
      · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  unfold m at *
  rw [hFS, Finset.card_union_of_disjoint hdisj_123_4,
    Finset.card_union_of_disjoint hdisj_12_3,
    Finset.card_union_of_disjoint hdisj_12a_2b,
    Finset.card_union_of_disjoint hdisj_1_2a,
    hA1, hA2a, hA3]
  omega

/-! ### Step 6: Power series identities and denominator clearing -/

private noncomputable def M (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (m k n : ℚ))

private lemma coeff_M (k n : ℕ) : PowerSeries.coeff n (M k) = (m k n : ℚ) :=
  PowerSeries.coeff_mk n _

private noncomputable def substPow (d : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if d ∣ n then PowerSeries.coeff (n / d) f else 0)

private lemma coeff_substPow (d n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (substPow d f) = if d ∣ n then PowerSeries.coeff (n / d) f else 0 :=
  PowerSeries.coeff_mk n _

private lemma substPow_add (d : ℕ) (f g : PowerSeries ℚ) :
    substPow d (f + g) = substPow d f + substPow d g := by
  ext n
  simp only [coeff_substPow, map_add]
  split_ifs <;> ring

private lemma substPow_sub (d : ℕ) (f g : PowerSeries ℚ) :
    substPow d (f - g) = substPow d f - substPow d g := by
  ext n
  simp only [coeff_substPow, map_sub]
  split_ifs <;> ring

private lemma substPow_one (d : ℕ) (hd : d ≠ 0) : substPow d 1 = 1 := by
  ext n
  rw [coeff_substPow, PowerSeries.coeff_one, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    split_ifs with h h2
    · exfalso
      obtain ⟨k, hk⟩ := h
      rcases k with _ | k
      · omega
      · rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at h2
        exact Nat.succ_ne_zero k h2
    · rfl
    · rfl

private lemma substPow_X (d : ℕ) (hd : d ≠ 0) : substPow d PowerSeries.X = PowerSeries.X ^ d := by
  ext n
  rw [coeff_substPow, PowerSeries.coeff_X_pow]
  by_cases hnd : n = d
  · subst hnd
    simp [Nat.div_self (Nat.pos_of_ne_zero hd), PowerSeries.coeff_X]
  · simp only [hnd, ↓reduceIte]
    split_ifs with h
    · have hne : n / d ≠ 1 := by
        intro h1
        obtain ⟨k, rfl⟩ := h
        rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at h1
        subst h1
        exact hnd (mul_one d)
      simp [PowerSeries.coeff_X, hne]
    · rfl

private lemma substPow_mul (d : ℕ) (hd : d ≠ 0) (f g : PowerSeries ℚ) :
    substPow d (f * g) = substPow d f * substPow d g := by
  ext n
  rw [coeff_substPow, PowerSeries.coeff_mul]
  by_cases hdiv : d ∣ n
  · obtain ⟨q, rfl⟩ := hdiv
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q hdpos, PowerSeries.coeff_mul]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => d ∣ p.1 ∧ d ∣ p.2)]
    · refine Finset.sum_bij (fun p _ => (p.1 / d, p.2 / d)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        obtain ⟨i, hi⟩ := hp.2.1
        obtain ⟨j, hj⟩ := hp.2.2
        rw [hi, hj, Nat.mul_div_cancel_left _ hdpos, Nat.mul_div_cancel_left _ hdpos]
        have : d * (i + j) = d * q := by linarith
        exact Nat.eq_of_mul_eq_mul_left hdpos this
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_filter] at hp1 hp2
        obtain ⟨i1, hi1⟩ := hp1.2.1; obtain ⟨j1, hj1⟩ := hp1.2.2
        obtain ⟨i2, hi2⟩ := hp2.2.1; obtain ⟨j2, hj2⟩ := hp2.2.2
        simp only [Prod.mk.injEq, hi1, hj1, hi2, hj2, Nat.mul_div_cancel_left _ hdpos] at heq
        ext <;> simp [hi1, hj1, hi2, hj2, heq.1, heq.2]
      · intro r hr
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
        refine ⟨(d * r.1, d * r.2), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by dsimp; rw [← mul_add, hr], ⟨r.1, rfl⟩, ⟨r.2, rfl⟩⟩
        · ext <;> simp [Nat.mul_div_cancel_left _ hdpos]
      · intro p hp
        rw [Finset.mem_filter] at hp
        simp [coeff_substPow, hp.2.1, hp.2.2]
    · intro p _ hne
      simp only [coeff_substPow] at hne
      by_contra h
      push Not at h
      by_cases h1 : d ∣ p.1
      · have h2 : ¬ d ∣ p.2 := h h1
        simp [h1, h2] at hne
      · simp [h1] at hne
  · rw [if_neg hdiv, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have hp' : p.1 + p.2 = n := (Finset.HasAntidiagonal.mem_antidiagonal (A := ℕ)).1 hp
    simp only [coeff_substPow]
    by_cases h1 : d ∣ p.1
    · have h2 : ¬ d ∣ p.2 := fun h2 => hdiv (hp' ▸ dvd_add h1 h2)
      simp [h2]
    · simp [h1]

private lemma substPow_pow (d : ℕ) (hd : d ≠ 0) (f : PowerSeries ℚ) (k : ℕ) :
    substPow d (f ^ k) = (substPow d f) ^ k := by
  induction k with
  | zero => simp [substPow_one d hd]
  | succ k ih => rw [pow_succ, pow_succ, substPow_mul d hd, ih]

private lemma coeff_X_mul_eq (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_succ_X_mul]

private lemma coeff_one_sub_X_mul (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff (n + 1) f - PowerSeries.coeff n f := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

private lemma coeff_M_mul (a b N : ℕ) :
    PowerSeries.coeff N (M a * M b) = ((P2 a b N).card : ℚ) := by
  rw [PowerSeries.coeff_mul, card_P2]
  push_cast
  refine Finset.sum_congr rfl (fun p _ => by simp [coeff_M])

private lemma coeff_M_mul3 (a b c N : ℕ) :
    PowerSeries.coeff N (M a * M b * M c) = ((P3 a b c N).card : ℚ) := by
  rw [PowerSeries.coeff_mul, card_P3]
  push_cast
  refine Finset.sum_congr rfl (fun p _ => by simp [coeff_M_mul, coeff_M])

private lemma coeff_M_mul4 (a b c d N : ℕ) :
    PowerSeries.coeff N (M a * M b * M c * M d) = ((P4 a b c d N).card : ℚ) := by
  rw [PowerSeries.coeff_mul, card_P4]
  push_cast
  refine Finset.sum_congr rfl (fun p _ => by simp [coeff_M_mul3, coeff_M])

private lemma eq_M1 : (1 - PowerSeries.X) * M 1 = PowerSeries.X := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, coeff_M, m_zero]
    simp [PowerSeries.coeff_X]
  | succ n =>
    rw [coeff_one_sub_X_mul, coeff_M, coeff_M, m1_succ]
    cases n with
    | zero => simp [m_zero, PowerSeries.coeff_X]
    | succ n => simp [m1_succ, PowerSeries.coeff_X]

private lemma eq_M1_pow (d : ℕ) (hd : d ≠ 0) :
    (1 - PowerSeries.X ^ d) * substPow d (M 1) = PowerSeries.X ^ d := by
  have h := congrArg (substPow d) eq_M1
  rw [substPow_mul d hd, substPow_sub, substPow_one d hd, substPow_X d hd] at h
  exact h

private lemma eq_M2_rec :
    (1 - PowerSeries.X) * M 2 =
      PowerSeries.X * (M 1 ^ 2 + substPow 2 (M 1)) * PowerSeries.C (1 / 2 : ℚ) := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, coeff_M, m_zero]
    rw [mul_assoc, PowerSeries.coeff_zero_X_mul]
    simp
  | succ n =>
    rw [coeff_one_sub_X_mul, coeff_M, coeff_M]
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul]
    rw [mul_comm _ (PowerSeries.C (1 / 2 : ℚ)), PowerSeries.coeff_C_mul]
    rw [map_add, sq, coeff_M_mul, coeff_substPow]
    have hrec : (2 : ℚ) * (m 2 (n + 1) : ℚ) =
        2 * (m 2 n : ℚ) + ((P2 1 1 n).card : ℚ) +
        (if 2 ∣ n then (m 1 (n / 2) : ℚ) else 0) := by
      have h := congrArg (fun k : ℕ => (k : ℚ)) (m2_recurrence n)
      push_cast at h
      split_ifs at h ⊢ <;> linarith
    simp only [coeff_M]
    linarith

private lemma eq_M2 :
    (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2 = PowerSeries.X ^ 3 := by
  have h1 := eq_M1
  have h1_2 := eq_M1_pow 2 (by omega)
  have h2 := eq_M2_rec
  have hC : PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) by exact (map_ofNat PowerSeries.C 2).symm,
      ← map_mul]
    norm_num
  have hmul : (2 : PowerSeries ℚ) * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2) =
      (2 : PowerSeries ℚ) * PowerSeries.X ^ 3 := by
    calc (2 : PowerSeries ℚ) * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2)
        = (2 : PowerSeries ℚ) * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) *
            ((1 - PowerSeries.X) * M 2)) := by ring
      _ = (2 : PowerSeries ℚ) * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) *
            (PowerSeries.X * (M 1 ^ 2 + substPow 2 (M 1)) * PowerSeries.C (1 / 2 : ℚ))) := by rw [h2]
      _ = (PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ)) *
            PowerSeries.X * ((1 + PowerSeries.X) * ((1 - PowerSeries.X) * M 1) ^ 2 +
            (1 - PowerSeries.X) * ((1 - PowerSeries.X ^ 2) * substPow 2 (M 1))) := by ring
      _ = 1 * PowerSeries.X * ((1 + PowerSeries.X) * PowerSeries.X ^ 2 +
            (1 - PowerSeries.X) * PowerSeries.X ^ 2) := by rw [hC, h1, h1_2]
      _ = (2 : PowerSeries ℚ) * PowerSeries.X ^ 3 := by ring
  have hscale := congrArg (fun f => PowerSeries.C (1 / 2 : ℚ) * f) hmul
  calc (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2
      = (PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ)) *
          ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2) := by rw [hC, one_mul]
    _ = PowerSeries.C (1 / 2 : ℚ) *
          ((2 : PowerSeries ℚ) * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2)) := by ring
    _ = PowerSeries.C (1 / 2 : ℚ) * ((2 : PowerSeries ℚ) * PowerSeries.X ^ 3) := hscale
    _ = (PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ)) * PowerSeries.X ^ 3 := by ring
    _ = PowerSeries.X ^ 3 := by rw [hC, one_mul]

private lemma eq_M2_pow2 :
    (1 - PowerSeries.X ^ 2) ^ 3 * (1 + PowerSeries.X ^ 2) * substPow 2 (M 2) =
      PowerSeries.X ^ 6 := by
  have h := congrArg (substPow 2) eq_M2
  rw [substPow_mul 2 (by omega), substPow_mul 2 (by omega),
    substPow_pow 2 (by omega), substPow_pow 2 (by omega),
    substPow_sub, substPow_add, substPow_one 2 (by omega), substPow_X 2 (by omega)] at h
  convert h using 1
  ring

private lemma eq_M3_rec :
    (1 - PowerSeries.X) * M 3 =
      PowerSeries.X * (M 2 * M 1 +
        (M 1 ^ 3 + 2 * substPow 3 (M 1)) * PowerSeries.C (1 / 3 : ℚ)) := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, coeff_M, m_zero]
    rw [PowerSeries.coeff_zero_X_mul]
    simp
  | succ n =>
    rw [coeff_one_sub_X_mul, coeff_M, coeff_M, PowerSeries.coeff_succ_X_mul]
    rw [map_add, coeff_M_mul]
    rw [mul_comm _ (PowerSeries.C (1 / 3 : ℚ)), PowerSeries.coeff_C_mul]
    rw [map_add, show M 1 ^ 3 = M 1 * M 1 * M 1 by ring, coeff_M_mul3]
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) by exact (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul]
    rw [coeff_substPow, coeff_M]
    have hrec : (3 : ℚ) * (m 3 (n + 1) : ℚ) =
        3 * (m 3 n : ℚ) + 3 * ((P2 2 1 n).card : ℚ) + ((P3 1 1 1 n).card : ℚ) +
        2 * (if 3 ∣ n then (m 1 (n / 3) : ℚ) else 0) := by
      have h := congrArg (fun k : ℕ => (k : ℚ)) (m3_recurrence n)
      push_cast at h
      split_ifs at h ⊢ <;> linarith
    linarith

private lemma eq_M3 :
    3 * (1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) * M 3 =
      PowerSeries.X ^ 4 * (3 * PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
        (1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
        2 * (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X)) := by
  have h1 := eq_M1
  have h1_3 := eq_M1_pow 3 (by omega)
  have h2 := eq_M2
  have h3 := eq_M3_rec
  have h3C : PowerSeries.C (1 / 3 : ℚ) * (3 : PowerSeries ℚ) = 1 := by
    rw [show (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) by exact (map_ofNat PowerSeries.C 3).symm,
      ← map_mul]
    norm_num
  calc 3 * (1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) * M 3
      = 3 * (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          ((1 - PowerSeries.X) * M 3) := by ring
    _ = 3 * (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          (PowerSeries.X * (M 2 * M 1 +
            (M 1 ^ 3 + 2 * substPow 3 (M 1)) * PowerSeries.C (1 / 3 : ℚ))) := by rw [h3]
    _ = PowerSeries.X * (3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2) * ((1 - PowerSeries.X) * M 1) +
          (PowerSeries.C (1 / 3 : ℚ) * 3) *
            ((1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
              ((1 - PowerSeries.X) * M 1) ^ 3 +
            2 * (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) *
              ((1 - PowerSeries.X ^ 3) * substPow 3 (M 1)))) := by ring
    _ = PowerSeries.X * (3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          PowerSeries.X ^ 3 * PowerSeries.X +
          1 * ((1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
              PowerSeries.X ^ 3 +
            2 * (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * PowerSeries.X ^ 3)) := by
          rw [h2, h1, h3C, h1_3]
    _ = PowerSeries.X ^ 4 * (3 * PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
          (1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
          2 * (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X)) := by ring

private lemma eq_M4_rec :
    (1 - PowerSeries.X) * M 4 =
      PowerSeries.X * (M 3 * M 1 +
        (M 2 ^ 2 + substPow 2 (M 2)) * PowerSeries.C (1 / 2 : ℚ) +
        M 2 * M 1 ^ 2 +
        (M 1 ^ 4 + substPow 2 (M 1) ^ 2 + 2 * substPow 4 (M 1)) * PowerSeries.C (1 / 4 : ℚ)) := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, coeff_M, m_zero]
    rw [PowerSeries.coeff_zero_X_mul]
    simp
  | succ n =>
    rw [coeff_one_sub_X_mul, coeff_M, coeff_M, PowerSeries.coeff_succ_X_mul]
    rw [map_add, map_add, map_add, coeff_M_mul]
    rw [mul_comm _ (PowerSeries.C (1 / 2 : ℚ)), PowerSeries.coeff_C_mul]
    rw [map_add, sq, coeff_M_mul, coeff_substPow, coeff_M]
    rw [show M 2 * M 1 ^ 2 = M 2 * M 1 * M 1 by ring, coeff_M_mul3]
    rw [mul_comm _ (PowerSeries.C (1 / 4 : ℚ)), PowerSeries.coeff_C_mul]
    rw [map_add, map_add]
    rw [show M 1 ^ 4 = M 1 * M 1 * M 1 * M 1 by ring, coeff_M_mul4]
    rw [sq, ← substPow_mul 2 (by omega), coeff_substPow, coeff_M_mul]
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) by exact (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul]
    rw [coeff_substPow, coeff_M]
    have hrec : (4 : ℚ) * (m 4 (n + 1) : ℚ) =
        4 * (m 4 n : ℚ) +
        4 * ((P2 3 1 n).card : ℚ) +
        2 * (((P2 2 2 n).card : ℚ) + (if 2 ∣ n then (m 2 (n / 2) : ℚ) else 0)) +
        4 * ((P3 2 1 1 n).card : ℚ) +
        (((P4 1 1 1 1 n).card : ℚ) +
          (if 2 ∣ n then ((P2 1 1 (n / 2)).card : ℚ) else 0) +
          2 * (if 4 ∣ n then (m 1 (n / 4) : ℚ) else 0)) := by
      have h := congrArg (fun k : ℕ => (k : ℚ)) (m4_recurrence n)
      push_cast at h
      split_ifs at h ⊢ <;> linarith
    linarith

private noncomputable def D_ps : PowerSeries ℚ :=
  ∑ j ∈ Finset.range den.length, PowerSeries.C (den[j]?.getD 0 : ℚ) * PowerSeries.X ^ j

private noncomputable def N_ps : PowerSeries ℚ :=
  ∑ j ∈ Finset.range num.length, PowerSeries.C (num[j]?.getD 0 : ℚ) * PowerSeries.X ^ j

private lemma D_ps_eq :
    D_ps = -(1 - PowerSeries.X) ^ 7 * (1 + PowerSeries.X) ^ 3 *
      (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
  unfold D_ps
  simp only [den, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]
  norm_num [List.getElem?_cons_zero, List.getElem?_cons_succ]
  simp only [map_ofNat]
  ring

private lemma N_ps_eq :
    N_ps = -(PowerSeries.X ^ 5) - PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 7 -
      6 * PowerSeries.X ^ 8 - 9 * PowerSeries.X ^ 9 - 5 * PowerSeries.X ^ 10 -
      2 * PowerSeries.X ^ 11 - 2 * PowerSeries.X ^ 12 + PowerSeries.X ^ 14 := by
  unfold N_ps
  simp only [num, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]
  norm_num [List.getElem?_cons_zero, List.getElem?_cons_succ]
  simp only [map_ofNat]
  ring

private lemma D_mul_M4 : D_ps * M 4 = N_ps := by
  have h1 := eq_M1
  have h1_2 := eq_M1_pow 2 (by omega)
  have h1_4 := eq_M1_pow 4 (by omega)
  have h2 := eq_M2
  have h2_2 := eq_M2_pow2
  have h3 := eq_M3
  have h4 := eq_M4_rec
  have hC2 : PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) by exact (map_ofNat PowerSeries.C 2).symm,
      ← map_mul]; norm_num
  have hC4 : PowerSeries.C (1 / 4 : ℚ) * (4 : PowerSeries ℚ) = 1 := by
    rw [show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) by exact (map_ofNat PowerSeries.C 4).symm,
      ← map_mul]; norm_num
  have h12 : (12 : PowerSeries ℚ) * (D_ps * M 4) = (12 : PowerSeries ℚ) * N_ps := by
    rw [D_ps_eq, N_ps_eq]
    calc (12 : PowerSeries ℚ) * (-(1 - PowerSeries.X) ^ 7 * (1 + PowerSeries.X) ^ 3 *
            (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) * M 4)
        = -(12 : PowerSeries ℚ) * (1 - PowerSeries.X) ^ 6 * (1 + PowerSeries.X) ^ 3 *
            (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
            ((1 - PowerSeries.X) * M 4) := by ring
      _ = -(12 : PowerSeries ℚ) * (1 - PowerSeries.X) ^ 6 * (1 + PowerSeries.X) ^ 3 *
            (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
            (PowerSeries.X * (M 3 * M 1 +
              (M 2 ^ 2 + substPow 2 (M 2)) * PowerSeries.C (1 / 2 : ℚ) +
              M 2 * M 1 ^ 2 +
              (M 1 ^ 4 + substPow 2 (M 1) ^ 2 + 2 * substPow 4 (M 1)) *
                PowerSeries.C (1 / 4 : ℚ))) := by rw [h4]
      _ = -PowerSeries.X * (
            4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
              (3 * (1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) * M 3) *
              ((1 - PowerSeries.X) * M 1) +
            6 * (PowerSeries.C (1 / 2 : ℚ) * 2) *
              ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) *
                ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2) ^ 2 +
              (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
                ((1 - PowerSeries.X ^ 2) ^ 3 * (1 + PowerSeries.X ^ 2) * substPow 2 (M 2))) +
            12 * (1 - PowerSeries.X) * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
              (1 + PowerSeries.X + PowerSeries.X ^ 2) *
              ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * M 2) *
              ((1 - PowerSeries.X) * M 1) ^ 2 +
            3 * (PowerSeries.C (1 / 4 : ℚ) * 4) *
              ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * M 1) ^ 4 +
              (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) *
                ((1 - PowerSeries.X ^ 2) * substPow 2 (M 1)) ^ 2 +
              2 * (1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) ^ 2 *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) *
                ((1 - PowerSeries.X ^ 4) * substPow 4 (M 1)))) := by ring
      _ = -PowerSeries.X * (
            4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
              (PowerSeries.X ^ 4 * (3 * PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
                (1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) +
                2 * (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X))) *
              PowerSeries.X +
            6 * 1 *
              ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) * (PowerSeries.X ^ 3) ^ 2 +
              (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
                PowerSeries.X ^ 6) +
            12 * (1 - PowerSeries.X) * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
              (1 + PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.X ^ 3 * PowerSeries.X ^ 2 +
            3 * 1 *
              ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.X ^ 4 +
              (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ 2 +
              2 * (1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) ^ 2 *
                (1 + PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.X ^ 4)) := by
            rw [h3, h1, hC2, h2, h2_2, hC4, h1_2, h1_4]
      _ = (12 : PowerSeries ℚ) * (-(PowerSeries.X ^ 5) - PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 7 -
            6 * PowerSeries.X ^ 8 - 9 * PowerSeries.X ^ 9 - 5 * PowerSeries.X ^ 10 -
            2 * PowerSeries.X ^ 11 - 2 * PowerSeries.X ^ 12 + PowerSeries.X ^ 14) := by ring
  have hC12 : PowerSeries.C (1 / 12 : ℚ) * (12 : PowerSeries ℚ) = 1 := by
    rw [show (12 : PowerSeries ℚ) = PowerSeries.C (12 : ℚ) by exact (map_ofNat PowerSeries.C 12).symm,
      ← map_mul]; norm_num
  have hscale := congrArg (fun f => PowerSeries.C (1 / 12 : ℚ) * f) h12
  calc D_ps * M 4
      = (PowerSeries.C (1 / 12 : ℚ) * 12) * (D_ps * M 4) := by rw [hC12, one_mul]
    _ = PowerSeries.C (1 / 12 : ℚ) * (12 * (D_ps * M 4)) := by ring
    _ = PowerSeries.C (1 / 12 : ℚ) * (12 * N_ps) := hscale
    _ = (PowerSeries.C (1 / 12 : ℚ) * 12) * N_ps := by ring
    _ = N_ps := by rw [hC12, one_mul]

private lemma coeff_D_ps (j : ℕ) :
    PowerSeries.coeff j D_ps = (den[j]?.getD 0 : ℚ) := by
  unfold D_ps
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < den.length
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro h; exact absurd (Finset.mem_range.2 hj) h
  · rw [Finset.sum_eq_zero]
    · have hnone : den[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
      simp [hnone]
    · intro b hb
      have hne : j ≠ b := fun h => hj (h ▸ Finset.mem_range.1 hb)
      simp [hne]

private lemma coeff_N_ps (n : ℕ) :
    PowerSeries.coeff n N_ps = (num[n]?.getD 0 : ℚ) := by
  unfold N_ps
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < num.length
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn.symm]
    · intro h; exact absurd (Finset.mem_range.2 hn) h
  · rw [Finset.sum_eq_zero]
    · have hnone : num[n]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hn)
      simp [hnone]
    · intro b hb
      have hne : n ≠ b := fun h => hn (h ▸ Finset.mem_range.1 hb)
      simp [hne]

private lemma list_range_sum_eq_finset {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

end OMA.P_oeis_a055342

theorem OMA.solution : type_of% @OMA.S_oeis_a055342.main := by
  intro n
  have h := congrArg (PowerSeries.coeff n) OMA.P_oeis_a055342.D_mul_M4
  rw [PowerSeries.coeff_mul, OMA.P_oeis_a055342.coeff_N_ps] at h
  have hsum :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 OMA.P_oeis_a055342.D_ps *
        PowerSeries.coeff p.2 (OMA.P_oeis_a055342.M 4) =
      (((List.range (n + 1)).map fun j =>
        OMA.S_oeis_a055342.den[j]?.getD 0 * OMA.S_oeis_a055342.a (n - j)).sum : ℚ) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i OMA.P_oeis_a055342.D_ps *
      PowerSeries.coeff j (OMA.P_oeis_a055342.M 4))]
    rw [OMA.P_oeis_a055342.list_range_sum_eq_finset]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [OMA.P_oeis_a055342.coeff_D_ps, OMA.P_oeis_a055342.coeff_M, OMA.P_oeis_a055342.a_eq_m]
    simp
  rw [hsum] at h
  exact_mod_cast h
