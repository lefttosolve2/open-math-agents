import OMAStatements.S_mo_308506
import Mathlib

/-!
MathOverflow question 308506 (https://mathoverflow.net/questions/308506): the maximum number of
Hamilton cycles in a Halin graph of a given order, as a certified tabulation.

Proof outline (pure bookkeeping, nothing about Halin graphs is needed):

* `sound` / `complete`: the cached enumeration `shapeCache` lists, in bucket `k + 1`, exactly the
  trees and forests of size `k + 1` (strong induction on the size, using that every tree and
  forest has positive size).
* `orders_card`: the number of admissible orderings of a vertex set equals the path recursion
  `walkRec` (induction on the cardinality, splitting an ordering at its first vertex).
* `cycle_card`: for a symmetric adjacency, reversal pairs the forward orderings with the
  backward ones, and at most one ordering (of length at most one) is neither; so the number of
  forward orderings is half of the total, rounded down.
* `bestShape` returns the seed or a listed tree, and its value dominates every listed tree.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P308506

open OMA.S_mo_308506

/-! ### Sizes -/

mutual
  theorem tree_size_pos : ∀ t : Tree, 0 < t.size
    | .leaf => by simp [Tree.size]
    | .node f t => by simp [Tree.size]
  theorem forest_size_pos : ∀ f : Forest, 0 < f.size
    | .single t => by
        have := tree_size_pos t
        simp only [Forest.size]; omega
    | .snoc f t => by
        have := forest_size_pos f
        simp only [Forest.size]; omega
end

theorem leafForest_size : ∀ k : ℕ, (leafForest k).size = k + 1
  | 0 => by simp [leafForest, Forest.size, Tree.size]
  | k+1 => by
      have := leafForest_size k
      simp only [leafForest, Forest.size, Tree.size]; omega

theorem wheel_size (n : ℕ) (hn : 4 ≤ n) : (wheel n).size = n - 1 := by
  have := leafForest_size (n - 4)
  simp only [wheel, Tree.size]; omega

/-! ### The cache -/

theorem lookup_shapeCache : ∀ n j : ℕ, (shapeCache n).lookup j =
    if 1 ≤ j ∧ j ≤ n then some (nextShapes (shapeCache (j-1)) (j-1)) else none
  | 0, j => by
    have h : ¬ (1 ≤ j ∧ j ≤ 0) := by omega
    rw [if_neg h]; rfl
  | n+1, j => by
    show ((n+1, nextShapes (shapeCache n) n) :: shapeCache n).lookup j = _
    rw [List.lookup_cons, lookup_shapeCache n j]
    by_cases h : j = n+1
    · subst h
      simp
    · have hb : (j == n+1) = false := by simpa using h
      rw [hb]
      simp only [Bool.false_eq_true, if_false, ite_false]
      by_cases h2 : 1 ≤ j ∧ j ≤ n
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

/-- The bucket of shapes of size `k + 1`. -/
def B (k : ℕ) : ShapeBucket := nextShapes (shapeCache k) k

theorem bucket_eq (n j : ℕ) : shapeBucket (shapeCache n) j =
    if 1 ≤ j ∧ j ≤ n then B (j-1) else ([],[]) := by
  unfold shapeBucket
  rw [lookup_shapeCache]
  split_ifs <;> rfl

theorem mem_bucket1 {n j : ℕ} {t : Tree} :
    t ∈ (shapeBucket (shapeCache n) j).1 ↔ 1 ≤ j ∧ j ≤ n ∧ t ∈ (B (j-1)).1 := by
  rw [bucket_eq]
  by_cases h : 1 ≤ j ∧ j ≤ n
  · rw [if_pos h]; exact ⟨fun ht => ⟨h.1, h.2, ht⟩, fun ht => ht.2.2⟩
  · rw [if_neg h]; exact ⟨fun ht => by simp at ht, fun ht => absurd ⟨ht.1, ht.2.1⟩ h⟩

theorem mem_bucket2 {n j : ℕ} {f : Forest} :
    f ∈ (shapeBucket (shapeCache n) j).2 ↔ 1 ≤ j ∧ j ≤ n ∧ f ∈ (B (j-1)).2 := by
  rw [bucket_eq]
  by_cases h : 1 ≤ j ∧ j ≤ n
  · rw [if_pos h]; exact ⟨fun ht => ⟨h.1, h.2, ht⟩, fun ht => ht.2.2⟩
  · rw [if_neg h]; exact ⟨fun ht => by simp at ht, fun ht => absurd ⟨ht.1, ht.2.1⟩ h⟩

theorem mem_joinShapes {X : Type} (xs : ℕ → List Forest) (ys : ℕ → List Tree)
    (make : Forest → Tree → X) (m : ℕ) (x : X) :
    x ∈ joinShapes xs ys make m ↔
      ∃ i, i ≤ m ∧ ∃ f, f ∈ xs i ∧ ∃ t, t ∈ ys (m-i) ∧ make f t = x := by
  unfold joinShapes
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Nat.lt_succ_iff]

theorem B_fst (k : ℕ) : (B k).1 = (if k = 0 then [OMA.S_mo_308506.Tree.leaf] else []) ++
    joinShapes (fun j => (shapeBucket (shapeCache k) j).2)
      (fun j => (shapeBucket (shapeCache k) j).1) OMA.S_mo_308506.Tree.node k := rfl

theorem B_snd (k : ℕ) : (B k).2 = (B k).1.map Forest.single ++
    joinShapes (fun j => (shapeBucket (shapeCache k) j).2)
      (fun j => (shapeBucket (shapeCache k) j).1) Forest.snoc (k+1) := rfl

theorem sound (k : ℕ) :
    (∀ t ∈ (B k).1, t.size = k+1) ∧ (∀ f ∈ (B k).2, f.size = k+1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have ht : ∀ t ∈ (B k).1, t.size = k+1 := by
      intro t ht
      rw [B_fst, List.mem_append] at ht
      rcases ht with ht | ht
      · by_cases h0 : k = 0
        · rw [if_pos h0] at ht
          have : t = OMA.S_mo_308506.Tree.leaf := by simpa using ht
          subst this; subst h0; simp [Tree.size]
        · rw [if_neg h0] at ht; simp at ht
      · obtain ⟨i, hi, f, hf, t', ht', rfl⟩ := (mem_joinShapes _ _ _ _ _).1 ht
        obtain ⟨h1, h2, hf⟩ := mem_bucket2.1 hf
        obtain ⟨h3, h4, ht'⟩ := mem_bucket1.1 ht'
        have e1 := (ih (i-1) (by omega)).2 f hf
        have e2 := (ih (k-i-1) (by omega)).1 t' ht'
        simp only [Tree.size]; omega
    refine ⟨ht, ?_⟩
    intro f hf
    rw [B_snd, List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 hf
      simp only [Forest.size]; exact ht t ht'
    · obtain ⟨i, hi, f', hf', t', ht', rfl⟩ := (mem_joinShapes _ _ _ _ _).1 hf
      obtain ⟨h1, h2, hf'⟩ := mem_bucket2.1 hf'
      obtain ⟨h3, h4, ht'⟩ := mem_bucket1.1 ht'
      have e1 := (ih (i-1) (by omega)).2 f' hf'
      have e2 := (ih (k+1-i-1) (by omega)).1 t' ht'
      simp only [Forest.size]; omega

theorem complete (k : ℕ) :
    (∀ t : Tree, t.size = k+1 → t ∈ (B k).1) ∧ (∀ f : Forest, f.size = k+1 → f ∈ (B k).2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have ht : ∀ t : Tree, t.size = k+1 → t ∈ (B k).1 := by
      intro t hs
      rw [B_fst, List.mem_append]
      cases t with
      | leaf =>
        left
        have h0 : k = 0 := by
          simp only [Tree.size] at hs; omega
        rw [if_pos h0]; simp
      | node f t' =>
        right
        simp only [Tree.size] at hs
        have p1 := forest_size_pos f
        have p2 := tree_size_pos t'
        refine (mem_joinShapes _ _ _ _ _).2 ⟨f.size, by omega, f,
          mem_bucket2.2 ⟨by omega, by omega, ?_⟩, t',
          mem_bucket1.2 ⟨by omega, by omega, ?_⟩, rfl⟩
        · exact (ih (f.size-1) (by omega)).2 f (by omega)
        · exact (ih (k - f.size - 1) (by omega)).1 t' (by omega)
    refine ⟨ht, ?_⟩
    intro f hs
    rw [B_snd, List.mem_append]
    cases f with
    | single t =>
      left
      simp only [Forest.size] at hs
      exact List.mem_map.2 ⟨t, ht t hs, rfl⟩
    | snoc f' t' =>
      right
      simp only [Forest.size] at hs
      have p1 := forest_size_pos f'
      have p2 := tree_size_pos t'
      refine (mem_joinShapes _ _ _ _ _).2 ⟨f'.size, by omega, f',
        mem_bucket2.2 ⟨by omega, by omega, ?_⟩, t',
        mem_bucket1.2 ⟨by omega, by omega, ?_⟩, rfl⟩
      · exact (ih (f'.size-1) (by omega)).2 f' (by omega)
      · exact (ih (k + 1 - f'.size - 1) (by omega)).1 t' (by omega)

theorem mem_fastCandidates {m : ℕ} (hm : 1 ≤ m) (t : Tree) :
    t ∈ fastCandidates m ↔ t.size = m := by
  unfold fastCandidates
  rw [mem_bucket1]
  constructor
  · rintro ⟨_, _, h⟩
    have := (sound (m-1)).1 t h
    omega
  · intro h
    exact ⟨hm, le_refl _, (complete (m-1)).1 t (by omega)⟩

/-! ### `bestShape` -/

theorem bestShape_mem (v : Tree → ℕ) (s : Tree) :
    ∀ l : List Tree, bestShape v s l = s ∨ bestShape v s l ∈ l
  | [] => Or.inl rfl
  | t :: ts => by
    show (if v (bestShape v s ts) < v t then t else bestShape v s ts) = s ∨
      (if v (bestShape v s ts) < v t then t else bestShape v s ts) ∈ t :: ts
    split_ifs
    · right; simp
    · rcases bestShape_mem v s ts with h | h
      · left; exact h
      · right; exact List.mem_cons_of_mem _ h

theorem bestShape_ge (v : Tree → ℕ) (s : Tree) :
    ∀ l : List Tree, ∀ t ∈ l, v t ≤ v (bestShape v s l)
  | [], t, ht => by simp at ht
  | u :: ts, t, ht => by
    show v t ≤ v (if v (bestShape v s ts) < v u then u else bestShape v s ts)
    rcases List.mem_cons.1 ht with rfl | h
    · split_ifs with hlt
      · exact le_refl _
      · exact not_lt.1 hlt
    · have := bestShape_ge v s ts t h
      split_ifs with hlt
      · omega
      · exact this

/-! ### Counting orderings -/

theorem pathOK_cons (adj : ℕ → ℕ → Bool) (last y : ℕ) (ys : List ℕ) :
    pathOK adj last (y :: ys) ↔ adj last y = true ∧ pathOK adj y ys := Iff.rfl

theorem pathOK_nil (adj : ℕ → ℕ → Bool) (last : ℕ) :
    pathOK adj last [] ↔ adj last 0 = true := Iff.rfl

/-- Prepend a vertex to an ordering. -/
def consOrder (adj : ℕ → ℕ → Bool) (s : Finset ℕ) (last : ℕ) :
    (Σ y : {y // y ∈ s.filter (fun y => adj last y = true)},
      Orders adj (s.erase y.1) y.1) → Orders adj s last :=
  fun p => ⟨p.1.1 :: p.2.1,
    List.nodup_cons.2 ⟨fun hmem => by
      have h : p.1.1 ∈ p.2.1.toFinset := List.mem_toFinset.2 hmem
      rw [p.2.2.2.1] at h
      exact (Finset.mem_erase.1 h).1 rfl, p.2.2.1⟩,
    by rw [List.toFinset_cons, p.2.2.2.1, Finset.insert_erase (Finset.mem_filter.1 p.1.2).1],
    ⟨(Finset.mem_filter.1 p.1.2).2, p.2.2.2.2⟩⟩

theorem consOrder_bijective (adj : ℕ → ℕ → Bool) (s : Finset ℕ) (last : ℕ) (hs : s.Nonempty) :
    Function.Bijective (consOrder adj s last) := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨ys, h⟩⟩ ⟨⟨y', hy'⟩, ⟨ys', h'⟩⟩ heq
    have h2 : y :: ys = y' :: ys' := congrArg Subtype.val heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj h2
    rfl
  · rintro ⟨l, hnd, hfs, hp⟩
    cases l with
    | nil =>
      exfalso
      rw [List.toFinset_nil] at hfs
      exact hs.ne_empty hfs.symm
    | cons y ys =>
      have hy : y ∈ s := by rw [← hfs]; simp
      have hys : ys.toFinset = s.erase y := by
        rw [← hfs, List.toFinset_cons,
          Finset.erase_insert (by simpa using (List.nodup_cons.1 hnd).1)]
      exact ⟨⟨⟨y, Finset.mem_filter.2 ⟨hy, hp.1⟩⟩,
        ⟨ys, (List.nodup_cons.1 hnd).2, hys, hp.2⟩⟩, rfl⟩

theorem orders_card (adj : ℕ → ℕ → Bool) : ∀ (k : ℕ) (s : Finset ℕ) (last : ℕ), s.card = k →
    Finite (Orders adj s last) ∧ Nat.card (Orders adj s last) = walkRec adj k s last
  | 0, s, last, hk => by
    have hs : s = ∅ := Finset.card_eq_zero.1 hk
    subst hs
    have hnil : ∀ o : Orders adj ∅ last, o.1 = [] := fun o =>
      (List.toFinset_eq_empty_iff _).1 o.2.2.1
    have hsub : Subsingleton (Orders adj ∅ last) :=
      ⟨fun a b => Subtype.ext ((hnil a).trans (hnil b).symm)⟩
    refine ⟨inferInstance, ?_⟩
    show _ = if adj last 0 = true then 1 else 0
    by_cases h : adj last 0 = true
    · rw [if_pos h]
      exact Nat.card_eq_one_iff_unique.2
        ⟨hsub, ⟨⟨[], List.nodup_nil, List.toFinset_nil, h⟩⟩⟩
    · rw [if_neg h]
      have : IsEmpty (Orders adj ∅ last) := ⟨fun o => h (by
        have h1 := o.2.2.2
        rw [hnil o] at h1
        exact h1)⟩
      exact Nat.card_of_isEmpty
  | k+1, s, last, hk => by
    have hs : s.Nonempty := Finset.card_pos.1 (by omega)
    have ih : ∀ y : {y // y ∈ s.filter (fun y => adj last y = true)},
        Finite (Orders adj (s.erase y.1) y.1) ∧
        Nat.card (Orders adj (s.erase y.1) y.1) = walkRec adj k (s.erase y.1) y.1 := fun y =>
      orders_card adj k (s.erase y.1) y.1 (by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.1 y.2).1]; omega)
    have : ∀ y : {y // y ∈ s.filter (fun y => adj last y = true)},
        Finite (Orders adj (s.erase y.1) y.1) := fun y => (ih y).1
    have hbij := consOrder_bijective adj s last hs
    refine ⟨Finite.of_surjective _ hbij.2, ?_⟩
    rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_sigma]
    show _ = ∑ y ∈ s, if adj last y = true then walkRec adj k (s.erase y) y else 0
    rw [← Finset.sum_filter,
      ← Finset.sum_coe_sort (s.filter (fun y => adj last y = true))
        (fun y => walkRec adj k (s.erase y) y)]
    exact Finset.sum_congr rfl (fun y _ => (ih y).2)

theorem pathOK_iff_isChain (adj : ℕ → ℕ → Bool) : ∀ (l : List ℕ) (a : ℕ),
    pathOK adj a l ↔ List.IsChain (fun x y => adj x y = true) (a :: (l ++ [0]))
  | [], a => by simp [pathOK]
  | y :: ys, a => by
    rw [pathOK_cons, pathOK_iff_isChain adj ys y]
    simp

theorem pathOK_reverse (adj : ℕ → ℕ → Bool) (hsym : ∀ x y, adj x y = adj y x) (l : List ℕ) :
    pathOK adj 0 l.reverse ↔ pathOK adj 0 l := by
  rw [pathOK_iff_isChain, pathOK_iff_isChain]
  have e : (0 :: (l.reverse ++ [0])) = (0 :: (l ++ [0])).reverse := by simp
  rw [e, List.isChain_reverse]
  have e2 : (fun a b => adj b a = true) = (fun x y => adj x y = true) := by
    funext a b; rw [hsym]
  rw [e2]

/-- Reverse an ordering. -/
def revOrder (adj : ℕ → ℕ → Bool) (hsym : ∀ x y, adj x y = adj y x) (s : Finset ℕ) :
    Orders adj s 0 → Orders adj s 0 :=
  fun o => ⟨o.1.reverse, List.nodup_reverse.2 o.2.1,
    by rw [List.toFinset_reverse]; exact o.2.2.1,
    (pathOK_reverse adj hsym _).2 o.2.2.2⟩

theorem revOrder_injective (adj : ℕ → ℕ → Bool) (hsym : ∀ x y, adj x y = adj y x)
    (s : Finset ℕ) : Function.Injective (revOrder adj hsym s) := by
  intro a b h
  have h2 : a.1.reverse = b.1.reverse := congrArg Subtype.val h
  exact Subtype.ext (List.reverse_injective h2)

theorem len_le_one : ∀ l : List ℕ, l.Nodup → l.head?.getD 0 = l.getLast?.getD 0 →
    l.length ≤ 1
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: r, hn, h => by
    exfalso
    have h1 : (a :: b :: r).getLast?.getD 0 ∈ b :: r := by
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil b r)]
      exact List.getLast_mem _
    rw [← h] at h1
    exact (List.nodup_cons.1 hn).1 (by simpa using h1)

theorem eq_of_short : ∀ l l' : List ℕ, l.length ≤ 1 → l'.length ≤ 1 →
    l.toFinset = l'.toFinset → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: r, _, _, h => by
    rw [List.toFinset_nil, List.toFinset_cons] at h
    exact (Finset.insert_ne_empty _ _ h.symm).elim
  | a :: r, [], _, _, h => by simp at h
  | [a], [b], _, _, h => by simpa using h
  | a :: c :: r, _, h, _, _ => by simp at h
  | [a], b :: c :: r, _, h, _ => by simp at h

theorem cycle_card (adj : ℕ → ℕ → Bool) (hsym : ∀ x y, adj x y = adj y x) (s : Finset ℕ) :
    Nat.card (CycleOrders adj s) = walkDP adj s 0 / 2 := by
  classical
  obtain ⟨hfin, hcard⟩ := orders_card adj s.card s 0 rfl
  haveI := Fintype.ofFinite (Orders adj s 0)
  unfold walkDP
  rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set A := (Finset.univ : Finset (Orders adj s 0)).filter (fun o => forward o.1) with hA
  set N := (Finset.univ : Finset (Orders adj s 0)).filter (fun o => ¬ forward o.1) with hN
  set Bk := N.filter (fun o => o.1.getLast?.getD 0 < o.1.head?.getD 0) with hBk
  set E := N.filter (fun o => ¬ o.1.getLast?.getD 0 < o.1.head?.getD 0) with hE
  have h1 : A.card + N.card = Fintype.card (Orders adj s 0) :=
    Finset.card_filter_add_card_filter_not _
  have h2 : Bk.card + E.card = N.card :=
    Finset.card_filter_add_card_filter_not _
  have hrev : ∀ o : Orders adj s 0, (revOrder adj hsym s o).1 = o.1.reverse := fun _ => rfl
  have memA : ∀ o : Orders adj s 0, o ∈ A ↔ o.1.head?.getD 0 < o.1.getLast?.getD 0 := by
    intro o; rw [hA, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have memN : ∀ o : Orders adj s 0, o ∈ N ↔ ¬ o.1.head?.getD 0 < o.1.getLast?.getD 0 := by
    intro o; rw [hN, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have memB : ∀ o : Orders adj s 0, o ∈ Bk ↔ o.1.getLast?.getD 0 < o.1.head?.getD 0 := by
    intro o; rw [hBk, Finset.mem_filter, memN]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have memE : ∀ o : Orders adj s 0, o ∈ E → o.1.head?.getD 0 = o.1.getLast?.getD 0 := by
    intro o; rw [hE, Finset.mem_filter, memN]
    intro h; omega
  have h3 : A.card ≤ Bk.card := by
    refine Finset.card_le_card_of_injOn (revOrder adj hsym s) ?_
      ((revOrder_injective adj hsym s).injOn)
    intro o ho
    rw [Finset.mem_coe] at ho ⊢
    rw [memA] at ho
    rw [memB, hrev, List.head?_reverse, List.getLast?_reverse]
    exact ho
  have h4 : Bk.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (revOrder adj hsym s) ?_
      ((revOrder_injective adj hsym s).injOn)
    intro o ho
    rw [Finset.mem_coe] at ho ⊢
    rw [memB] at ho
    rw [memA, hrev, List.head?_reverse, List.getLast?_reverse]
    exact ho
  have h5 : E.card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    intro a ha b hb
    exact Subtype.ext (eq_of_short a.1 b.1 (len_le_one a.1 a.2.1 (memE a ha))
      (len_le_one b.1 b.2.1 (memE b hb)) (a.2.2.1.trans b.2.2.1.symm))
  omega

theorem adjacent_symm (t : Tree) (x y : ℕ) : adjacent t x y = adjacent t y x := by
  unfold adjacent
  rw [decide_eq_decide]
  exact ⟨fun ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩, fun ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩

theorem hamilton_card (t : Tree) : Nat.card (HamiltonCycles t) = graphDP t :=
  cycle_card (adjacent t) (adjacent_symm t) (otherVertices t)

end OMA.P308506

open OMA.S_mo_308506 OMA.P308506 in
theorem OMA.solution : type_of% @OMA.S_mo_308506.main := by
  intro n hn
  have hsize : (extremizer n).size = n - 1 := by
    rcases bestShape_mem graphDP (wheel n) (fastCandidates (n-1)) with h | h
    · show (bestShape graphDP (wheel n) (fastCandidates (n-1))).size = n - 1
      rw [h]; exact wheel_size n hn
    · exact (mem_fastCandidates (by omega) _).1 h
  refine ⟨by omega, hamilton_card _, ?_⟩
  intro t ht
  rw [hamilton_card]
  exact bestShape_ge graphDP (wheel n) (fastCandidates (n-1)) t
    ((mem_fastCandidates (by omega) t).2 (by omega))
