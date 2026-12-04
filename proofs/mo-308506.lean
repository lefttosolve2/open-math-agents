import OMAStatements.S_mo_308506
import Mathlib

namespace OMA.X_mo_308506
open OMA.S_mo_308506

def F (adj : ℕ → ℕ → Bool) : ℕ → Finset ℕ → ℕ → Finset (List ℕ)
  | 0, _, last => if adj last 0 then {[]} else ∅
  | k+1, s, last => s.biUnion fun y =>
      if adj last y then (F adj k (s.erase y) y).image (y :: ·) else ∅

lemma F_card (adj : ℕ → ℕ → Bool) (k : ℕ) : ∀ s last, (F adj k s last).card = walkRec adj k s last := by
  induction k with
  | zero => intro s last; simp only [F, walkRec]; split_ifs <;> simp
  | succ k ih =>
    intro s last
    simp only [F, walkRec]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · rw [Finset.card_image_of_injective _ (fun a b h => List.cons_injective h), ih]
      · simp
    · intro y _ z _ hyz
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl hl'
      split_ifs at hl hl' <;> simp at hl hl'
      obtain ⟨a, -, rfl⟩ := hl
      obtain ⟨b, -, hb⟩ := hl'
      exact hyz (List.cons.inj hb).1.symm

lemma F_mem (adj : ℕ → ℕ → Bool) (k : ℕ) : ∀ s last l, s.card = k →
    (l ∈ F adj k s last ↔ l.Nodup ∧ l.toFinset = s ∧ pathOK adj last l) := by
  induction k with
  | zero =>
    intro s last l hs
    rw [Finset.card_eq_zero] at hs; subst hs
    simp only [F]
    constructor
    · intro h; split_ifs at h with h1
      · simp at h; subst h; simp [pathOK, h1]
      · simp at h
    · rintro ⟨-, h2, h3⟩
      rw [List.toFinset_eq_empty_iff] at h2; subst h2
      simp [pathOK] at h3; simp [h3]
  | succ k ih =>
    intro s last l hs
    simp only [F, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, hy, hl⟩
      split_ifs at hl with hadj
      · simp only [Finset.mem_image] at hl
        obtain ⟨l', hl', rfl⟩ := hl
        have hc : (s.erase y).card = k := by rw [Finset.card_erase_of_mem hy, hs]; rfl
        obtain ⟨n1, n2, n3⟩ := (ih _ _ _ hc).1 hl'
        refine ⟨List.nodup_cons.2 ⟨?_, n1⟩, ?_, ⟨hadj, n3⟩⟩
        · intro hm; have := List.mem_toFinset.2 hm; rw [n2] at this; simp at this
        · rw [List.toFinset_cons, n2, Finset.insert_erase hy]
      · simp at hl
    · rintro ⟨n1, n2, n3⟩
      cases l with
      | nil => simp at n2; subst n2; simp at hs
      | cons y l' =>
        have hy : y ∈ s := by rw [← n2]; simp
        obtain ⟨hadj, hp⟩ := n3
        refine ⟨y, hy, ?_⟩
        rw [if_pos hadj, Finset.mem_image]
        refine ⟨l', ?_, rfl⟩
        have hc : (s.erase y).card = k := by rw [Finset.card_erase_of_mem hy, hs]; rfl
        rw [ih _ _ _ hc]
        refine ⟨(List.nodup_cons.1 n1).2, ?_, hp⟩
        rw [← n2, List.toFinset_cons, Finset.erase_insert]
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 n1).1

lemma pathOK_iff (adj : ℕ → ℕ → Bool) (l : List ℕ) : ∀ a,
    pathOK adj a l ↔ (a :: (l ++ [0])).IsChain (fun x y => adj x y = true) := by
  induction l with
  | nil => intro a; simp [pathOK]
  | cons y ys ih => intro a; simp [pathOK, ih]

lemma pathOK_reverse (adj : ℕ → ℕ → Bool) (hs : ∀ x y, adj x y = adj y x) (l : List ℕ)
    (h : pathOK adj 0 l) : pathOK adj 0 l.reverse := by
  rw [pathOK_iff] at h ⊢
  have e : (0 :: (l.reverse ++ [0])) = (0 :: (l ++ [0])).reverse := by simp
  rw [e, List.isChain_reverse]
  convert h using 3 with x y
  rw [hs]

lemma forward_reverse (l : List ℕ) (hn : l.Nodup) (hl : 2 ≤ l.length) :
    forward l.reverse ↔ ¬ forward l := by
  unfold forward
  rw [List.head?_reverse, List.getLast?_reverse]
  match l, hn, hl with
  | a :: b :: m, hn, _ =>
    have hx : (a :: b :: m).getLast? = some ((b :: m).getLast (by simp)) := by
      rw [List.getLast?_eq_some_getLast (by simp)]; rfl
    have hmem : (b :: m).getLast (by simp) ∈ b :: m := List.getLast_mem _
    have hne : a ≠ (b :: m).getLast (by simp) := by
      intro h; rw [← h] at hmem; exact (List.nodup_cons.1 hn).1 hmem
    rw [hx]
    simp only [List.head?_cons, Option.getD_some]
    constructor
    · intro h1 h2; exact absurd (h1.trans h2) (lt_irrefl _)
    · intro h1; exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hne)

lemma card_cycles (adj : ℕ → ℕ → Bool) (hs : ∀ x y, adj x y = adj y x) (s : Finset ℕ)
    (h2 : 2 ≤ s.card) :
    Nat.card (CycleOrders adj s) = walkDP adj s 0 / 2 := by
  classical
  set G := F adj s.card s 0 with hG
  have hmem : ∀ l, l ∈ G ↔ l.Nodup ∧ l.toFinset = s ∧ pathOK adj 0 l :=
    fun l => F_mem adj _ s 0 l rfl
  have hlen : ∀ l ∈ G, 2 ≤ l.length := by
    intro l hl
    obtain ⟨n1, n2, -⟩ := (hmem l).1 hl
    rw [← List.toFinset_card_of_nodup n1, n2]; exact h2
  have hrev : ∀ l ∈ G, l.reverse ∈ G := by
    intro l hl
    obtain ⟨n1, n2, n3⟩ := (hmem l).1 hl
    exact (hmem _).2 ⟨List.nodup_reverse.2 n1, by rw [List.toFinset_reverse, n2],
      pathOK_reverse adj hs l n3⟩
  have e : CycleOrders adj s ≃ {l // l ∈ G.filter forward} :=
    { toFun := fun o => ⟨o.1.1, Finset.mem_filter.2 ⟨(hmem _).2 o.1.2, o.2⟩⟩
      invFun := fun l => ⟨⟨l.1, (hmem _).1 (Finset.mem_filter.1 l.2).1⟩,
        (Finset.mem_filter.1 l.2).2⟩
      left_inv := fun o => rfl
      right_inv := fun l => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsplit := Finset.card_filter_add_card_filter_not (s := G) (p := forward)
  have hbij : (G.filter (fun l => ¬ forward l)).card = (G.filter forward).card := by
    apply Finset.card_nbij' List.reverse List.reverse
    · intro l hl
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl ⊢
      refine ⟨hrev l hl.1, ?_⟩
      rw [forward_reverse l (hmem l |>.1 hl.1).1 (hlen l hl.1)]
      exact hl.2
    · intro l hl
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl ⊢
      refine ⟨hrev l hl.1, ?_⟩
      rw [forward_reverse l (hmem l |>.1 hl.1).1 (hlen l hl.1)]
      exact not_not.2 hl.2
    · intro l _; simp
    · intro l _; simp
  unfold walkDP
  rw [← F_card adj s.card s 0, ← hG, ← hsplit, hbij]
  omega

lemma tree_size_pos (t : Tree) : 1 ≤ t.size := by
  cases t with
  | leaf => simp [Tree.size]
  | node f t => simp [Tree.size]

lemma forest_size_pos (f : Forest) : 1 ≤ f.size := by
  cases f with
  | single t => simp only [Forest.size]; exact tree_size_pos t
  | snoc f t => simp only [Forest.size]; have := tree_size_pos t; omega

lemma leafForest_size (k : ℕ) : (leafForest k).size = k + 1 := by
  induction k with
  | zero => simp [leafForest, Forest.size, Tree.size]
  | succ k ih => simp [leafForest, Forest.size, Tree.size, ih]

lemma wheel_size (n : ℕ) (hn : 4 ≤ n) : (wheel n).size = n - 1 := by
  simp only [wheel, Tree.size, leafForest_size]; omega

lemma bucket_succ (n k : ℕ) : shapeBucket (shapeCache (n+1)) k =
    if k = n + 1 then nextShapes (shapeCache n) n else shapeBucket (shapeCache n) k := by
  by_cases hk : k = n + 1
  · subst hk; simp [shapeBucket, shapeCache, List.lookup]
  · rw [if_neg hk]
    simp only [shapeBucket, shapeCache, List.lookup]
    rw [show (k == n + 1) = false by simpa using hk]

lemma bucket_spec (n : ℕ) : ∀ k,
    (∀ t, t ∈ (shapeBucket (shapeCache n) k).1 ↔ 1 ≤ k ∧ k ≤ n ∧ t.size = k) ∧
    (∀ f, f ∈ (shapeBucket (shapeCache n) k).2 ↔ 1 ≤ k ∧ k ≤ n ∧ f.size = k) := by
  induction n with
  | zero =>
    intro k
    simp only [shapeCache, shapeBucket, List.lookup, Option.getD_none, List.not_mem_nil,
      false_iff]
    constructor <;> intro _ h <;> omega
  | succ n ih =>
    intro k
    rw [bucket_succ]
    by_cases hk : k = n + 1
    · rw [if_pos hk]; subst hk
      have htrees : ∀ t, t ∈ (nextShapes (shapeCache n) n).1 ↔ t.size = n + 1 := by
        intro t
        simp only [nextShapes, joinShapes, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_map]
        constructor
        · rintro (h | ⟨i, hi, f, hf, t', ht', rfl⟩)
          · split_ifs at h with h0
            · simp at h; subst h; subst h0; simp [Tree.size]
            · simp at h
          · have := ((ih i).2 f).1 hf
            have := ((ih (n - i)).1 t').1 ht'
            simp only [Tree.size]; omega
        · intro ht
          cases t with
          | leaf =>
            left; simp [Tree.size] at ht; subst ht; simp
          | node f t' =>
            right
            simp only [Tree.size] at ht
            have h1 := forest_size_pos f
            have h2 := tree_size_pos t'
            refine ⟨f.size, by omega, f, ((ih _).2 f).2 ⟨h1, by omega, rfl⟩, t',
              ((ih _).1 t').2 ⟨by omega, by omega, by omega⟩, rfl⟩
      have hF : (nextShapes (shapeCache n) n).2 = (nextShapes (shapeCache n) n).1.map Forest.single ++
          joinShapes (fun j => (shapeBucket (shapeCache n) j).2)
            (fun j => (shapeBucket (shapeCache n) j).1) Forest.snoc (n + 1) := rfl
      constructor
      · intro t; rw [htrees]; omega
      · intro f
        constructor
        · intro hf
          rw [hF] at hf
          simp only [joinShapes, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_map] at hf
          rcases hf with ⟨t, ht, rfl⟩ | ⟨i, hi, g, hg, t', ht', rfl⟩
          · have := (htrees t).1 ht
            simp only [Forest.size]; omega
          · have := ((ih i).2 g).1 hg
            have := ((ih (n + 1 - i)).1 t').1 ht'
            simp only [Forest.size]; omega
        · rintro ⟨-, -, hf⟩
          rw [hF]
          simp only [joinShapes, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_map]
          cases f with
          | single t =>
            left; exact ⟨t, (htrees t).2 (by simpa [Forest.size] using hf), rfl⟩
          | snoc g t' =>
            right
            simp only [Forest.size] at hf
            have h1 := forest_size_pos g
            have h2 := tree_size_pos t'
            refine ⟨g.size, by omega, g, ((ih _).2 g).2 ⟨h1, by omega, rfl⟩, t',
              ((ih _).1 t').2 ⟨by omega, by omega, by omega⟩, rfl⟩
    · rw [if_neg hk]
      obtain ⟨h1, h2⟩ := ih k
      constructor
      · intro t; rw [h1]; omega
      · intro f; rw [h2]; omega

lemma cand_mem (m : ℕ) (hm : 1 ≤ m) (t : Tree) : t ∈ fastCandidates m ↔ t.size = m := by
  unfold fastCandidates; rw [((bucket_spec m) m).1]; omega

lemma best_spec (value : Tree → ℕ) (seed : Tree) (l : List Tree) :
    value seed ≤ value (bestShape value seed l) ∧
    (∀ t ∈ l, value t ≤ value (bestShape value seed l)) ∧
    (bestShape value seed l = seed ∨ bestShape value seed l ∈ l) := by
  induction l with
  | nil => simp [bestShape]
  | cons t ts ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [bestShape]
    split_ifs with hlt
    · refine ⟨by omega, ?_, Or.inr (by simp)⟩
      intro u hu; simp at hu
      rcases hu with rfl | hu
      · exact le_rfl
      · have := h2 u hu; omega
    · refine ⟨h1, ?_, ?_⟩
      · intro u hu; simp at hu
        rcases hu with rfl | hu
        · omega
        · exact h2 u hu
      · rcases h3 with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])

lemma adj_symm (t : Tree) (x y : ℕ) : adjacent t x y = adjacent t y x := by
  unfold adjacent
  rw [decide_eq_decide]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, h2.symm⟩

lemma card_ham (t : Tree) (h : 2 ≤ t.size) : Nat.card (HamiltonCycles t) = graphDP t := by
  unfold HamiltonCycles graphDP
  apply card_cycles _ (adj_symm t)
  unfold otherVertices
  rw [Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]; exact h

end OMA.X_mo_308506

open OMA.S_mo_308506 in
theorem OMA.solution : type_of% @OMA.S_mo_308506.main := by
  intro n hn
  obtain ⟨h1, h2, h3⟩ := OMA.X_mo_308506.best_spec graphDP (wheel n) (fastCandidates (n - 1))
  have hsz : (extremizer n).size = n - 1 := by
    unfold extremizer
    rcases h3 with h | h
    · rw [h]; exact OMA.X_mo_308506.wheel_size n hn
    · exact (OMA.X_mo_308506.cand_mem (n - 1) (by omega) _).1 h
  refine ⟨by omega, OMA.X_mo_308506.card_ham _ (by omega), ?_⟩
  intro t ht
  rw [OMA.X_mo_308506.card_ham t (by omega)]
  exact h2 t ((OMA.X_mo_308506.cand_mem (n - 1) (by omega) t).2 (by omega))

