import OMAStatements.S_mo_308506
import Mathlib

/-!
Proof of the extremal Halin-graph Hamilton-cycle count theorem:
1. `shapeCache` enumerates all `Tree` shapes of each size `≥ 1`, so `extremizer n` has size `n - 1`
   and maximizes `graphDP` over all trees of size `n - 1`.
2. `walkDP (adjacent t) s last` counts `Orders (adjacent t) s last` by card-induction.
3. Reversing a Hamilton-order list pairs opposite orientations of each undirected Hamilton cycle
   when `(otherVertices t).card ≥ 2`, giving `Nat.card (HamiltonCycles t) = graphDP t`.
-/

open OMA.S_mo_308506

mutual
  private theorem tree_size_pos : ∀ t : Tree, 1 ≤ t.size
    | .leaf => by simp [Tree.size]
    | .node f t => by
      have _ := forest_size_pos f
      have _ := tree_size_pos t
      simp [Tree.size]

  private theorem forest_size_pos : ∀ f : Forest, 1 ≤ f.size
    | .single t => tree_size_pos t
    | .snoc f t => by
      have _ := forest_size_pos f
      have _ := tree_size_pos t
      simp [Forest.size]
      omega
end

private lemma leafForest_size (k : ℕ) : (leafForest k).size = k + 1 := by
  induction k with
  | zero => simp [leafForest, Forest.size, Tree.size]
  | succ k ih => simp [leafForest, Forest.size, Tree.size, ih]

private lemma wheel_size {n : ℕ} (hn : 4 ≤ n) : (wheel n).size + 1 = n := by
  simp only [wheel, Tree.size, leafForest_size]
  omega

private lemma mem_joinShapes {X : Type} (xs : ℕ → List Forest) (ys : ℕ → List Tree)
    (make : Forest → Tree → X) (m : ℕ) (x : X) :
    x ∈ joinShapes xs ys make m ↔
      ∃ i ≤ m, ∃ f ∈ xs i, ∃ t ∈ ys (m - i), make f t = x := by
  simp [joinShapes, List.mem_flatMap, List.mem_map, List.mem_range]

private lemma shapeBucket_cons_eq (k : ℕ) (b : ShapeBucket) (c : ShapeCache) (j : ℕ) :
    shapeBucket ((k, b) :: c) j = if j = k then b else shapeBucket c j := by
  simp only [shapeBucket, List.lookup]
  by_cases hjk : (j == k)
  · have heq : j = k := eq_of_beq hjk
    simp [heq]
  · have hne : j ≠ k := fun h => hjk (beq_iff_eq.mpr h)
    simp [hjk, hne]

private lemma shapeCache_spec (k : ℕ) :
    (shapeBucket (shapeCache k) 0 = ([], [])) ∧
    (∀ j, 1 ≤ j → j ≤ k →
      (∀ t, t ∈ (shapeBucket (shapeCache k) j).1 ↔ t.size = j) ∧
      (∀ f, f ∈ (shapeBucket (shapeCache k) j).2 ↔ f.size = j)) ∧
    (∀ j, k < j → shapeBucket (shapeCache k) j = ([], [])) := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, fun j _ => rfl⟩
    intro j h1 h0
    omega
  | succ k ih =>
    rcases ih with ⟨ih0, ihle, ihgt⟩
    have h0 : shapeBucket (shapeCache (k + 1)) 0 = ([], []) := by
      simp [shapeCache, shapeBucket_cons_eq, ih0]
    have hgt : ∀ j, k + 1 < j → shapeBucket (shapeCache (k + 1)) j = ([], []) := by
      intro j hj
      have hne : j ≠ k + 1 := by omega
      simp [shapeCache, shapeBucket_cons_eq, hne, ihgt j (by omega)]
    have hnext :
        (∀ t, t ∈ (nextShapes (shapeCache k) k).1 ↔ t.size = k + 1) ∧
        (∀ f, f ∈ (nextShapes (shapeCache k) k).2 ↔ f.size = k + 1) := by
      have htrees : ∀ t, t ∈ (nextShapes (shapeCache k) k).1 ↔ t.size = k + 1 := by
        intro t
        simp only [nextShapes, List.mem_append, mem_joinShapes]
        constructor
        · rintro (hl | ⟨i, hi, f, hf, u, hu, rfl⟩)
          · split_ifs at hl with hk
            · simp only [List.mem_singleton] at hl
              subst hl hk
              rfl
            · simp at hl
          · have hfsize : f.size = i := by
              rcases Nat.eq_zero_or_pos i with rfl | hipos
              · simp [ih0] at hf
              · exact (ihle i hipos hi).2 f |>.mp hf
            have husize : u.size = k - i := by
              rcases Nat.eq_zero_or_pos (k - i) with h0k | hkpos
              · rw [h0k, ih0] at hu
                simp at hu
              · exact (ihle (k - i) hkpos (by omega)).1 u |>.mp hu
            simp [Tree.size, hfsize, husize]
            omega
        · intro htsize
          cases t with
          | leaf =>
            have hk0 : k = 0 := by
              simp [Tree.size] at htsize
              omega
            left
            simp [hk0]
          | node f u =>
            right
            have hfpos := forest_size_pos f
            have hupos := tree_size_pos u
            have hsum : f.size + u.size = k := by
              simp [Tree.size] at htsize
              omega
            refine ⟨f.size, by omega, f, ?_, u, ?_, rfl⟩
            · exact (ihle f.size hfpos (by omega)).2 f |>.mpr rfl
            · have hki : k - f.size = u.size := by omega
              rw [hki]
              exact (ihle u.size hupos (by omega)).1 u |>.mpr rfl
      refine ⟨htrees, ?_⟩
      intro f
      have hdef : f ∈ (nextShapes (shapeCache k) k).2 ↔
          (∃ t ∈ (nextShapes (shapeCache k) k).1, Forest.single t = f) ∨
          (∃ i ≤ k + 1, ∃ g ∈ (shapeBucket (shapeCache k) i).2,
            ∃ u ∈ (shapeBucket (shapeCache k) (k + 1 - i)).1, Forest.snoc g u = f) := by
        simp only [nextShapes, List.mem_append, List.mem_map, mem_joinShapes]
      rw [hdef]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, g, hg, u, hu, rfl⟩)
        · exact (htrees t).mp ht
        · have hgsize : g.size = i := by
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · simp [ih0] at hg
            · by_cases hile : i ≤ k
              · exact (ihle i hipos hile).2 g |>.mp hg
              · rw [ihgt i (by omega)] at hg
                simp at hg
          have husize : u.size = k + 1 - i := by
            rcases Nat.eq_zero_or_pos (k + 1 - i) with h0k | hkpos
            · rw [h0k, ih0] at hu
              simp at hu
            · by_cases hle : k + 1 - i ≤ k
              · exact (ihle (k + 1 - i) hkpos hle).1 u |>.mp hu
              · rw [ihgt _ (by omega)] at hu
                simp at hu
          simp [Forest.size, hgsize, husize]
          omega
      · intro hfsize
        cases f with
        | single t =>
          left
          exact ⟨t, (htrees t).mpr (by simpa [Forest.size] using hfsize), rfl⟩
        | snoc g u =>
          right
          have hgpos := forest_size_pos g
          have hupos := tree_size_pos u
          have hsum : g.size + u.size = k + 1 := by
            simpa [Forest.size] using hfsize
          refine ⟨g.size, by omega, g, ?_, u, ?_, rfl⟩
          · exact (ihle g.size hgpos (by omega)).2 g |>.mpr rfl
          · have hki : k + 1 - g.size = u.size := by omega
            rw [hki]
            exact (ihle u.size hupos (by omega)).1 u |>.mpr rfl
    refine ⟨h0, ?_, hgt⟩
    intro j hj1 hjk
    by_cases hj : j = k + 1
    · subst hj
      simpa [shapeCache, shapeBucket_cons_eq] using hnext
    · simpa [shapeCache, shapeBucket_cons_eq, hj] using ihle j hj1 (by omega)

private lemma mem_fastCandidates_iff {m : ℕ} (hm : 1 ≤ m) (t : Tree) :
    t ∈ fastCandidates m ↔ t.size = m :=
  ((shapeCache_spec m).2.1 m hm le_rfl).1 t

private lemma bestShape_spec (value : Tree → ℕ) (seed : Tree) (ts : List Tree) :
    (bestShape value seed ts = seed ∨ bestShape value seed ts ∈ ts) ∧
    value seed ≤ value (bestShape value seed ts) ∧
    ∀ t ∈ ts, value t ≤ value (bestShape value seed ts) := by
  induction ts with
  | nil => simp [bestShape]
  | cons a ts ih =>
    rcases ih with ⟨hmem, hseed, hts⟩
    dsimp [bestShape]
    split_ifs with hlt
    · refine ⟨Or.inr (List.mem_cons_self), ?_, ?_⟩
      · omega
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact le_rfl
        · exact (hts t ht').trans hlt.le
    · refine ⟨?_, hseed, ?_⟩
      · rcases hmem with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · omega
        · exact hts t ht'

private lemma card_orders_eq_walkRec (adj : ℕ → ℕ → Bool) :
    ∀ k (s : Finset ℕ) (last : ℕ), s.card = k →
      Finite (Orders adj s last) ∧ Nat.card (Orders adj s last) = walkRec adj k s last := by
  intro k
  induction k with
  | zero =>
    intro s last hs
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    subst hs0
    have heq : Orders adj ∅ last ≃ { _u : Unit // adj last 0 = true } :=
      { toFun := fun ⟨l, _, hl, hp⟩ => ⟨(), by
          have hl0 : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
            have := hl ▸ List.mem_toFinset.mpr hx
            simp at this
          subst hl0
          exact hp⟩
        invFun := fun ⟨_, hp⟩ => ⟨[], List.nodup_nil, rfl, hp⟩
        left_inv := fun ⟨l, _, hl, _⟩ => by
          apply Subtype.ext
          exact (List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
            have := hl ▸ List.mem_toFinset.mpr hx
            simp at this).symm
        right_inv := fun ⟨⟨⟩, _⟩ => rfl }
    have hfin : Finite (Orders adj ∅ last) := Finite.of_equiv _ heq.symm
    refine ⟨hfin, ?_⟩
    rw [Nat.card_congr heq]
    by_cases h : adj last 0 = true
    · have hne : Nonempty { _u : Unit // adj last 0 = true } := ⟨⟨(), h⟩⟩
      simp [walkRec, h]
    · have hemp : IsEmpty { _u : Unit // adj last 0 = true } := ⟨fun ⟨_, h'⟩ => h h'⟩
      simp [walkRec, h]
  | succ k ih =>
    intro s last hs
    let F := { y : s // adj last y.1 = true }
    let T (y : F) := Orders adj (s.erase y.1.1) y.1.1
    have hih : ∀ y : F, Finite (T y) ∧ Nat.card (T y) = walkRec adj k (s.erase y.1.1) y.1.1 := by
      intro y
      apply ih
      rw [Finset.card_erase_of_mem y.1.2, hs]
      simp
    have : ∀ y : F, Finite (T y) := fun y => (hih y).1
    have heq : Orders adj s last ≃ Σ y : F, T y :=
      { toFun := fun ⟨l, hnd, hl, hp⟩ =>
          match l, hnd, hl, hp with
          | [], _, hl, _ => False.elim (by rw [← hl] at hs; simp at hs)
          | y :: ys, hnd, hl, hp =>
            ⟨⟨⟨y, hl ▸ List.mem_toFinset.mpr List.mem_cons_self⟩, hp.1⟩,
              ⟨ys, (List.nodup_cons.mp hnd).2, by
                ext z
                simp only [Finset.mem_erase, List.mem_toFinset]
                rw [← hl]
                simp only [List.mem_toFinset, List.mem_cons]
                constructor
                · intro hz
                  refine ⟨?_, Or.inr hz⟩
                  rintro rfl
                  exact (List.nodup_cons.mp hnd).1 hz
                · rintro ⟨hne, rfl | hz⟩
                  · exact absurd rfl hne
                  · exact hz,
                hp.2⟩⟩
        invFun := fun ⟨⟨⟨y, hys⟩, hy⟩, ⟨ys, hnd, hys_fin, hp⟩⟩ =>
          ⟨y :: ys, List.nodup_cons.mpr ⟨fun hyys => by
              have := hys_fin ▸ List.mem_toFinset.mpr hyys
              simp at this, hnd⟩,
            by
              ext z
              simp only [List.mem_toFinset, List.mem_cons]
              constructor
              · rintro (rfl | hz)
                · exact hys
                · have hz' : z ∈ s.erase y := by
                    rw [← List.mem_toFinset] at hz
                    change z ∈ s.erase y
                    rw [← hys_fin]
                    exact hz
                  exact (Finset.mem_erase.mp hz').2
              · intro hz
                by_cases hzy : z = y
                · exact Or.inl hzy
                · right
                  rw [← List.mem_toFinset]
                  change z ∈ ys.toFinset
                  rw [hys_fin]
                  exact Finset.mem_erase.mpr ⟨hzy, hz⟩,
            ⟨hy, hp⟩⟩
        left_inv := by
          rintro ⟨_ | ⟨y, ys⟩, hnd, hl, hp⟩
          · exfalso
            rw [← hl] at hs
            simp at hs
          · rfl
        right_inv := by
          rintro ⟨⟨⟨y, hys⟩, hy⟩, ⟨ys, hnd, hys_fin, hp⟩⟩
          rfl }
    have hfin : Finite (Orders adj s last) := Finite.of_equiv _ heq.symm
    refine ⟨hfin, ?_⟩
    rw [Nat.card_congr heq, Nat.card_sigma]
    let g : s → ℕ := fun y => if adj last y.1 = true then walkRec adj k (s.erase y.1) y.1 else 0
    have hsum_F : (∑ y : F, Nat.card (T y)) = ∑ y : F, g y.1 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(hih y).2]
      simp [g, y.2]
    have hsum_filt : (∑ y : F, g y.1) =
        ∑ y ∈ Finset.univ.filter (fun y : s => adj last y.1 = true), g y := by
      let eF : F ≃ { y : s // y ∈ Finset.univ.filter (fun y : s => adj last y.1 = true) } :=
        Equiv.subtypeEquivRight fun y => by simp
      trans (∑ y : { y : s // y ∈ Finset.univ.filter (fun y : s => adj last y.1 = true) }, g y.1)
      · exact Fintype.sum_equiv eF (fun y => g y.1) (fun y => g y.1) (fun _ => rfl)
      · exact Finset.sum_coe_sort (Finset.univ.filter (fun y : s => adj last y.1 = true)) g
    have hsum_s : (∑ y ∈ Finset.univ.filter (fun y : s => adj last y.1 = true), g y) =
        ∑ y ∈ s, if adj last y then walkRec adj k (s.erase y) y else 0 := by
      rw [Finset.sum_filter]
      have hs_eq : (∑ y : s, if adj last y.1 = true then g y else 0) =
          ∑ y : s, if adj last y.1 then walkRec adj k (s.erase y.1) y.1 else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : adj last y.1 = true <;> simp [g, h]
      rw [hs_eq]
      exact Finset.sum_coe_sort s (fun y => if adj last y then walkRec adj k (s.erase y) y else 0)
    rw [hsum_F, hsum_filt, hsum_s]
    rfl

private def walkOK (adj : ℕ → ℕ → Bool) (a b : ℕ) : List ℕ → Prop
  | [] => adj a b = true
  | y :: ys => adj a y = true ∧ walkOK adj y b ys

private lemma pathOK_eq_walkOK (adj : ℕ → ℕ → Bool) (a : ℕ) (l : List ℕ) :
    pathOK adj a l ↔ walkOK adj a 0 l := by
  induction l generalizing a with
  | nil => rfl
  | cons y ys ih => simp [pathOK, walkOK, ih]

private lemma walkOK_append_singleton (adj : ℕ → ℕ → Bool) (a b c : ℕ) (l : List ℕ) :
    walkOK adj a b (l ++ [c]) ↔ walkOK adj a c l ∧ adj c b = true := by
  induction l generalizing a with
  | nil => simp [walkOK]
  | cons y ys ih => simp [walkOK, ih, and_assoc]

private lemma walkOK_reverse {adj : ℕ → ℕ → Bool} (hsymm : ∀ x y, adj x y = adj y x)
    (a b : ℕ) (l : List ℕ) :
    walkOK adj a b l.reverse ↔ walkOK adj b a l := by
  induction l generalizing a b with
  | nil => simp [walkOK, hsymm a b]
  | cons x xs ih =>
    rw [List.reverse_cons, walkOK_append_singleton, ih, walkOK, hsymm x b, and_comm]

private lemma adjacent_symm (t : Tree) (x y : ℕ) : adjacent t x y = adjacent t y x := by
  simp only [adjacent, ne_comm, or_comm]

private lemma otherVertices_card (t : Tree) : (otherVertices t).card = t.size := by
  rw [otherVertices, Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]

private lemma getLast?_cons_append_singleton (x z : ℕ) (l : List ℕ) :
    (x :: (l ++ [z])).getLast? = some z := by
  induction l generalizing x with
  | nil => rfl
  | cons a as ih => exact ih a

private lemma head_ne_last_of_orders {adj : ℕ → ℕ → Bool} {s : Finset ℕ} (hs : 2 ≤ s.card)
    (o : Orders adj s 0) : o.1.head?.getD 0 ≠ o.1.getLast?.getD 0 := by
  have hlen : 2 ≤ o.1.length := by
    rw [← List.toFinset_card_of_nodup o.2.1, o.2.2.1]
    exact hs
  rcases o with ⟨l, hnd, _, _⟩
  cases l with
  | nil => simp at hlen
  | cons x xs =>
    have hxs_ne : xs ≠ [] := by
      intro h0
      subst h0
      simp at hlen
    have hx_notin : x ∉ xs := (List.nodup_cons.mp hnd).1
    cases hrev : xs.reverse with
    | nil =>
      exfalso
      exact hxs_ne (List.reverse_eq_nil_iff.mp hrev)
    | cons z zs =>
      have hxs : xs = zs.reverse ++ [z] := by
        have h1 := congrArg List.reverse hrev
        simpa [List.reverse_reverse] using h1
      have hz_mem : z ∈ xs := by
        rw [hxs]
        exact List.mem_append_right _ (List.mem_singleton_self z)
      have hlast : (x :: xs).getLast? = some z := by
        rw [hxs]
        exact getLast?_cons_append_singleton x z zs.reverse
      have hhead : (x :: xs).head? = some x := rfl
      rw [hhead, hlast]
      simp only [Option.getD_some]
      intro hxz
      exact hx_notin (hxz ▸ hz_mem)

private lemma card_hamiltonCycles_eq_graphDP {t : Tree} (ht : 3 ≤ t.size) :
    Nat.card (HamiltonCycles t) = graphDP t := by
  classical
  let s := otherVertices t
  let adj := adjacent t
  have hs : 2 ≤ s.card := by
    rw [otherVertices_card]
    omega
  have hord := card_orders_eq_walkRec adj s.card s 0 rfl
  have : Finite (Orders adj s 0) := hord.1
  have : Finite (CycleOrders adj s) := Subtype.finite
  have : Finite { o : Orders adj s 0 // ¬ forward o.1 } := Subtype.finite
  let revOrder (o : Orders adj s 0) : Orders adj s 0 :=
    ⟨o.1.reverse, List.nodup_reverse.mpr o.2.1, by simpa using o.2.2.1,
      (pathOK_eq_walkOK adj 0 o.1.reverse).mpr
        ((walkOK_reverse (adjacent_symm t) 0 0 o.1).mpr
          ((pathOK_eq_walkOK adj 0 o.1).mp o.2.2.2))⟩
  have hfwd_rev (o : Orders adj s 0) : forward (revOrder o).1 ↔ ¬ forward o.1 := by
    have hne := head_ne_last_of_orders hs o
    have h1 : (revOrder o).1.head? = o.1.getLast? := by simp [revOrder]
    have h2 : (revOrder o).1.getLast? = o.1.head? := by simp [revOrder]
    simp only [forward, h1, h2]
    omega
  let eRev : CycleOrders adj s ≃ { o : Orders adj s 0 // ¬ forward o.1 } :=
    { toFun := fun ⟨o, ho⟩ => ⟨revOrder o, by
        intro hno
        have := (hfwd_rev o).mp hno
        exact this ho⟩
      invFun := fun ⟨o, hno⟩ => ⟨revOrder o, (hfwd_rev o).mpr hno⟩
      left_inv := fun ⟨o, _⟩ => Subtype.ext (Subtype.ext (List.reverse_reverse _))
      right_inv := fun ⟨o, _⟩ => Subtype.ext (Subtype.ext (List.reverse_reverse _)) }
  have hsum : Nat.card (CycleOrders adj s) + Nat.card { o : Orders adj s 0 // ¬ forward o.1 } =
      Nat.card (Orders adj s 0) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun o : Orders adj s 0 => forward o.1))
  rw [Nat.card_congr eRev.symm, hord.2] at hsum
  change Nat.card (CycleOrders adj s) = walkDP adj s 0 / 2
  change Nat.card (CycleOrders adj s) + Nat.card (CycleOrders adj s) = walkDP adj s 0 at hsum
  omega

theorem OMA.solution : type_of% @OMA.S_mo_308506.main := by
  intro n hn
  have hm : 1 ≤ n - 1 := by omega
  have hbest := bestShape_spec graphDP (wheel n) (fastCandidates (n - 1))
  have hext_size : (extremizer n).size = n - 1 := by
    rcases hbest.1 with heq | hmem
    · change extremizer n = wheel n at heq
      rw [heq]
      have hw := wheel_size hn
      omega
    · exact (mem_fastCandidates_iff hm (extremizer n)).mp hmem
  have hext_size3 : 3 ≤ (extremizer n).size := by omega
  refine ⟨by omega, ?_, ?_⟩
  · exact card_hamiltonCycles_eq_graphDP hext_size3
  · intro t htsize
    have ht1 : t.size = n - 1 := by omega
    have ht3 : 3 ≤ t.size := by omega
    rw [card_hamiltonCycles_eq_graphDP ht3]
    exact hbest.2.2 t ((mem_fastCandidates_iff hm t).mpr ht1)
