import OMAStatements.S_mo_331116
import Mathlib

open OMA.S_mo_331116 Finset
open scoped Classical

namespace OMA

/- An ordered swap records the initial coloring and the two items in order. -/
private abbrev SwapEdge (n m : ℕ) := (Coloring n m × Fin n) × Fin n

private def swapped {n m : ℕ} (e : SwapEdge n m) : Coloring n m :=
  e.1.1 ∘ Equiv.swap e.1.2 e.2

private def reverseWorld {n m : ℕ} (e : SwapEdge n m) : SwapEdge n m :=
  ((swapped e, e.1.2), e.2)

private def reverseItems {n m : ℕ} (e : SwapEdge n m) : SwapEdge n m :=
  ((e.1.1, e.2), e.1.2)

@[simp] private lemma swapped_left {n m : ℕ} (e : SwapEdge n m) :
    swapped e e.1.2 = e.1.1 e.2 := by simp [swapped]

@[simp] private lemma swapped_right {n m : ℕ} (e : SwapEdge n m) :
    swapped e e.2 = e.1.1 e.1.2 := by simp [swapped]

private lemma swapped_of_ne {n m : ℕ} (e : SwapEdge n m) {x : Fin n}
    (hi : x ≠ e.1.2) (hj : x ≠ e.2) : swapped e x = e.1.1 x := by
  simp [swapped, Equiv.swap_apply_def, hi, hj]

@[simp] private lemma swapped_reverseWorld {n m : ℕ} (e : SwapEdge n m) :
    swapped (reverseWorld e) = e.1.1 := by
  funext x
  simp [reverseWorld, swapped]

@[simp] private lemma swapped_reverseItems {n m : ℕ} (e : SwapEdge n m) :
    swapped (reverseItems e) = swapped e := by
  simp [reverseItems, swapped, Equiv.swap_comm e.2 e.1.2]

private lemma reverseWorld_involutive {n m : ℕ} :
    Function.Involutive (@reverseWorld n m) := by
  intro e
  change ((swapped (reverseWorld e), e.1.2), e.2) = e
  simp

private lemma reverseItems_involutive {n m : ℕ} :
    Function.Involutive (@reverseItems n m) := by
  rintro ⟨⟨a, i⟩, j⟩
  rfl

private def edges {n m : ℕ} (W : Finset (Coloring n m)) : Finset (SwapEdge n m) :=
  univ.filter fun e => e.1.1 ∈ W ∧ swapped e ∈ W ∧ e.1.1 e.1.2 ≠ e.1.1 e.2

@[simp] private lemma mem_edges {n m : ℕ} {W : Finset (Coloring n m)}
    {e : SwapEdge n m} :
    e ∈ edges W ↔ e.1.1 ∈ W ∧ swapped e ∈ W ∧ e.1.1 e.1.2 ≠ e.1.1 e.2 := by
  simp [edges]

@[simp] private lemma reverseWorld_mem {n m : ℕ} {W : Finset (Coloring n m)}
    (e : SwapEdge n m) : reverseWorld e ∈ edges W ↔ e ∈ edges W := by
  simp only [mem_edges, swapped_reverseWorld]
  change (swapped e ∈ W ∧ e.1.1 ∈ W ∧ swapped e e.1.2 ≠ swapped e e.2) ↔ _
  simp [ne_comm, and_left_comm]

@[simp] private lemma reverseItems_mem {n m : ℕ} {W : Finset (Coloring n m)}
    (e : SwapEdge n m) : reverseItems e ∈ edges W ↔ e ∈ edges W := by
  simp only [mem_edges, swapped_reverseItems]
  simp [reverseItems, ne_comm]

private lemma swap_preserves_balance {n m s : ℕ} (e : SwapEdge n m)
    (h : e.1.1 ∈ worlds n m s) : swapped e ∈ worlds n m s := by
  have h' : ∀ c, (univ.filter fun i => e.1.1 i = c).card = s := by
    simpa [worlds] using h
  simp only [worlds, mem_filter, mem_univ, true_and]
  intro c
  rw [← h' c]
  apply card_bijective (Equiv.swap e.1.2 e.2) (Equiv.swap _ _).bijective
  intro i
  change (i ∈ univ.filter (fun j => swapped e j = c)) ↔ _
  constructor <;> intro hi
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

private lemma balance_card {n m s : ℕ} {a : Coloring n m}
    (ha : a ∈ worlds n m s) (c : Fin m) :
    (univ.filter fun j => a j = c).card = s :=
  (mem_filter.mp ha).2 c

private lemma other_card {n m s : ℕ} {a : Coloring n m}
    (ha : a ∈ worlds n m s) (c : Fin m) :
    (univ.filter fun j => a j ≠ c).card = n - s := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun j => a j = c)
  rw [balance_card ha c] at h
  simp only [card_univ, Fintype.card_fin] at h
  exact Nat.eq_sub_of_add_eq (by simpa only [Nat.add_comm] using h)

private lemma card_sum_pairs {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (E : Finset (α × β)) (A : Finset α) (h : ∀ e ∈ E, e.1 ∈ A) :
    E.card = ∑ x ∈ A, (univ.filter fun j => (x, j) ∈ E).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) h]
  apply sum_congr rfl
  intro x _
  refine card_bij' (fun e _ => e.2) (fun j _ => (x, j)) ?_ ?_ ?_ ?_
  · rintro ⟨y, j⟩ he
    obtain ⟨he, heq⟩ := mem_filter.mp he
    change y = x at heq
    subst y
    simpa only [mem_filter, mem_univ, true_and] using he
  · intro j hj
    simpa using hj
  · rintro ⟨y, j⟩ he
    have heq : y = x := (mem_filter.mp he).2
    subst y
    rfl
  · intros
    rfl

private lemma edge_card_le {n m s : ℕ} {W : Finset (Coloring n m)}
    {E : Finset (SwapEdge n m)} (hW : W ⊆ worlds n m s) (hE : E ⊆ edges W)
    (A : Finset (Coloring n m × Fin n)) (hA : ∀ e ∈ E, e.1 ∈ A) :
    E.card ≤ A.card * (n - s) := by
  rw [card_sum_pairs E A hA]
  calc
    _ ≤ ∑ _x ∈ A, (n - s) := by
      apply sum_le_sum
      rintro ⟨a, i⟩ _
      by_cases ha : a ∈ W
      · rw [← other_card (hW ha) (a i)]
        apply card_le_card
        intro j hj
        have h := mem_edges.mp (hE (mem_filter.mp hj).2)
        exact mem_filter.mpr ⟨mem_univ _, Ne.symm h.2.2⟩
      · have hempty : (univ.filter fun j => ((a, i), j) ∈ E) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro j hj
          exact ha (mem_edges.mp (hE (mem_filter.mp hj).2)).1
        simp [hempty]
    _ = _ := by simp

private lemma root_edge_card (n m s : ℕ) :
    (edges (worlds n m s)).card = ((worlds n m s).card * n) * (n - s) := by
  rw [card_sum_pairs _ ((worlds n m s) ×ˢ (univ : Finset (Fin n)))]
  · have hcard : ((worlds n m s) ×ˢ (univ : Finset (Fin n))).card =
        (worlds n m s).card * n := by simp
    rw [← hcard]
    apply sum_const_nat
    rintro ⟨a, i⟩ hai
    have ha := (mem_product.mp hai).1
    rw [← other_card ha (a i)]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_edges, ha]
    exact ⟨fun h => h.2.symm, fun h => ⟨swap_preserves_balance ((a, i), j) ha, h.symm⟩⟩
  · intro e he
    exact mem_product.mpr ⟨(mem_edges.mp he).1, mem_univ _⟩

@[simp] private lemma mem_yes {n m : ℕ} {W : Finset (Coloring n m)}
    {x : Fin n} {c : Fin m} {a : Coloring n m} :
    a ∈ yes W x c ↔ a ∈ W ∧ a x = c := by simp [yes]

@[simp] private lemma mem_no {n m : ℕ} {W : Finset (Coloring n m)}
    {x : Fin n} {c : Fin m} {a : Coloring n m} :
    a ∈ no W x c ↔ a ∈ W ∧ a x ≠ c := by simp [no]

private def hitCut {n m : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m) :
    Finset (SwapEdge n m) :=
  (edges W).filter fun e => e.1.2 = x ∧ e.1.1 x = c ∧ swapped e x ≠ c

private def missCut {n m : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m) :
    Finset (SwapEdge n m) :=
  (edges W).filter fun e => e.1.2 = x ∧ e.1.1 x ≠ c ∧ swapped e x = c

private lemma cuts_card_eq {n m : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m) :
    (hitCut W x c).card = (missCut W x c).card := by
  apply card_bijective reverseWorld reverseWorld_involutive.bijective
  intro e
  simp only [hitCut, missCut, mem_filter, reverseWorld_mem, swapped_reverseWorld]
  change (_ ∧ _ ∧ e.1.1 x = c ∧ swapped e x ≠ c) ↔
    (_ ∧ _ ∧ swapped e x ≠ c ∧ e.1.1 x = c)
  tauto

private lemma hit_cut_bound {n m s : ℕ} {W : Finset (Coloring n m)}
    (hW : W ⊆ worlds n m s) (x : Fin n) (c : Fin m) :
    (hitCut W x c).card ≤ (yes W x c).card * (n - s) := by
  simpa only [card_product, card_singleton, mul_one] using
    (edge_card_le hW (filter_subset _ _) ((yes W x c) ×ˢ {x}) (E := hitCut W x c) (by
      intro e he
      obtain ⟨he, hx, hc, _⟩ := mem_filter.mp he
      exact mem_product.mpr ⟨mem_yes.mpr ⟨(mem_edges.mp he).1, hc⟩, mem_singleton.mpr hx⟩))

private lemma miss_cut_bound {n m s : ℕ} {W : Finset (Coloring n m)}
    (hW : W ⊆ worlds n m s) (x : Fin n) (c : Fin m) :
    (missCut W x c).card ≤ (no W x c).card * s := by
  rw [card_sum_pairs _ ((no W x c) ×ˢ {x})]
  · calc
      _ ≤ ∑ _e ∈ (no W x c) ×ˢ {x}, s := ?_
      _ = _ := by simp
    apply sum_le_sum
    rintro ⟨a, i⟩ hai
    obtain ⟨ha, hi⟩ := mem_product.mp hai
    simp only [mem_singleton] at hi
    subst i
    rw [← balance_card (hW (mem_no.mp ha).1) c]
    apply card_le_card
    intro j hj
    have hc := (mem_filter.mp (mem_filter.mp hj).2).2.2.2
    exact mem_filter.mpr ⟨mem_univ _, (swapped_left (((a, x), j) : SwapEdge n m)) ▸ hc⟩
  · intro e he
    obtain ⟨he, hx, hc, _⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨mem_no.mpr ⟨(mem_edges.mp he).1, hc⟩, mem_singleton.mpr hx⟩

private lemma query_cover {n m : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m) :
    edges W ⊆ (edges (yes W x c) ∪ edges (no W x c)) ∪
      ((hitCut W x c ∪ missCut W x c) ∪
        (hitCut W x c ∪ missCut W x c).image reverseItems) := by
  intro e he
  obtain ⟨ha, hb, hab⟩ := mem_edges.mp he
  have hcut : ∀ f ∈ edges W, f.1.2 = x →
      ¬ (f.1.1 x = c ↔ swapped f x = c) → f ∈ hitCut W x c ∪ missCut W x c := by
    intro f hf hx h
    simp only [hitCut, missCut, mem_union, mem_filter, hf, hx, true_and]
    tauto
  by_cases h : e.1.1 x = c ↔ swapped e x = c
  · by_cases hc : e.1.1 x = c
    · exact mem_union_left _ (mem_union_left _ (by simp [ha, hb, hab, hc, h.mp hc]))
    · exact mem_union_left _ (mem_union_right _ (by simp [ha, hb, hab, hc, mt h.mpr hc]))
  · apply mem_union_right
    by_cases hx : e.1.2 = x
    · exact mem_union_left _ (hcut e he hx h)
    · have hy : e.2 = x := by
        by_contra hy
        exact h (by rw [swapped_of_ne e (Ne.symm hx) (Ne.symm hy)])
      apply mem_union_right
      exact mem_image.mpr ⟨reverseItems e,
        hcut _ ((reverseItems_mem e).mpr he) hy (by
          change ¬ (e.1.1 x = c ↔ swapped (reverseItems e) x = c)
          rwa [swapped_reverseItems]),
        reverseItems_involutive e⟩

private lemma query_card {n m : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m) :
    (edges W).card ≤ (edges (yes W x c)).card + (edges (no W x c)).card +
      4 * (hitCut W x c).card := by
  let C := hitCut W x c ∪ missCut W x c
  have hC : C.card ≤ 2 * (hitCut W x c).card := by
    calc
      _ ≤ (hitCut W x c).card + (missCut W x c).card := card_union_le _ _
      _ = _ := by rw [← cuts_card_eq, two_mul]
  have hi : (C.image reverseItems).card ≤ C.card := card_image_le
  have hs := card_le_card (query_cover W x c)
  have h₁ := card_union_le (edges (yes W x c)) (edges (no W x c))
  have h₂ := card_union_le C (C.image reverseItems)
  have h₃ := card_union_le (edges (yes W x c) ∪ edges (no W x c)) (C ∪ C.image reverseItems)
  change _ ≤ ((edges (yes W x c) ∪ edges (no W x c)) ∪ (C ∪ C.image reverseItems)).card at hs
  omega

private lemma yes_no_card {n m : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m) :
    (yes W x c).card + (no W x c).card = W.card := by
  exact card_filter_add_card_filter_not ..

/- Each cut swap can be counted from either endpoint, whose respective degrees
   for the queried item are at most n − s and s. -/
private lemma query_bound {n m s : ℕ} {W : Finset (Coloring n m)}
    (hW : W ⊆ worlds n m s) (hn : n = m * s) (hm : 2 ≤ m)
    (x : Fin n) (c : Fin m) :
    m * (edges W).card ≤ m * (edges (yes W x c)).card +
      m * (edges (no W x c)).card + 4 * (n - s) * W.card := by
  have hms : m = 1 + (m - 1) := by omega
  have hd : n - s = (m - 1) * s := by
    have h := congrArg (· * s) hms
    rw [Nat.add_mul, one_mul, ← hn] at h
    omega
  have hhit := hit_cut_bound hW x c
  have hmiss := Nat.mul_le_mul_left (m - 1) (miss_cut_bound hW x c)
  rw [← cuts_card_eq, Nat.mul_left_comm, ← hd] at hmiss
  have hcross : m * (hitCut W x c).card ≤ (n - s) * W.card := calc
    _ = (hitCut W x c).card + (m - 1) * (hitCut W x c).card := by
      simpa only [Nat.add_mul, one_mul] using congrArg (· * (hitCut W x c).card) hms
    _ ≤ (yes W x c).card * (n - s) + (no W x c).card * (n - s) :=
      Nat.add_le_add hhit hmiss
    _ = _ := by rw [← Nat.add_mul, yes_no_card, Nat.mul_comm]
  calc
    _ ≤ m * ((edges (yes W x c)).card + (edges (no W x c)).card +
        4 * (hitCut W x c).card) := Nat.mul_le_mul_left _ (query_card W x c)
    _ = m * (edges (yes W x c)).card + m * (edges (no W x c)).card +
        4 * (m * (hitCut W x c).card) := by ring
    _ ≤ _ := Nat.add_le_add_left (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hcross) _

private lemma unknown_at_stop {n m s : ℕ} {W : Finset (Coloring n m)}
    (hW : W ⊆ worlds n m s) :
    (edges W).card ≤ (n - s) * totalUnknown (.stop) W := by
  have h := edge_card_le hW (Subset.rfl : edges W ⊆ edges W) (W ×ˢ uncertain W) (by
    intro e he
    obtain ⟨ha, hb, hab⟩ := mem_edges.mp he
    exact mem_product.mpr ⟨ha, mem_filter.mpr ⟨mem_univ _,
      e.1.1, ha, swapped e, hb, by simpa only [swapped_left] using hab⟩⟩)
  simpa [card_product, totalUnknown, remaining, Nat.mul_comm, Nat.mul_left_comm] using h

/- With a fixed guess, at least one endpoint of each swap is wrong at the first item. -/
private lemma wrong_at_stop {n m s : ℕ} {W : Finset (Coloring n m)}
    (hW : W ⊆ worlds n m s) (g : Coloring n m) :
    (edges W).card ≤ 2 * (n - s) * (∑ a ∈ W, mistakes a g) := by
  let E := (edges W).filter fun e => g e.1.2 ≠ e.1.1 e.1.2
  let A := W.biUnion fun a => ({a} : Finset (Coloring n m)) ×ˢ
    (univ.filter fun i => g i ≠ a i)
  have hc : A.card ≤ ∑ a ∈ W, mistakes a g := by
    simpa [A, mistakes] using (card_biUnion_le (s := W)
      (t := fun a => ({a} : Finset (Coloring n m)) ×ˢ (univ.filter fun i => g i ≠ a i)))
  have hE := edge_card_le hW (filter_subset _ _) A (E := E) (by
    intro e he
    obtain ⟨he, hwrong⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨e.1.1, (mem_edges.mp he).1,
      mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, hwrong⟩⟩⟩)
  have hcover : edges W ⊆ E ∪ E.image reverseWorld := by
    intro e he
    by_cases h : g e.1.2 = e.1.1 e.1.2
    · have h' : g e.1.2 ≠ swapped e e.1.2 := by
        rw [h, swapped_left]
        exact (mem_edges.mp he).2.2
      exact mem_union_right _ (mem_image.mpr ⟨reverseWorld e,
        mem_filter.mpr ⟨(reverseWorld_mem e).mpr he, h'⟩, reverseWorld_involutive e⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
  calc
    _ ≤ E.card + (E.image reverseWorld).card :=
      (card_le_card hcover).trans (card_union_le _ _)
    _ ≤ E.card + E.card := Nat.add_le_add_left card_image_le _
    _ ≤ _ := by
      have hh := Nat.mul_le_mul_right (n - s) hc
      calc
        _ ≤ A.card * (n - s) + A.card * (n - s) := Nat.add_le_add hE hE
        _ ≤ _ := by
          convert Nat.add_le_add hh hh using 1
          ring

private lemma sum_query {n m : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m)
    (u v : Coloring n m → ℕ) :
    (∑ a ∈ W, if a x = c then u a else v a) =
      (∑ a ∈ yes W x c, u a) + ∑ a ∈ no W x c, v a := by
  rw [sum_ite]
  rfl

private lemma unknown_ask {n m q : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m)
    (hit miss : Strategy n m q) :
    totalUnknown (.ask x c hit miss) W =
      totalUnknown hit (yes W x c) + totalUnknown miss (no W x c) := by
  unfold totalUnknown
  simp only [remaining]
  rw [← sum_query W x c]
  apply sum_congr rfl
  intro a _
  split_ifs <;> rfl

private lemma wrong_ask {n m q : ℕ} (W : Finset (Coloring n m)) (x : Fin n) (c : Fin m)
    (hit miss : Strategy n m q) (g : List Bool → Coloring n m) :
    totalWrong (.ask x c hit miss) W g =
      totalWrong hit (yes W x c) (fun h => g (true :: h)) +
      totalWrong miss (no W x c) (fun h => g (false :: h)) := by
  unfold totalWrong
  simp only [history]
  rw [← sum_query W x c]
  apply sum_congr rfl
  intro a _
  split_ifs <;> rfl

private lemma totals_bound {n m s q : ℕ} (hn : n = m * s) (hm : 2 ≤ m)
    (T : Strategy n m q) (W : Finset (Coloring n m)) (hW : W ⊆ worlds n m s) :
    (m * (edges W).card ≤ m * (n - s) * totalUnknown T W + 4 * (n - s) * q * W.card) ∧
    ∀ g, m * (edges W).card ≤
      2 * (m * (n - s)) * totalWrong T W g + 4 * (n - s) * q * W.card := by
  induction T generalizing W with
  | stop =>
    constructor
    · simpa [Nat.mul_assoc] using Nat.mul_le_mul_left m (unknown_at_stop hW)
    · intro g
      have h := Nat.mul_le_mul_left m (wrong_at_stop hW (g []))
      simpa [totalWrong, history, Nat.mul_assoc, Nat.mul_left_comm] using h
  | @ask q x c hit miss ihHit ihMiss =>
    have hy := ihHit (yes W x c) (fun _ ha => hW (mem_yes.mp ha).1)
    have hz := ihMiss (no W x c) (fun _ ha => hW (mem_no.mp ha).1)
    have combine (b u v : ℕ)
        (hu : m * (edges (yes W x c)).card ≤ b * u + 4 * (n - s) * q * (yes W x c).card)
        (hv : m * (edges (no W x c)).card ≤ b * v + 4 * (n - s) * q * (no W x c).card) :
        m * (edges W).card ≤ b * (u + v) + 4 * (n - s) * (q + 1) * W.card := by
      calc
        _ ≤ m * (edges (yes W x c)).card + m * (edges (no W x c)).card + 4 * (n - s) * W.card :=
          query_bound hW hn hm x c
        _ ≤ (b * u + 4 * (n - s) * q * (yes W x c).card) +
            (b * v + 4 * (n - s) * q * (no W x c).card) + 4 * (n - s) * W.card :=
          Nat.add_le_add_right (Nat.add_le_add hu hv) _
        _ = _ := by rw [← yes_no_card W x c]; ring
    constructor
    · rw [unknown_ask]
      exact combine _ _ _ hy.1 hz.1
    · intro g
      rw [wrong_ask]
      exact combine _ _ _ (hy.2 _) (hz.2 _)

private lemma worlds_nonempty {n m s : ℕ} (hn : n = m * s) :
    (worlds n m s).Nonempty := by
  let e : Fin n ≃ Fin m × Fin s := (finCongr hn).trans finProdFinEquiv.symm
  let a : Coloring n m := fun i => (e i).1
  refine ⟨a, mem_filter.mpr ⟨mem_univ _, fun c => ?_⟩⟩
  have h : (univ.filter fun i => a i = c).card =
      (({c} : Finset (Fin m)) ×ˢ (univ : Finset (Fin s))).card :=
    card_bijective e e.bijective fun i => by
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
      rfl
  simpa using h

private lemma normalize_bound {m n q C U : ℕ} (hm : 0 < m) (hC : 0 < C)
    (h : m * (C * n) ≤ m * U + 4 * q * C) :
    (n : ℚ) ≤ (U : ℚ) / C + 4 * (q : ℚ) / m := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hC' : (0 : ℚ) < C := by exact_mod_cast hC
  have h' : (m : ℚ) * ((C : ℚ) * n) ≤ (m : ℚ) * U + 4 * (q : ℚ) * C := by
    exact_mod_cast h
  calc
    (n : ℚ) = ((m : ℚ) * ((C : ℚ) * n)) / ((m : ℚ) * C) := by
      field_simp
    _ ≤ ((m : ℚ) * U + 4 * (q : ℚ) * C) / ((m : ℚ) * C) :=
      div_le_div_of_nonneg_right h' (mul_pos hm' hC').le
    _ = _ := by field_simp

private lemma deterministic_bounds {n m s q : ℕ} (T : Strategy n m q)
    (hn : n = m * s) (hm : 2 ≤ m) (hs : 0 < s) :
    (worlds n m s).Nonempty ∧
      ((n : ℚ) ≤ expectedUnknown T s + 4 * q / m ∧
        ∀ g, (n : ℚ) ≤ 2 * expectedWrong T s g + 4 * q / m) ∧
      (8 * q ≤ n * m → (n : ℚ) / 2 ≤ expectedUnknown T s ∧
        ∀ g, (n : ℚ) / 4 ≤ expectedWrong T s g) := by
  let W := worlds n m s
  have hW : W.Nonempty := worlds_nonempty hn
  have hC := card_pos.mpr hW
  have hm₀ : 0 < m := by omega
  have hd : 0 < n - s := by
    have hh := Nat.mul_le_mul_right s hm
    omega
  have ht := totals_bound hn hm T W (Subset.rfl : W ⊆ worlds n m s)
  have he : (edges W).card = W.card * n * (n - s) := root_edge_card n m s
  have cancel {U : ℕ} (h : m * (edges W).card ≤
      (n - s) * (m * U + 4 * q * W.card)) :
      m * (W.card * n) ≤ m * U + 4 * q * W.card := by
    apply le_of_mul_le_mul_left _ hd
    calc
      (n - s) * (m * (W.card * n)) = m * (edges W).card := by rw [he]; ring
      _ ≤ _ := h
  have hu : (n : ℚ) ≤ expectedUnknown T s + 4 * q / m :=
    normalize_bound hm₀ hC (cancel (U := totalUnknown T W) (by
      convert ht.1 using 1
      ring))
  have hw (g : List Bool → Coloring n m) :
      (n : ℚ) ≤ 2 * expectedWrong T s g + 4 * q / m := by
    have h := normalize_bound hm₀ hC (cancel (U := 2 * totalWrong T W g) (by
      convert ht.2 g using 1
      ring))
    simpa only [expectedWrong, W, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using h
  refine ⟨hW, ⟨hu, hw⟩, fun hq => ?_⟩
  have hq' : 8 * (q : ℚ) ≤ (n : ℚ) * m := by exact_mod_cast hq
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm₀
  have hbudget : 4 * (q : ℚ) / m ≤ (n : ℚ) / 2 := by
    apply (div_le_iff₀ hm').mpr
    linarith only [hq']
  exact ⟨by linarith only [hu, hbudget], fun g => by linarith only [hw g, hbudget]⟩

private lemma one_color {n q : ℕ} (T : Strategy n 1 q) :
    expectedUnknown T n = 0 ∧ ∀ g, expectedWrong T n g = 0 := by
  have hu (W : Finset (Coloring n 1)) : uncertain W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨a, _, b, _, hab⟩ := (mem_filter.mp hi).2
    exact hab (Subsingleton.elim _ _)
  have hw (a g : Coloring n 1) : mistakes a g = 0 := by
    unfold mistakes
    rw [show (univ.filter fun i => g i ≠ a i) = ∅ from
      eq_empty_iff_forall_notMem.mpr fun i hi => (mem_filter.mp hi).2 (Subsingleton.elim _ _)]
    rfl
  exact ⟨by simp [expectedUnknown, totalUnknown, hu],
    fun g => by simp [expectedWrong, totalWrong, hw]⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_331116.main := by
  refine ⟨fun _ _ _ _ T => deterministic_bounds T, ?_, fun _ _ T => one_color T⟩
  intro n m s q k p T g hn hm hs hq hp hsum
  constructor
  · calc
      (n : ℝ) / 2 = ∑ i, p i * ((n : ℝ) / 2) := by rw [← sum_mul, hsum, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i)
        have h := ((deterministic_bounds (T i) hn hm hs).2.2 hq).1
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr h
  · calc
      (n : ℝ) / 4 = ∑ i, p i * ((n : ℝ) / 4) := by rw [← sum_mul, hsum, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i)
        have h := ((deterministic_bounds (T i) hn hm hs).2.2 hq).2 (g i)
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr h
