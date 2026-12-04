import OMAReductions.R_mo_114646_R1
import Mathlib

-- Step mo-114646.R1.H1: hypothesis H1 of reduction mo-114646.R1
-- Credit: @ehsanmok
-- Triangulations are counted by splitting at the apex of the triangle on the base edge,
-- giving the Catalan recursion (catalan_succ' in Mathlib).

namespace OMA.MO114646H1
open OMA.S_mo_114646

/-- Admissible chords of the polygon on vertices a, a+1, ..., b (base edge (a, b)). -/
def Adm (a b : ℕ) (d : ℕ × ℕ) : Prop :=
  a ≤ d.1 ∧ d.2 ≤ b ∧ d.1 + 1 < d.2 ∧ ¬ (d.1 = a ∧ d.2 = b)

/-- Pairwise non-crossing. -/
def NC (T : Finset (ℕ × ℕ)) : Prop := ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e

theorem apex (a b : ℕ) (T : Finset (ℕ × ℕ)) (hA : ∀ d ∈ T, Adm a b d) (hN : NC T)
    (hab : a + 1 < b) :
    ∃ k, a < k ∧ k < b ∧ (∀ d ∈ T, d.2 ≤ k ∨ k ≤ d.1) ∧ ((a, k) ∈ T ↔ a + 1 < k) := by
  classical
  set S := insert (a + 1) ((T.filter (fun d => d.1 = a)).image Prod.snd) with hS
  have hne : S.Nonempty := ⟨a + 1, Finset.mem_insert_self _ _⟩
  set k := S.max' hne with hk
  have hkS : k ∈ S := S.max'_mem hne
  have hle : ∀ j ∈ S, j ≤ k := fun j hj => S.le_max' j hj
  have hmemS : ∀ d ∈ T, d.1 = a → d.2 ∈ S := by
    intro d hd hd1
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hd1⟩, rfl⟩)
  have hS' : ∀ j ∈ S, j = a + 1 ∨ (a, j) ∈ T := by
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · exact Or.inl h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hd, hd1⟩ := Finset.mem_filter.mp hd
      right
      have : d = (a, d.2) := Prod.ext hd1 rfl
      rw [← this]; exact hd
  have ha1 : a + 1 ≤ k := hle _ (Finset.mem_insert_self _ _)
  have hkb : k < b := by
    rcases hS' k hkS with h | h
    · omega
    · have := hA _ h
      unfold Adm at this
      dsimp only at this
      omega
  refine ⟨k, by omega, hkb, ?_, ?_⟩
  · intro d hd
    by_contra hc
    push_neg at hc
    have hdA := hA d hd
    unfold Adm at hdA
    by_cases hd1 : d.1 = a
    · have := hle _ (hmemS d hd hd1)
      omega
    · have hk1 : a + 1 < k := by omega
      have hakT : (a, k) ∈ T := by
        rcases hS' k hkS with h | h
        · omega
        · exact h
      apply hN _ hakT d hd
      unfold Cross
      left
      dsimp only
      omega
  · constructor
    · intro h
      have := hA _ h
      unfold Adm at this
      dsimp only at this
      omega
    · intro h
      rcases hS' k hkS with h' | h'
      · omega
      · exact h'

/-- Pieces left and right of the apex. -/
def left (a k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun d => d.2 ≤ k ∧ ¬ (d.1 = a ∧ d.2 = k))

def right (k b : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun d => k ≤ d.1 ∧ ¬ (d.1 = k ∧ d.2 = b))

theorem left_adm (a b k : ℕ) (T : Finset (ℕ × ℕ)) (hA : ∀ d ∈ T, Adm a b d) :
    ∀ d ∈ left a k T, Adm a k d := by
  intro d hd
  obtain ⟨hd, h1, h2⟩ := Finset.mem_filter.mp hd
  have := hA d hd
  unfold Adm at this ⊢
  exact ⟨this.1, h1, this.2.2.1, h2⟩

theorem right_adm (a b k : ℕ) (T : Finset (ℕ × ℕ)) (hA : ∀ d ∈ T, Adm a b d) :
    ∀ d ∈ right k b T, Adm k b d := by
  intro d hd
  obtain ⟨hd, h1, h2⟩ := Finset.mem_filter.mp hd
  have := hA d hd
  unfold Adm at this ⊢
  exact ⟨h1, this.2.1, this.2.2.1, h2⟩

theorem nc_sub (T U : Finset (ℕ × ℕ)) (h : U ⊆ T) (hN : NC T) : NC U :=
  fun d hd e he => hN d (h hd) e (h he)

theorem left_nc (a k : ℕ) (T : Finset (ℕ × ℕ)) (hN : NC T) : NC (left a k T) :=
  nc_sub T _ (Finset.filter_subset _ _) hN

theorem right_nc (k b : ℕ) (T : Finset (ℕ × ℕ)) (hN : NC T) : NC (right k b T) :=
  nc_sub T _ (Finset.filter_subset _ _) hN

theorem card_single (T : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    (T.filter (fun d => d = p)).card = if p ∈ T then 1 else 0 := by
  rw [Finset.filter_eq']
  split_ifs <;> simp

/-- Cardinality decomposition at a splitting vertex. -/
theorem decomp (a b k : ℕ) (T : Finset (ℕ × ℕ))
    (hk : ∀ d ∈ T, d.2 ≤ k ∨ k ≤ d.1) :
    T.card ≤ (left a k T).card + (right k b T).card + (if (a, k) ∈ T then 1 else 0) +
      (if (k, b) ∈ T then 1 else 0) := by
  classical
  rw [← card_single, ← card_single]
  have hsub : T ⊆ left a k T ∪ right k b T ∪ T.filter (fun d => d = (a, k)) ∪
      T.filter (fun d => d = (k, b)) := by
    intro d hd
    simp only [left, right, Finset.mem_union, Finset.mem_filter]
    rcases hk d hd with h | h
    · by_cases he : d.1 = a ∧ d.2 = k
      · left; right; exact ⟨hd, Prod.ext he.1 he.2⟩
      · left; left; left; exact ⟨hd, h, he⟩
    · by_cases he : d.1 = k ∧ d.2 = b
      · right; exact ⟨hd, Prod.ext he.1 he.2⟩
      · left; left; right; exact ⟨hd, h, he⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
  exact Nat.add_le_add_right (Finset.card_union_le _ _) _

theorem not_mem_short (a b : ℕ) (T : Finset (ℕ × ℕ)) (hA : ∀ d ∈ T, Adm a b d)
    (x y : ℕ) (hxy : ¬ x + 1 < y) : (x, y) ∉ T := by
  intro h
  have := hA _ h
  unfold Adm at this
  exact hxy this.2.2.1

/-- Upper bound on non-crossing admissible sets. -/
theorem ub : ∀ m a b, b = a + m → ∀ T : Finset (ℕ × ℕ), (∀ d ∈ T, Adm a b d) → NC T →
    T.card ≤ b - a - 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b hb T hA hN
  by_cases hab : a + 1 < b
  · obtain ⟨k, hak, hkb, hsplit, hiff⟩ := apex a b T hA hN hab
    have h1 := ih (k - a) (by omega) a k (by omega) (left a k T) (left_adm a b k T hA)
      (left_nc a k T hN)
    have h2 := ih (b - k) (by omega) k b (by omega) (right k b T) (right_adm a b k T hA)
      (right_nc k b T hN)
    have hd := decomp a b k T hsplit
    have e1 : (a, k) ∈ T → a + 1 < k := hiff.mp
    have e2 : (k, b) ∈ T → k + 1 < b := by
      intro h
      by_contra hc
      exact not_mem_short a b T hA k b hc h
    split_ifs at hd with c1 c2 c2
    · have := e1 c1; have := e2 c2; omega
    · have := e1 c1; omega
    · have := e2 c2; omega
    · omega
  · have : T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      have := hA d hd
      unfold Adm at this
      omega
    subst this
    simp

/-- Fibre predicate: k is a valid apex of T. -/
def Apex (a b k : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ d ∈ T, d.2 ≤ k ∨ k ≤ d.1) ∧ ((a, k) ∈ T ↔ a + 1 < k) ∧ ((k, b) ∈ T ↔ k + 1 < b)

theorem apex_full (a b : ℕ) (T : Finset (ℕ × ℕ)) (hA : ∀ d ∈ T, Adm a b d) (hN : NC T)
    (hab : a + 1 < b) (hc : T.card = b - a - 2) :
    ∃ i < b - a - 1, Apex a b (a + 1 + i) T := by
  obtain ⟨k, hak, hkb, hsplit, hiff⟩ := apex a b T hA hN hab
  refine ⟨k - a - 1, by omega, ?_⟩
  rw [show a + 1 + (k - a - 1) = k by omega]
  refine ⟨hsplit, hiff, ?_⟩
  constructor
  · intro h
    by_contra hc'
    exact not_mem_short a b T hA k b hc' h
  · intro hkb1
    by_contra hnot
    have h1 := ub (k - a) a k (by omega) (left a k T) (left_adm a b k T hA) (left_nc a k T hN)
    have h2 := ub (b - k) k b (by omega) (right k b T) (right_adm a b k T hA)
      (right_nc k b T hN)
    have hd := decomp a b k T hsplit
    rw [if_neg hnot] at hd
    split_ifs at hd with c1
    · have := hiff.mp c1; omega
    · omega

theorem pieces_full (a b k : ℕ) (T : Finset (ℕ × ℕ)) (hA : ∀ d ∈ T, Adm a b d) (hN : NC T)
    (hak : a < k) (hkb : k < b) (hc : T.card = b - a - 2) (hP : Apex a b k T) :
    (left a k T).card = k - a - 2 ∧ (right k b T).card = b - k - 2 := by
  obtain ⟨hsplit, hiff1, hiff2⟩ := hP
  have h1 := ub (k - a) a k (by omega) (left a k T) (left_adm a b k T hA) (left_nc a k T hN)
  have h2 := ub (b - k) k b (by omega) (right k b T) (right_adm a b k T hA)
    (right_nc k b T hN)
  have hd := decomp a b k T hsplit
  have e1 : (a, k) ∈ T → a + 1 < k := hiff1.mp
  have e2 : (k, b) ∈ T → k + 1 < b := hiff2.mp
  have f1 : ¬ (a, k) ∈ T → ¬ a + 1 < k := fun h h' => h (hiff1.mpr h')
  have f2 : ¬ (k, b) ∈ T → ¬ k + 1 < b := fun h h' => h (hiff2.mpr h')
  split_ifs at hd with c1 c2 c2
  · have := e1 c1; have := e2 c2; omega
  · have := e1 c1; have := f2 c2; omega
  · have := f1 c1; have := e2 c2; omega
  · have := f1 c1; have := f2 c2; omega

/-- The extra chords at an apex. -/
def extra (a b k : ℕ) : Finset (ℕ × ℕ) :=
  ({(a, k), (k, b)} : Finset (ℕ × ℕ)).filter (fun d => d.1 + 1 < d.2)

theorem reassemble (a b k : ℕ) (T : Finset (ℕ × ℕ)) (hak : a < k) (hkb : k < b)
    (hP : Apex a b k T) :
    left a k T ∪ right k b T ∪ extra a b k = T := by
  obtain ⟨hsplit, hiff1, hiff2⟩ := hP
  ext ⟨x, y⟩
  simp only [left, right, extra, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h1 | h1, h2⟩)
    · exact h
    · exact h
    · obtain ⟨rfl, rfl⟩ := h1; exact hiff1.mpr h2
    · obtain ⟨rfl, rfl⟩ := h1; exact hiff2.mpr h2
  · intro h
    rcases hsplit _ h with h' | h'
    · by_cases he : x = a ∧ y = k
      · right
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨Or.inl ⟨rfl, rfl⟩, hiff1.mp h⟩
      · left; left; exact ⟨h, h', he⟩
    · by_cases he : x = k ∧ y = b
      · right
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨Or.inr ⟨rfl, rfl⟩, hiff2.mp h⟩
      · left; right; exact ⟨h, h', he⟩

/-- The Catalan bound for families of full-size non-crossing sets. -/
theorem count : ∀ m a b, b = a + m + 1 → ∀ A : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ A, (∀ d ∈ T, Adm a b d) ∧ NC T ∧ T.card = b - a - 2) → A.card ≤ catalan m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  classical
  intro a b hb A hA
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hsub : A ⊆ {∅} := by
      intro T hT
      rw [Finset.mem_singleton]
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      have := (hA T hT).1 d hd
      unfold Adm at this
      omega
    simpa using Finset.card_le_card hsub
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let F : ℕ → Finset (Finset (ℕ × ℕ)) := fun i =>
      A.filter (fun T => Apex a b (a + 1 + i) T)
    have hcover : A ⊆ (Finset.range (m' + 1)).biUnion F := by
      intro T hT
      obtain ⟨h1, h2, h3⟩ := hA T hT
      obtain ⟨i, hi, hP⟩ := apex_full a b T h1 h2 (by omega) h3
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hT, hP⟩⟩
    have hfib : ∀ i ∈ Finset.range (m' + 1), (F i).card ≤ catalan i * catalan (m' - i) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      set k := a + 1 + i with hk
      let L := (F i).image (left a k)
      let R := (F i).image (right k b)
      have hsub : F i ⊆ (L ×ˢ R).image (fun p => p.1 ∪ p.2 ∪ extra a b k) := by
        intro T hT
        obtain ⟨hT, hP⟩ := Finset.mem_filter.mp hT
        refine Finset.mem_image.mpr ⟨(left a k T, right k b T), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hT, hP⟩),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hT, hP⟩)⟩
        · exact reassemble a b k T (by omega) (by omega) hP
      have hL : L.card ≤ catalan i := by
        apply ih i (by omega) a k (by omega)
        intro U hU
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hT, hP⟩ := Finset.mem_filter.mp hT
        obtain ⟨h1, h2, h3⟩ := hA T hT
        exact ⟨left_adm a b k T h1, left_nc a k T h2,
          (pieces_full a b k T h1 h2 (by omega) (by omega) h3 hP).1⟩
      have hR : R.card ≤ catalan (m' - i) := by
        apply ih (m' - i) (by omega) k b (by omega)
        intro U hU
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hT, hP⟩ := Finset.mem_filter.mp hT
        obtain ⟨h1, h2, h3⟩ := hA T hT
        exact ⟨right_adm a b k T h1, right_nc k b T h2,
          (pieces_full a b k T h1 h2 (by omega) (by omega) h3 hP).2⟩
      calc (F i).card ≤ ((L ×ˢ R).image (fun p => p.1 ∪ p.2 ∪ extra a b k)).card :=
            Finset.card_le_card hsub
        _ ≤ (L ×ˢ R).card := Finset.card_image_le
        _ = L.card * R.card := Finset.card_product _ _
        _ ≤ catalan i * catalan (m' - i) := Nat.mul_le_mul hL hR
    calc A.card ≤ ((Finset.range (m' + 1)).biUnion F).card := Finset.card_le_card hcover
      _ ≤ ∑ i ∈ Finset.range (m' + 1), (F i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range (m' + 1), catalan i * catalan (m' - i) := Finset.sum_le_sum hfib
      _ = catalan (m' + 1) := by
        rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => catalan x * catalan y)]

end OMA.MO114646H1

theorem OMA.solution : OMA.R_mo_114646_R1.H1 := by
  intro n hn A hA
  apply OMA.MO114646H1.count (n - 2) 0 (n - 1) (by omega) A
  intro T hT
  obtain ⟨hc, hd, hn'⟩ := hA T hT
  refine ⟨?_, hn', by omega⟩
  intro d hdT
  have := hd d hdT
  unfold OMA.S_mo_114646.IsDiagonal at this
  unfold OMA.MO114646H1.Adm
  omega
