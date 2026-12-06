import OMAStatements.S_mo_244593
import Mathlib

/-!
Proof of MathOverflow 244593 (`OMA.S_mo_244593.main`).

Statement PR #154369 by @Venkat-RJ.
Source: https://mathoverflow.net/questions/244593/random-polyominoes-containing-2-times2-squares

Summary of proof:
1. For `k < 3`, every `A ∈ sample k b` has `k + 1 < 4 = square.card` cells, so `anchors square A = ∅` and `mean k b = 0`.
2. Shifting `(A, p)` (with `A ∈ sample (k + 3) b` and `p ∈ anchors square A`) by `-p` gives an explicit bijection onto `squareSeed k b`, using canonical lexicographic-minimum shifting and grid-connectivity characterization of `grow`. This proves both the `mean (k + 3) b` identity and the `frequency (k + 3) t b * t` identity.
3. For the support characterization `0 < frequency k t b ↔ t < k + 1 ∧ 4 * (k + 1) ≤ (k + 2 - t)^2`, the forward direction bounds `|(T ∪ (T + (1,0)) ∪ (T + (0,1)) ∪ (T + (1,1))) \ T|` from below by `|X| + |Y| + 1` where `X, Y` are projections of `T = anchors square A`, and the reverse direction constructs an explicit hole-free canonical Ferrers diagram for every admissible `(k, t)`.
-/

namespace OMA.P_mo_244593

open Finset
open OMA.S_mo_244593 hiding main

/-! ### Part A: Basic shift, neighbor, anchor, and canonical lemmas -/

lemma mem_steps (d : Cell) :
    d ∈ steps ↔ d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) := by
  simp [steps]

lemma steps_neg (d : Cell) : -d ∈ steps ↔ d ∈ steps := by
  simp only [mem_steps]
  rcases d with ⟨x, y⟩
  simp only [Prod.neg_mk, Prod.mk.injEq]
  omega

lemma mem_neighbors (p q : Cell) : q ∈ neighbors p ↔ q - p ∈ steps := by
  simp only [neighbors, mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa [add_sub_cancel_right] using hd
  · intro h
    refine ⟨q - p, h, ?_⟩
    exact sub_add_cancel q p

lemma neighbors_symm (p q : Cell) : q ∈ neighbors p ↔ p ∈ neighbors q := by
  rw [mem_neighbors, mem_neighbors, ← steps_neg (q - p), neg_sub]

lemma mem_shift (d : Cell) (A : Shape) (q : Cell) : q ∈ shift d A ↔ q - d ∈ A := by
  simp only [shift, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [add_sub_cancel_right] using hp
  · intro h
    refine ⟨q - d, h, ?_⟩
    exact sub_add_cancel q d

@[simp]
lemma shift_zero (A : Shape) : shift 0 A = A := by
  ext q
  simp [mem_shift]

lemma shift_shift (d₁ d₂ : Cell) (A : Shape) : shift d₁ (shift d₂ A) = shift (d₁ + d₂) A := by
  ext q
  simp only [mem_shift]
  have : q - d₁ - d₂ = q - (d₁ + d₂) := by ext <;> simp <;> ring
  rw [this]

lemma shift_card (d : Cell) (A : Shape) : (shift d A).card = A.card := by
  unfold shift
  exact card_image_of_injective A (add_left_injective d)

lemma shift_subset_shift (d : Cell) (A B : Shape) : shift d A ⊆ shift d B ↔ A ⊆ B := by
  constructor
  · intro h p hp
    have : p + d ∈ shift d B := h (by simp [mem_shift, hp])
    simpa [mem_shift] using this
  · intro h q hq
    rw [mem_shift] at hq ⊢
    exact h hq

lemma shift_insert (d q : Cell) (A : Shape) :
    shift d (insert q A) = insert (q + d) (shift d A) := by
  ext x
  simp only [mem_shift, mem_insert]
  constructor
  · rintro (h | h)
    · left; rw [← h, sub_add_cancel]
    · right; exact h
  · rintro (rfl | h)
    · left; simp
    · right; exact h

lemma shift_union (d : Cell) (A B : Shape) :
    shift d (A ∪ B) = shift d A ∪ shift d B := by
  ext x
  simp [mem_shift]

lemma disjoint_shift (d : Cell) (A B : Shape) :
    Disjoint (shift d A) (shift d B) ↔ Disjoint A B := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h p hpA hpB
    apply h (a := p + d)
    · rw [mem_shift]; simpa [add_sub_cancel_right] using hpA
    · rw [mem_shift]; simpa [add_sub_cancel_right] using hpB
  · intro h p hpA hpB
    rw [mem_shift] at hpA hpB
    exact h hpA hpB

lemma neighbors_add (p d : Cell) : neighbors (p + d) = shift d (neighbors p) := by
  ext q
  simp only [mem_neighbors, mem_shift]
  have : q - (p + d) = q - d - p := by ext <;> simp <;> ring
  rw [this]

lemma mem_anchors (P A : Shape) (p : Cell) :
    p ∈ anchors P A ↔ p ∈ A ∧ shift p P ⊆ A := by
  simp [anchors]

lemma anchors_shift (P : Shape) (d : Cell) (A : Shape) :
    anchors P (shift d A) = shift d (anchors P A) := by
  ext q
  simp only [mem_anchors, mem_shift]
  constructor
  · rintro ⟨hqA, hsub⟩
    refine ⟨hqA, ?_⟩
    intro x hx
    rw [mem_shift] at hx
    have hx' : x + d ∈ shift d A := by
      apply hsub
      rw [mem_shift]
      have h1 : x + d - q = x - (q - d) := by ext <;> simp <;> ring
      rw [h1]
      exact hx
    rw [mem_shift, add_sub_cancel_right] at hx'
    exact hx'
  · rintro ⟨hqA, hsub⟩
    refine ⟨hqA, ?_⟩
    intro x hx
    rw [mem_shift] at hx ⊢
    apply hsub
    rw [mem_shift]
    have h1 : x - d - (q - d) = x - q := by ext <;> simp
    rw [h1]
    exact hx

lemma anchors_shift_card (P : Shape) (d : Cell) (A : Shape) :
    (anchors P (shift d A)).card = (anchors P A).card := by
  rw [anchors_shift, shift_card]

lemma toLex_le_sub_iff (p q : Cell) :
    (0 : ℤ ×ₗ ℤ) ≤ toLex (q - p) ↔ toLex p ≤ toLex q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  change toLex (0, 0) ≤ toLex (x₂ - x₁, y₂ - y₁) ↔ toLex (x₁, y₁) ≤ toLex (x₂, y₂)
  simp only [Prod.Lex.le_iff, ofLex_toLex]
  omega

lemma canonical_shift_lexMin (A : Shape) (hA : A.Nonempty) :
    ∃ m ∈ A, Canonical (shift (-m) A) := by
  obtain ⟨m, hmA, hmMin⟩ := Finset.exists_min_image A toLex hA
  refine ⟨m, hmA, ?_, ?_⟩
  · rw [mem_shift]
    simpa using hmA
  · intro p hp
    rw [mem_shift, sub_neg_eq_add] at hp
    have hle : toLex m ≤ toLex (p + m) := hmMin (p + m) hp
    simpa [toLex_le_sub_iff] using hle

lemma canonical_shift_inj (A B : Shape) (p q : Cell)
    (hA : Canonical A) (hB : Canonical B)
    (heq : shift (-p) A = shift (-q) B) :
    A = B ∧ p = q := by
  have hpMem : -p ∈ shift (-p) A := by
    rw [mem_shift]
    simpa using hA.1
  have hqMem : -q ∈ shift (-q) B := by
    rw [mem_shift]
    simpa using hB.1
  have h1 : toLex (-p) ≤ toLex (-q) := by
    have hmem : -q ∈ shift (-p) A := by rw [heq]; exact hqMem
    rw [mem_shift, sub_neg_eq_add] at hmem
    have hle := hA.2 (-q + p) hmem
    rw [← toLex_le_sub_iff]
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hle
  have h2 : toLex (-q) ≤ toLex (-p) := by
    have hmem : -p ∈ shift (-q) B := by rw [← heq]; exact hpMem
    rw [mem_shift, sub_neg_eq_add] at hmem
    have hle := hB.2 (-p + q) hmem
    rw [← toLex_le_sub_iff]
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hle
  have hlex : toLex (-p) = toLex (-q) := le_antisymm h1 h2
  have hpq : -p = -q := toLex.injective hlex
  have hpq' : p = q := neg_inj.mp hpq
  refine ⟨?_, hpq'⟩
  rw [hpq'] at heq
  have := congrArg (shift q) heq
  simpa [shift_shift] using this

/-! ### Part B: Connectivity and grow characterization -/

def adj (A : Shape) (x y : Cell) : Prop := x ∈ A ∧ y ∈ A ∧ y ∈ neighbors x

def GridConnected (A : Shape) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (adj A) u v

lemma adj_symm {A : Shape} {x y : Cell} (h : adj A x y) : adj A y x :=
  ⟨h.2.1, h.1, (neighbors_symm x y).mp h.2.2⟩

lemma adj_mono {A B : Shape} (hAB : A ⊆ B) {x y : Cell} (h : adj A x y) : adj B x y :=
  ⟨hAB h.1, hAB h.2.1, h.2.2⟩

lemma gridConnected_singleton (p : Cell) : GridConnected {p} := by
  intro u hu v hv
  simp only [mem_singleton] at hu hv
  subst hu hv
  exact Relation.ReflTransGen.refl

lemma adj_reflTransGen_mono {A B : Shape} (hAB : A ⊆ B) {u v : Cell}
    (h : Relation.ReflTransGen (adj A) u v) : Relation.ReflTransGen (adj B) u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (adj_mono hAB hbc)

lemma adj_reflTransGen_symm {A : Shape} {u v : Cell}
    (h : Relation.ReflTransGen (adj A) u v) : Relation.ReflTransGen (adj A) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (adj_symm hbc)).trans ih

lemma gridConnected_insert (S : Shape) (s₀ q : Cell)
    (hS : GridConnected S) (hs₀ : s₀ ∈ S) (hq : q ∈ neighbors s₀) :
    GridConnected (insert q S) := by
  have hsub : S ⊆ insert q S := subset_insert q S
  have h1 : ∀ x ∈ insert q S, Relation.ReflTransGen (adj (insert q S)) x s₀ := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxS
    · exact Relation.ReflTransGen.single ⟨mem_insert_self _ _, hsub hs₀, (neighbors_symm s₀ x).mp hq⟩
    · exact adj_reflTransGen_mono hsub (hS x hxS s₀ hs₀)
  have h2 : ∀ y ∈ insert q S, Relation.ReflTransGen (adj (insert q S)) s₀ y := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hyS
    · exact Relation.ReflTransGen.single ⟨hsub hs₀, mem_insert_self _ _, hq⟩
    · exact adj_reflTransGen_mono hsub (hS s₀ hs₀ y hyS)
  intro u hu v hv
  exact (h1 u hu).trans (h2 v hv)

lemma gridConnected_shift (d : Cell) (A : Shape) (hA : GridConnected A) :
    GridConnected (shift d A) := by
  intro u hu v hv
  rw [mem_shift] at hu hv
  have hpath := hA (u - d) hu (v - d) hv
  have hmap : Relation.ReflTransGen (adj (shift d A)) (u - d + d) (v - d + d) := by
    refine hpath.lift (fun p => p + d) ?_
    intro x y ⟨hx, hy, hxy⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_shift]; simpa using hx
    · rw [mem_shift]; simpa using hy
    · rw [neighbors_add, mem_shift]; simpa using hxy
  simpa [sub_add_cancel] using hmap

lemma grow_mem_prop (k : ℕ) :
    ∀ S A : Shape, GridConnected S → A ∈ grow k S →
      S ⊆ A ∧ GridConnected A ∧ A.card = S.card + k := by
  induction k with
  | zero =>
    intro S A hS hA
    simp only [grow, mem_singleton] at hA
    subst hA
    exact ⟨Subset.rfl, hS, rfl⟩
  | succ k ih =>
    intro S A hS hA
    simp only [grow, mem_biUnion] at hA
    rcases hA with ⟨q, hqF, hA⟩
    have hqN : q ∉ S := (mem_sdiff.mp hqF).2
    have hqNb : ∃ s₀ ∈ S, q ∈ neighbors s₀ := by
      have := (mem_sdiff.mp hqF).1
      rwa [mem_biUnion] at this
    rcases hqNb with ⟨s₀, hs₀, hqs₀⟩
    have hS' : GridConnected (insert q S) := gridConnected_insert S s₀ q hS hs₀ hqs₀
    obtain ⟨hsub, hconn, hcard⟩ := ih (insert q S) A hS' hA
    refine ⟨(subset_insert q S).trans hsub, hconn, ?_⟩
    rw [hcard, card_insert_of_notMem hqN]
    omega

lemma exists_boundary_of_reflTransGen {α : Type*} {r : α → α → Prop} {P : α → Prop}
    {s a : α} (h : Relation.ReflTransGen r s a) (hs : P s) (ha : ¬ P a) :
    ∃ x y, P x ∧ ¬ P y ∧ r x y := by
  induction h with
  | refl => exact absurd hs ha
  | @tail b c _ hbc ih =>
    by_cases hb : P b
    · exact ⟨b, c, hb, ha, hbc⟩
    · exact ih hb

lemma mem_grow_of_gridConnected (k : ℕ) :
    ∀ S A : Shape, S.Nonempty → S ⊆ A → GridConnected A → A.card = S.card + k →
      A ∈ grow k S := by
  induction k with
  | zero =>
    intro S A _ hsub _ hcard
    have heq : S = A := eq_of_subset_of_card_le hsub (by omega)
    subst heq
    simp [grow]
  | succ k ih =>
    intro S A hSne hsub hconn hcard
    have hlt : S.card < A.card := by omega
    obtain ⟨a, haA, haS⟩ : ∃ a ∈ A, a ∉ S := by
      by_contra h
      push Not at h
      exact absurd (card_le_card h) (by omega)
    obtain ⟨s, hsS⟩ := hSne
    have hpath : Relation.ReflTransGen (adj A) s a := hconn s (hsub hsS) a haA
    obtain ⟨x, y, hxS, hyS, _, hyA, hyx⟩ :=
      exists_boundary_of_reflTransGen hpath hsS haS
    have hyF : y ∈ S_mo_244593.frontier S := by
      unfold S_mo_244593.frontier
      rw [mem_sdiff, mem_biUnion]
      exact ⟨⟨x, hxS, hyx⟩, hyS⟩
    have hsub' : insert y S ⊆ A := insert_subset_iff.mpr ⟨hyA, hsub⟩
    have hcard' : A.card = (insert y S).card + k := by
      rw [card_insert_of_notMem hyS]
      omega
    have hgrow : A ∈ grow k (insert y S) :=
      ih (insert y S) A ⟨y, mem_insert_self y S⟩ hsub' hconn hcard'
    rw [grow, mem_biUnion]
    exact ⟨y, hyF, hgrow⟩

lemma gridConnected_square : GridConnected square := by
  have h00 : (0, 0) ∈ square := by decide
  have h10 : (1, 0) ∈ square := by decide
  have h01 : (0, 1) ∈ square := by decide
  have h11 : (1, 1) ∈ square := by decide
  have ha01 : adj square (0, 0) (1, 0) := by
    refine ⟨h00, h10, ?_⟩
    rw [mem_neighbors]; simp [mem_steps]
  have ha02 : adj square (0, 0) (0, 1) := by
    refine ⟨h00, h01, ?_⟩
    rw [mem_neighbors]; simp [mem_steps]
  have ha11 : adj square (1, 0) (1, 1) := by
    refine ⟨h10, h11, ?_⟩
    rw [mem_neighbors]
    have : ((1, 1) : Cell) - (1, 0) = (0, 1) := by ext <;> simp
    rw [this]; simp [mem_steps]
  have hfrom0 : ∀ p ∈ square, Relation.ReflTransGen (adj square) (0, 0) p := by
    intro p hp
    simp only [square, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Relation.ReflTransGen.single ha01).tail ha11
    · exact Relation.ReflTransGen.single ha01
    · exact Relation.ReflTransGen.single ha02
    · exact Relation.ReflTransGen.refl
  have hto0 : ∀ p ∈ square, Relation.ReflTransGen (adj square) p (0, 0) :=
    fun p hp => adj_reflTransGen_symm (hfrom0 p hp)
  intro u hu v hv
  exact (hto0 u hu).trans (hfrom0 v hv)

lemma square_card : square.card = 4 := by decide

lemma zero_mem_square : (0 : Cell) ∈ square := by decide

/-! ### Part C: holeFree characterization and translation invariance -/

lemma mem_axisRange (r : ℕ) (x : ℤ) :
    x ∈ axisRange r ↔ -(r : ℤ) ≤ x ∧ x ≤ (r : ℤ) := by
  simp only [axisRange, mem_image, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(x + (r : ℤ)).toNat, ?_, ?_⟩ <;> omega

lemma subset_box (A : Shape) : A ⊆ S_mo_244593.box A := by
  intro p hp
  have hrad : p.1.natAbs + p.2.natAbs ≤ radius A :=
    le_sup (f := fun q : Cell => q.1.natAbs + q.2.natAbs) hp
  unfold S_mo_244593.box
  rw [mem_product, mem_axisRange, mem_axisRange]
  constructor <;> omega

lemma peel_subset (A T : Shape) : peel A T ⊆ T :=
  filter_subset _ _

lemma peel_mono (A : Shape) {T₁ T₂ : Shape} (h : T₁ ⊆ T₂) : peel A T₁ ⊆ peel A T₂ := by
  intro p hp
  simp only [peel, mem_filter] at hp ⊢
  refine ⟨h hp.1, fun q hq => ?_⟩
  rcases mem_union.mp (hp.2 hq) with hq1 | hq2
  · exact mem_union_left A (h hq1)
  · exact mem_union_right T₂ hq2

lemma interior_subset (A T : Shape) : S_mo_244593.interior A T ⊆ T := by
  suffices ∀ n T, T.card = n → S_mo_244593.interior A T ⊆ T from this T.card T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard
    unfold S_mo_244593.interior
    split_ifs with h
    · exact Subset.rfl
    · have hlt : (peel A T).card < n := by
        rw [← hcard]
        exact card_lt_card ((peel_subset A T).ssubset_of_ne h)
      exact (ih (peel A T).card hlt (peel A T) rfl).trans (peel_subset A T)

lemma peel_interior (A T : Shape) : peel A (S_mo_244593.interior A T) = S_mo_244593.interior A T := by
  suffices ∀ n T, T.card = n → peel A (S_mo_244593.interior A T) = S_mo_244593.interior A T from
    this T.card T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard
    unfold S_mo_244593.interior
    split_ifs with h
    · exact h
    · have hlt : (peel A T).card < n := by
        rw [← hcard]
        exact card_lt_card ((peel_subset A T).ssubset_of_ne h)
      exact ih (peel A T).card hlt (peel A T) rfl

lemma subset_interior (A H T : Shape) (hHT : H ⊆ T) (hH : H ⊆ peel A H) :
    H ⊆ S_mo_244593.interior A T := by
  suffices ∀ n T, T.card = n → H ⊆ T → H ⊆ S_mo_244593.interior A T from this T.card T rfl hHT
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard hHT'
    unfold S_mo_244593.interior
    split_ifs with h
    · exact hHT'
    · have hlt : (peel A T).card < n := by
        rw [← hcard]
        exact card_lt_card ((peel_subset A T).ssubset_of_ne h)
      exact ih (peel A T).card hlt (peel A T) rfl (hH.trans (peel_mono A hHT'))

lemma closed_subset_box (A H : Shape) (hH : ∀ p ∈ H, neighbors p ⊆ H ∪ A) :
    H ⊆ S_mo_244593.box A := by
  intro p hp
  have hp1_le : p.1 ≤ (radius A : ℤ) := by
    obtain ⟨q, hqH, hqmax⟩ := Finset.exists_max_image H Prod.fst ⟨p, hp⟩
    have hnb : q + (1, 0) ∈ neighbors q := by
      rw [mem_neighbors]
      have : q + (1, 0) - q = (1, 0) := by ext <;> simp
      rw [this]; simp [mem_steps]
    have hmem := hH q hqH hnb
    rw [mem_union] at hmem
    have hnotH : q + (1, 0) ∉ H := by
      intro hmemH
      have := hqmax (q + (1, 0)) hmemH
      simp at this
    have hA : q + (1, 0) ∈ A := hmem.resolve_left hnotH
    have hbox := subset_box A hA
    unfold S_mo_244593.box at hbox
    rw [mem_product, mem_axisRange] at hbox
    have hqp : p.1 ≤ q.1 := hqmax p hp
    simp at hbox
    omega
  have hp1_ge : -(radius A : ℤ) ≤ p.1 := by
    obtain ⟨q, hqH, hqmin⟩ := Finset.exists_min_image H Prod.fst ⟨p, hp⟩
    have hnb : q + (-1, 0) ∈ neighbors q := by
      rw [mem_neighbors]
      have : q + (-1, 0) - q = (-1, 0) := by ext <;> simp
      rw [this]; simp [mem_steps]
    have hmem := hH q hqH hnb
    rw [mem_union] at hmem
    have hnotH : q + (-1, 0) ∉ H := by
      intro hmemH
      have := hqmin (q + (-1, 0)) hmemH
      simp at this
    have hA : q + (-1, 0) ∈ A := hmem.resolve_left hnotH
    have hbox := subset_box A hA
    unfold S_mo_244593.box at hbox
    rw [mem_product, mem_axisRange] at hbox
    have hqp : q.1 ≤ p.1 := hqmin p hp
    simp at hbox
    omega
  have hp2_le : p.2 ≤ (radius A : ℤ) := by
    obtain ⟨q, hqH, hqmax⟩ := Finset.exists_max_image H Prod.snd ⟨p, hp⟩
    have hnb : q + (0, 1) ∈ neighbors q := by
      rw [mem_neighbors]
      have : q + (0, 1) - q = (0, 1) := by ext <;> simp
      rw [this]; simp [mem_steps]
    have hmem := hH q hqH hnb
    rw [mem_union] at hmem
    have hnotH : q + (0, 1) ∉ H := by
      intro hmemH
      have := hqmax (q + (0, 1)) hmemH
      simp at this
    have hA : q + (0, 1) ∈ A := hmem.resolve_left hnotH
    have hbox := subset_box A hA
    unfold S_mo_244593.box at hbox
    rw [mem_product, mem_axisRange, mem_axisRange] at hbox
    have hqp : p.2 ≤ q.2 := hqmax p hp
    simp at hbox
    omega
  have hp2_ge : -(radius A : ℤ) ≤ p.2 := by
    obtain ⟨q, hqH, hqmin⟩ := Finset.exists_min_image H Prod.snd ⟨p, hp⟩
    have hnb : q + (0, -1) ∈ neighbors q := by
      rw [mem_neighbors]
      have : q + (0, -1) - q = (0, -1) := by ext <;> simp
      rw [this]; simp [mem_steps]
    have hmem := hH q hqH hnb
    rw [mem_union] at hmem
    have hnotH : q + (0, -1) ∉ H := by
      intro hmemH
      have := hqmin (q + (0, -1)) hmemH
      simp at this
    have hA : q + (0, -1) ∈ A := hmem.resolve_left hnotH
    have hbox := subset_box A hA
    unfold S_mo_244593.box at hbox
    rw [mem_product, mem_axisRange, mem_axisRange] at hbox
    have hqp : q.2 ≤ p.2 := hqmin p hp
    simp at hbox
    omega
  unfold S_mo_244593.box
  rw [mem_product, mem_axisRange, mem_axisRange]
  exact ⟨⟨hp1_ge, hp1_le⟩, ⟨hp2_ge, hp2_le⟩⟩

lemma holeFree_iff (A : Shape) :
    holeFree A = true ↔
      ¬ ∃ H : Shape, H.Nonempty ∧ Disjoint H A ∧ ∀ p ∈ H, neighbors p ⊆ H ∪ A := by
  rw [holeFree, beq_iff_eq]
  constructor
  · intro hEmpty ⟨H, hHne, hHdisj, hHnb⟩
    have hHbox : H ⊆ S_mo_244593.box A := closed_subset_box A H hHnb
    have hHT : H ⊆ S_mo_244593.box A \ A := subset_sdiff.mpr ⟨hHbox, hHdisj⟩
    have hHpeel : H ⊆ peel A H := fun p hp => by
      simp only [peel, mem_filter]
      exact ⟨hp, hHnb p hp⟩
    have hsub := subset_interior A H (S_mo_244593.box A \ A) hHT hHpeel
    rw [hEmpty] at hsub
    obtain ⟨p, hp⟩ := hHne
    exact notMem_empty p (hsub hp)
  · intro hno
    by_contra hne
    set H := S_mo_244593.interior A (S_mo_244593.box A \ A)
    have hHne : H.Nonempty := nonempty_iff_ne_empty.mpr hne
    have hHsub : H ⊆ S_mo_244593.box A \ A := interior_subset A (S_mo_244593.box A \ A)
    have hHdisj : Disjoint H A := Finset.disjoint_left.mpr (fun p hp => (mem_sdiff.mp (hHsub hp)).2)
    have hHpeel : peel A H = H := peel_interior A (S_mo_244593.box A \ A)
    have hHnb : ∀ p ∈ H, neighbors p ⊆ H ∪ A := by
      intro p hp
      rw [← hHpeel, peel, mem_filter] at hp
      exact hp.2
    exact hno ⟨H, hHne, hHdisj, hHnb⟩

lemma holeFree_shift (d : Cell) (A : Shape) : holeFree (shift d A) = holeFree A := by
  rw [Bool.eq_iff_iff, holeFree_iff, holeFree_iff]
  constructor
  · intro h ⟨H, hHne, hHdisj, hHnb⟩
    apply h
    refine ⟨shift d H, ?_, (disjoint_shift d H A).mpr hHdisj, ?_⟩
    · obtain ⟨p, hp⟩ := hHne
      exact ⟨p + d, by rw [mem_shift]; simpa using hp⟩
    · intro q hq
      rw [mem_shift] at hq
      have hq' := hHnb (q - d) hq
      have : neighbors q = shift d (neighbors (q - d)) := by
        simpa [sub_add_cancel] using neighbors_add (q - d) d
      rw [this, ← shift_union]
      exact (shift_subset_shift d _ _).mpr hq'
  · intro h ⟨H, hHne, hHdisj, hHnb⟩
    apply h
    refine ⟨shift (-d) H, ?_, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hHne
      exact ⟨p - d, by rw [mem_shift, sub_neg_eq_add]; simpa [sub_add_cancel] using hp⟩
    · have h1 : shift (-d) (shift d A) = A := by simp [shift_shift]
      rw [← h1]
      exact (disjoint_shift (-d) H (shift d A)).mpr hHdisj
    · intro q hq
      rw [mem_shift, sub_neg_eq_add] at hq
      have hq' := hHnb (q + d) hq
      have hnb : neighbors q = shift (-d) (neighbors (q + d)) := by
        rw [neighbors_add q d, shift_shift]
        simp
      have h1 : shift (-d) (shift d A) = A := by simp [shift_shift]
      rw [hnb]
      conv_rhs => rw [← h1, ← shift_union]
      exact (shift_subset_shift (-d) _ _).mpr hq'

lemma holeFree_of_downClosed (A : Shape)
    (hnonneg : ∀ p ∈ A, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hdown : ∀ x y : ℤ, 0 ≤ x → (x + 1, y) ∈ A → (x, y) ∈ A) :
    holeFree A = true := by
  rw [holeFree_iff]
  rintro ⟨H, hHne, hHdisj, hHnb⟩
  obtain ⟨⟨x₀, y₀⟩, hpH, hpmax⟩ := Finset.exists_max_image H (fun p : Cell => p.1 + p.2) hHne
  have h1 : (x₀ + 1, y₀) ∈ neighbors (x₀, y₀) := by
    rw [mem_neighbors]
    have : (x₀ + 1, y₀) - (x₀, y₀) = (1, 0) := by ext <;> simp
    rw [this]; simp [mem_steps]
  have h2 : (x₀, y₀ + 1) ∈ neighbors (x₀, y₀) := by
    rw [mem_neighbors]
    have : (x₀, y₀ + 1) - (x₀, y₀) = (0, 1) := by ext <;> simp
    rw [this]; simp [mem_steps]
  have h1notH : (x₀ + 1, y₀) ∉ H := by
    intro hmem
    have := hpmax (x₀ + 1, y₀) hmem
    simp at this
  have h2notH : (x₀, y₀ + 1) ∉ H := by
    intro hmem
    have := hpmax (x₀, y₀ + 1) hmem
    simp at this
  have h1A : (x₀ + 1, y₀) ∈ A := (mem_union.mp (hHnb (x₀, y₀) hpH h1)).resolve_left h1notH
  have h2A : (x₀, y₀ + 1) ∈ A := (mem_union.mp (hHnb (x₀, y₀) hpH h2)).resolve_left h2notH
  have hx₀ : 0 ≤ x₀ := (hnonneg (x₀, y₀ + 1) h2A).1
  have h0A : (x₀, y₀) ∈ A := hdown x₀ y₀ hx₀ h1A
  exact Finset.disjoint_left.mp hHdisj hpH h0A

/-! ### Part D: Conjuncts 1, 2, and 3 -/

lemma mean_lt_three (k : ℕ) (b : Bool) (hk : k < 3) : mean k b = 0 := by
  unfold mean
  have hsum : ∑ A ∈ sample k b, ((anchors square A).card : ℚ) = 0 := by
    apply Finset.sum_eq_zero
    intro A hA
    have hfixed : A ∈ fixed k := (mem_filter.mp hA).1
    have hrooted : A ∈ rooted k := (mem_filter.mp hfixed).1
    have hcard : A.card = k + 1 := by
      have := (grow_mem_prop k {0} A (gridConnected_singleton 0) hrooted).2.2
      simp only [card_singleton] at this
      omega
    have hanch : anchors square A = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      have hsub : shift p square ⊆ A := (mem_anchors square A p).mp hp |>.2
      have hle : (shift p square).card ≤ A.card := card_le_card hsub
      rw [shift_card, square_card, hcard] at hle
      omega
    simp [hanch]
  simp [hsum]

lemma frequency_eq_sample_filter (k t : ℕ) (b : Bool) :
    frequency k t b = ((sample k b).filter (fun A => (anchors square A).card = t)).card := by
  unfold frequency sample
  congr 1
  ext A
  simp only [mem_filter]
  tauto

lemma rooted_mem_prop (n : ℕ) (A : Shape) (hA : A ∈ rooted n) :
    GridConnected A ∧ A.card = n + 1 := by
  rw [rooted] at hA
  obtain ⟨_, hconn, hcard⟩ := grow_mem_prop n {0} A (gridConnected_singleton 0) hA
  simp only [card_singleton] at hcard
  exact ⟨hconn, by omega⟩

lemma mem_rooted_of_gridConnected (n : ℕ) (A : Shape) (h0 : (0 : Cell) ∈ A)
    (hconn : GridConnected A) (hcard : A.card = n + 1) : A ∈ rooted n := by
  rw [rooted]
  exact mem_grow_of_gridConnected n {0} A ⟨0, mem_singleton_self 0⟩
    (singleton_subset_iff.mpr h0) hconn (by simpa [card_singleton] using by omega)

lemma sigma_filter_card_eq (k : ℕ) (b : Bool) (pred : Shape → Bool)
    (hpred : ∀ d A, pred (shift d A) = pred A) :
    (((sample (k + 3) b).filter (fun A => pred A = true)).sigma
      (fun A => anchors square A)).card =
    ((squareSeed k b).filter (fun B => pred B = true)).card := by
  refine Finset.card_bij (fun x _ => shift (-x.2) x.1) ?_ ?_ ?_
  · rintro ⟨A, p⟩ hx
    rw [mem_sigma, mem_filter, sample, mem_filter] at hx
    rcases hx with ⟨⟨⟨hAfixed, hAb⟩, hApred⟩, hp⟩
    have hArooted : A ∈ rooted (k + 3) := (mem_filter.mp hAfixed).1
    obtain ⟨hAconn, hAcard⟩ := rooted_mem_prop (k + 3) A hArooted
    have hp_sub : shift p square ⊆ A := (mem_anchors square A p).mp hp |>.2
    have hsq_sub : square ⊆ shift (-p) A := by
      have := (shift_subset_shift (-p) (shift p square) A).mpr hp_sub
      rwa [shift_shift, neg_add_cancel, shift_zero] at this
    have hBconn : GridConnected (shift (-p) A) := gridConnected_shift (-p) A hAconn
    have hBcard : (shift (-p) A).card = square.card + k := by
      rw [shift_card, hAcard, square_card]
      omega
    have hBgrow : shift (-p) A ∈ grow k square :=
      mem_grow_of_gridConnected k square (shift (-p) A) ⟨0, zero_mem_square⟩ hsq_sub hBconn hBcard
    rw [mem_filter, squareSeed, mem_filter]
    refine ⟨⟨hBgrow, ?_⟩, ?_⟩
    · rw [holeFree_shift]; exact hAb
    · rw [hpred]; exact hApred
  · rintro ⟨A₁, p₁⟩ hx₁ ⟨A₂, p₂⟩ hx₂ heq
    rw [mem_sigma, mem_filter, sample, mem_filter] at hx₁ hx₂
    have hcan₁ : Canonical A₁ := (mem_filter.mp hx₁.1.1.1).2
    have hcan₂ : Canonical A₂ := (mem_filter.mp hx₂.1.1.1).2
    obtain ⟨hAeq, hpeq⟩ := canonical_shift_inj A₁ A₂ p₁ p₂ hcan₁ hcan₂ heq
    subst hAeq hpeq
    rfl
  · intro B hB
    rw [mem_filter, squareSeed, mem_filter] at hB
    rcases hB with ⟨⟨hBgrow, hBb⟩, hBpred⟩
    obtain ⟨hsqB, hBconn, hBcard⟩ := grow_mem_prop k square B gridConnected_square hBgrow
    have hBne : B.Nonempty := ⟨0, hsqB zero_mem_square⟩
    obtain ⟨m, hmB, hmCan⟩ := canonical_shift_lexMin B hBne
    set A := shift (-m) B
    set p := -m
    have hAconn : GridConnected A := gridConnected_shift (-m) B hBconn
    have hAcard : A.card = (k + 3) + 1 := by
      change (shift (-m) B).card = (k + 3) + 1
      rw [shift_card, hBcard, square_card]
      omega
    have hArooted : A ∈ rooted (k + 3) :=
      mem_rooted_of_gridConnected (k + 3) A hmCan.1 hAconn hAcard
    have hAfixed : A ∈ fixed (k + 3) := mem_filter.mpr ⟨hArooted, hmCan⟩
    have hAsamp : A ∈ sample (k + 3) b := by
      rw [sample, mem_filter]
      refine ⟨hAfixed, ?_⟩
      change (!b || holeFree (shift (-m) B)) = true
      rw [holeFree_shift]
      exact hBb
    have hpAnch : p ∈ anchors square A := by
      rw [mem_anchors]
      refine ⟨?_, ?_⟩
      · rw [mem_shift]
        simpa [p] using hsqB zero_mem_square
      · exact (shift_subset_shift (-m) square B).mpr hsqB
    refine ⟨⟨A, p⟩, ?_, ?_⟩
    · rw [mem_sigma, mem_filter]
      refine ⟨⟨hAsamp, ?_⟩, hpAnch⟩
      change pred (shift (-m) B) = true
      rw [hpred]
      exact hBpred
    · dsimp only [A, p]
      rw [neg_neg, shift_shift, add_neg_cancel, shift_zero]

lemma mean_succ_three (k : ℕ) (b : Bool) :
    mean (k + 3) b = (squareSeed k b).card / ((sample (k + 3) b).card : ℚ) := by
  unfold mean
  have hbij := sigma_filter_card_eq k b (fun _ => true) (fun _ _ => rfl)
  simp only [filter_true] at hbij
  rw [card_sigma] at hbij
  have hq : (∑ A ∈ sample (k + 3) b, ((anchors square A).card : ℚ)) = ((squareSeed k b).card : ℚ) := by
    exact_mod_cast hbij
  rw [hq]

lemma frequency_mul_eq (k t : ℕ) (b : Bool) :
    frequency (k + 3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card = t)).card := by
  have hpred : ∀ d A, ((anchors square (shift d A)).card == t) = ((anchors square A).card == t) := by
    intro d A
    rw [anchors_shift_card]
  have hbij := sigma_filter_card_eq k b (fun A => (anchors square A).card == t) hpred
  rw [card_sigma] at hbij
  have hLHS :
      ∑ A ∈ (sample (k + 3) b).filter (fun A => ((anchors square A).card == t) = true),
        (anchors square A).card =
      frequency (k + 3) t b * t := by
    have hsum :
        ∑ A ∈ (sample (k + 3) b).filter (fun A => ((anchors square A).card == t) = true),
          (anchors square A).card =
        ∑ A ∈ (sample (k + 3) b).filter (fun A => ((anchors square A).card == t) = true), t := by
      refine Finset.sum_congr rfl ?_
      intro A hA
      have := (mem_filter.mp hA).2
      simpa [beq_iff_eq] using this
    rw [hsum, sum_const, smul_eq_mul, frequency_eq_sample_filter]
    congr 2
    ext A
    simp [beq_iff_eq]
  have hRHS :
      ((squareSeed k b).filter (fun B => ((anchors square B).card == t) = true)).card =
      ((squareSeed k b).filter (fun A => (anchors square A).card = t)).card := by
    congr 1
    ext A
    simp [beq_iff_eq]
  rw [← hLHS, hbij, hRHS]

/-! ### Part E: Conjunct 4 (support characterization) -/

lemma frequency_pos_mp (k t : ℕ) (b : Bool) (hpos : 0 < frequency k t b) :
    t < k + 1 ∧ 4 * (k + 1) ≤ (k + 2 - t) ^ 2 := by
  rw [frequency, card_pos] at hpos
  obtain ⟨A, hA⟩ := hpos
  rw [mem_filter] at hA
  rcases hA with ⟨hAfixed, ht, _⟩
  have hArooted : A ∈ rooted k := (mem_filter.mp hAfixed).1
  have hAcard : A.card = k + 1 := by
    have := (grow_mem_prop k {0} A (gridConnected_singleton 0) hArooted).2.2
    simp only [card_singleton] at this
    omega
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨Nat.succ_pos k, ?_⟩
    simp only [Nat.sub_zero]
    nlinarith
  · set T := anchors square A
    have hTne : T.Nonempty := card_pos.mp (by omega)
    set H := T ∪ shift (1, 0) T
    set U := H ∪ shift (0, 1) H
    have hTH : T ⊆ H := subset_union_left
    have hHU : H ⊆ U := subset_union_left
    have hTU : T ⊆ U := hTH.trans hHU
    have hUA : U ⊆ A := by
      intro q hq
      have hsq : ∀ d ∈ square, shift d T ⊆ A := by
        intro d hd x hx
        rw [mem_shift] at hx
        have hsub : shift (x - d) square ⊆ A := (mem_anchors square A (x - d)).mp hx |>.2
        have hmem : (x - d) + d ∈ shift (x - d) square := by
          rw [mem_shift]
          have : (x - d) + d - (x - d) = d := by ext <;> simp
          rw [this]
          exact hd
        have : x ∈ shift (x - d) square := by simpa [sub_add_cancel] using hmem
        exact hsub this
      have h10 : (1, 0) ∈ square := by decide
      have h01 : (0, 1) ∈ square := by decide
      have h11 : (1, 1) ∈ square := by decide
      dsimp only [U] at hq
      rw [mem_union] at hq
      rcases hq with hqH | hqSH
      · dsimp only [H] at hqH
        rw [mem_union] at hqH
        rcases hqH with hqT | hqST
        · exact (mem_anchors square A q).mp hqT |>.1
        · exact hsq (1, 0) h10 hqST
      · dsimp only [H] at hqSH
        rw [shift_union, mem_union] at hqSH
        rcases hqSH with hq01 | hq11
        · exact hsq (0, 1) h01 hq01
        · rw [shift_shift] at hq11
          have hadd : ((0, 1) : Cell) + (1, 0) = (1, 1) := by ext <;> simp
          change q ∈ shift ((0, 1) + (1, 0)) T at hq11
          rw [hadd] at hq11
          exact hsq (1, 1) h11 hq11
    have hUT_card : (U \ T).card = (H \ T).card + (U \ H).card := by
      have hunion : U \ T = (H \ T) ∪ (U \ H) := by
        ext q
        simp only [mem_union, mem_sdiff]
        constructor
        · intro ⟨hqU, hqT⟩
          by_cases hqH : q ∈ H
          · left; exact ⟨hqH, hqT⟩
          · right; exact ⟨hqU, hqH⟩
        · rintro (⟨hqH, hqT⟩ | ⟨hqU, hqH⟩)
          · exact ⟨hHU hqH, hqT⟩
          · exact ⟨hqU, fun hqT => hqH (hTH hqT)⟩
      have hdisj : Disjoint (H \ T) (U \ H) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        exact (mem_sdiff.mp hq2).2 (mem_sdiff.mp hq1).1
      rw [hunion, card_union_of_disjoint hdisj]
    set X := T.image Prod.fst
    set Y := T.image Prod.snd
    have hY_le : Y.card ≤ (H \ T).card := by
      have hsub : Y ⊆ (H \ T).image Prod.snd := by
        intro y hy
        rw [mem_image] at hy
        obtain ⟨p₀, hp₀T, rfl⟩ := hy
        set S := T.filter (fun p => p.2 = p₀.2)
        have hSne : S.Nonempty := ⟨p₀, mem_filter.mpr ⟨hp₀T, rfl⟩⟩
        obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image S Prod.fst hSne
        rw [mem_filter] at hqS
        have hq1H : q + (1, 0) ∈ H \ T := by
          rw [mem_sdiff]
          refine ⟨mem_union_right T ?_, ?_⟩
          · rw [mem_shift]; simpa using hqS.1
          · intro hmem
            have hmemS : q + (1, 0) ∈ S := mem_filter.mpr ⟨hmem, by simp [hqS.2]⟩
            have := hqmax (q + (1, 0)) hmemS
            simp at this
        rw [mem_image]
        exact ⟨q + (1, 0), hq1H, by simp [hqS.2]⟩
      exact (card_le_card hsub).trans card_image_le
    have hXH_le : (H.image Prod.fst).card ≤ (U \ H).card := by
      have hsub : H.image Prod.fst ⊆ (U \ H).image Prod.fst := by
        intro x hx
        rw [mem_image] at hx
        obtain ⟨p₀, hp₀H, rfl⟩ := hx
        set S := H.filter (fun p => p.1 = p₀.1)
        have hSne : S.Nonempty := ⟨p₀, mem_filter.mpr ⟨hp₀H, rfl⟩⟩
        obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image S Prod.snd hSne
        rw [mem_filter] at hqS
        have hq1U : q + (0, 1) ∈ U \ H := by
          rw [mem_sdiff]
          refine ⟨mem_union_right H ?_, ?_⟩
          · rw [mem_shift]; simpa using hqS.1
          · intro hmem
            have hmemS : q + (0, 1) ∈ S := mem_filter.mpr ⟨hmem, by simp [hqS.2]⟩
            have := hqmax (q + (0, 1)) hmemS
            simp at this
        rw [mem_image]
        exact ⟨q + (0, 1), hq1U, by simp [hqS.2]⟩
      exact (card_le_card hsub).trans card_image_le
    have hX_lt : X.card + 1 ≤ (H.image Prod.fst).card := by
      have hXne : X.Nonempty := hTne.image Prod.fst
      obtain ⟨x₀, hx₀X, hx₀max⟩ := Finset.exists_max_image X id hXne
      have hx₀' : x₀ ∈ X := hx₀X
      rw [mem_image] at hx₀'
      obtain ⟨p, hpT, hp1⟩ := hx₀'
      have hx1 : x₀ + 1 ∈ H.image Prod.fst := by
        rw [mem_image]
        refine ⟨p + (1, 0), mem_union_right T ?_, by simp [hp1]⟩
        rw [mem_shift]; simpa using hpT
      have hx1notX : x₀ + 1 ∉ X := by
        intro hmem
        have := hx₀max (x₀ + 1) hmem
        simp at this
      have hsub : insert (x₀ + 1) X ⊆ H.image Prod.fst :=
        insert_subset_iff.mpr ⟨hx1, image_subset_image hTH⟩
      have hcard := card_le_card hsub
      rwa [card_insert_of_notMem hx1notX] at hcard
    have hT_le_prod : t ≤ X.card * Y.card := by
      have hsub : T ⊆ X ×ˢ Y := by
        intro p hp
        exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩
      have hle := card_le_card hsub
      rw [card_product, ht] at hle
      exact hle
    have hU_card : U.card = t + (U \ T).card := by
      rw [← ht, ← card_sdiff_add_card_eq_card hTU, add_comm]
    have hU_le_A : U.card ≤ k + 1 := by
      rw [← hAcard]
      exact card_le_card hUA
    have hXpos : 1 ≤ X.card := Finset.card_pos.mpr (hTne.image Prod.fst)
    have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr (hTne.image Prod.snd)
    have hd_lb : X.card + Y.card + 1 ≤ (U \ T).card := by omega
    have h_lt : t < k + 1 := by omega
    refine ⟨h_lt, ?_⟩
    set d := (U \ T).card
    have h1 : 4 * t ≤ (d - 1) ^ 2 := by
      have h1z : (4 : ℤ) * (t : ℤ) ≤ ((d : ℤ) - 1) ^ 2 := by
        have hT_z : (t : ℤ) ≤ (X.card : ℤ) * (Y.card : ℤ) := by exact_mod_cast hT_le_prod
        have hd_z : (X.card : ℤ) + (Y.card : ℤ) ≤ (d : ℤ) - 1 := by omega
        nlinarith [sq_nonneg ((X.card : ℤ) - (Y.card : ℤ))]
      zify [show 1 ≤ d by omega]
      exact h1z
    have h_ineq : (4 : ℤ) * (k + 1 : ℤ) ≤ ((k + 2 - t : ℕ) : ℤ) ^ 2 := by
      have h1z : (4 : ℤ) * (t : ℤ) ≤ ((d : ℤ) - 1) ^ 2 := by
        zify [show 1 ≤ d by omega] at h1
        exact h1
      have h_le_z : (t : ℤ) + (d : ℤ) ≤ (k : ℤ) + 1 := by omega
      have hd1_z : (1 : ℤ) ≤ (d : ℤ) := by omega
      zify [show t ≤ k + 2 by omega]
      nlinarith only [h1z, h_le_z, hd1_z, sq_nonneg ((k : ℤ) + 1 - (t : ℤ) - (d : ℤ))]
    exact_mod_cast h_ineq

def ferrers (W : ℕ) (h : ℕ → ℕ) : Shape :=
  (Finset.range W).biUnion (fun x => (Finset.range (h x)).image (fun y : ℕ => ((x : ℤ), (y : ℤ))))

lemma mem_ferrers_nat (W : ℕ) (h : ℕ → ℕ) (x y : ℕ) :
    ((x : ℤ), (y : ℤ)) ∈ ferrers W h ↔ x < W ∧ y < h x := by
  simp only [ferrers, mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨x', hx', y', hy', heq⟩
    simp only [Prod.mk.injEq, Nat.cast_inj] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hx', hy'⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl⟩

lemma mem_ferrers_iff (W : ℕ) (h : ℕ → ℕ) (p : Cell) :
    p ∈ ferrers W h ↔ ∃ x y : ℕ, x < W ∧ y < h x ∧ p = ((x : ℤ), (y : ℤ)) := by
  simp only [ferrers, mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, hx, hy, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

lemma ferrers_card (W : ℕ) (h : ℕ → ℕ) :
    (ferrers W h).card = ∑ x ∈ Finset.range W, h x := by
  unfold ferrers
  rw [card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro x _
    rw [card_image_of_injective]
    · exact card_range (h x)
    · intro y₁ y₂ heq
      simp only [Prod.mk.injEq, Nat.cast_inj] at heq
      exact heq.2
  · intro x₁ _ x₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_image, mem_range] at hp1 hp2
    rcases hp1 with ⟨y₁, _, rfl⟩
    rcases hp2 with ⟨y₂, _, heq⟩
    simp only [Prod.mk.injEq, Nat.cast_inj] at heq
    exact hne heq.1.symm

lemma ferrers_gridConnected (W : ℕ) (h : ℕ → ℕ)
    (hpos : ∀ x < W, 1 ≤ h x) :
    GridConnected (ferrers W h) := by
  set A := ferrers W h
  have hrow : ∀ x < W, Relation.ReflTransGen (adj A) (0, 0) ((x : ℤ), (0 : ℤ)) := by
    intro x
    induction x with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ x ih =>
      intro hx
      have hx' : x < W := Nat.lt_of_succ_lt hx
      have h1 : ((x : ℤ), (0 : ℤ)) ∈ A := (mem_ferrers_nat W h x 0).mpr ⟨hx', hpos x hx'⟩
      have h2 : (((x + 1 : ℕ) : ℤ), (0 : ℤ)) ∈ A :=
        (mem_ferrers_nat W h (x + 1) 0).mpr ⟨hx, hpos (x + 1) hx⟩
      have hnb : (((x + 1 : ℕ) : ℤ), (0 : ℤ)) ∈ neighbors ((x : ℤ), (0 : ℤ)) := by
        rw [mem_neighbors]
        have : (((x + 1 : ℕ) : ℤ), (0 : ℤ)) - ((x : ℤ), (0 : ℤ)) = (1, 0) := by
          ext <;> simp
        rw [this]; simp [mem_steps]
      exact (ih hx').tail ⟨h1, h2, hnb⟩
  have hcol : ∀ x < W, ∀ y < h x,
      Relation.ReflTransGen (adj A) ((x : ℤ), (0 : ℤ)) ((x : ℤ), (y : ℤ)) := by
    intro x hx y
    induction y with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ y ih =>
      intro hy
      have hy' : y < h x := Nat.lt_of_succ_lt hy
      have h1 : ((x : ℤ), (y : ℤ)) ∈ A := (mem_ferrers_nat W h x y).mpr ⟨hx, hy'⟩
      have h2 : ((x : ℤ), ((y + 1 : ℕ) : ℤ)) ∈ A :=
        (mem_ferrers_nat W h x (y + 1)).mpr ⟨hx, hy⟩
      have hnb : ((x : ℤ), ((y + 1 : ℕ) : ℤ)) ∈ neighbors ((x : ℤ), (y : ℤ)) := by
        rw [mem_neighbors]
        have : ((x : ℤ), ((y + 1 : ℕ) : ℤ)) - ((x : ℤ), (y : ℤ)) = (0, 1) := by
          ext <;> simp
        rw [this]; simp [mem_steps]
      exact (ih hy').tail ⟨h1, h2, hnb⟩
  have hfrom0 : ∀ p ∈ A, Relation.ReflTransGen (adj A) (0, 0) p := by
    intro p hp
    rw [mem_ferrers_iff] at hp
    rcases hp with ⟨x, y, hx, hy, rfl⟩
    exact (hrow x hx).trans (hcol x hx y hy)
  have hto0 : ∀ p ∈ A, Relation.ReflTransGen (adj A) p (0, 0) :=
    fun p hp => adj_reflTransGen_symm (hfrom0 p hp)
  intro u hu v hv
  exact (hto0 u hu).trans (hfrom0 v hv)

lemma ferrers_holeFree (W : ℕ) (h : ℕ → ℕ)
    (hmono : ∀ x y, x ≤ y → y < W → h y ≤ h x) :
    holeFree (ferrers W h) = true := by
  apply holeFree_of_downClosed
  · intro p hp
    rw [mem_ferrers_iff] at hp
    rcases hp with ⟨x, y, _, _, rfl⟩
    exact ⟨Int.natCast_nonneg x, Int.natCast_nonneg y⟩
  · intro x y hx hmem
    rw [mem_ferrers_iff] at hmem
    rcases hmem with ⟨x', y', hx', hy', heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hx1, hy1⟩
    have hx_nat : x.toNat + 1 = x' := by omega
    rw [show x = (x.toNat : ℤ) by omega, hy1, mem_ferrers_nat]
    have hxW : x.toNat < W := by omega
    have hle : h x' ≤ h x.toNat := hmono x.toNat x' (by omega) hx'
    exact ⟨hxW, lt_of_lt_of_le hy' hle⟩

lemma ferrers_anchors_card (W : ℕ) (h : ℕ → ℕ)
    (hmono : ∀ x y, x ≤ y → y < W → h y ≤ h x) :
    (anchors square (ferrers W h)).card = ∑ x ∈ Finset.range (W - 1), (h (x + 1) - 1) := by
  set A := ferrers W h
  set B := (Finset.range (W - 1)).biUnion
    (fun x => (Finset.range (h (x + 1) - 1)).image (fun y : ℕ => ((x : ℤ), (y : ℤ))))
  have heq : anchors square A = B := by
    ext p
    rw [mem_anchors]
    constructor
    · rintro ⟨hpA, hsub⟩
      rw [mem_ferrers_iff] at hpA
      rcases hpA with ⟨x, y, _, _, rfl⟩
      have h11 : ((x : ℤ), (y : ℤ)) + (1, 1) ∈ A := by
        apply hsub
        rw [mem_shift]
        have : ((x : ℤ), (y : ℤ)) + (1, 1) - ((x : ℤ), (y : ℤ)) = (1, 1) := by ext <;> simp
        rw [this]
        decide
      have h11' : (((x + 1 : ℕ) : ℤ), ((y + 1 : ℕ) : ℤ)) ∈ A := by
        have hpt : ((x : ℤ), (y : ℤ)) + (1, 1) = (((x + 1 : ℕ) : ℤ), ((y + 1 : ℕ) : ℤ)) := by
          ext <;> simp
        rwa [← hpt]
      rw [mem_ferrers_nat] at h11'
      rcases h11' with ⟨hx1, hy1⟩
      simp only [B, mem_biUnion, mem_image, mem_range]
      exact ⟨x, by omega, y, by omega, rfl⟩
    · intro hpB
      simp only [B, mem_biUnion, mem_image, mem_range] at hpB
      rcases hpB with ⟨x, hx, y, hy, rfl⟩
      have hxW : x < W := by omega
      have hx1W : x + 1 < W := by omega
      have hy1 : y + 1 < h (x + 1) := by omega
      have hle : h (x + 1) ≤ h x := hmono x (x + 1) (Nat.le_succ x) hx1W
      have h00 : ((x : ℤ), (y : ℤ)) ∈ A :=
        (mem_ferrers_nat W h x y).mpr ⟨hxW, lt_of_lt_of_le (Nat.lt_of_succ_lt hy1) hle⟩
      refine ⟨h00, ?_⟩
      intro q hq
      rw [mem_shift] at hq
      have hqsq : q - ((x : ℤ), (y : ℤ)) ∈ square := hq
      have hq' : q = ((x : ℤ), (y : ℤ)) + (q - ((x : ℤ), (y : ℤ))) :=
        (add_sub_cancel ((x : ℤ), (y : ℤ)) q).symm
      rw [hq']
      simp only [square, mem_insert, mem_singleton] at hqsq
      rcases hqsq with hqsq | hqsq | hqsq | hqsq <;> rw [hqsq]
      · have : ((x : ℤ), (y : ℤ)) + (1, 1) = (((x + 1 : ℕ) : ℤ), ((y + 1 : ℕ) : ℤ)) := by
          ext <;> simp
        rw [this, mem_ferrers_nat]
        exact ⟨hx1W, hy1⟩
      · have : ((x : ℤ), (y : ℤ)) + (1, 0) = (((x + 1 : ℕ) : ℤ), (y : ℤ)) := by
          ext <;> simp
        rw [this, mem_ferrers_nat]
        exact ⟨hx1W, Nat.lt_of_succ_lt hy1⟩
      · have : ((x : ℤ), (y : ℤ)) + (0, 1) = ((x : ℤ), ((y + 1 : ℕ) : ℤ)) := by
          ext <;> simp
        rw [this, mem_ferrers_nat]
        exact ⟨hxW, lt_of_lt_of_le hy1 hle⟩
      · simpa using h00
  rw [heq]
  exact ferrers_card (W - 1) (fun x => h (x + 1) - 1)

lemma ferrers_mem_frequency (k t : ℕ) (b : Bool) (W : ℕ) (h : ℕ → ℕ)
    (hW : 1 ≤ W)
    (hpos : ∀ x < W, 1 ≤ h x)
    (hmono : ∀ x y, x ≤ y → y < W → h y ≤ h x)
    (hsum : ∑ x ∈ Finset.range W, h x = k + 1)
    (hanch : ∑ x ∈ Finset.range (W - 1), (h (x + 1) - 1) = t) :
    0 < frequency k t b := by
  set A := ferrers W h
  have h0A : (0 : Cell) ∈ A := (mem_ferrers_nat W h 0 0).mpr ⟨hW, hpos 0 hW⟩
  have hCan : Canonical A := by
    refine ⟨h0A, ?_⟩
    intro p hp
    rw [mem_ferrers_iff] at hp
    rcases hp with ⟨x, y, _, _, rfl⟩
    change toLex (0, 0) ≤ toLex ((x : ℤ), (y : ℤ))
    simp only [Prod.Lex.le_iff, ofLex_toLex]
    omega
  have hConn : GridConnected A := ferrers_gridConnected W h hpos
  have hcard : A.card = ({0} : Shape).card + k := by
    rw [ferrers_card, hsum, card_singleton]
    omega
  have hrooted : A ∈ rooted k :=
    mem_grow_of_gridConnected k {0} A ⟨0, mem_singleton_self 0⟩
      (singleton_subset_iff.mpr h0A) hConn hcard
  have hfixed : A ∈ fixed k := mem_filter.mpr ⟨hrooted, hCan⟩
  have hhf : holeFree A = true := ferrers_holeFree W h hmono
  have hanch_eq : (anchors square A).card = t := by
    rw [ferrers_anchors_card W h hmono, hanch]
  rw [frequency, card_pos]
  exact ⟨A, mem_filter.mpr ⟨hfixed, hanch_eq, by simp [hhf]⟩⟩

lemma frequency_pos_mpr (k t : ℕ) (b : Bool)
    (ht : t < k + 1) (hineq : 4 * (k + 1) ≤ (k + 2 - t) ^ 2) :
    0 < frequency k t b := by
  set n := k + 1
  set d := n - t
  have hd_pos : 1 ≤ d := by omega
  have htd_eq : t + d = n := by omega
  have h4t : 4 * t ≤ (d - 1) ^ 2 := by
    have h1 : (4 : ℤ) * (t : ℤ) + 4 * (d : ℤ) ≤ ((d : ℤ) + 1) ^ 2 := by
      have hk_eq : (n : ℤ) = (t : ℤ) + (d : ℤ) := by omega
      have hsub_eq : ((k + 2 - t : ℕ) : ℤ) = (d : ℤ) + 1 := by omega
      have hineq_z : (4 : ℤ) * (n : ℤ) ≤ ((k + 2 - t : ℕ) : ℤ) ^ 2 := by exact_mod_cast hineq
      rw [hk_eq, hsub_eq] at hineq_z
      linarith
    have : (4 : ℤ) * (t : ℤ) ≤ ((d : ℤ) - 1) ^ 2 := by linarith
    zify [hd_pos]
    exact this
  by_cases ht0 : t = 0
  · subst ht0
    refine ferrers_mem_frequency k 0 b n (fun _ => 1) (by omega)
      (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_ ?_
    · simp [n]
    · simp
  · set a := Nat.sqrt t
    have ha_pos : 1 ≤ a := by
      rw [Nat.succ_le_iff, Nat.sqrt_pos]
      omega
    have ha_sq : a * a ≤ t := Nat.sqrt_le t
    have hlt_sq : t < (a + 1) * (a + 1) := Nat.lt_succ_sqrt t
    by_cases hcase1 : t = a * a
    · have hd_lb : 2 * a + 1 ≤ d := by
        have h4tz : (4 : ℤ) * (t : ℤ) ≤ ((d : ℤ) - 1) ^ 2 := by
          zify [hd_pos] at h4t; exact h4t
        have ha_z : (t : ℤ) = (a : ℤ) * (a : ℤ) := by exact_mod_cast hcase1
        have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
        have hd0 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
        have hle_z : 2 * (a : ℤ) ≤ (d : ℤ) - 1 := by nlinarith only [h4tz, ha_z, ha0, hd0]
        omega
      have hn_lb : (a + 1) * (a + 1) ≤ n := by
        have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
        omega
      set m := n - (a + 1) * (a + 1)
      set W := (a + 1) + m
      set h : ℕ → ℕ := fun x => if x < a + 1 then a + 1 else 1
      refine ferrers_mem_frequency k t b W h (by omega) ?_ ?_ ?_ ?_
      · intro x _
        dsimp only [h]
        split_ifs <;> omega
      · intro x y hxy _
        dsimp only [h]
        split_ifs <;> omega
      · dsimp only [W, h]
        rw [Finset.sum_range_add _ (a + 1) m]
        have hsum1 : ∑ x ∈ Finset.range (a + 1), (if x < a + 1 then a + 1 else 1) = (a + 1) * (a + 1) := by
          have : ∑ x ∈ Finset.range (a + 1), (if x < a + 1 then a + 1 else 1) =
              ∑ _ ∈ Finset.range (a + 1), (a + 1) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            rw [mem_range] at hx
            rw [if_pos hx]
          rw [this, sum_const, card_range, smul_eq_mul]
        have hsum2 : ∑ x ∈ Finset.range m, (if a + 1 + x < a + 1 then a + 1 else 1) = m := by
          have : ∑ x ∈ Finset.range m, (if a + 1 + x < a + 1 then a + 1 else 1) =
              ∑ _ ∈ Finset.range m, 1 := by
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [if_neg (by omega)]
          rw [this, sum_const, card_range, smul_eq_mul, mul_one]
        rw [hsum1, hsum2]
        omega
      · have hW1 : W - 1 = a + m := by omega
        rw [hW1, Finset.sum_range_add _ a m]
        have hsum1 : ∑ x ∈ Finset.range a, (h (x + 1) - 1) = a * a := by
          have : ∑ x ∈ Finset.range a, (h (x + 1) - 1) = ∑ _ ∈ Finset.range a, a := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            rw [mem_range] at hx
            dsimp only [h]
            rw [if_pos (by omega)]
            omega
          rw [this, sum_const, card_range, smul_eq_mul]
        have hsum2 : ∑ x ∈ Finset.range m, (h (a + x + 1) - 1) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro x _
          dsimp only [h]
          rw [if_neg (by omega)]
          norm_num
        rw [hsum1, hsum2, add_zero, hcase1]
    · by_cases hcase2 : t ≤ a * a + a
      · set r := t - a * a
        have hr_pos : 1 ≤ r := by omega
        have hr_le : r ≤ a := by omega
        have hd_lb : 2 * a + 2 ≤ d := by
          have h4tz : (4 : ℤ) * (t : ℤ) ≤ ((d : ℤ) - 1) ^ 2 := by
            zify [hd_pos] at h4t; exact h4t
          have hlt_z : (a : ℤ) * (a : ℤ) < (t : ℤ) := by
            exact_mod_cast (show a * a < t by omega)
          have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
          have hd0 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
          have hle_z : 2 * (a : ℤ) < (d : ℤ) - 1 := by nlinarith only [h4tz, hlt_z, ha0, hd0]
          omega
        have hn_lb : (a + 1) * (a + 1) + r + 1 ≤ n := by
          have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
          omega
        set m := n - ((a + 1) * (a + 1) + r + 1)
        set W := (a + 1) + (1 + m)
        set h : ℕ → ℕ := fun x => if x < a + 1 then a + 1 else if x = a + 1 then r + 1 else 1
        refine ferrers_mem_frequency k t b W h (by omega) ?_ ?_ ?_ ?_
        · intro x _
          dsimp only [h]
          split_ifs <;> omega
        · intro x y hxy _
          dsimp only [h]
          split_ifs <;> omega
        · dsimp only [W, h]
          rw [Finset.sum_range_add _ (a + 1) (1 + m), Finset.sum_range_add _ 1 m]
          have hsum1 : ∑ x ∈ Finset.range (a + 1),
              (if x < a + 1 then a + 1 else if x = a + 1 then r + 1 else 1) = (a + 1) * (a + 1) := by
            have : ∑ x ∈ Finset.range (a + 1),
                (if x < a + 1 then a + 1 else if x = a + 1 then r + 1 else 1) =
                ∑ _ ∈ Finset.range (a + 1), (a + 1) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [mem_range] at hx
              rw [if_pos hx]
            rw [this, sum_const, card_range, smul_eq_mul]
          have hsum2 : ∑ x ∈ Finset.range 1,
              (if a + 1 + x < a + 1 then a + 1 else if a + 1 + x = a + 1 then r + 1 else 1) = r + 1 := by
            simp
          have hsum3 : ∑ x ∈ Finset.range m,
              (if a + 1 + (1 + x) < a + 1 then a + 1 else
                if a + 1 + (1 + x) = a + 1 then r + 1 else 1) = m := by
            have : ∑ x ∈ Finset.range m,
                (if a + 1 + (1 + x) < a + 1 then a + 1 else
                  if a + 1 + (1 + x) = a + 1 then r + 1 else 1) =
                ∑ _ ∈ Finset.range m, 1 := by
              refine Finset.sum_congr rfl ?_
              intro x _
              rw [if_neg (by omega), if_neg (by omega)]
            rw [this, sum_const, card_range, smul_eq_mul, mul_one]
          rw [hsum1, hsum2, hsum3]
          omega
        · have hW1 : W - 1 = a + (1 + m) := by omega
          rw [hW1, Finset.sum_range_add _ a (1 + m), Finset.sum_range_add _ 1 m]
          have hsum1 : ∑ x ∈ Finset.range a, (h (x + 1) - 1) = a * a := by
            have : ∑ x ∈ Finset.range a, (h (x + 1) - 1) = ∑ _ ∈ Finset.range a, a := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [mem_range] at hx
              dsimp only [h]
              rw [if_pos (by omega)]
              omega
            rw [this, sum_const, card_range, smul_eq_mul]
          have hsum2 : ∑ x ∈ Finset.range 1, (h (a + x + 1) - 1) = r := by
            dsimp only [h]
            simp
          have hsum3 : ∑ x ∈ Finset.range m, (h (a + (1 + x) + 1) - 1) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro x _
            dsimp only [h]
            rw [if_neg (by omega), if_neg (by omega)]
            norm_num
          rw [hsum1, hsum2, hsum3, add_zero]
          omega
      · set r := t - (a * a + a)
        have hr_pos : 1 ≤ r := by omega
        have hr_le : r ≤ a := by
          have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
          omega
        have hd_lb : 2 * a + 3 ≤ d := by
          have h4tz : (4 : ℤ) * (t : ℤ) ≤ ((d : ℤ) - 1) ^ 2 := by
            zify [hd_pos] at h4t; exact h4t
          have hlt_z : (a : ℤ) * (a : ℤ) + (a : ℤ) + 1 ≤ (t : ℤ) := by
            exact_mod_cast (show a * a + a + 1 ≤ t by omega)
          have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
          have hd0 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
          have hle_z : 2 * (a : ℤ) + 1 < (d : ℤ) - 1 := by nlinarith only [h4tz, hlt_z, ha0, hd0]
          omega
        have hn_lb : (a + 2) * (a + 1) + r + 1 ≤ n := by
          have : (a + 2) * (a + 1) = a * a + 3 * a + 2 := by ring
          omega
        set m := n - ((a + 2) * (a + 1) + r + 1)
        set W := (r + 1) + ((a + 1 - r) + m)
        set h : ℕ → ℕ := fun x => if x < r + 1 then a + 2 else if x < a + 2 then a + 1 else 1
        refine ferrers_mem_frequency k t b W h (by omega) ?_ ?_ ?_ ?_
        · intro x _
          dsimp only [h]
          split_ifs <;> omega
        · intro x y hxy _
          dsimp only [h]
          split_ifs <;> omega
        · dsimp only [W, h]
          rw [Finset.sum_range_add _ (r + 1) (a + 1 - r + m),
              Finset.sum_range_add _ (a + 1 - r) m]
          have hsum1 : ∑ x ∈ Finset.range (r + 1),
              (if x < r + 1 then a + 2 else if x < a + 2 then a + 1 else 1) = (r + 1) * (a + 2) := by
            have : ∑ x ∈ Finset.range (r + 1),
                (if x < r + 1 then a + 2 else if x < a + 2 then a + 1 else 1) =
                ∑ _ ∈ Finset.range (r + 1), (a + 2) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [mem_range] at hx
              rw [if_pos hx]
            rw [this, sum_const, card_range, smul_eq_mul]
          have hsum2 : ∑ x ∈ Finset.range (a + 1 - r),
              (if r + 1 + x < r + 1 then a + 2 else if r + 1 + x < a + 2 then a + 1 else 1) =
              (a + 1 - r) * (a + 1) := by
            have : ∑ x ∈ Finset.range (a + 1 - r),
                (if r + 1 + x < r + 1 then a + 2 else if r + 1 + x < a + 2 then a + 1 else 1) =
                ∑ _ ∈ Finset.range (a + 1 - r), (a + 1) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [mem_range] at hx
              rw [if_neg (by omega), if_pos (by omega)]
            rw [this, sum_const, card_range, smul_eq_mul]
          have hsum3 : ∑ x ∈ Finset.range m,
              (if r + 1 + (a + 1 - r + x) < r + 1 then a + 2 else
                if r + 1 + (a + 1 - r + x) < a + 2 then a + 1 else 1) = m := by
            have : ∑ x ∈ Finset.range m,
                (if r + 1 + (a + 1 - r + x) < r + 1 then a + 2 else
                  if r + 1 + (a + 1 - r + x) < a + 2 then a + 1 else 1) =
                ∑ _ ∈ Finset.range m, 1 := by
              refine Finset.sum_congr rfl ?_
              intro x _
              rw [if_neg (by omega), if_neg (by omega)]
            rw [this, sum_const, card_range, smul_eq_mul, mul_one]
          rw [hsum1, hsum2, hsum3]
          dsimp only [m, n]
          zify [show r ≤ a + 1 by omega, show (a + 2) * (a + 1) + r + 1 ≤ k + 1 by omega]
          ring
        · have hW1 : W - 1 = r + ((a + 1 - r) + m) := by omega
          rw [hW1, Finset.sum_range_add _ r (a + 1 - r + m),
              Finset.sum_range_add _ (a + 1 - r) m]
          have hsum1 : ∑ x ∈ Finset.range r, (h (x + 1) - 1) = r * (a + 1) := by
            have : ∑ x ∈ Finset.range r, (h (x + 1) - 1) = ∑ _ ∈ Finset.range r, (a + 1) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [mem_range] at hx
              dsimp only [h]
              rw [if_pos (by omega)]
              omega
            rw [this, sum_const, card_range, smul_eq_mul]
          have hsum2 : ∑ x ∈ Finset.range (a + 1 - r), (h (r + x + 1) - 1) = (a + 1 - r) * a := by
            have : ∑ x ∈ Finset.range (a + 1 - r), (h (r + x + 1) - 1) =
                ∑ _ ∈ Finset.range (a + 1 - r), a := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [mem_range] at hx
              dsimp only [h]
              rw [if_neg (by omega), if_pos (by omega)]
              omega
            rw [this, sum_const, card_range, smul_eq_mul]
          have hsum3 : ∑ x ∈ Finset.range m, (h (r + (a + 1 - r + x) + 1) - 1) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro x _
            dsimp only [h]
            rw [if_neg (by omega), if_neg (by omega)]
            norm_num
          rw [hsum1, hsum2, hsum3, add_zero]
          have ht_eq : r + a * a + a = t := by omega
          zify [show r ≤ a + 1 by omega]
          linarith [show (r : ℤ) + (a : ℤ) * (a : ℤ) + (a : ℤ) = (t : ℤ) by exact_mod_cast ht_eq]

end OMA.P_mo_244593

theorem OMA.solution : type_of% @OMA.S_mo_244593.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_244593.mean_lt_three
  · exact OMA.P_mo_244593.mean_succ_three
  · exact OMA.P_mo_244593.frequency_mul_eq
  · intro k t b
    exact ⟨OMA.P_mo_244593.frequency_pos_mp k t b, fun ⟨h1, h2⟩ =>
      OMA.P_mo_244593.frequency_pos_mpr k t b h1 h2⟩
