import OMAStatements.S_oeis_a005994
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OeisA005994Proof

open Finset OMA.S_oeis_a005994

private instance : DecidableEq Counts := fun a b =>
  decidable_of_iff (a.one = b.one ∧ a.two = b.two ∧ a.three = b.three)
    (by cases a; cases b; simp)

private def pairsLe (M : ℕ) : Finset (ℕ × ℕ) :=
  (range (M + 1) ×ˢ range (M + 1)).filter fun p => p.1 + p.2 ≤ M

private lemma card_pairsLe (M : ℕ) : (pairsLe M).card = (M + 2).choose 2 := by
  have h : pairsLe M = (range (M + 1)).biUnion fun a => (range (M + 1 - a)).image (a, ·) := by
    ext ⟨a, b⟩; simp [pairsLe]; omega
  rw [h, card_biUnion]
  · simp_rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_range]
    clear h
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [ih, show (M + 1 + 2).choose 2 = (M + 2).choose 1 + (M + 2).choose 2 from
        Nat.choose_succ_succ (M + 2) 1, Nat.choose_one_right]; omega
  · intro a _ b _ hab
    refine disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
    simp only [mem_image, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, rfl, _⟩; exact hab rfl

private def mkPair (k : ℕ) (s : Bool) (d : ℕ) (p : ℕ × ℕ) : Counts × Counts :=
  let q := (⟨p.1, p.2 + 2 * d, k - 2 * d - p.1 - p.2⟩, ⟨p.1 + d, p.2, k - 2 * d - p.1 - p.2 + d⟩)
  if s then q.swap else q

private def slice (k : ℕ) (s : Bool) (d : ℕ) : Finset (Counts × Counts) :=
  (pairsLe (k - 2 * d)).image (mkPair k s d)

private lemma card_slice {k d : ℕ} (s : Bool) (hd : 2 * d ≤ k) :
    (slice k s d).card = triangle k d := by
  rw [slice, card_image_of_injective, card_pairsLe, triangle]
  · congr 1; omega
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    cases s <;> simp only [mkPair, Bool.false_eq_true, ↓reduceIte, Prod.swap,
      Prod.mk.injEq, Counts.mk.injEq] at h <;> exact Prod.ext (by omega) (by omega)

private def exactFinset (k : ℕ) : Finset (Counts × Counts) :=
  ((range (k / 2 + 1)).biUnion (slice k false)) ∪
    ((range (k / 2)).biUnion fun d => slice k true (d + 1))

private lemma mem_exactFinset {k : ℕ} {p : Counts × Counts} :
    p ∈ exactFinset k ↔ total p.1 = k ∧ total p.2 = k ∧ weight p.1 = weight p.2 := by
  rcases p with ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩
  simp only [exactFinset, slice, mkPair, pairsLe, mem_union, mem_biUnion, mem_range, mem_image,
    mem_filter, mem_product, Bool.false_eq_true, ↓reduceIte, Prod.swap, Prod.mk.injEq,
    Counts.mk.injEq, total, weight]
  constructor
  · rintro (⟨d, hd, ⟨x, y⟩, hxy, h1, h2⟩ | ⟨d, hd, ⟨x, y⟩, hxy, h1, h2⟩) <;>
      · dsimp only at hxy h1 h2; omega
  · rintro ⟨h1, h2, hw⟩
    by_cases hc : c1 ≤ c2
    · left; refine ⟨c2 - c1, by omega, (a1, b2), ⟨⟨by omega, by omega⟩, by omega⟩, ?_, ?_⟩ <;>
        dsimp only <;> omega
    · right; refine ⟨c1 - c2 - 1, by omega, (a2, b1), ⟨⟨by omega, by omega⟩, by omega⟩, ?_, ?_⟩ <;>
        dsimp only <;> omega

private lemma card_exactFinset (k : ℕ) :
    (exactFinset k).card = triangle k 0 + 2 * ∑ d ∈ range (k / 2), triangle k (d + 1) := by
  have hdisj : Disjoint ((range (k / 2 + 1)).biUnion (slice k false))
      ((range (k / 2)).biUnion fun d => slice k true (d + 1)) := by
    rw [disjoint_left]; intro p h1 h2
    simp only [mem_biUnion, slice, mkPair, mem_image, Bool.false_eq_true, ↓reduceIte,
      Prod.swap] at h1 h2
    rcases h1 with ⟨d1, _, _, _, rfl⟩; rcases h2 with ⟨d2, _, _, _, h2⟩
    simp only [Prod.mk.injEq, Counts.mk.injEq] at h2; omega
  have h1 : ((range (k / 2 + 1)).biUnion (slice k false)).card =
      ∑ d ∈ range (k / 2 + 1), triangle k d := by
    rw [card_biUnion]
    · exact sum_congr rfl fun d hd => card_slice false (by rw [mem_range] at hd; omega)
    · intro d1 _ d2 _ hne; refine disjoint_left.mpr fun p h1 h2 => ?_
      simp only [slice, mkPair, mem_image, Bool.false_eq_true, ↓reduceIte] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h2⟩
      simp only [Prod.mk.injEq, Counts.mk.injEq] at h2; omega
  have h2 : ((range (k / 2)).biUnion fun d => slice k true (d + 1)).card =
      ∑ d ∈ range (k / 2), triangle k (d + 1) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun d hd => card_slice true (by rw [mem_range] at hd; omega)
    · intro d1 _ d2 _ hne; refine disjoint_left.mpr fun p h1 h2 => ?_
      simp only [slice, mkPair, mem_image, ↓reduceIte, Prod.swap] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h2⟩
      simp only [Prod.mk.injEq, Counts.mk.injEq] at h2; omega
  rw [exactFinset, card_union_of_disjoint hdisj, h1, h2, sum_range_succ']; omega

private lemma arrayCount_eq (m : ℕ) :
    arrayCount m = ∑ k ∈ range (m + 1), (exactFinset k).card := by
  let S := (range (m + 1)).biUnion exactFinset
  have hmem : ∀ p, p ∈ S ↔ total p.1 = total p.2 ∧ weight p.1 = weight p.2 ∧ total p.1 ≤ m := by
    intro p; simp only [S, mem_biUnion, mem_range, mem_exactFinset]
    exact ⟨fun ⟨k, hk, h1, h2, hw⟩ => by omega, fun ⟨ht, hw, hl⟩ => ⟨total p.1, by omega, rfl, ht.symm, hw⟩⟩
  have hcard : S.card = ∑ k ∈ range (m + 1), (exactFinset k).card := by
    refine card_biUnion fun k1 _ k2 _ hne => disjoint_left.mpr fun p h1 h2 => ?_
    rw [mem_exactFinset] at h1 h2; omega
  rw [arrayCount, Configuration, Nat.card_congr (Equiv.subtypeEquivRight fun p => (hmem p).symm),
    Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

private lemma alkaneCount_add_two (n : ℕ) :
    alkaneCount (n + 2) = alkaneCount n + (exactFinset (n + 2)).card := by
  rw [card_exactFinset]
  have htri : ∀ d, triangle (n + 2) (d + 1) = triangle n d := fun d => by
    unfold triangle; congr 1; omega
  have hsum : ∑ d ∈ range ((n + 2) / 2), triangle (n + 2) (d + 1) =
      ∑ d ∈ range (n + 1), triangle n d := by
    simp_rw [htri]
    refine sum_subset (range_mono (by omega)) fun d hd hnot => ?_
    rw [mem_range] at hd hnot; unfold triangle; exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hsum, alkaneCount, sum_range_succ', sum_range_succ, alkaneCount]
  have hlast : triangle n (n + 1) = 0 := by
    unfold triangle; exact Nat.choose_eq_zero_of_lt (by omega)
  simp_rw [htri, hlast]
  have hsplit : ∑ d ∈ range (n + 1), (2 * (d + 1) + 1) * triangle n d =
      (∑ d ∈ range (n + 1), (2 * d + 1) * triangle n d) + 2 * ∑ d ∈ range (n + 1), triangle n d := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun d _ => by ring
  rw [hsplit]; omega

end OeisA005994Proof

open Finset OeisA005994Proof OMA.S_oeis_a005994 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005994.main := by
  intro n
  induction n with
  | zero =>
    rw [arrayCount_eq, sum_range_succ, sum_range_one, card_exactFinset, card_exactFinset]
    decide
  | succ n ih =>
    rw [arrayCount_eq, sum_range_succ, ← arrayCount_eq, ← ih, alkaneCount_add_two]
    omega
