import OMAStatements.S_oeis_a188541
import Mathlib

open OMA.S_oeis_a188541

namespace OMA.P_oeis_a188541

open Finset

/-- Block lists of the compositions of `n`. -/
def S (n : ℕ) : Finset (List ℕ) := Finset.univ.image (fun c : Composition n => c.blocks)

lemma mem_S {n : ℕ} {l : List ℕ} : l ∈ S n ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by
  unfold S
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨l, fun hx => h1 _ hx, h2⟩, rfl⟩

lemma card_filter_eq (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun c : Composition n => P c.blocks)).card = ((S n).filter P).card := by
  unfold S
  rw [Finset.filter_image, Finset.card_image_of_injective]
  intro c d h
  exact Composition.ext h

lemma S_zero : S 0 = {[]} := by
  ext l
  simp only [mem_S, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    cases l with
    | nil => rfl
    | cons a t =>
      have := h1 a (by simp)
      simp at h2
      omega
  · rintro rfl
    simp

lemma head_split (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    ((S (n+1)).filter P).card =
      ∑ j ∈ range (n+1), ((S (n - j)).filter (fun t => P ((j+1) :: t))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => l.headI - 1) (t := range (n+1))]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    conv_rhs => rw [← Finset.card_image_of_injective _ (List.cons_injective (a := j+1))]
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_image, mem_S]
    constructor
    · rintro ⟨⟨⟨hpos, hsum⟩, hP⟩, hj'⟩
      cases l with
      | nil => simp at hsum
      | cons a t =>
        simp only [List.headI_cons] at hj'
        have ha : 0 < a := hpos a (by simp)
        have hae : a = j + 1 := by omega
        subst hae
        refine ⟨t, ⟨⟨fun x hx => hpos x (by simp [hx]), ?_⟩, hP⟩, rfl⟩
        simp only [List.sum_cons] at hsum
        omega
    · rintro ⟨t, ⟨⟨hpos, hsum⟩, hP⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, hP⟩, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hpos x hx
      · simp only [List.sum_cons]
        omega
      · simp
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_S] at hl
    obtain ⟨⟨hpos, hsum⟩, -⟩ := hl
    simp only [Finset.coe_range, Set.mem_Iio]
    cases l with
    | nil => simp at hsum
    | cons a t =>
      simp only [List.sum_cons] at hsum
      simp only [List.headI_cons]
      omega

/-- Compositions of `r` with all parts at most `m`. -/
def N (r m : ℕ) : ℕ := ((S r).filter (fun l => ∀ x ∈ l, x ≤ m)).card

lemma N_zero (m : ℕ) : N 0 m = 1 := by
  rw [N, S_zero, filter_singleton]
  simp

lemma N_succ (r m : ℕ) : N (r+1) m = ∑ j ∈ range (r+1), if j < m then N (r - j) m else 0 := by
  unfold N
  rw [head_split]
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · congr 1
    apply filter_congr
    intro t _
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · exact fun h' => h'.2
    · exact fun h' => ⟨by omega, h'⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro t _
    simp only [List.mem_cons, forall_eq_or_imp, not_and]
    intro h'
    omega

lemma a079500_succ (n : ℕ) : a079500 (n+1) = ∑ j ∈ range (n+1), N (n - j) (j+1) := by
  unfold a079500
  rw [card_filter_eq (n+1) (fun l => ∀ x ∈ l.tail, x ≤ l.headI), head_split]
  rfl

lemma a079500_zero : a079500 0 = 1 := by
  unfold a079500
  rw [card_filter_eq 0 (fun l => ∀ x ∈ l.tail, x ≤ l.headI), S_zero, filter_singleton]
  simp

lemma even_zero : evenHeadCount 0 = 1 := by
  unfold evenHeadCount
  rw [card_filter_eq 0 (fun l => Even l.headI ∧ ∀ x ∈ l.tail, 2 * x ≤ l.headI), S_zero,
    filter_singleton]
  simp

lemma even_succ (n : ℕ) : evenHeadCount (n+1) =
    ∑ j ∈ range (n+1), if Even (j+1) then N (n - j) ((j+1)/2) else 0 := by
  unfold evenHeadCount
  rw [card_filter_eq (n+1) (fun l => Even l.headI ∧ ∀ x ∈ l.tail, 2 * x ≤ l.headI), head_split]
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · unfold N
    congr 1
    apply filter_congr
    intro t _
    simp only [List.headI_cons, List.tail_cons]
    constructor
    · intro h' x hx
      have := h'.2 x hx
      omega
    · intro h'
      refine ⟨h, fun x hx => ?_⟩
      have := h' x hx
      omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro t _
    simp only [List.headI_cons, not_and]
    intro h'
    exact absurd h' h


lemma N_two (k m : ℕ) (hm : 1 ≤ m) :
    (N (k+1) m : ℤ) = 2 * N k m - (if m ≤ k then (N (k - m) m : ℤ) else 0)
      - (if k = 0 then 1 else 0) := by
  cases k with
  | zero =>
    rw [N_succ, sum_range_one, if_pos (by omega), N_zero]
    simp only [Nat.cast_one, if_neg (show ¬ m ≤ 0 by omega)]
    norm_num
  | succ k =>
    rw [N_succ (k+1), Finset.sum_range_succ']
    have h0 : (if 0 < m then N (k + 1 - 0) m else 0) = N (k+1) m := by
      rw [if_pos (by omega)]
      rfl
    rw [h0, N_succ k]
    push_cast
    have key : ∀ j ∈ range (k+1),
        ((if j + 1 < m then (N (k - j) m : ℤ) else 0)) =
          (if j < m then (N (k - j) m : ℤ) else 0) - (if m - 1 = j then (N (k - j) m : ℤ) else 0) := by
      intro j _
      by_cases h1 : j + 1 < m
      · rw [if_pos h1, if_pos (by omega), if_neg (by omega)]
        ring
      · rw [if_neg h1]
        by_cases h2 : j < m
        · rw [if_pos h2, if_pos (by omega)]
          ring
        · rw [if_neg h2, if_neg (by omega)]
          ring
    rw [sum_congr rfl key, sum_sub_distrib, sum_ite_eq]
    simp only [Finset.mem_range]
    by_cases hmk : m ≤ k + 1
    · rw [if_pos (by omega), if_pos hmk]
      have e : k - (m - 1) = k + 1 - m := by omega
      rw [e]
      ring
    · rw [if_neg (by omega), if_neg hmk]
      ring

lemma reindex (n : ℕ) :
    (∑ j ∈ range (n+1), if Even (j+1) then (N (n - j) ((j+1)/2) : ℤ) else 0) =
      ∑ j ∈ range (n+1), if j + 1 ≤ n - j then (N (n - j - (j+1)) (j+1) : ℤ) else 0 := by
  rw [← sum_filter, ← sum_filter]
  have himg : (range (n+1)).filter (fun j => Even (j+1)) =
      ((range (n+1)).filter (fun j => j + 1 ≤ n - j)).image (fun j => 2 * j + 1) := by
    ext i
    simp only [mem_filter, mem_range, mem_image, Nat.even_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(i - 1) / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      omega
  rw [himg, sum_image]
  · apply sum_congr rfl
    intro j _
    have e1 : n - (2 * j + 1) = n - j - (j + 1) := by omega
    have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    rw [e1, e2]
  · intro a _ b _ h
    simp only at h
    omega

theorem arndt : ∀ n : ℕ, a188541 n = evenHeadCount n := by
  intro n
  unfold a188541
  cases n with
  | zero =>
    rw [a079500_zero, a079500_succ, even_zero]
    simp [N_zero]
  | succ n =>
    rw [a079500_succ (n+1), a079500_succ n, even_succ, Finset.sum_range_succ _ (n+1)]
    simp only [Nat.sub_self, N_zero]
    have h1 : ∀ j ∈ range (n+1), (N (n + 1 - j) (j+1) : ℤ) =
        2 * N (n - j) (j+1) - (if j + 1 ≤ n - j then (N (n - j - (j+1)) (j+1) : ℤ) else 0)
          - (if n - j = 0 then 1 else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have e : n + 1 - j = (n - j) + 1 := by omega
      rw [e, N_two _ _ (by omega)]
    push_cast
    rw [sum_congr rfl h1, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    have h2 : (∑ j ∈ range (n+1), (if n - j = 0 then (1 : ℤ) else 0)) = 1 := by
      rw [Finset.sum_range_succ]
      rw [sum_eq_zero]
      · simp
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [if_neg (by omega)]
    rw [h2]
    rw [reindex]
    ring

end OMA.P_oeis_a188541

theorem OMA.solution : type_of% @OMA.S_oeis_a188541.main := by
  exact OMA.P_oeis_a188541.arndt
