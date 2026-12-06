import OMAStatements.S_oeis_a390878
import Mathlib

open OMA.S_oeis_a390878

private lemma loop_len (r : ℕ → ℕ → Bool) (l : List ℕ) :
    ∀ (a : ℕ) (g : List ℕ) (gs : List (List ℕ)),
    (List.splitBy.loop r l a g gs).length
      = gs.length + 1 + (List.consecutivePairs (a :: l)).countP (fun p => !r p.1 p.2) := by
  induction l with
  | nil =>
    intro a g gs
    have e : List.consecutivePairs [a] = [] := rfl
    rw [e]
    simp [List.splitBy.loop]
  | cons b l ih =>
    intro a g gs
    have e : List.consecutivePairs (a :: b :: l)
        = (a, b) :: List.consecutivePairs (b :: l) := rfl
    rw [e, List.countP_cons]
    simp only [List.splitBy.loop]
    cases h : r a b <;> simp [h, ih] <;> omega

private lemma splitBy_len (r : ℕ → ℕ → Bool) (l : List ℕ) (hl : l ≠ []) :
    (l.splitBy r).length = 1 + l.consecutivePairs.countP (fun p => !r p.1 p.2) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    have e : (a :: l).splitBy r = List.splitBy.loop r l a [] [] := rfl
    rw [e, loop_len]
    simp

private lemma adj (x y : ℕ) : ∀ l : List ℕ, l.Pairwise (· < ·) → (x, y) ∈ l.consecutivePairs →
    x ∈ l ∧ y ∈ l ∧ ∀ z ∈ l, x < z → y ≤ z
  | [], _, hp => by
    have e : List.consecutivePairs ([] : List ℕ) = [] := rfl
    simp [e] at hp
  | [a], _, hp => by
    have e : List.consecutivePairs [a] = [] := rfl
    simp [e] at hp
  | a :: b :: l, h, hp => by
    have e : List.consecutivePairs (a :: b :: l)
        = (a, b) :: List.consecutivePairs (b :: l) := rfl
    rw [e, List.mem_cons] at hp
    obtain ⟨ha, ht⟩ := List.pairwise_cons.1 h
    rcases hp with hp | hp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
        fun z hz hxz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · omega
      rcases List.mem_cons.1 hz with rfl | hz
      · exact le_rfl
      exact le_of_lt ((List.pairwise_cons.1 ht).1 z hz)
    · obtain ⟨hx, hy, hz'⟩ := adj x y (b :: l) ht hp
      refine ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, fun z hz hxz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · have := ha x hx
        omega
      exact hz' z hz hxz

private lemma key (k : ℕ) (hk : 1 ≤ k) : a237271 k = (denseBlocks k).length := by
  have hs : (sortedDivisors k).Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have h1 : 1 ∈ sortedDivisors k := by
    rw [sortedDivisors, Finset.mem_sort, Nat.mem_divisors]
    exact ⟨one_dvd _, by omega⟩
  rw [a237271, denseBlocks, splitBy_len _ _ (List.ne_nil_of_mem h1)]
  congr 1
  apply List.countP_congr
  rintro ⟨x, y⟩ hp
  obtain ⟨-, hy, hmin⟩ := adj x y _ hs hp
  have e : ∀ (b : Prop) [Decidable b], ((!decide b) = true ↔ ¬ b) := by
    intro b _
    simp
  show decide (Odd y ∧ 2 * x ≤ y) = true ↔ (!decide (y ≤ 2 * x)) = true
  rw [decide_eq_true_eq, e, not_le]
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    omega
  · intro h
    refine ⟨Nat.not_even_iff_odd.1 ?_, le_of_lt h⟩
    rintro ⟨m, hm⟩
    have hyk : y ∣ k := by
      rw [sortedDivisors, Finset.mem_sort, Nat.mem_divisors] at hy
      exact hy.1
    have hmy : m ∣ y := ⟨2, by omega⟩
    have hmk : m ∈ sortedDivisors k := by
      rw [sortedDivisors, Finset.mem_sort, Nat.mem_divisors]
      exact ⟨hmy.trans hyk, by omega⟩
    have := hmin m hmk (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a390878.main := by
  intro n _
  unfold a totalDenseBlocks integerRow
  simp only [List.map_flatMap, List.map_replicate]
  rw [List.flatMap_def, List.sum_flatten, List.map_map, List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Function.comp, key (j + 1) (by omega)]
