import OMAStatements.S_mo_476259
import Mathlib

open OMA.S_mo_476259
open Finset

lemma hv15_A (n : ℕ) (s : Finset ℕ) (hs : s ⊆ range (n + 1)) :
    matchingWeight (n + 2) s = 2 * matchingWeight (n + 1) s := by
  unfold matchingWeight
  split_ifs with h
  · rw [Finset.prod_range_succ]
    have h1 : n + 1 ∉ s := fun hm => by simpa using hs hm
    have h2 : n + 1 + 1 ∉ s := fun hm => by have := hs hm; simp at this
    have : vertexWeight s (n + 1) = 2 := by
      unfold vertexWeight
      rw [if_neg h1, if_neg h2, if_neg (by omega)]
    rw [this]; ring
  · simp

lemma hv15_B (n : ℕ) (t : Finset ℕ) (ht : t ⊆ range n) :
    matchingWeight (n + 2) (insert (n + 1) t)
      = (Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1) * matchingWeight n t := by
  have hnt : ∀ i ∈ t, i < n := fun i hi => by simpa using ht hi
  have hadm : admissible (insert (n + 1) t) ↔ admissible t := by
    unfold admissible
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun h => h0 (mem_insert_of_mem h), fun i hi hi1 => ?_⟩
      exact h1 i (mem_insert_of_mem hi) (mem_insert_of_mem hi1)
    · rintro ⟨h0, h1⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [mem_insert]; rintro (h | h)
        · omega
        · exact h0 h
      · rw [mem_insert] at hi ⊢
        rcases hi with rfl | hi
        · rintro (h | h)
          · omega
          · have := hnt _ h; omega
        · rintro (h | h)
          · have := hnt _ hi; omega
          · exact h1 i hi h
  unfold matchingWeight
  by_cases ha : admissible t
  · rw [if_pos (hadm.mpr ha), if_pos ha, Finset.prod_range_succ, Finset.prod_range_succ]
    have hn : vertexWeight (insert (n + 1) t) n = 1 := by
      unfold vertexWeight
      have h1 : n ∉ insert (n + 1) t := by
        rw [mem_insert]; rintro (h | h)
        · omega
        · have := hnt _ h; omega
      rw [if_neg h1, if_pos (mem_insert_self _ _)]
    have hn1 : vertexWeight (insert (n + 1) t) (n + 1)
        = Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1 := by
      unfold vertexWeight
      rw [if_pos (mem_insert_self _ _)]
    have hrest : ∏ i ∈ range n, vertexWeight (insert (n + 1) t) i = ∏ i ∈ range n, vertexWeight t i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : i < n := by simpa using hi
      unfold vertexWeight
      simp only [mem_insert, show i ≠ n + 1 by omega, show i + 1 ≠ n + 1 by omega, false_or]
    rw [hn, hn1, hrest]; ring
  · rw [if_neg (fun h => ha (hadm.mp h)), if_neg ha]; ring

lemma hv15_C (n : ℕ) :
    ∑ t ∈ (range (n + 1)).powerset, matchingWeight (n + 2) (insert (n + 1) t)
      = (Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1) * matchingFormula n := by
  rw [Finset.range_add_one, Finset.sum_powerset_insert (by simp)]
  have hz : ∀ t ∈ (range n).powerset, matchingWeight (n + 2) (insert (n + 1) (insert n t)) = 0 := by
    intro t _
    unfold matchingWeight
    rw [if_neg]
    unfold admissible
    rintro ⟨_, h1⟩
    exact h1 n (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)
  rw [Finset.sum_eq_zero hz, add_zero, matchingFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  exact hv15_B n t (mem_powerset.mp ht)

lemma hv15_rec (n : ℕ) : matchingFormula (n + 2)
    = 2 * matchingFormula (n + 1) +
      (Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1) * matchingFormula n := by
  rw [← hv15_C n]
  conv_lhs => rw [matchingFormula, show n + 2 = (n + 1) + 1 from rfl, Finset.range_add_one,
    Finset.sum_powerset_insert (by simp)]
  congr 1
  rw [matchingFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact hv15_A n s (mem_powerset.mp hs)

theorem OMA.solution : type_of% @OMA.S_mo_476259.main := by
  have h0 : matchingFormula 0 = 1 := by
    simp [matchingFormula, matchingWeight, admissible]
  have h1 : matchingFormula 1 = 1 := by
    rw [matchingFormula, Finset.range_add_one, Finset.range_zero, Finset.sum_powerset_insert (by simp)]
    simp [matchingWeight, admissible, vertexWeight]
  have key : ∀ n, gessel n = matchingFormula n ∧ gessel (n + 1) = matchingFormula (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [h0]; rfl, by rw [h1]; rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hv15_rec, gessel, ih.1, ih.2]
  exact fun n => (key n).1
