import OMAStatements.S_mo_234251
import Mathlib

open OMA.S_mo_234251

private noncomputable def a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 4)

private lemma a_pos (k : ℕ) : 0 < a k := by unfold a; positivity

private lemma a_le (k : ℕ) : a k ≤ 1 / 4 := by
  unfold a
  apply one_div_le_one_div_of_le (by norm_num)
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma a_inj {i j : ℕ} (h : a i = a j) : i = j := by
  unfold a at h
  have hi : (0 : ℝ) < (i : ℝ) + 4 := by positivity
  have hj : (0 : ℝ) < (j : ℝ) + 4 := by positivity
  rw [div_eq_div_iff hi.ne' hj.ne'] at h
  exact_mod_cast (by linarith : (i : ℝ) = j)

private lemma a_ne {i j : ℕ} : a i ≠ 1 - a j := by
  have := a_le i; have := a_le j; intro h; linarith

private noncomputable def P (n : ℕ) : Set ℝ := {x | ∃ k < n, x = a k ∨ x = 1 - a k}

private noncomputable def blk (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  if i.val < n then {a i.val, 1 - a i.val} else Set.Icc 0 1 \ P n

private lemma zero_notin (n : ℕ) : (0 : ℝ) ∉ P n := by
  rintro ⟨k, _, h | h⟩
  · have := a_pos k; linarith
  · have := a_le k; linarith

private lemma one_notin (n : ℕ) : (1 : ℝ) ∉ P n := by
  rintro ⟨k, _, h | h⟩
  · have := a_le k; linarith
  · have := a_pos k; linarith

private lemma spread (n : ℕ) (i : Fin (n + 1)) : 1 / 2 ≤ sSup (blk n i) - sInf (blk n i) := by
  unfold blk
  split_ifs with h
  · rw [csSup_pair, csInf_pair]
    have h1 := a_le i.val
    have h2 := a_pos i.val
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    linarith
  · have hS : sSup (Set.Icc (0 : ℝ) 1 \ P n) = 1 := by
      apply IsGreatest.csSup_eq
      exact ⟨⟨⟨by norm_num, le_rfl⟩, one_notin n⟩, fun x hx => hx.1.2⟩
    have hI : sInf (Set.Icc (0 : ℝ) 1 \ P n) = 0 := by
      apply IsLeast.csInf_eq
      exact ⟨⟨⟨le_rfl, by norm_num⟩, zero_notin n⟩, fun x hx => hx.1.1⟩
    rw [hS, hI]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  set n := 2 * ⌈V⌉₊ + 2 with hn
  refine ⟨n + 1, blk n, ⟨fun i => ?_, fun i j hij => ?_, ?_⟩, ?_⟩
  · unfold blk
    split_ifs
    · exact ⟨a i.val, by simp⟩
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, zero_notin n⟩
  · show Disjoint (blk n i) (blk n j)
    unfold blk
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    split_ifs with hi hj hj
    · rw [Set.disjoint_left]
      intro x hx hx'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact hv (a_inj h)
      · exact a_ne h
      · exact a_ne h.symm
      · exact hv (a_inj (by linarith))
    · rw [Set.disjoint_left]
      intro x hx hx'
      apply hx'.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      exact ⟨i.val, hi, hx⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      apply hx.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      exact ⟨j.val, hj, hx'⟩
    · exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) hij
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      unfold blk at hi
      split_ifs at hi with h
      · have h1 := a_le i.val; have h2 := a_pos i.val
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        rcases hi with rfl | rfl <;> constructor <;> linarith
      · exact hi.1
    · intro hx
      by_cases hP : x ∈ P n
      · obtain ⟨k, hk, hx'⟩ := hP
        refine ⟨⟨k, by omega⟩, ?_⟩
        unfold blk
        rw [if_pos hk]
        simpa using hx'
      · refine ⟨Fin.last n, ?_⟩
        unfold blk
        rw [if_neg (by simp)]
        exact ⟨hx, hP⟩
  · have hsum : ∑ _i : Fin (n + 1), (1 / 2 : ℝ) ≤ ∑ i, (sSup (blk n i) - sInf (blk n i)) :=
      Finset.sum_le_sum fun i _ => spread n i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hc : V ≤ (⌈V⌉₊ : ℝ) := Nat.le_ceil V
    have : ((n + 1 : ℕ) : ℝ) = 2 * (⌈V⌉₊ : ℝ) + 3 := by rw [hn]; push_cast; ring
    rw [this] at hsum
    linarith
