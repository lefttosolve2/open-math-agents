import OMAStatements.S_mo_64942
import Mathlib

namespace OMA.X_mo_64942
open OMA.S_mo_64942 Finset

theorem rank_lt {n : ℕ} (a : Axis n → ℝ) (i : Axis n) :
    (univ.filter (fun j => a j < a i)).card < 3 * n + 2 := by
  have h : univ.filter (fun j => a j < a i) ⊆ univ.erase i := by
    intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
    exact mem_erase.mpr ⟨fun h => by rw [h] at hj; exact lt_irrefl _ hj, mem_univ _⟩
  have := card_le_card h
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
  omega

noncomputable def rank {n : ℕ} (a : Axis n → ℝ) : Axis n → Axis n :=
  fun i => ⟨(univ.filter (fun j => a j < a i)).card, rank_lt a i⟩

theorem rank_iff {n : ℕ} (a : Axis n → ℝ) (i j : Axis n) : rank a i < rank a j ↔ a i < a j := by
  rw [Fin.lt_def]
  simp only [rank]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : univ.filter (fun k => a k < a j) ⊆ univ.filter (fun k => a k < a i) := by
      intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢; linarith
    have := card_le_card this
    omega
  · intro h
    apply card_lt_card
    refine ⟨?_, ?_⟩
    · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢; linarith
    · intro hsub
      have := hsub (mem_filter.mpr ⟨mem_univ i, h⟩)
      simp at this

theorem table_rank {n : ℕ} (a : Axis n → ℝ) : table (rank a) = table a := by
  funext i j
  simp only [table]
  exact decide_eq_decide.mpr (rank_iff a i j)

noncomputable def aff {n : ℕ} (b : Axis n → Axis n) : Axis n → ℝ :=
  fun i => (((b i : ℕ) : ℝ) - ((b low : ℕ) : ℝ)) / (((b high : ℕ) : ℝ) - ((b low : ℕ) : ℝ))

theorem table_aff {n : ℕ} (b : Axis n → Axis n) (h : b low < b high) : table (aff b) = table b := by
  funext i j
  simp only [table, aff]
  apply decide_eq_decide.mpr
  have hd : (0:ℝ) < ((b high : ℕ) : ℝ) - ((b low : ℕ) : ℝ) := by
    have : ((b low : ℕ) : ℝ) < ((b high : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  rw [div_lt_div_iff_of_pos_right hd, sub_lt_sub_iff_right, Nat.cast_lt, Fin.lt_def]

end OMA.X_mo_64942

open OMA.X_mo_64942 OMA.S_mo_64942 in
theorem OMA.solution : type_of% @OMA.S_mo_64942.main := by
  intro n g
  refine ⟨fun p hV hM => ?_, fun q hq => ?_⟩
  · refine ⟨(rank p.1, rank p.2.1, p.2.2), ?_, table_rank _, table_rank _, rfl⟩
    simp only [enumerate, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [table_rank, table_rank]
    exact ⟨hV, hM⟩
  · simp only [enumerate, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hV, hM⟩ := hq
    have h1 : q.1 low < q.1 high := by
      have := hV.1
      exact of_decide_eq_true this
    have h2 : q.2.1 low < q.2.1 high := by
      have := hV.2.1
      exact of_decide_eq_true this
    have d1 : ((q.1 high : ℕ) : ℝ) - ((q.1 low : ℕ) : ℝ) ≠ 0 := by
      have : ((q.1 low : ℕ) : ℝ) < ((q.1 high : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have d2 : ((q.2.1 high : ℕ) : ℝ) - ((q.2.1 low : ℕ) : ℝ) ≠ 0 := by
      have : ((q.2.1 low : ℕ) : ℝ) < ((q.2.1 high : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    refine ⟨(aff q.1, aff q.2.1, q.2.2), ?_, ?_, ?_, ?_, ?_, ?_, table_aff _ h1, table_aff _ h2, rfl⟩
    · simp [aff]
    · simp only [aff]; exact div_self d1
    · simp [aff]
    · simp only [aff]; exact div_self d2
    · simp only; rw [table_aff _ h1, table_aff _ h2]; exact hV
    · simp only; rw [table_aff _ h1, table_aff _ h2]; exact hM
