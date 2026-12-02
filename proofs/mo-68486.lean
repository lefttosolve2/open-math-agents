import OMAStatements.S_mo_68486
import Mathlib

-- Induction on k: rows base (ps ++ [p]) = rows base ps ++ block base p, and a list
-- concatenation is pairwise compatible iff both parts are and every cross pair is.

namespace OMA.P68486

open OMA.S_mo_68486

theorem rows_append {b : ℕ} (base : List (Row b)) (ps : List (Perm b)) (p : Perm b) :
    rows base (ps ++ [p]) = rows base ps ++ block base p := by
  simp [rows, List.flatMap_append, List.append_assoc]

theorem key {b : ℕ} (base : List (Row b)) (k : ℕ) : ∀ ps : List (Perm b),
    ps ∈ search base k ↔ ps.length = k ∧ (rows base ps).Pairwise compatible := by
  induction k with
  | zero =>
    intro ps
    simp only [search]
    split_ifs with h
    · simp only [Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl
        exact ⟨rfl, by simpa [rows] using h⟩
      · exact fun h' => h'.1
    · simp only [Finset.notMem_empty, false_iff, not_and, List.length_eq_zero_iff]
      rintro rfl h'
      exact h (by simpa [rows] using h')
  | succ k ih =>
    intro ps
    simp only [search, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ps0, hps0, p, ⟨hp1, hp2⟩, rfl⟩
      obtain ⟨hl, hpw⟩ := (ih ps0).1 hps0
      refine ⟨by simp [hl], ?_⟩
      rw [rows_append, List.pairwise_append]
      exact ⟨hpw, hp1, hp2⟩
    · rintro ⟨hl, hpw⟩
      obtain ⟨ps0, p, rfl⟩ : ∃ ps0 p, ps = ps0 ++ [p] := by
        rcases List.eq_nil_or_concat ps with h | ⟨L, x, h⟩
        · subst h
          simp at hl
        · exact ⟨L, x, by simpa using h⟩
      rw [rows_append, List.pairwise_append] at hpw
      obtain ⟨h1, h2, h3⟩ := hpw
      refine ⟨ps0, (ih ps0).2 ⟨by simpa using hl, h1⟩, p, ⟨h2, h3⟩, rfl⟩

end OMA.P68486

theorem OMA.solution : type_of% @OMA.S_mo_68486.main := by
  intro b base k ps
  exact OMA.P68486.key base k ps
