import OMAReductions.R_oeis_a066888_R1
import Mathlib

open OMA.S_oeis_a066888

def W : List (ℕ × ℕ) := [(1,2), (2,5), (3,7), (4,11), (5,17), (6,23), (7,29), (8,37), (9,47), (10,59), (11,67), (12,79), (13,97), (14,107), (15,127), (16,137), (17,157), (18,173), (19,191), (20,211), (21,233), (22,257), (23,277), (24,307), (25,331), (26,353), (27,379), (28,409), (29,439), (30,467), (31,499), (32,541), (33,563), (34,599), (35,631), (36,673), (37,709), (38,743), (39,787), (40,821)]

lemma allw : ∀ t ∈ W, T t.1 < t.2 ∧ t.2 ≤ T (t.1 + 1) ∧ t.2.Prime := by decide +kernel

lemma cover : ∀ n ∈ Finset.Icc 1 40, ∃ t ∈ W, t.1 = n := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n hn h0
  have : n ∈ Finset.Icc 1 40 := Finset.mem_Icc.2 ⟨h0, hn⟩
  obtain ⟨t, ht, rfl⟩ := cover n this
  obtain ⟨h1, h2, h3⟩ := allw t ht
  apply Finset.card_pos.2
  exact ⟨t.2, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1, h2⟩, h3⟩⟩
