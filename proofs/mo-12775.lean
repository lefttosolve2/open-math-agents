import OMAStatements.S_mo_12775
import Mathlib

open OMA.S_mo_12775

theorem OMA.dist12775 {V : Type} [DecidableEq V] (a b c : V)
    (h : ({a, b, c} : Finset V).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have key : ∀ x y : V, ({a, b, c} : Finset V) ⊆ {x, y} → False := by
    intro x y hs
    have := (Finset.card_le_card hs).trans (Finset.card_le_two (a := x) (b := y))
    omega
  refine ⟨fun e => key a c ?_, fun e => key a b ?_, fun e => key a b ?_⟩ <;>
    intro z hz <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢ <;>
    subst e <;> tauto

theorem OMA.solution : type_of% @OMA.S_mo_12775.main := by
  intro V _ H hH
  constructor
  · rintro ⟨i, j, k, ⟨l, h1, h2, h3⟩, h4⟩
    obtain ⟨d1, d2, d3⟩ := OMA.dist12775 i j l (hH _ h1)
    obtain ⟨d4, d5, d6⟩ := OMA.dist12775 j l k (hH _ h2)
    obtain ⟨d7, d8, d9⟩ := OMA.dist12775 l k i (hH _ h3)
    obtain ⟨d10, d11, d12⟩ := OMA.dist12775 i j k (hH _ h4)
    refine ⟨i, j, k, l, d10, d11, d2, d12, d4, Ne.symm d6, h4, h1, ?_, ?_⟩
    · unfold Adj at h3 ⊢
      have e : ({i, k, l} : Finset V) = {l, k, i} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [e]
      exact h3
    · unfold Adj at h2 ⊢
      have e : ({j, k, l} : Finset V) = {j, l, k} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [e]
      exact h2
  · rintro ⟨a, b, c, d, -, -, -, -, -, -, habc, habd, hacd, hbcd⟩
    refine ⟨a, b, c, ⟨d, habd, ?_, ?_⟩, habc⟩
    · unfold Adj at hbcd ⊢
      have e : ({b, d, c} : Finset V) = {b, c, d} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [e]
      exact hbcd
    · unfold Adj at hacd ⊢
      have e : ({d, c, a} : Finset V) = {a, c, d} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [e]
      exact hacd
