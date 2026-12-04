import OMAStatements.S_mo_173520
import Mathlib.NumberTheory.FrobeniusNumber

-- Problem: Degrees of maps from curves to $\mathbb P^1$
-- Upstream: formal-conjectures statements/mo-173520.lean:0 (declaration OMA.S_mo_173520.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hab ha hb
  have h := frobeniusNumber_pair hab ha hb
  have key : ∀ k : ℕ, k ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
      ∃ i j : ℕ, k = i * a + j * b := by
    intro k
    rw [AddSubmonoid.mem_closure_pair]
    constructor
    · rintro ⟨i, j, hij⟩
      exact ⟨i, j, by simpa [smul_eq_mul] using hij.symm⟩
    · rintro ⟨i, j, hij⟩
      exact ⟨i, j, by simpa [smul_eq_mul] using hij.symm⟩
  refine ⟨fun hex => h.1 ((key _).2 hex), fun k hk => ?_⟩
  by_contra hne
  have hle : k ≤ a * b - a - b := h.2 (fun hmem => hne ((key k).1 hmem))
  omega
