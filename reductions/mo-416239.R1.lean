import OMAStatements.S_mo_416239

-- Reduction mo-416239.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_416239_R1

open OMA.S_mo_416239

def H1 : Prop := (∃ t : C, ∀ x, x ≤ t)

def H2 : Prop := (∀ a b : C, ∃ m, IsGLB {a,b} m)

def H3 : Prop := (∀ s : Set C, s.Nonempty → DirectedOn (· ≤ ·) s → ∃ u, IsLUB s u)

def H4 : Prop := (∀ (n : ℕ) (p : C → C), (∀ x, IsGLB (Set.range (fun _ : Fin n => x)) (p x)) →
 ∀ (s : Set C) (u : C), s.Nonempty → DirectedOn (· ≤ ·) s → IsLUB s u → IsLUB (p '' s) (p u)) ∧ (∃ a b : C, ¬ ∃ e : C, ∀ z : C, z ≤ e ↔ ∀ w : C, w ≤ z → w ≤ a → w ≤ b) ∧ (¬ ∃ i : C, ∀ x, i ≤ x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_416239.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_416239_R1
