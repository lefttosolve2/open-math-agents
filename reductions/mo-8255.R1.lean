import OMAStatements.S_mo_8255

-- Reduction mo-8255.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_8255_R1

open OMA.S_mo_8255

def H1 : Prop := (∀ a b c d : V, face b c d - face a c d + face a b d - face a b c = 0)

def H2 : Prop := (∀ a b c p : V, face a b p + face b c p + face c a p = face a b c)

def H3 : Prop := (∀ a b c : V, face b a c = -face a b c)

def H4 : Prop := (∀ (n : ℕ) [NeZero n] (p x : Fin n → ℝ), (∀ i, 0<p i) →
 (∑ i, p i)=1 → (∀ i, 0≤x i) → (∑ i, x i)=1 → ∃ k : Fin n, ∃ t : ℝ,
  0≤t ∧ t≤1 ∧ x k-t*p k=0 ∧ (∀ i, 0≤x i-t*p i) ∧ (∑ i, (x i-t*p i))=1-t) ∧ (∀ t u : ℝ, 0<t → t<1/2 → 0<u → u<1/2 → t≠u → face o e (apex t) ≠ face o e (apex u))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_8255.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_8255_R1
