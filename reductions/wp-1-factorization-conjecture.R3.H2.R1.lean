import OMAReductions.R_wp_1_factorization_conjecture_R3

-- Reduction wp-1-factorization-conjecture.R3.H2.R1 of step wp-1-factorization-conjecture.R3.H2
-- Credit: @para1lel

namespace OMA.R_wp_1_factorization_conjecture_R3_H2_R1

open SimpleGraph

/-- Three common monochromatic crossing edges suffice to join two locally proper colorings
at an odd cut with two more edges than the degree. -/
def H1 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj],
  G.IsRegularOfDegree k → ∀ S : Finset (Fin (2*n)), Odd S.card →
  let B := {e : G.edgeSet // (∃ v ∈ S, v ∈ e.val) ∧ ∃ v ∉ S, v ∈ e.val}
  let proper := fun (A : Set (Fin (2*n))) (c : G.edgeSet → Fin k) =>
    ∀ (e d : G.edgeSet) (v : Fin (2*n)), v ∈ A → v ∈ e.val → v ∈ d.val → e ≠ d → c e ≠ c d
  Nat.card B = k+2 → ∀ l r : G.edgeSet → Fin k, proper S l → proper (S : Set _)ᶜ r →
  ∀ a b d : B, a≠b → a≠d → b≠d → l a=l b → l a=l d → r a=r b → r a=r d →
  Nonempty (G.lineGraph.Coloring (Fin k))

/-- Find the same exceptional triple from the two sides, allowing independent palette labels. -/
def H2 : Prop := ∀ n k : ℕ, 2≤k → ((Odd n ∧ n≤k) ∨ (Even n ∧ n-1≤k)) →
  ∀ (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj], G.IsRegularOfDegree k → G.IsHamiltonian →
  ∀ S : Finset (Fin (2*n)), Odd S.card →
  let B := {e : G.edgeSet // (∃ v ∈ S, v ∈ e.val) ∧ ∃ v ∉ S, v ∈ e.val}
  let proper := fun (A : Set (Fin (2*n))) (c : G.edgeSet → Fin k) =>
    ∀ (e d : G.edgeSet) (v : Fin (2*n)), v ∈ A → v ∈ e.val → v ∈ d.val → e ≠ d → c e ≠ c d
  Nat.card B = k+2 → ∃ l r : G.edgeSet → Fin k, proper S l ∧ proper (S : Set _)ᶜ r ∧
  ∃ a b d : B, a≠b ∧ a≠d ∧ b≠d ∧ l a=l b ∧ l a=l d ∧ r a=r b ∧ r a=r d

/-- The remaining graphs have no odd cut of size k+2. -/
def H3 : Prop := ∀ n k : ℕ, 2≤k → ((Odd n ∧ n≤k) ∨ (Even n ∧ n-1≤k)) →
  ∀ (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj], G.IsRegularOfDegree k → G.IsHamiltonian →
  (∀ S : Finset (Fin (2*n)), Odd S.card →
    Nat.card {e : G.edgeSet // (∃ v ∈ S, v ∈ e.val) ∧ ∃ v ∉ S, v ∈ e.val} ≠ k+2) →
  Nonempty (G.lineGraph.Coloring (Fin k))

theorem main : H1 → H2 → H3 → OMA.R_wp_1_factorization_conjecture_R3.H2 := by
  intro join chooseTriple other n k hk hd G _ hr hh
  classical
  by_cases h : ∃ S : Finset (Fin (2*n)), Odd S.card ∧
    Nat.card {e : G.edgeSet // (∃ v ∈ S, v ∈ e.val) ∧ ∃ v ∉ S, v ∈ e.val} = k+2
  · obtain ⟨S,ho,hs⟩ := h
    obtain ⟨l,r,hl,hr',a,b,d,hab,had,hbd,h1,h2,h3,h4⟩ := chooseTriple n k hk hd G hr hh S ho hs
    exact join n k G hr S ho hs l r hl hr' a b d hab had hbd h1 h2 h3 h4
  · exact other n k hk hd G hr hh fun S ho hs => h ⟨S,ho,hs⟩

end OMA.R_wp_1_factorization_conjecture_R3_H2_R1
