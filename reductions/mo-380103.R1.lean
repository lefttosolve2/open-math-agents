import OMAStatements.S_mo_380103

-- Reduction mo-380103.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_380103_R1

open OMA.S_mo_380103

def H1 : Prop := (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (K : V → ℕ) (k : ℕ), 0<k → (∀ i,k≤K i) → degrees G K →
      Fintype.card V*k ≤ (mat ℝ G K).rank*(k+2))

def H2 : Prop := (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (K : V → ℕ) (u p : ℕ) [Fact p.Prime], (∀ i,0<K i) → (∀ i,K i≤u) → degrees G K →
      Fintype.card V ≤ (mat (ZMod p) G K).rank*(2*u+1))

def H3 : Prop := (∀ h k : ℕ, 0<k → degrees (partGraph h 3 k) (fun _ => k) ∧
      (mat ℝ (partGraph h 3 k) (fun _ => k)).rank+2*h ≤ 3*h*k)

def H4 : Prop := (∀ (h p : ℕ) [Fact p.Prime], degrees (partGraph h 2 (2*p)) (fun _ => p) ∧
      (mat (ZMod p) (partGraph h 2 (2*p)) (fun _ => p)).rank=2*h)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_380103.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_380103_R1
