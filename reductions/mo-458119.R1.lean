import OMAStatements.S_mo_458119

-- Reduction mo-458119.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_458119_R1

open OMA.S_mo_458119

def H1 : Prop := (∀ (n : ℕ) (k : ℝ) (x : Fin (n+2) → ℝ), (∀ i, 0 ≤ x i) →
      (cutConnected (cycle n) k x ↔ pairCuts k x))

def H2 : Prop := (∀ {E : Type*} (k : ℝ) (cap : E → ℝ) (e f : E),
      e ≠ f → (∀ i, cap e ≤ cap i) → (∀ i, i ≠ e → cap f ≤ cap i) →
      (pairCuts k cap ↔ k ≤ cap e + cap f))

def H3 : Prop := (∀ (n : ℕ) (k : ℝ) (cap : Fin (n+2) → ℝ) (e : Fin (n+2)),
      0 ≤ k → (∀ i, 0 ≤ cap i) → (∀ i, cap e ≤ cap i) →
      ((∃ x, installation (cycle n) k cap x) ↔ pairCuts k cap) ∧
      (pairCuts k cap →
        installation (cycle n) k cap (allocateCycle k cap e) ∧
        (∑ i, allocateCycle k cap e i) =
          (if k/2 ≤ cap e then ((n : ℝ)+2)*(k/2) else cap e+((n : ℝ)+1)*(k-cap e)) ∧
        ∀ x, installation (cycle n) k cap x → (∑ i, allocateCycle k cap e i) ≤ ∑ i, x i))

def H4 : Prop := (∀ (k : ℝ) (cap x : Unit → ℝ),
      installation bridge k cap x ↔ 0 ≤ x () ∧ x () ≤ cap () ∧ k ≤ x ()) ∧ (∀ {V W E : Type*} [Fintype E] (φ : V ≃ W) (g : Network V E)
      (k : ℝ) (cap x : E → ℝ),
      installation (relabel φ g) k cap x ↔ installation g k cap x) ∧ (∀ {A B E F : Type*} [Fintype E] [Fintype F]
      (g : Network (Option A) E) (h : Network (Option B) F) (k : ℝ)
      (ca x : E → ℝ) (cb y : F → ℝ),
      (installation (glue g h) k (Sum.elim ca cb) (Sum.elim x y) ↔
        installation g k ca x ∧ installation h k cb y) ∧
      (∑ i : E ⊕ F, Sum.elim x y i) = (∑ e, x e) + ∑ f, y f)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_458119.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_458119_R1
