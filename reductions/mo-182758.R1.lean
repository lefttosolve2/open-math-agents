import OMAStatements.S_mo_182758

-- Reduction mo-182758.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_182758_R1

open OMA.S_mo_182758

def H1 : Prop := ∀ {n : ℕ} (o r : Vec n) (M R : Mat n)
    (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j) (hM : M.IsHermitian)
    (hsym : ∀ i j, R i j = R j i) (hne : (shapeBox M R).Nonempty), (∃ Q : Mat n, optimal o r M R o Q)

def H2 : Prop := ∀ {n : ℕ} (o r : Vec n) (M R : Mat n)
    (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j) (hM : M.IsHermitian)
    (hsym : ∀ i j, R i j = R j i) (hne : (shapeBox M R).Nonempty), (∀ (c : Vec n) (Q : Mat n), optimal o r M R c Q ↔
      c = o ∧ Q.PosDef ∧ directional r M R Q ∧
      ∀ A : Mat n, A.PosDef → directional r M R A → Q.det ≤ A.det)

def H3 : Prop := ∀ {n : ℕ} (o r : Vec n) (M R : Mat n)
    (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j) (hM : M.IsHermitian)
    (hsym : ∀ i j, R i j = R j i) (hne : (shapeBox M R).Nonempty), ((∀ s : Fin n → Bool, (signedShape M R s).PosDef) →
      ∀ (c : Vec n) (Q : Mat n), Q.PosDef → (encloses o r M R c Q ↔
        ∀ s : Fin n → Bool, ell (signedCenter o r s) (signedShape M R s) ⊆ ell c Q))

def H4 : Prop := ∀ {n : ℕ} (o r : Vec n) (M R : Mat n)
    (hr : ∀ i, 0 ≤ r i) (hR : ∀ i j, 0 ≤ R i j) (hM : M.IsHermitian)
    (hsym : ∀ i j, R i j = R j i) (hne : (shapeBox M R).Nonempty), (∀ β : ℝ, 0 < β →
      (cheapShape M R r β).PosDef ∧ encloses o r M R o (cheapShape M R r β))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_182758.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_182758_R1
