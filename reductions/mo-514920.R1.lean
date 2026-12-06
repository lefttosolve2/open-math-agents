import OMAStatements.S_mo_514920

-- Reduction mo-514920.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_514920_R1

open OMA.S_mo_514920

def H1 : Prop := (∀ b : List Bool, (tridiagMat b.reverse).charpoly = (tridiagMat b).charpoly)

def H2 : Prop := (∀ n : ℕ, 0 < n → distinctCharpolyCount n ≤ 2 ^ (n - 1) + 2 ^ ((n + 1) / 2 - 1))

def H3 : Prop := (∀ (w : List Bool) (x y : Bool),
      (tridiagMat (w ++ [x] ++ w ++ [y] ++ w)).charpoly =
        (tridiagMat (w ++ [y] ++ w ++ [x] ++ w)).charpoly ∧
      (x ≠ y → w ≠ w.reverse →
        w ++ [x] ++ w ++ [y] ++ w ≠ w ++ [y] ++ w ++ [x] ++ w ∧
        (w ++ [x] ++ w ++ [y] ++ w).reverse ≠ w ++ [y] ++ w ++ [x] ++ w))

def H4 : Prop := (∀ j : ℕ, ∃ S : Finset (List Bool),
      S.card = 2 ^ (j + 1) ∧
      (∀ w ∈ S, w.length = 3 ^ (j + 1) - 1 ∧ w.reverse ∈ S ∧ w ≠ w.reverse) ∧
      ∃ p : Polynomial ℤ, ∀ w ∈ S, (tridiagMat w).charpoly = p) ∧ (∀ k : ℕ, 1 ≤ k →
      distinctCharpolyCount (3 * k + 2) + (2 ^ (k - 1) - 2 ^ ((k + 1) / 2 - 1)) ≤
        2 ^ (3 * k + 1) + 2 ^ ((3 * k + 3) / 2 - 1)) ∧ (∀ k : ℕ, 1 ≤ k → ∃ u v : List Bool,
      u.length = 2 * k + 6 ∧ v.length = 2 * k + 6 ∧
      u ≠ v ∧ u.reverse ≠ v ∧
      (tridiagMat u).charpoly = (tridiagMat v).charpoly)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_514920.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_514920_R1
