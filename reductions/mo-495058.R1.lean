import OMAStatements.S_mo_495058

-- Reduction mo-495058.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_495058_R1

open OMA.S_mo_495058

def H1 : Prop := (∀ n m (A : Rect n m), ‖A‖ ≤ 1 ↔
      (fromBlocks (1:Mat n) A A.transpose (1:Mat m)).PosSemidef)

def H2 : Prop := (∀ n (H : Mat n), H.IsHermitian → (H.PosSemidef ↔
      ‖(1:Mat n) - (decisionScale H)⁻¹ • H‖ ≤ 1))

def H3 : Prop := (∀ n m (A : Rect n m), ‖A‖^2 ≤ upperSq A ∧
      upperSq A ≤ (((n+1)/2:ℕ):ℝ)*‖A‖^2)

def H4 : Prop := (∀ n, upperSq (1:Mat n) = (((n+1)/2:ℕ):ℝ)) ∧ (∀ n (A : Mat n), maxRow n A ≤ ‖A‖) ∧ (∀ n (d c : Fin n → ℝ) (a b : ℝ), 0<a → 0<b →
      (∀ i, a≤|d i|) → (∀ j, b≤|c j|) → ∀ A : Mat n, a*b*‖A‖ ≤ ‖scale d c A‖) ∧ (∀ n (d c : Fin n → ℝ) (i j : Fin n),
      ∃ A : Mat n, ‖A‖=1 ∧ ‖scale d c A‖= |d i| * |c j|) ∧ (∀ n, 0<n → ∀ (A : Mat n) (ε : ℝ), 0<ε →
      ∃ i : Fin n, Real.sqrt (rowSq (A i))=maxRow n A ∧
        let d : Fin n → ℝ := fun j => if j=i then 2+2*n/ε else 2
        (∀ j, 2≤d j) ∧ ‖scale d (fun _ => 2) A‖ ≤ (1+ε)*maxRow n (scale d (fun _ => 2) A))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_495058.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_495058_R1
