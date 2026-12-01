import Mathlib
/-! # Schur-Horn theorem for principal submatrices
Source: https://mathoverflow.net/questions/415111
-/
namespace OMA.S_mo_415111
abbrev KSets (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
def Majorizes {ι : Type*} [Fintype ι] (x y : ι → ℝ) : Prop :=
  (∑ i, x i) = ∑ i, y i ∧ ∀ s : Finset ι, ∃ t : Finset ι,
    t.card = s.card ∧ (∑ i ∈ s, y i) ≤ ∑ i ∈ t, x i
noncomputable def Realizes (n k : ℕ) (d l : KSets n k → ℝ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
    (∀ s : KSets n k, (A.submatrix (fun i : s.val => i.val) (fun i : s.val => i.val)).det = (d s : ℂ)) ∧
    ∃ e : KSets n k ≃ KSets n k, ∀ s, l (e s) = ∏ i ∈ s.val, hA.eigenvalues i
 theorem main : ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (d l : KSets n k → ℝ),
    Realizes n k d l ↔ Majorizes l d := by sorry
end OMA.S_mo_415111
