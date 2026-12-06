import Mathlib
/-! # Averaging number of lattice points in a box over a family of lattices
https://mathoverflow.net/questions/293139

An exceptional-set estimate for the first minimum in the sup norm. -/
namespace OMA.S_mo_293139

abbrev Vec (s : ℕ) := Fin s → ℤ

noncomputable def box (s R : ℕ) : Finset (Vec s) := Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

def primitive {s : ℕ} (y : Vec s) : Prop := Finset.univ.gcd (fun i => (y i).natAbs) = 1

noncomputable def exceptional (s Y R : ℕ) : Finset (Vec s) := by
  classical
  exact (box s Y).filter fun y => primitive y ∧ ∃ x ∈ box s R, x ≠ 0 ∧ ∑ i, x i * y i ^ 3 = 0

noncomputable def invMinimum {s : ℕ} (y : Vec s) (k : ℕ) : ℝ := sSup (insert 0
  {a | ∃ r : ℕ, 0 < r ∧ a = (1 : ℝ) / r ∧ ∃ v : Fin k → Vec s,
    LinearIndependent ℤ v ∧ ∀ i, v i ∈ box s r ∧ ∑ j, v i j * y j ^ 3 = 0})

open scoped Classical in
theorem main : ∀ s : ℕ, 3 ≤ s → ∀ X Y R : ℕ, Y ≤ X → 1 ≤ Y → 1 ≤ R →
    (∑ y ∈ (box s Y).filter primitive, (1 + (X : ℝ)^(s-2) * ∏ i ∈ Finset.range (s-2), invMinimum y (i+1))) ≤
    (2*(Y:ℝ)+1)^s + (X:ℝ)^(s-2) * (((2*(R:ℝ)+1)^s * (2*(Y:ℝ)+1)^(s-1)) + (2*(Y:ℝ)+1)^s * (1/(R:ℝ))^(s-2)) := by sorry

end OMA.S_mo_293139
