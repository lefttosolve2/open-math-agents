import Mathlib

/-! # Estimate for the Iwasawa decomposition in loop groups
https://mathoverflow.net/questions/187424 -/
namespace OMA.S_mo_187424
open MeasureTheory
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev T := AddCircle (2 * Real.pi)
instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
noncomputable def coeff {n : ℕ} (g : T → M n) (m : ℤ) (i j : Fin n) : ℂ := fourierCoeff (fun x => g x i j) m
noncomputable def energy {n : ℕ} (s : ℝ) (g : T → M n) (m : ℤ) : ℝ := (1 + (m : ℝ)^2)^s * ∑ i, ∑ j, ‖coeff g m i j‖^2
noncomputable def hs {n : ℕ} (s : ℝ) (g : T → M n) := Real.sqrt (∑' m, energy s g m)
def regular {n : ℕ} (s : ℝ) (g : T → M n) := Continuous g ∧ Summable (energy s g)
def positiveLoop {n : ℕ} (b : T → M n) := ∀ m : ℤ, m < 0 → ∀ i j, coeff b m i j = 0 ∧ coeff (fun x => (b x)⁻¹) m i j = 0
noncomputable def invDet {n : ℕ} (g : T → M n) := ⨆ x, ‖(g x).det⁻¹‖
theorem main : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 1/2 < s → ∃ C : ℝ, 0 < C ∧ ∀ g k b : T → M n, regular s g → regular s k → regular s b → (∀ x, IsUnit (g x).det ∧ k x ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ IsUnit (b x).det ∧ g x = k x * b x) → positiveLoop b → hs s k ≤ C * hs s g * invDet g := by sorry
end OMA.S_mo_187424
