import Mathlib
/-! # Integrability condition on a simple quadratic planar system
https://mathoverflow.net/questions/511202 -/
namespace OMA.S_mo_511202
/-- Convergent nonconstant Taylor first integral at the origin, in the fixed linear
coordinates x,u=y+x. The last identity sets every coefficient of its Lie derivative to zero. -/
def HasIntegral (a b d : ℝ) : Prop := ∃ C : ℤ → ℤ → ℝ,
 (∀ i j, i < 0 ∨ j < 0 → C i j = 0) ∧
 (∃ r : ℝ, 0 < r ∧ Summable (fun p : ℕ × ℕ => |C p.1 p.2| * r^(p.1+p.2))) ∧
 (∃ i j : ℕ, 0 < i+j ∧ C i j ≠ 0) ∧
 ∀ i j : ℕ, let k : ℤ := i; let l : ℤ := j
 ((k:ℝ)+1)*C (k+1) (l-2) - 2*k*C k (l-1) + ((k:ℝ)-1)*C (k-1) l +
 (a+1)*(((l:ℝ)-1)*C k (l-1) - 2*l*C (k-1) l + ((l:ℝ)+1)*C (k-2) (l+1)) + b*l*C k l + (d-b)*((l:ℝ)+1)*C (k-1) (l+1) = 0
theorem main : ∀ a b d : ℝ, d ≠ 0 → (HasIntegral a b d ↔ (a = 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = -d/b)) := by sorry
end OMA.S_mo_511202
