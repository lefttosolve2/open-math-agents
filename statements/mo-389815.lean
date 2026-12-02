import Mathlib
/-! # Deduce Sheffer's classification of orthogonal polynomials of A-type 0
https://mathoverflow.net/questions/389815

Classification starting from Chihara's monic recurrence. The pair is the diagonal
and subdiagonal in degree n. Changing x to s*x+t and restoring monicity acts on
these coefficients by s,t and s². -/
namespace OMA.S_mo_389815

def Equivalent (d f g h : ℝ) (B U : ℝ → ℝ) : Prop :=
  ∃ s t : ℝ, s ≠ 0 ∧ ∀ n : ℝ, d*n+f = s*B n+t ∧ n*(g*n+h) = s^2*U n

theorem main : ∀ d f g h : ℝ,
  (g ≥ 0 → g+h > 0 →
    (g = 0 ∧ d = 0 → Equivalent d f g h (fun _ => 0) id) ∧
    (g = 0 ∧ d ≠ 0 → ∃ a : ℝ, a > 0 ∧ Equivalent d f g h (fun n => n+a) (fun n => a*n)) ∧
    (g ≠ 0 ∧ d^2 = 4*g → ∃ α : ℝ, -1 < α ∧ Equivalent d f g h (fun n => 2*n+α+1) (fun n => n*(n+α))) ∧
    (g ≠ 0 ∧ d^2 > 4*g → ∃ β c : ℝ, β > 0 ∧ 0 < c ∧ c < 1 ∧ Equivalent d f g h (fun n => ((1+c)*n+c*β)/(1-c)) (fun n => c*n*(n+β-1)/(1-c)^2)) ∧
    (d^2 < 4*g → ∃ L b : ℝ, L > 0 ∧ Equivalent d f g h (fun n => (n+L)*b) (fun n => (1+b^2)*n*(n+2*L-1)/4))) ∧
  (∀ N : ℕ, 0 < N → g < 0 → g*((N:ℝ)+1)+h = 0 → ∃ p : ℝ, 0 < p ∧ p < 1 ∧ Equivalent d f g h (fun n => (1-2*p)*n+N*p) (fun n => p*(1-p)*n*(N+1-n))) := by sorry
end OMA.S_mo_389815
