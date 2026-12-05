import Mathlib
/-! # When the square root of integral operator becomes also integral operator (with continuous kernel)?
https://mathoverflow.net/questions/346534

We use the atomic weighted sequence model of real L² on the one-point compactification of ℕ, with no mass at infinity. Operators are specified on coordinates. -/
namespace OMA.S_mo_346534
open Filter Topology
abbrev X := WithTop ℕ
noncomputable def w (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n+1)
def SqInt (f : ℕ → ℝ) : Prop := Summable (fun n => w n * (f n)^2)
def Represents (K : X × X → ℝ) (A : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ f, SqInt f → ∀ n : ℕ, HasSum (fun m : ℕ => w m * K (n,m) * f m) (A f n)
/-- A positive diagonal operator with null diagonal is compact and self-adjoint on weighted ℓ²; its positive square root acts by the entrywise square roots. -/
theorem main : ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
    (∃ K : X × X → ℝ, Continuous K ∧ Represents K (fun f n => d n * f n)) ∧
    ¬ ∃ L : X × X → ℝ, Continuous L ∧ Represents L (fun f n => Real.sqrt (d n) * f n) := by sorry
end OMA.S_mo_346534
