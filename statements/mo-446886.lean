import Mathlib
/-! # Ramanujan's pi formulas with a twist (nine years later)
https://mathoverflow.net/questions/446886 -/
namespace OMA.S_mo_446886
open PowerSeries
noncomputable def K (r : ℝ) (m k : ℕ) : ℝ := (Nat.centralBinom m : ℝ) * r^(m-k) * (m.choose k : ℝ) / Nat.centralBinom k
noncomputable def T (p : ℕ) (r : ℝ) (s : ℕ → ℝ) : PowerSeries ℝ :=
  mk fun m => ∑ n ∈ Finset.range (m+1), K r m (p*n) * s n
/-- Taylor expansion of (1 - t X)^(-a), via its rising-factorial coefficients. -/
noncomputable def negPowCoeff (a t : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (a+j)*t/(j+1)*negPowCoeff a t j
/-- The coefficientwise (formal Taylor series) version of Method 2. With
X=1/(β+4r), u=1-4rX, one has 1/β=X/u. The right side expands
u^(-1/2) times the original weighted series at (X/u)^p. -/
theorem main : ∀ (p : ℕ), 0 < p → ∀ (r A B : ℝ) (s : ℕ → ℝ),
  let F := T p r s
  (1 - C (4*r) * X) * (C (A / p) * X * derivative ℝ F + C B * F) - C (2*r*(A/p-2*B)) * X * F =
    mk (fun m => ∑ n ∈ Finset.range (m+1), if p*n ≤ m then
      negPowCoeff ((p*n:ℕ) + (1/2:ℝ)) (4*r) (m-p*n) * ((A*n+B)*s n) else 0) := by sorry
end OMA.S_mo_446886
