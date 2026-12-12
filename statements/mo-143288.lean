import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# A factored preconditioner for a shifted graph Laplacian

Source: https://mathoverflow.net/questions/143288 (Jeff)
Formalization by @manolosake.

The question asks for a preconditioner exploiting L = D - S B Sᵀ in
shift-and-invert eigensolves. We use arbitrary dimensions, including the
given 4000000 by 10000000, and the usual undirected weighted Laplacian.
Remove the diagonal of F = S B Sᵀ from both F and D to get the nonnegative
adjacency W and the degrees d. This also permits a nonzero diagonal of F.

K is a two-term approximate inverse. The first conclusion gives its action
using the original factors and diagonal data only. The remaining conclusions
give symmetry, strict positivity, the exact error operator for M = L + cI,
and a sharp coordinatewise error bound. Applying the error to the all-ones
vector computes all worst-case coordinate errors simultaneously.
-/

namespace OMA.S_mo_143288

open Matrix

variable {n : ℕ}

noncomputable def scale (d : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i / (d i + c)

noncomputable def walk (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (c : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  scale d c (W *ᵥ x)

noncomputable def precondition (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (c : ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  scale d c b + walk W d c (scale d c b)

theorem main :
    ∀ (n m : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
      (D : Fin n → ℝ) (c Δ : ℝ), 0 < c → 0 ≤ Δ →
    let F := S * B * Sᵀ
    let W := F - diagonal (fun i => F i i)
    let d := fun i => D i - F i i
    (∀ i j, W i j = W j i) → (∀ i j, 0 ≤ W i j) →
    (∀ i, ∑ j, W i j = d i) → (∀ i, d i ≤ Δ) →
    let M := fun (x : Fin n → ℝ) i => (D i + c) * x i - (S *ᵥ (B *ᵥ (Sᵀ *ᵥ x))) i
    let T := walk W d c
    let K := precondition W d c
    let θ := T (fun j => d j / (d j + c))
    (∀ b i, let u := scale d c b
            K b i = u i + ((S *ᵥ (B *ᵥ (Sᵀ *ᵥ u))) i - F i i * u i) / (d i + c)) ∧
    (∀ b z, b ⬝ᵥ K z = z ⬝ᵥ K b) ∧
    (∀ b, b ≠ 0 → 0 < b ⬝ᵥ K b) ∧
    (∀ x, x - K (M x) = T (T x)) ∧
    (∀ i, IsGreatest {e : ℝ | ∃ x : Fin n → ℝ, (∀ j, |x j| ≤ 1) ∧
        e = |x i - K (M x) i|} (θ i)) ∧
    (∀ i, θ i ≤ (Δ / (Δ + c)) ^ 2) ∧ (Δ / (Δ + c)) ^ 2 < 1 := by
  sorry

end OMA.S_mo_143288
