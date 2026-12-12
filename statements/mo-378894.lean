import Mathlib

/-!
# A certified expansion for the minimum identity norm

Source: https://mathoverflow.net/questions/378894 (I. Pinelis)
Credit: @czm111111

Write n = m + 2. We represent Q by its transpose U, an orthogonal
linear isometry. Thus its first two columns in the question are
specified by U c = e₀ and U d = e₁. The first two rows are U e₀
and U e₁, so the source norm is the one-norm of U (x e₀ + y e₁).

The formula uses only finite minima and maxima at each order k.
Reflect c and d successively into the two coordinate axes. Append
two more reflections whose normals have zero first two entries
and are sampled on a dyadic grid. Zero gives the identity.
Each trial is an actual completion. Evaluate the one-norm on
the same mesh of the upper half of the unit one-norm diamond.

The answer is the initial reciprocal plus a series of successive
differences. A uniform error bound is given after each finite
stage, including when the residual directions are dependent.
-/

noncomputable section

namespace OMA.S_mo_378894

open scoped RealInnerProductSpace

abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin (m+2))
abbrev Ortho (m : ℕ) := V m ≃ₗᵢ[ℝ] V m

variable {m : ℕ}

def axis (i : Fin (m+2)) : V m := EuclideanSpace.single i 1

def plane (m : ℕ) (x y : ℝ) : V m := x • axis 0 + y • axis 1

def oneNorm (v : V m) : ℝ := ∑ i, |v i|

def Rows (c d : V m) (U : Ortho m) := U c = axis 0 ∧ U d = axis 1

def Optimal (c d : V m) (r : ℝ) : Prop :=
  (∃ U, Rows c d U ∧ ∀ x y, oneNorm (U (plane m x y)) ≤ 1 → |x| + |y| ≤ r) ∧
  (∀ U, Rows c d U → ∃ x y, oneNorm (U (plane m x y)) ≤ 1 ∧ r ≤ |x| + |y|)

def mirror (v : V m) : Ortho m := (ℝ ∙ v)ᗮ.reflection

def start (c d : V m) : Ortho m :=
  let H := mirror (c - axis 0)
  H.trans (mirror (H d - axis 1))

def trial (c d : V m) (u v : V m) : Ortho m :=
  ((start c d).trans (mirror u)).trans (mirror v)

def gain (U : Ortho m) (t : ℝ) : ℝ :=
  oneNorm (U (plane m t (1 - |t|)))

abbrev Digit (k : ℕ) := Fin (2 * 2^k + 1)
abbrev Code (m k : ℕ) := Fin (m+2) → Digit k

def step (k : ℕ) : ℝ := 1 / 2^k

def coord {k : ℕ} (i : Digit k) : ℝ := (i.val : ℝ) / 2^k - 1

def direction {k : ℕ} (z : Code m k) : V m :=
  NormedSpace.normalize (WithLp.toLp 2 fun i =>
    if i = 0 ∨ i = 1 then (0 : ℝ) else coord (z i))

def approx (c d : V m) (k : ℕ) : ℝ :=
  (⨆ z : Code m k × Code m k, ⨅ j : Digit k,
    gain (trial c d (direction z.1) (direction z.2)) (coord j))⁻¹

theorem main :
    ∀ {m : ℕ} (c d : V m), ‖c‖ = 1 → ‖d‖ = 1 → ⟪c, d⟫ = 0 →
      (∀ k (z w : Code m k), Rows c d (trial c d (direction z) (direction w))) ∧
      ∃ r : ℝ, Optimal c d r ∧
        (∀ k, |approx c d k - r| ≤ 64 * (m + 2 : ℝ)^2 * step k) ∧
        HasSum (fun k => approx c d (k+1) - approx c d k) (r - approx c d 0) := by
  sorry

end OMA.S_mo_378894

end
