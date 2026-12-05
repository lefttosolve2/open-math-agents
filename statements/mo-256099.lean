import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Is the determinant a Hochschild coboundary?

Source: https://mathoverflow.net/questions/256099

For `n > 2`, the source asks whether there exists an associative unital `ℂ`-algebra structure on
`ℂ^n` such that the determinant `n`-form `D : (ℂ^n)^n → ℂ` is a Hochschild coboundary `δ β` of
some `(n - 1)`-linear form `β : (ℂ^n)^{n-1} → ℂ` (in dual / cyclic Hochschild cohomology
`C^*(A, A^*)`, where `(δ f)(a_0, ..., a_k) = ∑_{i=0}^{k-1} (-1)^i f(..., a_i a_{i+1}, ...) +
(-1)^k f(a_k a_0, a_1, ..., a_{k-1})`).

The answer is negative for every `n > 2`: for any associative multiplication, `δ² = 0`, whereas
evaluating `δ(det)` on the `(n + 1)`-tuple `(1, 1, v_2, ..., v_n)` extending the unit `1` to a
basis `(1, v_2, ..., v_n)` of `ℂ^n` yields `(+1 - 1 + 0 - 1) · det(1, v_2, ..., v_n) =
-det(1, v_2, ..., v_n) ≠ 0`, so `det` is never even a Hochschild cocycle.

Conventions:
* `n = k + 1` with `2 ≤ k` encodes `n > 2`, with `ℂ^n` represented as `Fin (k + 1) → ℂ`.
* An associative unital `ℂ`-algebra structure on `Fin (k + 1) → ℂ` compatible with its standard
  vector space structure is given by a `ℂ`-bilinear associative multiplication `mul` with two-sided
  unit `one`.
* The determinant `n`-form is `Matrix.det : (Fin (k + 1) → Fin (k + 1) → ℂ) → ℂ`.
-/

namespace OMA.S_mo_256099

/-- The `i`-th Hochschild face operator on `(k + 1)`-tuples in an algebra with multiplication `mul`,
multiplying adjacent entries `(i, i + 1)` for `i < k` and cyclically multiplying `(k, 0)` for
`i = k`. -/
def hochschildFace {A : Type*} (mul : A → A → A) {k : ℕ} (i : Fin (k + 1)) (a : Fin (k + 1) → A) :
    Fin k → A :=
  fun t =>
    if hi : i.val < k then
      if ht : t.val < i.val then a ⟨t.val, by omega⟩
      else if ht' : t.val = i.val then mul (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩)
      else a ⟨t.val + 1, by omega⟩
    else
      if ht0 : t.val = 0 then mul (a ⟨k, by omega⟩) (a ⟨0, by omega⟩)
      else a ⟨t.val, by omega⟩

/-- The dual (cyclic) Hochschild coboundary mapping a `k`-linear form `f : (Fin k → A) → ℂ`
to a `(k + 1)`-linear form `(Fin (k + 1) → A) → ℂ`. -/
def hochschildCoboundary {A : Type*} (mul : A → A → A) {k : ℕ}
    (f : (Fin k → A) → ℂ) (a : Fin (k + 1) → A) : ℂ :=
  ∑ i : Fin (k + 1), ((-1 : ℂ) ^ i.val) * f (hochschildFace mul i a)

/-- Does there exist a dimension `n = k + 1 > 2` (i.e. `k ≥ 2`) and an associative unital
`ℂ`-algebra structure on `ℂ^n` such that the determinant `n`-form is a Hochschild coboundary
`δ β` of some `(n - 1)`-linear form `β`? -/
theorem main :
    ∃ k : ℕ, 2 ≤ k ∧
      ∃ (mul : (Fin (k + 1) → ℂ) → (Fin (k + 1) → ℂ) → (Fin (k + 1) → ℂ))
        (one : Fin (k + 1) → ℂ),
        (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x, mul one x = x) ∧
        (∀ x, mul x one = x) ∧
        (∀ x y z, mul (x + y) z = mul x z + mul y z) ∧
        (∀ x y z, mul x (y + z) = mul x y + mul x z) ∧
        (∀ (c : ℂ) x y, mul (c • x) y = c • mul x y) ∧
        (∀ (c : ℂ) x y, mul x (c • y) = c • mul x y) ∧
        ∃ β : MultilinearMap ℂ (fun _ : Fin k => Fin (k + 1) → ℂ) ℂ,
          ∀ a : Fin (k + 1) → (Fin (k + 1) → ℂ),
            hochschildCoboundary mul (fun v => β v) a = Matrix.det a := by
  sorry

end OMA.S_mo_256099
