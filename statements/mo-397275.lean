import Mathlib

/-!
# Discrete-time Feynman-Kac formula on the lattice Z^d
Source: https://mathoverflow.net/questions/397275
Question 1 asks for the discrete-time analogue of the Feynman-Kac formula (what plays the role of
exp(-t(-Delta+V)) on the left and of the Wiener-measure expectation on the right).
Here the discrete-time Schroedinger step on Z^d is `T f (x) = exp(-V x) * (average of f over the 2d
neighbours of x)`, and the claim is that the n-th power of `T` is given by an expectation over the
uniform measure on the 2d^n nearest-neighbour paths (simple random walk of n steps started at x):
`T^n f (x) = E_x [ exp(-sum_{k<n} V(X_k)) f(X_n) ]`.  Taking f an indicator gives the kernel
`T^n(x,y)`, the analogue of the conditioned-path formula.
-/

namespace OMA.S_mo_397275

/-- A nearest-neighbour step of the lattice Z^d: a coordinate direction and a sign. -/
abbrev Dir (d : ℕ) := Fin d × Bool

/-- The step vector of a direction. -/
def step {d : ℕ} (e : Dir d) : Fin d → ℤ := Pi.single e.1 (if e.2 then 1 else -1)

/-- One step of the discrete Schroedinger semigroup: multiply by `exp(-V)` after averaging over
the `2d` neighbours. -/
noncomputable def T {d : ℕ} (V : (Fin d → ℤ) → ℝ) (f : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ :=
  fun x => Real.exp (-V x) * ((1 / (2 * (d : ℝ))) * ∑ e : Dir d, f (x + step e))

/-- Position after `k` steps of the path `s` started at `x`. -/
def pos {d n : ℕ} (x : Fin d → ℤ) (s : Fin n → Dir d) (k : ℕ) : Fin d → ℤ :=
  x + ∑ j : Fin n, if j.val < k then step (s j) else 0

theorem main : ∀ (d : ℕ) (V : (Fin d → ℤ) → ℝ) (f : (Fin d → ℤ) → ℝ) (n : ℕ) (x : Fin d → ℤ),
    (T V)^[n] f x =
      (1 / (2 * (d : ℝ)) ^ n) *
        ∑ s : Fin n → Dir d,
          (∏ k : Fin n, Real.exp (-V (pos x s k.val))) * f (pos x s n) := by
  sorry

end OMA.S_mo_397275
