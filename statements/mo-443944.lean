import Mathlib

/-!
# L² Robin data need not give H² regularity on a smooth annulus

Lozio
Source https://mathoverflow.net/questions/443944 by monotone operator.

A negative answer to both questions, since the identity matrix is
smooth, symmetric and uniformly elliptic. Use the round planar annulus
exp(-1) < r < 1 and s = 1 + log r. Dirichlet data are zero at s = 0.
At s = 1 the outward normal derivative is the s derivative.

We use the Fourier definition of the Sobolev spaces in these coordinates.
The coefficients u k s multiply cos(4^k θ), with every unlisted mode
zero. The positive frequencies are distinct. The smooth coordinate change
on the closed annulus preserves Sobolev membership. In these coordinates
area has weight exp(2(s-1)), bounded above and below by positive constants.
Thus square summability of unweighted masses tests L². Parseval gives
the H¹ gradient energy below up to the common factor π. For H² one must
also sum the squared ss, sθ and θθ derivatives. We require smooth radial
profiles, so all these tests use ordinary one-dimensional derivatives.

We seek a harmonic example, so the interior forcing f in -Δu+u=f
is u itself. The mass terms cancel in the weak identity. We test every
mode against every C¹ radial test with zero inner trace. These tests
suffice by linearity and density, with all sine and unlisted cosine
equations identically zero. The Robin coefficients are g k.
-/

namespace OMA.S_mo_443944

noncomputable def freq (k : ℕ) : ℝ := 4 ^ k

noncomputable def mass (v : ℝ → ℝ) : ℝ := ∫ s in (0:ℝ)..1, v s ^ 2

noncomputable def energy (k : ℕ) (v : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, deriv v s ^ 2 + freq k ^ 2 * v s ^ 2

noncomputable def second (k : ℕ) (v : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, deriv (deriv v) s ^ 2 +
    freq k ^ 2 * deriv v s ^ 2 + freq k ^ 4 * v s ^ 2

def WeakMode (k : ℕ) (v : ℝ → ℝ) (g : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 →
    (∫ s in (0:ℝ)..1, deriv v s * deriv φ s + freq k ^ 2 * v s * φ s) +
      v 1 * φ 1 = g * φ 1

theorem main :
    ∃ (u : ℕ → ℝ → ℝ) (g : ℕ → ℝ),
      (∀ k, ContDiff ℝ 2 (u k) ∧ u k 0 = 0 ∧
        (∀ s, deriv (deriv (u k)) s = freq k ^ 2 * u k s) ∧
        deriv (u k) 1 + u k 1 = g k ∧ WeakMode k (u k) (g k)) ∧
      Summable (fun k => mass (u k)) ∧
      Summable (fun k => energy k (u k)) ∧
      Summable (fun k => g k ^ 2) ∧
      (∀ q : ℝ, 0 ≤ q → q < 2 → Summable (fun k => q ^ k * |g k|)) ∧
      ¬ Summable (fun k => second k (u k)) := by
  sorry

end OMA.S_mo_443944
