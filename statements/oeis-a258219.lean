import Mathlib

/-!
# OEIS A258219: Bala's conjecture on the column generating functions (a Riccati equation and a Stieltjes fraction)

Source: https://oeis.org/A258219, revision 30 (August 15, 2022), Alois P. Heinz; the conjecture
is by Peter Bala (July 28, 2022). A(n,k) is the sum over all Dyck paths of semilength n of the product over all
peaks p of (x_p + k*y_p)/y_p, where (x_p, y_p) are the coordinates of p; a Dyck path of
semilength n goes from (0,0) to (2n,0) with steps U=(1,1) and D=(1,-1) and never goes below the
x-axis, and a peak is a lattice point visited between two consecutive steps UD. The entry
conjectures that for every k >= 0 the generating function G(k,x) = sum_n A(n,k) x^n of the k-th column satisfies the Riccati
differential equation 2*x^2*G' + 1 + (k*x - 1)*G + x*G^2 = 0, and G(k,x) is the continued
fraction 1/(1 - (k+1)*x/(1 - 3*x/(1 - (k+3)*x/(1 - 5*x/(1 - (k+5)*x/(1 - 7*x/(1 - ...))))))) of
Stieltjes type, as formal power series: every coefficient of G(k,x) is the eventual value of the
same coefficient of the convergents.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Astra and other OpenAI models, formalized and checked with Claude.
-/

open PowerSeries

namespace OMA.S_oeis_a258219

/-- All step sequences of length `L`; `true` is an up step U = (1,1), `false` a down step
D = (1,-1). -/
def words (L : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin L → Bool)).image List.ofFn

/-- The height (y-coordinate) of the lattice point reached after the first `i` steps. -/
def height (w : List Bool) (i : ℕ) : ℤ :=
  ((w.take i).count true : ℤ) - ((w.take i).count false : ℤ)

/-- `w` is a Dyck path of semilength `n`: a path from (0,0) to (2n,0) with steps U, D
that never goes below the x-axis. -/
abbrev IsDyckPath (n : ℕ) (w : List Bool) : Prop :=
  w.length = 2 * n ∧ (∀ i ≤ 2 * n, 0 ≤ height w i) ∧ height w (2 * n) = 0

/-- The peaks of `w`, indexed by `j` with step `j` equal to U and step `j + 1` equal to D;
the peak is the lattice point `(j + 1, height w (j + 1))` visited between these two steps. -/
def peaks (w : List Bool) : Finset ℕ :=
  (Finset.range w.length).filter (fun j => w[j]? = some true ∧ w[j + 1]? = some false)

/-- The product over all peaks `p` of `(x_p + k * y_p) / y_p`. -/
def peakWeight (k : ℕ) (w : List Bool) : ℚ :=
  ∏ j ∈ peaks w,
    (((j + 1 : ℕ) : ℚ) + (k : ℚ) * (height w (j + 1) : ℚ)) / (height w (j + 1) : ℚ)

/-- The entry `A(n,k)` of A258219. -/
def A (n k : ℕ) : ℚ :=
  ∑ w ∈ (words (2 * n)).filter (IsDyckPath n), peakWeight k w

/-- The generating function of the `k`-th column. -/
noncomputable def G (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => A n k

/-- The Stieltjes coefficients `k+1, 3, k+3, 5, k+5, 7, ...`. -/
def alpha (k i : ℕ) : ℚ :=
  if i % 2 = 0 then (k : ℚ) + i + 1 else (i : ℚ) + 2

/-- `convergent k i m` is the continued fraction
`1/(1 - alpha_i x/(1 - alpha_(i+1) x/(... /(1 - alpha_(i+m-1) x))))` with `m` levels. -/
noncomputable def convergent (k : ℕ) : ℕ → ℕ → ℚ⟦X⟧
  | _, 0 => 1
  | i, m + 1 => (1 - C (alpha k i) * X * convergent k (i + 1) m)⁻¹

theorem main : ∀ k : ℕ,
    2 * X ^ 2 * d⁄dX ℚ (G k) + 1 + (C (k : ℚ) * X - 1) * G k + X * G k ^ 2 = 0 ∧
    ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, coeff n (convergent k 0 m) = coeff n (G k) := by
  sorry

end OMA.S_oeis_a258219
