import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform cancellation test for the critical-line sum

Source: H A Helfgott, https://mathoverflow.net/questions/485682
Credit: @siddsg7

Under RH(T) the input is the given list of signed ordinates, with multiplicity.
The result works for **every** such list, even without using that they come
from zeta. Take log x = A+t for 0 ≤ t ≤ D. The maximum of the computed
magnitudes over the grid differs from the supremum of |S_T(x)| / √x
by at most the explicit error below. Thus a small computed maximum proves
uniform cancellation, while a large one exhibits a witness. There is no
assumption of a particular amount of cancellation.

The inner sum over j has phase 2πjk/N since the spacing is 2πL/N.
Compute the K arrays of bucket sums in one pass, then use K length-N FFTs
and combine pointwise. For L ≥ 2D one only needs k ≤ N. Arithmetic cost
is O(K(n+N log N)) with radix two. For example take L = 2D for D > 0,
K so that W exp(1/2) 2^(-K) ≤ ε/2 with W the sum of reciprocal norms,
and N a power of two above max(2TL,4πLn/ε). This gives additive error ≤ ε
at nearly linear cost for fixed accuracy and logarithmic D and T = O(n).
The theorem proves the exact transform certificate. In numerical use add
any certified rounding radius on the outputs to the error. No execution
at a particular height or complexity bound for floating point is claimed.
-/
namespace OMA.S_mo_485682

open Complex Finset
noncomputable section

def rho (u : ℝ) : ℂ := 1 / 2 + I * u

def phase (u : ℝ) : ℂ := Complex.exp (I * u)

def spacing (L : ℝ) (N : ℕ) : ℝ := 2 * Real.pi * L / N

def bin (T L u : ℝ) : ℕ := ⌊(u + T) * L⌋₊

def offset (T L u : ℝ) : ℝ := u + T - bin T L u / L

variable {n : ℕ}

def S (g : Fin n → ℝ) (x : ℝ) : ℂ :=
  ∑ i, (x : ℂ) ^ (rho (g i)) / rho (g i)

def bucket (g : Fin n → ℝ) (A T L : ℝ) (m j : ℕ) : ℂ :=
  ∑ i with bin T L (g i) = j,
    (phase (g i * A) / rho (g i)) * (I * offset T L (g i)) ^ m

def output (g : Fin n → ℝ) (A T L : ℝ) (N K k : ℕ) : ℂ :=
  let t := (k : ℝ) * spacing L N
  phase (-T * t) * ∑ m ∈ range K, ((t : ℂ) ^ m / m.factorial) *
    ∑ j ∈ range N, bucket g A T L m j * phase (j / L * t)

def budget (g : Fin n → ℝ) (D L : ℝ) (N K : ℕ) : ℝ :=
  n * spacing L N + (∑ i, 1 / ‖rho (g i)‖) * ((D / L) ^ K * Real.exp (D / L))

def Certificate : Prop :=
  ∀ (n : ℕ) (g : Fin n → ℝ) (A D T L : ℝ) (N K : ℕ),
    0 ≤ D → 0 < L → 0 < N → 2 * T * L < N → (∀ i, |g i| ≤ T) →
    let gap := fun (t : ℝ) (k : ℕ) =>
      |‖S g (Real.exp (A+t))‖ / Real.sqrt (Real.exp (A+t)) - ‖output g A T L N K k‖|
    let J := ⌊D / spacing L N⌋₊
    (∀ t ∈ Set.Icc (0 : ℝ) D, ∃ k ≤ J, gap t k ≤ budget g D L N K) ∧
    (∀ k ≤ J, ∃ t ∈ Set.Icc (0 : ℝ) D, gap t k ≤ budget g D L N K)

/-- Arbitrary additive accuracy with radix-two transforms and L = 2D. -/
def Precision : Prop :=
  ∀ (n : ℕ) (g : Fin n → ℝ) (D T ε : ℝ), 0 < D → 0 < ε →
    ∃ r K : ℕ, 2 * T * (2 * D) < ((2 ^ r : ℕ) : ℝ) ∧ budget g D (2 * D) (2 ^ r) K ≤ ε

def Claim : Prop := Certificate ∧ Precision

theorem main : Claim := by
  sorry

end
end OMA.S_mo_485682
