import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Explicit directional representation near a rank-one irregular singularity

Source: 0x11111, https://mathoverflow.net/questions/467389
Credit: @siddsg7

Let A = diag(a), D = diag(B). For f' = (A/t² + B/t)f write
f = g exp(-A/t) t^D as in the question. Differentiating the diagonal
factor on the right gives t²g' = Ag - gA + t(Bg - gD). We take the usual
fundamental solution with leading coefficient I. Equating coefficients
of t^(n+1) gives exactly FormalGauge. The constant equation AI = IA
is automatic. First solve for off-diagonal entries at level n+1, then
use the diagonal equations one level later. This determines every entry.

We use the directional Borel summability given in the question, on any
ray xu, x ≥ 0, where the indicated Laplace integral converges absolutely.
BorelSum specifies this convention pointwise at t. The analytic continuation
of the Borel transform is an existential witness in that definition. The
representation below eliminates this witness, using only a, B, t and u.

For each entry, start with c(k) equal to the computed formal coefficient,
hence the kth derivative at zero of its Borel transform. For z = xu and
N subdivisions, replace every c(k) simultaneously by
  ∑_{m≥0} (z/N)^m c(m+k) / m!
and repeat N times. Take the zeroth entry. At each fixed z, for every
sufficiently large N all the sums converge and the result is independent
of N. Integrate that stabilized value against (u/t) exp(-xu/t) on x > 0.
This is a pointwise representation by convergent sums and a quadrature.
No expansion of g converging at the singularity is needed.
-/

namespace OMA.S_mo_467389
open Filter Metric Set MeasureTheory
open scoped Topology
noncomputable section

abbrev Rows (d : ℕ) := Fin d → Fin d → ℂ
variable {d : ℕ}

def eye (d : ℕ) : Rows d := fun i j => if i = j then 1 else 0

def rhs (B H : Rows d) (n : ℕ) (i j : Fin d) : ℂ :=
  n * H i j - (∑ k, B i k * H k j) + H i j * B j j

def FormalGauge (a : Fin d → ℂ) (B : Rows d) (H : ℕ → Rows d) : Prop :=
  H 0 = eye d ∧ ∀ n i j, (a i - a j) * H (n+1) i j = rhs B (H n) n i j

-- Only distinct indices are used in this quotient.
def off (a : Fin d → ℂ) (B H : Rows d) (n : ℕ) (i j : Fin d) : ℂ :=
  rhs B H n i j / (a i - a j)

def advance (a : Fin d → ℂ) (B H : Rows d) (n : ℕ) (i j : Fin d) : ℂ :=
  if i = j then
    (∑ k ∈ Finset.univ.erase i, B i k * off a B H n k i) / ((n:ℂ) + 1)
  else off a B H n i j

def coeff (a : Fin d → ℂ) (B : Rows d) : ℕ → Rows d
  | 0 => eye d
  | n+1 => advance a B (coeff a B n) n

def summand (h : ℂ) (c : ℕ → ℂ) (k m : ℕ) : ℂ :=
  (m.factorial : ℂ)⁻¹ • h ^ m • c (m + k)

def jet (c : ℕ → ℂ) (h : ℂ) : ℕ → ℕ → ℂ
  | 0 => c
  | r+1 => fun k => ∑' m, summand h (jet c h r) k m

def value (c : ℕ → ℂ) (z : ℂ) (N : ℕ) : ℂ := jet c (z / N) N 0

def recovered (c : ℕ → ℂ) (z : ℂ) : ℂ := limUnder atTop (value c z)

-- Require actual summability at every step of every sufficiently fine grid.
def Stable (c : ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ᶠ N : ℕ in atTop, value c z N = recovered c z ∧
    ∀ r < N, ∀ k, Summable (summand (z / N) (jet c (z / N) r) k)

def laplace (t u : ℂ) (F : ℂ → ℂ) (x : ℝ) : ℂ :=
  (u / t) * Complex.exp (-((x:ℂ) * u / t)) * F (x * u)

def BorelSum (t u : ℂ) (c : ℕ → ℂ) (g : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ x : ℝ, 0 ≤ x → AnalyticAt ℂ F (x * u)) ∧
    (∀ k : ℕ, iteratedDeriv k F 0 = c k) ∧
    IntegrableOn (laplace t u F) (Ioi 0) ∧ g = ∫ x in Ioi 0, laplace t u F x

def Claim : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℂ) (B : Rows d), Function.Injective a →
    FormalGauge a B (coeff a B) ∧
    ∀ (H : ℕ → Rows d) (t u : ℂ) (G : Rows d), FormalGauge a B H → 0 < (u / t).re →
      (∀ i j, BorelSum t u (fun n => H n i j) (G i j)) →
      H = coeff a B ∧ ∀ i j,
        let c := fun n => coeff a B n i j
        (∀ x : ℝ, 0 ≤ x → Stable c (x * u)) ∧
        IntegrableOn (laplace t u (recovered c)) (Ioi 0) ∧
        G i j = ∫ x in Ioi 0, laplace t u (recovered c) x

theorem main : Claim := by
  sorry

end
end OMA.S_mo_467389
