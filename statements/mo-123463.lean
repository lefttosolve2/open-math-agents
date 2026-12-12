import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Inferring asymptotic behaviour from the dominant pole of the Laplace transform
Source: https://mathoverflow.net/questions/123463
Credit: Eric Foxall (question), @siddsg7 (residue estimates and formalization).

The explicit request is for a general result implying item 2. We give a
sufficient criterion on residue coefficients, component by component. The
question supplies the contour expansion, so its derivation from a particular
delay equation is unnecessary here.

A pole s of order h contributes exp(st) times a polynomial of degree at most
h-1. Split each finite contour sum to the left of σ = x₀-δ into the blocks
in Packet. Add the coefficient costs and take the maximum polynomial order.
Uniformly bounded costs and orders suffice.

* Single terms allow any absolutely summable family of coefficients.
* Symmetric vertical strings s ± i k ω with residues ±a exp(±i k θ)/k
  cost at most 6‖a‖ independently of the cutoff, despite harmonic absolute
  sums. The proof splits at the inverse chord length and telescopes the tail.
* A displacement from r to s can be paid for by 2‖a‖‖s-r‖ at one extra order.
  Thus even strings perturbed by O(1/k) in location and O(1/k²) in the
  residues qualify, provided the points stay in the specified half-plane.

The first two conclusions give a uniform contour estimate and the requested
bound for every 0 < Δ < δ, including an explicit constant. The last conclusion
treats the full limiting question. For near poles, group their contributions
into blocks j whose real parts are at most x₀-2ε_j. The gaps can tend to zero.
P n is the far sum on contour n. Q j n is the near contribution for block j
on that contour, with zero for blocks not yet present. We require convergence
within each near block to G j and summability of the indicated costs.
The proof derives convergence of P from the joint contour convergence.
Take k = m-1 for the leading pole of order m. Its top residue coefficient
c k is the limit, positive when that coefficient is positive. The criterion
does not assert that pole locations and pointwise convergence alone suffice.
-/

namespace OMA.S_mo_123463
open Finset Filter
noncomputable section

def wt (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

def wave (s : ℂ) (t : ℝ) := Complex.exp (s * t)

def phase (x : ℝ) := Complex.exp (x * Complex.I)

/-- One side of a vertical arithmetic progression of poles. -/
def side (a s : ℂ) (ω θ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range n, a * phase (((k : ℝ)+1)*θ) * (wt k : ℂ) *
    wave (s + ((k : ℂ)+1)*ω*Complex.I) t

/-- A finite far-pole residue sum, with a coefficient budget and polynomial order.
The criteria use just the poles, amplitudes, and frequencies. -/
inductive Packet (σ : ℝ) : (ℝ → ℂ) → ℝ → ℕ → Prop where
  | single (a s : ℂ) (hs : s.re ≤ σ) :
      Packet σ (fun t => a * wave s t) ‖a‖ 0
  | dipole (a s r : ℂ) (hs : s.re ≤ σ) (hr : r.re ≤ σ) :
      Packet σ (fun t => a * (wave s t - wave r t)) (2 * ‖a‖ * ‖s-r‖) 1
  | progression (a s : ℂ) (hs : s.re ≤ σ) (ω θ : ℝ) (n : ℕ) :
      Packet σ (fun t => side a s ω θ n t - side a s (-ω) (-θ) n t) (6 * ‖a‖) 0
  | add {f g : ℝ → ℂ} {a b : ℝ} {m n : ℕ} (hf : Packet σ f a m) (hg : Packet σ g b n) :
      Packet σ (fun t => f t + g t) (a+b) (max m n)
  | higher {f : ℝ → ℂ} {a : ℝ} {m : ℕ} (hf : Packet σ f a m) :
      Packet σ (fun t => (t : ℂ) * f t) a (m+1)

/-- Limits use the given contour order. There is no unconditional convergence
assumption and no requirement to identify individual limits of the packets. -/
def Controlled (σ A : ℝ) (d : ℕ) (F : ℝ → ℂ) : Prop :=
  ∃ p : ℕ → ℝ → ℂ,
    (∀ n, ∃ a m, Packet σ (p n) a m ∧ a ≤ A ∧ m ≤ d) ∧
    ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => p n t) atTop (nhds (F t))

def cost (A : ℝ) (d : ℕ) (ε : ℝ) : ℝ :=
  A * (d.factorial : ℝ) / ε^d * Real.exp ε

def normalized (x₀ : ℝ) (k : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t / ((Real.exp (x₀*t) : ℂ) * (t : ℂ)^k)

def principal (x₀ : ℝ) (k : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (x₀*t) : ℂ) * ∑ i ∈ range (k+1), c i * (t : ℂ)^i

def Claim : Prop :=
  (∀ (σ a : ℝ) (m : ℕ) (f : ℝ → ℂ), Packet σ f a m →
    ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ a * (1+t)^m * Real.exp (σ*t)) ∧
  (∀ (x₀ δ A : ℝ) (d : ℕ) (F : ℝ → ℂ), 0 < δ → Controlled (x₀-δ) A d F →
    ∀ t : ℝ, 0 ≤ t →
      ‖F t‖ ≤ A * (1+t)^d * Real.exp ((x₀-δ)*t) ∧
      ∀ Δ : ℝ, 0 < Δ → Δ < δ →
        ‖F t‖ ≤ cost A d Δ * Real.exp ((x₀-δ+Δ)*t)) ∧
  (∀ (x₀ δ A : ℝ) (d k : ℕ) (c : ℕ → ℂ) (X : ℝ → ℂ)
    (P : ℕ → ℝ → ℂ) (Q : ℕ → ℕ → ℝ → ℂ) (G : ℕ → ℝ → ℂ)
    (ε B : ℕ → ℝ) (m : ℕ → ℕ),
    0 < δ →
    (∀ n, ∃ a r, Packet (x₀-δ) (P n) a r ∧ a ≤ A ∧ r ≤ d) →
    (∀ j, 0 < ε j) →
    (∀ j n, ∃ a r, Packet (x₀-2*ε j) (Q j n) a r ∧ a ≤ B j ∧ r ≤ m j) →
    (∀ j t, 0 ≤ t → Tendsto (fun n => Q j n t) atTop (nhds (G j t))) →
    Summable (fun j => cost (B j) (m j) (ε j)) →
    (∀ t, 0 ≤ t →
      Tendsto (fun n => principal x₀ k c t + P n t + ∑' j, Q j n t) atTop (nhds (X t))) →
      Tendsto (normalized x₀ k X) atTop (nhds (c k)))

theorem main : Claim := by
  sorry

end
end OMA.S_mo_123463
