import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Fintype.BigOperators

/-!
# Which symmetric tensors have reproducing kernel primitives?

Source: https://mathoverflow.net/questions/203349
Credit: question and rank-one discussion on MathOverflow by Josh Burby,
proof by @siddsg7. The centering trick is the classical Schoenberg
correspondence between squared Hilbert distances and kernels.

An exact criterion in terms of the null quotient, valid also for varying
rank: collapse each smooth curve of zero α-speed to a point. Seek squared
distances D on the resulting quotient (further identifications are allowed)
with smooth pullback to M × M. Their finite matrices must be nonpositive
on zero-sum vectors. Recover twice α(c′,d′) from the small triangles
with vertices c(s) = d(t), c(s+h) and d(t+h) by the cosine rule, i.e.
the two squared leg lengths minus the squared opposite side, over h².
We use the negative of this expression in the limit below. All tests are on M, so no smooth structure on the quotient is
required. Constancy in one variable suffices by symmetry. This is a global
extension criterion, not a pointwise rank test. In particular null-related
points cannot have inconsistent transverse measurements. The smooth
positive semidefinite tensor y² dx² on the plane fails this test, even
though it is a square of a smooth one-form. In fact, for α = w(y) dx²
the criterion is exactly that w be constant and nonnegative.

Use the curve formulation in the source. For a smooth manifold M take C
to consist of its smooth real-parameter curves. The input α(c,s,d,t) is
the tensor evaluated on c′(s), d′(t) when c(s) = d(t). Smoothness of a
two-point function is tested on pairs of smooth curves. This agrees with
ordinary smoothness by the smooth curve test (Boman) on M × M, taking
the diagonal in the two parameters. The proof works for any family
containing constants. Real symmetric positive semidefinite kernels are
exactly reproducing kernels by Moore–Aronszajn.
-/

namespace OMA.S_mo_203349
open Set
open scoped ContDiff Topology
noncomputable section

abbrev Curve (M : Type) := ℝ → M
abbrev Tensor (M : Type) := Curve M → ℝ → Curve M → ℝ → ℝ
abbrev Plane := ℝ × ℝ
variable {M : Type}

def pull (K : M → M → ℝ) (c d : Curve M) (z : Plane) := K (c z.1) (d z.2)
def d₂ (F : Plane → ℝ) (z : Plane) := deriv (fun t => F (z.1,t)) z.2
def mixed (F : Plane → ℝ) (z : Plane) := deriv (fun s => d₂ F (s,z.2)) z.1
def gram {I : Type} [Fintype I] (K : M → M → ℝ) (p : I → M) (w : I → ℝ) :=
  ∑ i, w i * ∑ j, w j * K (p i) (p j)

def Smooth (C : Set (Curve M)) (K : M → M → ℝ) :=
  ∀ c ∈ C, ∀ d ∈ C, ContDiff ℝ ∞ (pull K c d)
def Primitive (C : Set (Curve M)) (α : Tensor M) :=
  ∃ K : M → M → ℝ, Smooth C K ∧ (∀ x y, K x y = K y x) ∧
    (∀ (I : Type) [Fintype I] (p : I → M) (w : I → ℝ), 0 ≤ gram K p w) ∧
    ∀ c ∈ C, ∀ d ∈ C, ∀ s t, c s = d t → mixed (pull K c d) (s,t) = α c s d t

def difference (F : Plane → ℝ) (s t h : ℝ) :=
  (F (s+h,t+h) - F (s,t+h) - (F (s+h,t) - F (s,t))) / h / h

def NullExtension (C : Set (Curve M)) (α : Tensor M) :=
  ∃ D : M → M → ℝ, Smooth C D ∧ (∀ x y, D x y = D y x) ∧ (∀ x, D x x = 0) ∧
    (∀ x y, 0 ≤ D x y) ∧
    (∀ (I : Type) [Fintype I] (p : I → M) (w : I → ℝ),
      (∑ i, w i) = 0 → gram D p w ≤ 0) ∧
    (∀ c ∈ C, (∀ t, α c t c t = 0) → ∀ s t x, D (c s) x = D (c t) x) ∧
    ∀ c ∈ C, ∀ d ∈ C, ∀ s t, c s = d t →
      Filter.Tendsto (difference (pull D c d) s t) (𝓝[>] 0) (𝓝 (-2 * α c s d t))

def weighted (w : ℝ → ℝ) : Tensor Plane := fun c s d t =>
  w (c s).2 * deriv (fun r => (c r).1) s * deriv (fun r => (d r).1) t

def smoothCurves : Set (Curve Plane) := {c | ContDiff ℝ ∞ c}

def Claim : Prop :=
  (∀ (X : Type) (C : Set (Curve X)), (∀ x, (fun _ => x) ∈ C) →
    ∀ α : Tensor X, Primitive C α ↔ NullExtension C α) ∧
  (∀ w : ℝ → ℝ, Primitive smoothCurves (weighted w) ↔
    ∃ a : ℝ, 0 ≤ a ∧ ∀ y, w y = a) ∧
  (∀ (c : Curve Plane) s, 0 ≤ weighted (fun y => y^2) c s c s) ∧
  ¬ Primitive smoothCurves (weighted (fun y => y^2))

end
theorem main : Claim := by
  sorry
end OMA.S_mo_203349
