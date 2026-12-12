import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Which exceptional sets can occur in Egorov's theorem?

Source https://mathoverflow.net/questions/65029 by Acky.
Formalization and proof by @kimihiro64.

Use measurable versions on the line, with convergence and equality of
representatives required only on I. This includes the smooth and L¹ case.
Use the cofinal budgets 1/(m+1) and index the error levels by k+1.
The isolated points form a discrete subset D of the interval.

1. For the literal tail unions in the question, D is attainable exactly
   when it is null and the complement admits an increasing exhaustion by
   uniform Cauchy sets. No topology on the pieces is required.
2. For nested closed exceptions off which convergence is uniform, D must
   be finite and convergence must be uniformly Cauchy on every compact set
   disjoint from D in I. Conversely one can use closed neighborhoods,
   even intervals when D is a singleton.
3. If particular sets E m are required to equal the literal unions, test
   the complement for uniform Cauchy convergence and each x in E m outside
   D for a single tail containing x, contained in E m and within budget.
   This test uses the pointwise limit wherever forced by convergence.
   It applies in particular to prescribed nested closed intervals.

The second clause permits enlarging the error sets. The third addresses
the stronger equality requirement without assuming that a union is closed.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OMA.S_mo_65029

def tol (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

def tail (I : Set ℝ) (u : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (k N : ℕ) : Set ℝ :=
  {x ∈ I | ∃ i ≥ N, tol k ≤ |u i x - g x|}

def bad (I : Set ℝ) (u : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (r : ℕ → ℕ) : Set ℝ :=
  ⋃ k, tail I u g k (r k)

def Raw (I : Set ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᵐ x ∂volume, x ∈ I → g x = f x) ∧
    ∃ r : ℕ → ℕ → ℕ, Antitone (fun m => bad I u g (r m)) ∧
      (∀ m, volume (bad I u g (r m)) < ENNReal.ofReal (tol m) ∧
        ∀ k, volume (tail I u g k (r m k)) < ENNReal.ofReal (tol m / 2^(k+1))) ∧
      (⋂ m, bad I u g (r m)) = D

def ClosedExceptions (I : Set ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᵐ x ∂volume, x ∈ I → g x = f x) ∧
    ∃ E : ℕ → Set ℝ, Antitone E ∧
      (∀ m, E m ⊆ I ∧ IsClosed (E m) ∧ TendstoUniformlyOn u g atTop (I \ E m)) ∧
      (⋂ m, E m) = D ∧ Tendsto (fun m => volume (E m)) atTop (𝓝 0) ∧
      (∀ p : ℝ, D = {p} → ∀ m, ∃ l r : ℝ, E m = Icc l r)

def fits (I : Set ℝ) (u : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (m k : ℕ) (B : Set ℝ) (i : ℕ) : Prop :=
  tail I u g k i ⊆ B ∧ volume (tail I u g k i) < ENNReal.ofReal (tol m / 2^(k+1))

def Realizes (I : Set ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (E : ℕ → Set ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᵐ x ∂volume, x ∈ I → g x = f x) ∧
    ∃ r : ℕ → ℕ → ℕ, ∀ m, bad I u g (r m) = E m ∧
      ∀ k, volume (tail I u g k (r m k)) < ENNReal.ofReal (tol m / 2^(k+1))

def pointLimit (u : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := limUnder atTop (fun n => u n x)

def Reachable (I : Set ℝ) (u : ℕ → ℝ → ℝ) (D : Set ℝ) (E : ℕ → Set ℝ) : Prop :=
  ∀ m, UniformCauchySeqOn u atTop (I \ E m) ∧
    ∀ x ∈ E m \ D, ∃ k i, x ∈ tail I u (pointLimit u) k i ∧
      fits I u (pointLimit u) m k (E m) i

theorem main :
    ∀ (a b : ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ),
    (∀ n, StronglyMeasurable (u n)) → StronglyMeasurable f →
    (∀ᵐ x ∂volume, x ∈ Icc a b → Tendsto (fun n => u n x) atTop (𝓝 (f x))) →
    D ⊆ Icc a b → IsDiscrete D →
    (Raw (Icc a b) u f D ↔ volume D = 0 ∧ ∃ A : ℕ → Set ℝ, Monotone A ∧
      (⋃ m, A m) = Icc a b \ D ∧ ∀ m, UniformCauchySeqOn u atTop (A m)) ∧
    (ClosedExceptions (Icc a b) u f D ↔
      D.Finite ∧ ∀ K ⊆ Icc a b \ D, IsCompact K → UniformCauchySeqOn u atTop K) ∧
    (volume D = 0 → ∀ E : ℕ → Set ℝ, Antitone E → (⋂ m, E m) = D →
      (∀ m, volume (E m) < ENNReal.ofReal (tol m)) →
      (Realizes (Icc a b) u f E ↔ Reachable (Icc a b) u D E)) := by sorry

end OMA.S_mo_65029
end
