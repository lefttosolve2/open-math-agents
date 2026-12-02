import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tight offspring distributions with non-tight bounded-time birth counts

MathOverflow question https://mathoverflow.net/questions/499037/probability-mass-control-of-branching-processes

Let J have probability 2^(-j-1) of taking the value j. For each cap n, take
offspring L_n = min(n, 2^(4J)), and take independent uniform lifetimes on (0,1).
Use independent copies of the offspring-lifetime pair at all vertices. At the
end of its lifetime a vertex gives birth to all its children together. The
bound L_n ≤ 2^(4J) proves uniform tightness of the offspring laws.

Each fixed cap gives a nonexplosive process. There are at most n^d potential
paths to generation d. Along each path the d parent lifetimes are independent.
For n > 0, the exponential Markov inequality at parameter 2n gives the
probability bound exp(2nT) / 2^d for any generation-d birth by time T, after
summing over paths. A vertex has at most n children, so infinitely many births
by T would require arbitrarily large generations by T. The bound tends to zero.
For n = 0 the population consists solely of the root. A common countable
independent array can assign marks to potential vertices, so the bound applies
even to potential paths whose vertices do not exist.

The birth counts by time one fail uniform tightness. In generation k call a
vertex qualified if its offspring is at least m_k = 2^(4(k+2)) and its lifetime
is at most b_k = 2^(-k-1). Its qualification probability, when the cap allows,
is q_k = 2^(-k-2) b_k. Starting from a qualified vertex in generation k, search
only its first m_k children for a qualified continuation. For any prescribed
total depth d allowed by the cap, induct backwards on the remaining depth.
The chance of a qualified continuation starting at generation k is at least
q_k/2, counting the qualification of the starting vertex. For the induction,
if the child chance is p ≥ q_(k+1)/2, the identity
m_k q_(k+1)/2 = 2^(2k+2) gives m_k p ≥ 1. Bernoulli's inequality gives
(1-p)^m_k ≤ 1/(1+m_k p) ≤ 1/2. Consequently the root succeeds with probability
at least q_0/2 = 1/16. All d + 1 vertices on this chain are born strictly before
one, since the sum of the d parent lifetime bounds is 1 - 2^(-d). For each d,
the resulting lower bound for P(Z_n(1) > d) holds for all n ≥ m_d, and hence for
the limit inferior over n. The hypothesis therefore fails to imply the requested
conclusion even with bounded offspring and nonexplosion at every n.

The finite samples below are recursively assembled from independent single
vertex laws and a product of child samples. The recorded count explores only
the first m_k potential children of each generation-k vertex, disregards
unborn children, and truncates at its specified depth. It is a lower bound for
the full population count when coupled through the same vertex marks. The Lean
proof checks the exact finite product-sample event probability, the measured
birth-count lower bound, the tight offspring tails, and the generation bound
for fixed caps. The infinite branching process uses the usual independent array
construction. For related explosion results in heavy-tailed age-dependent
branching random walks, see Amini, Devroye, Griffiths, and Olver
(https://arxiv.org/abs/1102.0950).
-/

namespace OMA.S_mo_499037

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators Topology ENNReal

def quota (k : ℕ) : ℕ := 2 ^ (4 * (k + 2))

def timeBudget (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

def qualify (k : ℕ) : ℝ :=
  (1 / 2) ^ (k + 2) * timeBudget k

def branchChance (cap k : ℕ) : ℕ → ℝ
  | 0 => if quota k ≤ cap then qualify k else 0
  | d + 1 => if quota k ≤ cap then
      qualify k * (1 - (1 - branchChance cap (k + 1) d) ^ quota k)
    else 0

def generationBound (cap : ℕ) (T : ℝ) (depth : ℕ) : ℝ :=
  Real.exp (2 * (cap : ℝ) * T) * (1 / 2) ^ depth

def offspring (cap j : ℕ) : ℕ := min cap (2 ^ (4 * j))

def geomWeight (j : ℕ) : ℝ := (1 / 2) ^ j * (1 / 2)

def offspringTail (cap cutoff : ℕ) : ℝ :=
  ∑' j : ℕ, if cutoff ≤ offspring cap j then geomWeight j else 0

def offspringLaw (cap : ℕ) : Measure ℕ :=
  Measure.sum fun j : ℕ => ENNReal.ofReal (geomWeight j) • Measure.dirac (offspring cap j)

def lifetime : Measure ℝ := volume.restrict (Ioc 0 1)

def lifetimePath (depth : ℕ) : Measure (Fin depth → ℝ) :=
  Measure.pi (fun _ => lifetime)

def quickPath (depth : ℕ) (T : ℝ) : Set (Fin depth → ℝ) :=
  {x | (∑ i, x i) ≤ T}

def Sample : ℕ → ℕ → Type
  | _, 0 => ℕ × ℝ
  | k, d + 1 => (ℕ × ℝ) × (Fin (quota k) → Sample (k + 1) d)

instance sampleMeasureSpace (k d : ℕ) : MeasurableSpace (Sample k d) := by
  induction d generalizing k with
  | zero =>
    change MeasurableSpace (ℕ × ℝ)
    infer_instance
  | succ d ih =>
    letI : MeasurableSpace (Sample (k + 1) d) := ih (k + 1)
    change MeasurableSpace ((ℕ × ℝ) × (Fin (quota k) → Sample (k + 1) d))
    infer_instance

def sampleLaw (cap : ℕ) : ∀ k d, Measure (Sample k d)
  | _, 0 => (offspringLaw cap).prod lifetime
  | k, d + 1 => ((offspringLaw cap).prod lifetime).prod
      (Measure.pi fun _ : Fin (quota k) => sampleLaw cap (k + 1) d)

def goodNode (k : ℕ) : Set (ℕ × ℝ) :=
  Ici (quota k) ×ˢ Ioc 0 (timeBudget k)

def goodSample : ∀ k d, Set (Sample k d)
  | k, 0 => goodNode k
  | k, d + 1 => goodNode k ×ˢ
      {x : Fin (quota k) → Sample (k + 1) d | ∃ i, x i ∈ goodSample (k + 1) d}

def edgeBudget (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => timeBudget k + edgeBudget (k + 1) d

def recordedCount : (k d : ℕ) → Sample k d → ℝ → ℕ
  | _, 0, _, t => if 0 < t then 1 else 0
  | k, d + 1, x, t => if 0 < t then
      1 + ∑ i : Fin (quota k), if (i : ℕ) < x.1.1 then
        recordedCount (k + 1) d (x.2 i) (t - x.1.2) else 0
    else 0

theorem main :
    (∀ cap : ℕ, IsProbabilityMeasure (offspringLaw cap)) ∧
    (∀ cap cutoff : ℕ, (offspringLaw cap).real (Ici cutoff) = offspringTail cap cutoff) ∧
    (∀ ε : ℝ, 0 < ε → ∃ cutoff : ℕ,
      ∀ cap j : ℕ, cutoff ≤ j → (offspringLaw cap).real (Ici j) < ε) ∧
    (IsProbabilityMeasure lifetime ∧ ∀ s ∈ Icc (0 : ℝ) 1, lifetime.real (Ioc 0 s) = s) ∧
    (∀ cap k depth : ℕ, IsProbabilityMeasure (sampleLaw cap k depth) ∧
      MeasurableSet (goodSample k depth) ∧
      (sampleLaw cap k depth).real (goodSample k depth) = branchChance cap k depth) ∧
    (∀ cap depth : ℕ, quota depth ≤ cap →
      MeasurableSet {x : Sample 0 depth | depth < recordedCount 0 depth x 1} ∧
      (1 / 16 : ℝ) ≤ (sampleLaw cap 0 depth).real {x | depth < recordedCount 0 depth x 1}) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (cap depth : ℕ), 0 < cap → ∀ (T : ℝ) (event : (Fin depth → Fin cap) → Set Ω),
      (∀ path, μ.real (event path) ≤ (lifetimePath depth).real (quickPath depth T)) →
      μ.real (⋃ path, event path) ≤ generationBound cap T depth) ∧
    (∀ (cap : ℕ) (T : ℝ), Tendsto (generationBound cap T) atTop (𝓝 0)) := by
  sorry

end

end OMA.S_mo_499037
