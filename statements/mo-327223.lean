import Mathlib

/-!
# Smoothness of an expected exit payoff

A bounded nonnegative adapted volatility can produce a discontinuous value
even for zero running reward and a continuous terminal reward. Fix a standard
Brownian motion B with continuous sample paths. After time 1, watch the
increment B(s)-B(1). At its first hit of 1, or at time 2 if earlier, freeze
the process. Denote the stopping time by rho. The single fixed volatility
is c on (0,rho] and zero elsewhere, where c=1/(m+4). For a deterministic
start (t,x), the elementary stochastic integral on (t,s] gives exactly
x+c*(B(min(s,rho))-B(min(t,rho))). This is the definition of the stochastic
integral for one stopping-time interval. It gives a strong solution on the
natural Brownian filtration, with the same coefficient for every (t,x).

The exit time is the first exit from (-1,1), capped at 3. Its continuous
reward max(time-2,0) is the indicator of survival through time 2 because
the motion has frozen by then. Starting at time 1 and point 1-c, an upward
hit of size 1 exits at the upper endpoint. From a point a little farther
inside the interval, the stopped upward excursion cannot reach that endpoint.
By taking m large, the probability of reaching the lower endpoint becomes
arbitrarily small. For starts just before time 1, the increment up to time 1
has an independent, equally likely sign. On a negative increment, some of
the upward hits that caused exit from the original start now survive.
Compactness of each continuous path and dominated convergence control the
errors. Both failures occur at the same interior starting point.

Source: https://mathoverflow.net/questions/327223/smoothness-of-expectation
Question by avk255. Formalization by @jh005479-sudo.
-/

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace OMA.S_mo_327223

def hitsBy (u : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := ∃ s ≤ t, u s = 0

def raw (b : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := b (1+s)-b 1

def scale (m : ℕ) : ℝ := 1/((m:ℝ)+4)

def center (m : ℕ) : ℝ := 1-scale m

def payoff (s : ℝ≥0) (_ : ℝ) : ℝ := max ((s:ℝ)-2) 0

def stopAt (b : ℝ≥0 → ℝ) : ℝ≥0 := by
  classical
  exact if hitsBy (fun u => raw b u-1) 1 then sInf {u | raw b u-1=0} else 1

def rho (b : ℝ≥0 → ℝ) : ℝ≥0 := 1 + stopAt b

def stoppedStart (m : ℕ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) : ℝ :=
  x + scale m*(b (min s (rho b))-b (min t (rho b)))

def firstExit (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  sInf (insert 3 {s ∈ Icc t 3 | 1 ≤ |y s|})

def value (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ ω, let y := stoppedStart m (fun s => B s ω) t x
       let τ := firstExit y t
       payoff τ (y τ) ∂P

def volatility (m : ℕ) (b : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  if 0 < s ∧ s ≤ rho b then scale m else 0

theorem main :
    ∀ {Ω : Type*} [M : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 M)
      (B : ℝ≥0 → Ω → ℝ), IsPreBrownianReal B P → Adapted F B →
      (∀ ω, Continuous (fun s => B s ω)) →
      ∃ m : ℕ, center m ∈ Ioo (-1:ℝ) 1 ∧
        IsStoppingTime F (fun ω => (rho (fun s => B s ω) : WithTop ℝ≥0)) ∧
        (∀ ω, rho (fun s => B s ω) ∈ Icc 1 2) ∧
        Adapted F (fun s ω => volatility m (fun u => B u ω) s) ∧
        (∀ s ω, volatility m (fun u => B u ω) s ∈ Icc (0:ℝ) 1) ∧
        Continuous (fun z : ℝ≥0 × ℝ => payoff z.1 z.2) ∧
        ¬ContinuousWithinAt (fun t => value m P B t (center m)) (Icc 0 3) 1 ∧
        ¬UpperSemicontinuousWithinAt (value m P B 1) (Ioo (-1) 1) (center m) ∧
        ¬ContinuousWithinAt (value m P B 1) (Ioo (-1) 1) (center m) := by
  sorry

end OMA.S_mo_327223
