import Mathlib

-- Credit: @menelikbaye-digitalmethod

/-!
# Spatial discontinuity of a stopped diffusion's payoff

Source: https://mathoverflow.net/questions/327223

Start the diffusion at time zero at x, drive it by Brownian motion, and switch
off its volatility at the first visit to either half-unit barrier or at time 1,
whichever comes first. This is stopped Brownian motion translated by x. Its
volatility is the adapted indicator of the interval up to the stopping time.
With horizon 2 and zero running cost, take the continuous terminal payoff
h(t,y) = min 0 (max (-1) (t-2)). An exit by time 1 pays -1. Otherwise the
path stays fixed through time 2 and pays 0. Thus the expected payoff equals
minus the probability of the event defined below.

The counterexample addresses upper semicontinuity and hence continuity in
space under the source's hypotheses. It makes no separate claim about time
regularity. The two initial points under consideration are interior to (-1,1).
-/

namespace OMA.S_mo_327223

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

abbrev Path := C(ℝ≥0, ℝ)
abbrev Time := Set.Icc (0 : ℝ) 1

instance : MeasurableSpace Path := borel Path
instance : BorelSpace Path := ⟨rfl⟩

def clock (t : Time) : ℝ≥0 := Real.toNNReal t.val
def observe (w : Path) (t : Time) : ℝ := w (clock t)

def times (w : Path) : Set Time := insert 1 {t | |observe w t| = 1/2}
noncomputable def stop (w : Path) : Time := sInf (times w)

/-- Before freezing, the translated path reaches the complement of (-1,1). -/
def exits (x : ℝ) : Set Path :=
  {w | ∃ t : Time, t ≤ stop w ∧ 1 ≤ |x + observe w t|}

noncomputable def payoff (P : Measure Path) (x : ℝ) : ℝ := -(P (exits x)).toReal

theorem main : ∀ (P : Measure Path) [IsProbabilityMeasure P],
    IsBrownianReal (fun t (w : Path) => w t) P →
    (∀ x : ℝ, MeasurableSet (exits x)) ∧
    (∀ x ∈ Ioo (-(1/2 : ℝ)) (1/2), payoff P x = 0) ∧
    ∃ x ∈ ({-(1/2 : ℝ), 1/2} : Set ℝ),
      payoff P x < 0 ∧ ¬ UpperSemicontinuousAt (payoff P) x := by
  sorry

end OMA.S_mo_327223
