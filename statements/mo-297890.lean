import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Gamma convergence of kinetic energies with a moving state constraint

Source: https://mathoverflow.net/questions/297890
Credit: snar (question), @siddsg7 (argument and formalization).

We take the uniform topology on C([0,T],ℝ) suggested in the question,
retaining both the moving lower obstacle and the exact initial value.
The answer is yes for each y > 0. At y = 0 even the zero path cannot
be recovered. For y < 0 all functionals are identically infinite.

We use the standard partition definition of Dirichlet energy. See
Yilin Wang, Large deviations of Schramm-Loewner evolutions: A survey,
(1.2)–(1.3), https://yilwang.weebly.com/uploads/1/2/7/0/127073729/ldp_lecture_notes.pdf .
Subtracting the starting value leaves all increments unchanged. The
supremum below equals half the integral of the squared derivative on
absolutely continuous paths and is infinite otherwise. Indeed, finite
energy implies absolute continuity by Cauchy-Schwarz on any disjoint
family of intervals. For absolutely continuous paths Cauchy-Schwarz
bounds each grid sum by the integral. Fatou's lemma on uniform grids,
whose slopes converge to the derivative a.e., gives the reverse bound.

We state sequential Γ-convergence along every positive null sequence,
using separate liminf and recovery inequalities with extended costs.
-/

namespace OMA.S_mo_297890
open Filter Set Topology
open scoped ENNReal
noncomputable section

abbrev Trajectory (T : ℝ) := C(Icc (0 : ℝ) T, ℝ)

structure Grid (T : ℝ) where
  steps : ℕ
  time : Fin (steps + 1) → Icc (0 : ℝ) T
  first : (time 0).val = 0
  ordered : StrictMono time

variable {T : ℝ}

def sampleEnergy (p : Grid T) (x : Trajectory T) : ℝ :=
  ∑ i : Fin p.steps, (x (p.time i.succ) - x (p.time i.castSucc)) ^ 2 /
    (2 * ((p.time i.succ).val - (p.time i.castSucc).val))

def energy (x : Trajectory T) : ℝ≥0∞ :=
  ⨆ p : Grid T, ENNReal.ofReal (sampleEnergy p x)

def feasible (hT : 0 < T) (y ε : ℝ) (x : Trajectory T) : Prop :=
  x ⟨0, le_rfl, hT.le⟩ = ε ∧ x ⟨T, hT.le, le_rfl⟩ = y ∧ ∀ t, ε ≤ x t

open Classical in
def cost (hT : 0 < T) (y ε : ℝ) (x : Trajectory T) : ℝ≥0∞ :=
  if feasible hT y ε x then energy x else ∞

def GammaLimit (hT : 0 < T) (y : ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ x : Trajectory T,
    (∀ u : ℕ → Trajectory T, Tendsto u atTop (𝓝 x) →
      cost hT y 0 x ≤ liminf (fun j => cost hT y (e j) (u j)) atTop) ∧
    (∃ u : ℕ → Trajectory T, Tendsto u atTop (𝓝 x) ∧
      limsup (fun j => cost hT y (e j) (u j)) atTop ≤ cost hT y 0 x)

def Claim : Prop := ∀ (T : ℝ) (hT : 0 < T) (y : ℝ) (e : ℕ → ℝ),
    (∀ j, 0 < e j) → Tendsto e atTop (𝓝 0) → (GammaLimit hT y e ↔ y ≠ 0)

end

theorem main : Claim := by
  sorry

end OMA.S_mo_297890
