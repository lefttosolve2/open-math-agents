import Mathlib

/-!
# Uniform transit times in open-boundary TASEP

Source: https://mathoverflow.net/questions/463426
Credit: @SimonkingCat

The initially empty chain has N sites. An independent rate-α inlet clock puts a
particle at site 1 if empty. The internal nearest-neighbor bonds and the outlet
at N have rate 1. This is the standard open-boundary TASEP referred to in the
edited question, including the move from site 1 to 2. We use the equivalent
last-passage construction: each successful move uses a fresh independent
exponential after its two prerequisites have occurred. The empty initial row
contains the virtual departure times of particle zero, all equal to zero.

Bond 0 denotes entry. For 1 ≤ j < N, passing bond j is arrival at site j+1;
passing bond N is departure from the chain. The elapsed time starts upon entry
of the tagged particle, so the arrival index differs by one from the bond index.
The high-probability meaning of O(j) follows the interpretation in Dan Romik's
answer; the probability is uniform also when j/N tends to zero. The edited
question asks how slowly the inlet must run: the claim includes the original
unit rate and all positive slower rates.
-/

namespace OMA.S_mo_463426

open MeasureTheory ProbabilityTheory

abbrev Tape (N K : ℕ) := (Fin K × Fin (N + 1)) → ℝ

/-- One independent rate-one exponential for every particle/bond pair. -/
noncomputable def tapeLaw (N K : ℕ) : Measure (Tape N K) :=
  Measure.pi (fun _ => expMeasure 1)

/-- Read a waiting time. Scaling the inlet waiting time by `1/α` gives rate α.
The positive part only specifies the behavior off the support of `tapeLaw`. -/
noncomputable def waitAt {N K : ℕ} (α : ℝ) (ω : Tape N K) (k j : ℕ) : ℝ :=
  if hk : k < K then
    if hj : j < N + 1 then
      let t := max 0 (ω (⟨k, hk⟩, ⟨j, hj⟩))
      if j = 0 then t / α else t
    else 0
  else 0

/-- The `(k+1)`st particle enters after `k` vacates site 1. At an internal
bond it must both have arrived and have a vacant downstream site. -/
noncomputable def nextRow (N : ℕ) (prev wait : ℕ → ℝ) : ℕ → ℝ
  | 0 => prev 1 + wait 0
  | j + 1 => (if j + 1 < N then max (nextRow N prev wait j) (prev (j + 2))
              else nextRow N prev wait j) + wait (j + 1)

/-- Row `k`, indexed from 1, describes the actual kth admitted particle. -/
noncomputable def departure (N : ℕ) (w : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | k + 1 => nextRow N (departure N w k) (w k)

noncomputable def transit {N K : ℕ} (α : ℝ) (j : ℕ) (ω : Tape N K) : ℝ :=
  departure N (waitAt α ω) K j - departure N (waitAt α ω) K 0

/-- A fixed constant works at high probability as the traversed distance
increases, uniformly in both system length and the particle's entry label. -/
def linearTransit (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
    ∀ (N K j : ℕ), 0 < K → J ≤ j → j ≤ N →
      tapeLaw N K {ω | C * (j : ℝ) < transit α j ω} ≤ ENNReal.ofReal ε

theorem main : ∀ α : ℝ, 0 < α → α ≤ 1 → linearTransit α := by
  sorry

end OMA.S_mo_463426
