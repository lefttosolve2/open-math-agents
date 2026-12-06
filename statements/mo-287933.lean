import Mathlib

/-!
# Linear growth of the expected maximum disk-piercing count

MathOverflow question 287933 by Joseph O'Rourke
https://mathoverflow.net/questions/287933

This states the growth law asked for in Q1, incorporating the post's
correction that the growth is at least linear. For each fixed `R > 1`, the
centers have normalized Lebesgue law on the radius-`R` ball. Unit normals
have normalized spherical measure, with either sign giving the same disk.
Centers and normals are independent, and the disks are sampled independently
from this common law.

A line pierces a disk if it meets the closed unit disk transversally. The
line has a nonzero direction, and transversality means its direction has
nonzero inner product with the normal. The maximum over all lines is the
supremum of a nonempty set of natural counts bounded by the sample size.
Integrability makes the expectation a genuine real integral. The bounds
give order `n`, with a positive lower coefficient depending only on `R`.
-/

namespace OMA.S_mo_287933

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Normal := Metric.sphere (0 : Space) 1
abbrev Disk := Space × Normal

noncomputable def diskLaw (R : ℝ) : Measure Disk :=
  let angular := (volume : Measure Space).toSphere
  let direction := (angular Set.univ)⁻¹ • angular
  (ProbabilityTheory.cond volume (Metric.ball (0 : Space) R)).prod direction

noncomputable def sampleLaw (R : ℝ) (n : ℕ) : Measure (Fin n → Disk) :=
  Measure.pi (fun _ : Fin n => diskLaw R)

def Pierces (base direction : Space) (disk : Disk) : Prop :=
  ⟪direction, (disk.2 : Space)⟫ ≠ 0 ∧
    ∃ t : ℝ,
      let offset := base + t • direction - disk.1
      ⟪offset, (disk.2 : Space)⟫ = 0 ∧ ‖offset‖ ≤ 1

noncomputable def piercingCount {n : ℕ} (disks : Fin n → Disk) (base direction : Space) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => Pierces base direction (disks i))).card

noncomputable def maxPiercings {n : ℕ} (disks : Fin n → Disk) : ℕ :=
  sSup {k | ∃ base direction : Space, direction ≠ 0 ∧ k = piercingCount disks base direction}

theorem main :
    ∀ R : ℝ, 1 < R → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      Integrable (fun disks => (maxPiercings disks : ℝ)) (sampleLaw R n) ∧
      let expected := ∫ disks, (maxPiercings disks : ℝ) ∂(sampleLaw R n)
      c * (n : ℝ) ≤ expected ∧ expected ≤ (n : ℝ) := by
  sorry

end OMA.S_mo_287933
