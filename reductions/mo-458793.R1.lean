import OMAStatements.S_mo_458793
import Mathlib

/-!
Reduction of MathOverflow 458793.

The closed unit disk is the open unit ball together with the unit circle, and the
open unit ball is the increasing union of the closed balls of radii `1 - 1/(m+1)`.
Almost-sure covering of every closed ball of radius `r < 1` (H1) and of the unit
circle (H2) therefore gives an almost-sure covering of the closed disk, by a
countable intersection of conull sets.

H1 is the interior input. A compact subset of the open disk is covered almost
surely by Zhou's torus criterion (arXiv:2609.02156, Theorem 2.1). H2 is the
boundary input, Shepp's theorem on random arcs (Israel J. Math. 11, 1972).
-/

noncomputable section

namespace OMA.R_mo_458793_R1

open MeasureTheory ProbabilityTheory Metric Set

/-- Interior: every closed ball of radius strictly less than 1 is covered almost surely. -/
def H1 : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ n, Measurable (X n)) →
      iIndepFun X μ →
      (∀ n, μ.map (X n) = cond volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) →
      ∀ᵐ ω ∂μ, closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
        ⋃ n : ℕ, ball (X n ω) (1 / Real.sqrt ((n : ℝ) + 1))

/-- Boundary: the unit circle is covered almost surely. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
    (∀ n, Measurable (X n)) →
    iIndepFun X μ →
    (∀ n, μ.map (X n) = cond volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) →
    ∀ᵐ ω ∂μ, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      ⋃ n : ℕ, ball (X n ω) (1 / Real.sqrt ((n : ℝ) + 1))

lemma one_div_succ_pos (m : ℕ) : 0 < 1 / (m + 1 : ℝ) :=
  one_div_pos.mpr (by exact_mod_cast Nat.succ_pos m)

lemma shrink_nonneg (m : ℕ) : 0 ≤ 1 - 1 / (m + 1 : ℝ) := by
  have hpos : 0 < (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hone : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  exact sub_nonneg.mpr ((div_le_one hpos).mpr hone)

lemma shrink_lt_one (m : ℕ) : 1 - 1 / (m + 1 : ℝ) < 1 :=
  sub_lt_self 1 (one_div_succ_pos m)

/-- The open unit ball is the union of the closed balls of radii `1 - 1/(m+1)`. -/
lemma unitBall_eq_iUnion_shrink :
    ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      ⋃ m : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - 1 / (m + 1 : ℝ)) := by
  ext x
  constructor
  · intro hx
    have hdist : dist x (0 : EuclideanSpace ℝ (Fin 2)) < 1 := mem_ball.mp hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hdist)
    refine mem_iUnion.mpr ⟨m, mem_closedBall.mpr (le_of_lt ?_)⟩
    linarith
  · intro hx
    rcases mem_iUnion.mp hx with ⟨m, hm⟩
    exact closedBall_subset_ball (shrink_lt_one m) hm

/-- Closed unit disk = exhausted interior ∪ unit circle. -/
lemma disk_decomposition :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      (⋃ m : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - 1 / (m + 1 : ℝ))) ∪
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [← ball_union_sphere (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1), unitBall_eq_iUnion_shrink]

theorem main : H1 → H2 → type_of% @OMA.S_mo_458793.main := by
  intro hInterior hRim Ω _ μ _ X hMeas hIndep hLaw
  have hLaw' (n : ℕ) :
      μ.map (X n) = cond volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    simpa only [OMA.S_mo_458793.D] using hLaw n
  have hPieces : ∀ m : ℕ, ∀ᵐ ω ∂μ,
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - 1 / (m + 1 : ℝ)) ⊆
        ⋃ n : ℕ, ball (X n ω) (1 / Real.sqrt ((n : ℝ) + 1)) := by
    intro m
    exact hInterior (1 - 1 / (m + 1 : ℝ)) (shrink_nonneg m) (shrink_lt_one m)
      Ω μ X hMeas hIndep hLaw'
  have hCircle : ∀ᵐ ω ∂μ,
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        ⋃ n : ℕ, ball (X n ω) (1 / Real.sqrt ((n : ℝ) + 1)) :=
    hRim Ω μ X hMeas hIndep hLaw'
  refine ((ae_all_iff.mpr hPieces).and hCircle).mono ?_
  intro ω hω
  rcases hω with ⟨hAll, hOnCircle⟩
  change closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
    ⋃ n : ℕ, ball (X n ω) (1 / Real.sqrt ((n : ℝ) + 1))
  rw [disk_decomposition]
  intro x hx
  rcases hx with hxIn | hxOn
  · rcases mem_iUnion.mp hxIn with ⟨m, hm⟩
    exact hAll m hm
  · exact hOnCircle hxOn

end OMA.R_mo_458793_R1

end
