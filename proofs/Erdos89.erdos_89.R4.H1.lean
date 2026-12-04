import OMAReductions.R_Erdos89_erdos_89_R4
import Mathlib

/-!
# Proof of Erdos89.erdos_89.R4.H1

Proves the weighted distance-quadruple Cauchy–Schwarz inequality on `P.offDiag`:
`(∑ e ∈ P.offDiag, w e)² ≤ distinctDistances P * ∑ e₁ ∈ P.offDiag, ∑ e₂ ∈ P.offDiag,
  if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0`.

Proof:
Group `P.offDiag` by distance `d ∈ distanceSet P`, letting
`W d = ∑ e ∈ P.offDiag.filter (fun e => dist e.1 e.2 = d), w e`.
Then:
1. `∑ e ∈ P.offDiag, w e = ∑ d ∈ distanceSet P, W d` (by `Finset.sum_fiberwise_of_maps_to`).
2. `∑ e₁ ∈ P.offDiag, ∑ e₂ ∈ P.offDiag, (if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0)
    = ∑ d ∈ distanceSet P, (W d)²`.
3. `Finset.sq_sum_le_card_mul_sum_sq` directly yields
   `(∑ d ∈ distanceSet P, W d)² ≤ (distanceSet P).card * ∑ d ∈ distanceSet P, (W d)²`.
-/

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R4.H1 := by
  classical
  unfold OMA.R_Erdos89_erdos_89_R4.H1
  intro P w
  let D : Finset ℝ := distanceSet P
  let W : ℝ → ℝ := fun d => ∑ e ∈ P.offDiag.filter (fun e => dist e.1 e.2 = d), w e
  have hmaps : ∀ e ∈ P.offDiag, dist e.1 e.2 ∈ D := fun e he =>
    Finset.mem_image.mpr ⟨e, he, rfl⟩
  have hsum_eq : ∑ e ∈ P.offDiag, w e = ∑ d ∈ D, W d :=
    (Finset.sum_fiberwise_of_maps_to hmaps w).symm
  have hquad_eq :
      (∑ e₁ ∈ P.offDiag, ∑ e₂ ∈ P.offDiag,
        if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0) =
      ∑ d ∈ D, (W d) ^ 2 := by
    have hstep1 :
        (∑ e₁ ∈ P.offDiag, ∑ e₂ ∈ P.offDiag,
          if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0) =
        ∑ d ∈ D, ∑ e₁ ∈ P.offDiag.filter (fun e => dist e.1 e.2 = d),
          ∑ e₂ ∈ P.offDiag, if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0 :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    rw [hstep1]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hinner :
        (∑ e₁ ∈ P.offDiag.filter (fun e => dist e.1 e.2 = d),
          ∑ e₂ ∈ P.offDiag, if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0) =
        ∑ e₁ ∈ P.offDiag.filter (fun e => dist e.1 e.2 = d), w e₁ * W d := by
      refine Finset.sum_congr rfl fun e₁ he₁ => ?_
      have hd1 : dist e₁.1 e₁.2 = d := (Finset.mem_filter.mp he₁).2
      dsimp only [W]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      by_cases hd2 : dist e₂.1 e₂.2 = d
      · simp [hd1, hd2]
      · have hne : dist e₁.1 e₁.2 ≠ dist e₂.1 e₂.2 := by rw [hd1]; exact Ne.symm hd2
        simp [hd2, hne]
    rw [hinner, ← Finset.sum_mul, sq]
  rw [hsum_eq, hquad_eq]
  change (∑ d ∈ D, W d) ^ 2 ≤ (D.card : ℝ) * ∑ d ∈ D, (W d) ^ 2
  exact sq_sum_le_card_mul_sum_sq
