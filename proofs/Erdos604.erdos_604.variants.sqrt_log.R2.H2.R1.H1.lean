import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R1

/-!
Proof of `Erdos604.erdos_604.variants.sqrt_log.R2.H2.R1.H1`.

For each pin `x ∈ B`:
1. The image `D = (B.erase x).image (fun y => dist y x)` has cardinality `distinctDistancesFrom B x`.
2. Partitioning `B.erase x` by distance `r ∈ D` gives `∑ r ∈ D, |F_r| = B.card - 1`, while
   partitioning `{(y, z) ∈ (B.erase x)² | dist y x = dist z x}` by the common distance `r ∈ D`
   gives `∑ r ∈ D, |F_r| ^ 2 = ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card`.
3. Applying Cauchy–Schwarz (`Finset.sq_sum_le_card_mul_sum_sq`) at each pin `x ∈ B` yields the
   pin-wise bound, and bounding `distinctDistancesFrom B x ≤ B.sup (distinctDistancesFrom B)` and
   summing over `x ∈ B` yields the global pinned-energy inequality.
-/

namespace OMA.P_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R1_H1

open Finset
open scoped EuclideanGeometry Classical

private lemma card_dist_pairs_eq_sum_sq (B : Finset ℝ²) (x : ℝ²) :
    ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card =
      ∑ r ∈ (B.erase x).image (fun y => dist y x),
        ((B.erase x).filter (fun y => dist y x = r)).card ^ 2 := by
  let D := (B.erase x).image (fun y => dist y x)
  have hmaps : ∀ p ∈ (B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x),
      dist p.1 x ∈ D := by
    intro p hp
    simp only [mem_filter, mem_product] at hp
    exact mem_image_of_mem _ hp.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  have heq :
      (((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).filter
        (fun p => dist p.1 x = r)) =
      ((B.erase x).filter (fun y => dist y x = r)) ×ˢ
        ((B.erase x).filter (fun y => dist y x = r)) := by
    ext ⟨y, z⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hy, hz⟩, hyz⟩, hyr⟩
      exact ⟨⟨hy, hyr⟩, ⟨hz, hyz.symm.trans hyr⟩⟩
    · rintro ⟨⟨hy, hyr⟩, ⟨hz, hzr⟩⟩
      exact ⟨⟨⟨hy, hz⟩, hyr.trans hzr.symm⟩, hyr⟩
  rw [heq, Finset.card_product, sq]

private lemma pin_cauchy_schwarz (B : Finset ℝ²) (x : ℝ²) (hx : x ∈ B) :
    ((B.card - 1 : ℕ) : ℝ) ^ 2 ≤
      (distinctDistancesFrom B x : ℝ) *
        ((((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card : ℕ) : ℝ) := by
  let D := (B.erase x).image (fun y => dist y x)
  have hd : distinctDistancesFrom B x = D.card := by
    unfold distinctDistancesFrom
    congr 1
    ext z
    simp [D]
  have hsum_nat :
      ∑ r ∈ D, ((B.erase x).filter (fun y => dist y x = r)).card = B.card - 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun y => dist y x) (t := D)
      (fun y hy => mem_image_of_mem _ hy), Finset.card_erase_of_mem hx]
  have hcs : (∑ r ∈ D, (((B.erase x).filter (fun y => dist y x = r)).card : ℝ)) ^ 2 ≤
      (D.card : ℝ) * ∑ r ∈ D, (((B.erase x).filter (fun y => dist y x = r)).card : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := D)
      (f := fun r => (((B.erase x).filter (fun y => dist y x = r)).card : ℝ))
    simpa [nsmul_eq_mul] using h
  have hsum_real :
      (∑ r ∈ D, (((B.erase x).filter (fun y => dist y x = r)).card : ℝ)) =
        ((B.card - 1 : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  have hsq_real :
      (∑ r ∈ D, (((B.erase x).filter (fun y => dist y x = r)).card : ℝ) ^ 2) =
        ((((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card : ℕ) : ℝ) := by
    rw [card_dist_pairs_eq_sum_sq B x]
    push_cast
    rfl
  rw [hd, ← hsum_real, ← hsq_real]
  exact hcs

end OMA.P_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R1.H1 := by
  intro B
  refine ⟨fun x hx => OMA.P_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R1_H1.pin_cauchy_schwarz B x hx, ?_⟩
  have hstep : ∀ x ∈ B,
      ((B.card - 1 : ℕ) : ℝ) ^ 2 ≤
        ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) *
          ((((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card : ℕ) : ℝ) := by
    intro x hx
    have hpin := OMA.P_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R1_H1.pin_cauchy_schwarz B x hx
    have hle : (distinctDistancesFrom B x : ℝ) ≤ ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := distinctDistancesFrom B) hx
    exact hpin.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  simpa only [Nat.cast_sum] using hsum
