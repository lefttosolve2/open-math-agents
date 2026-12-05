import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R3

-- Proof of Erdos661.erdos_661.variants.little_o_distinct_distances.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos661.erdos_661.variants.little_o_distinct_distances.R3.H1`

Proves:
1. `#(Erdos661.crossDistanceSet A B) = ((A ×ˢ B).image (fun p => (p.1 0 - p.2 0)^2 + (p.1 1 - p.2 1)^2)).card`
   via strict injectivity of `Real.sqrt` on `[0, ∞)`.
2. `sInf`-elimination bridge: upper-bounding `minimalCrossDistances ℝ² n` via `Nat.sInf_le` and
   lower-bounding `minimalDistinctDistances ℝ² (2 * n)` via `Nat.sInf_mem` (with existence of a
   `2n`-point set from `Infinite.exists_subset_card_eq ℝ² (2 * n)`).
-/

namespace OMA.P_Erdos661_erdos_661_variants_little_o_distinct_distances_R3_H1

open Filter Finset EuclideanGeometry
open scoped EuclideanGeometry Asymptotics Classical

lemma crossDistanceSet_card_eq_sq (A B : Finset ℝ²) :
    #(Erdos661.crossDistanceSet A B) =
      ((A ×ˢ B).image (fun p => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)).card := by
  unfold Erdos661.crossDistanceSet
  have hcomp :
      (A ×ˢ B).image (fun p : ℝ² × ℝ² => dist p.1 p.2) =
        ((A ×ˢ B).image (fun p : ℝ² × ℝ² => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)).image
          Real.sqrt := by
    rw [Finset.image_image]
    congr 1
    ext p
    simp only [Function.comp_apply, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rw [hcomp]
  refine Finset.card_image_of_injOn ?_
  intro u hu v hv hsq
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
  exact (Real.sqrt_inj (by positivity) (by positivity)).mp hsq

lemma witness_to_littleO
    (hwit : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      ∃ A B : Finset ℝ², #A = n ∧ #B = n ∧ Disjoint A B ∧
        ∀ P : Finset ℝ², #P = 2 * n →
          (((A ×ˢ B).image (fun p => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)).card : ℝ) ≤
            ε * (distinctDistances P : ℝ)) :
    (fun n => (Erdos661.minimalCrossDistances ℝ² n : ℝ)) =o[atTop]
      (fun n => (minimalDistinctDistances ℝ² (2 * n) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := hwit c hc
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  obtain ⟨A, B, hA, hB, hdisj, hbd⟩ := hN n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hcross_le : Erdos661.minimalCrossDistances ℝ² n ≤ #(Erdos661.crossDistanceSet A B) :=
    Nat.sInf_le ⟨A, B, hA, hB, hdisj, rfl⟩
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_subset_card_eq ℝ² (2 * n)
  obtain ⟨P, hPcard, hPmin⟩ := Nat.sInf_mem
    (s := {m : ℕ | ∃ points : Finset ℝ², #points = 2 * n ∧ distinctDistances points = m})
    ⟨_, P₀, hP₀, rfl⟩
  have hmin_eq : minimalDistinctDistances ℝ² (2 * n) = distinctDistances P := hPmin.symm
  rw [hmin_eq]
  have hcross_cast : (Erdos661.minimalCrossDistances ℝ² n : ℝ) ≤
      (((A ×ˢ B).image (fun p => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)).card : ℝ) := by
    rw [← crossDistanceSet_card_eq_sq A B]
    exact_mod_cast hcross_le
  exact hcross_cast.trans (hbd P hPcard)

end OMA.P_Erdos661_erdos_661_variants_little_o_distinct_distances_R3_H1

open scoped EuclideanGeometry Classical in
theorem OMA.solution : OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R3.H1 :=
  ⟨OMA.P_Erdos661_erdos_661_variants_little_o_distinct_distances_R3_H1.crossDistanceSet_card_eq_sq,
   OMA.P_Erdos661_erdos_661_variants_little_o_distinct_distances_R3_H1.witness_to_littleO⟩
