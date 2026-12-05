import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R3

-- Proof of Erdos94.erdos_94.variants.regular_ngon.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos94.erdos_94.variants.regular_ngon.R3.H1`

Proves the exact quadruple squared-distance collision identity for every finite planar point set
`P : Finset ℝ²`:
`4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u)^2 = #((P.offDiag ×ˢ P.offDiag).filter (fun q => ‖q.1.1 - q.1.2‖² = ‖q.2.1 - q.2.2‖²))`.
-/

namespace OMA.P_Erdos94_erdos_94_variants_regular_ngon_R3_H1

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

lemma two_mul_distanceMultiplicity (P : Finset ℝ²) (u : ℝ) :
    2 * distanceMultiplicity P u = #(P.offDiag.filter fun pair => dist pair.1 pair.2 = u) := by
  unfold distanceMultiplicity
  obtain ⟨k, hk⟩ := even_card_offDiag_filter_dist_eq P u
  omega

lemma dist_eq_iff_sq_eq (a b c d : ℝ²) :
    dist a b = dist c d ↔
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  exact Real.sqrt_inj (by positivity) (by positivity)

end OMA.P_Erdos94_erdos_94_variants_regular_ngon_R3_H1

open Finset EuclideanGeometry in
open scoped EuclideanGeometry Classical in
theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3.H1 := by
  intro P
  rw [Finset.mul_sum]
  have hterm : ∀ u ∈ distanceSet P,
      4 * (distanceMultiplicity P u) ^ 2 =
        ((P.offDiag.filter fun p => dist p.1 p.2 = u) ×ˢ
         (P.offDiag.filter fun p => dist p.1 p.2 = u)).card := by
    intro u _
    rw [Finset.card_product,
      ← OMA.P_Erdos94_erdos_94_variants_regular_ngon_R3_H1.two_mul_distanceMultiplicity P u]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hdisj :
      ((distanceSet P : Set ℝ)).PairwiseDisjoint
        (fun u => (P.offDiag.filter fun p => dist p.1 p.2 = u) ×ˢ
          (P.offDiag.filter fun p => dist p.1 p.2 = u)) := by
    intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hqu hqv
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hqu).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hqv).1).2
    exact huv (h1.symm.trans h2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
    OMA.P_Erdos94_erdos_94_variants_regular_ngon_R3_H1.dist_eq_iff_sq_eq]
  constructor
  · rintro ⟨u, -, ⟨⟨h1, hu1⟩, ⟨h2, hu2⟩⟩⟩
    exact ⟨⟨h1, h2⟩, (OMA.P_Erdos94_erdos_94_variants_regular_ngon_R3_H1.dist_eq_iff_sq_eq _ _ _ _).mp
      (hu1.trans hu2.symm)⟩
  · rintro ⟨⟨h1, h2⟩, hsq⟩
    have hdist : dist q.1.1 q.1.2 = dist q.2.1 q.2.2 :=
      (OMA.P_Erdos94_erdos_94_variants_regular_ngon_R3_H1.dist_eq_iff_sq_eq _ _ _ _).mpr hsq
    refine ⟨dist q.1.1 q.1.2, ?_, ⟨⟨h1, rfl⟩, ⟨h2, hdist.symm⟩⟩⟩
    exact Finset.mem_image.mpr ⟨q.1, h1, rfl⟩
