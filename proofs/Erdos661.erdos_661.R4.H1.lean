import OMAReductions.R_Erdos661_erdos_661_R4
import Mathlib

/-!
# Proof of Erdos661.erdos_661.R4.H1

Given `A, B : Finset (ℝ × ℝ)` with `n ≤ A.card` and `2 * n ≤ B.card`:
1. Pick `A₀ ⊆ A` of size `n`, and then `B₀ ⊆ B \ A₀` of size `n` (possible since
   `(B \ A₀).card ≥ B.card - A₀.card ≥ n`), giving disjoint `A₀, B₀` of exact size `n`.
2. Embed `ℝ × ℝ` isometrically into `ℝ² = EuclideanSpace ℝ (Fin 2)` via
   `emb (x, y) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]`.
3. Every cross distance `dist (emb p) (emb q)` equals `Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)`,
   so `crossDistanceSet (A₀.image emb) (B₀.image emb)` is contained in the `Real.sqrt`-image of
   the squared cross distances of `A ×ˢ B`.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.P_Erdos661_erdos_661_R4_H1

private noncomputable def emb (p : ℝ × ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]

private lemma emb_injective : Function.Injective emb := by
  intro p q h
  have h' : (![p.1, p.2] : Fin 2 → ℝ) = ![q.1, q.2] :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm.injective h
  ext
  · simpa using congrFun h' 0
  · simpa using congrFun h' 1

private lemma dist_emb (p q : ℝ × ℝ) :
    dist (emb p) (emb q) = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [emb, WithLp.equiv_symm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Real.dist_eq, sq_abs]

end OMA.P_Erdos661_erdos_661_R4_H1

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R4.H1 := by
  intro n A B hA hB
  obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hA
  have hBdiff : n ≤ (B \ A₀).card := by
    have := Finset.le_card_sdiff A₀ B
    omega
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq hBdiff
  have hdisj0 : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp (hB₀_sub hxB)).2 hxA
  have hB₀_subB : B₀ ⊆ B := hB₀_sub.trans Finset.sdiff_subset
  let e := OMA.P_Erdos661_erdos_661_R4_H1.emb
  have he_inj : Function.Injective e := OMA.P_Erdos661_erdos_661_R4_H1.emb_injective
  let A' : Finset ℝ² := A₀.image e
  let B' : Finset ℝ² := B₀.image e
  have hA'_card : #A' = n := by rw [Finset.card_image_of_injective _ he_inj, hA₀_card]
  have hB'_card : #B' = n := by rw [Finset.card_image_of_injective _ he_inj, hB₀_card]
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp hzB
    have hpq : q = p := he_inj hEq
    exact (Finset.disjoint_left.mp hdisj0) hp (hpq ▸ hq)
  have hmin_le : Erdos661.minimalCrossDistances ℝ² n ≤ #(Erdos661.crossDistanceSet A' B') := by
    apply Nat.sInf_le
    exact ⟨A', B', hA'_card, hB'_card, hdisj', rfl⟩
  let sqSet : Finset ℝ :=
    (A ×ˢ B).image fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2
  have hcross_sub : Erdos661.crossDistanceSet A' B' ⊆ sqSet.image Real.sqrt := by
    intro d hd
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    rw [OMA.P_Erdos661_erdos_661_R4_H1.dist_emb p q]
    exact Finset.mem_image.mpr ⟨(p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2,
      Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hA₀_sub hp, hB₀_subB hq⟩, rfl⟩, rfl⟩
  exact hmin_le.trans ((Finset.card_le_card hcross_sub).trans Finset.card_image_le)
