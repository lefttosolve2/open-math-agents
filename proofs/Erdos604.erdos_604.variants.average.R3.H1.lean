import OMAReductions.R_Erdos604_erdos_604_variants_average_R3

-- Proof of Erdos604.erdos_604.variants.average.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos604.erdos_604.variants.average.R3.H1`

Proves:
1. Exact squared-distance coordinate identity:
   `∑ x ∈ A, distinctDistancesFrom A x = ∑ i : Fin n, #((univ.erase i).image (fun j => ((p i).1 - (p j).1)^2 + ((p i).2 - (p j).2)^2))`.
2. Elementary lower bound `2 ≤ #A → #A ≤ ∑ x ∈ A, distinctDistancesFrom A x`.
-/

namespace OMA.P_Erdos604_erdos_604_variants_average_R3_H1

open Finset EuclideanGeometry Classical
open scoped EuclideanGeometry

lemma dist_eq_sqrt_sq_coord (a b : ℝ × ℝ) :
    dist (!₂[a.1, a.2] : ℝ²) (!₂[b.1, b.2] : ℝ²) =
      Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma mk_vec_inj (p : Fin n ↪ ℝ × ℝ) :
    Function.Injective (fun i : Fin n => (!₂[(p i).1, (p i).2] : ℝ²)) := by
  intro i j hij
  apply p.injective
  ext
  · simpa using congrArg (fun v : ℝ² => v 0) hij
  · simpa using congrArg (fun v : ℝ² => v 1) hij

lemma pinned_card_eq_sq (n : ℕ) (p : Fin n ↪ ℝ × ℝ) (i : Fin n) :
    distinctDistancesFrom (Finset.univ.image (fun j : Fin n => (!₂[(p j).1, (p j).2] : ℝ²)))
      (!₂[(p i).1, (p i).2] : ℝ²) =
    ((Finset.univ.erase i).image
      (fun j : Fin n => ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2)).card := by
  unfold distinctDistancesFrom
  have hinj := mk_vec_inj p
  trans (((Finset.univ.erase i).image
      (fun j : Fin n => ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2)).image Real.sqrt).card
  · congr 1
    ext d
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨x, ⟨hne, j, rfl⟩, rfl⟩
      refine ⟨((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2,
        ⟨j, fun hji => hne (by rw [hji]), rfl⟩, ?_⟩
      rw [dist_comm, dist_eq_sqrt_sq_coord]
    · rintro ⟨r, ⟨j, hji, rfl⟩, rfl⟩
      refine ⟨!₂[(p j).1, (p j).2], ⟨fun heq => hji (hinj heq), j, rfl⟩, ?_⟩
      rw [dist_comm, dist_eq_sqrt_sq_coord]
  · refine Finset.card_image_of_injOn ?_
    intro u hu v hv hsq
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hv
    exact (Real.sqrt_inj (by positivity) (by positivity)).mp hsq

end OMA.P_Erdos604_erdos_604_variants_average_R3_H1

open Finset Classical in
open scoped EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R3.H1 := by
  constructor
  · intro n A p hA
    subst hA
    rw [Finset.sum_image (fun i _ j _ h => OMA.P_Erdos604_erdos_604_variants_average_R3_H1.mk_vec_inj p h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact OMA.P_Erdos604_erdos_604_variants_average_R3_H1.pinned_card_eq_sq n p i
  · intro A hA
    have h1 : ∀ x ∈ A, 1 ≤ distinctDistancesFrom A x := by
      intro x hx
      obtain ⟨y, hyA, z, hzA, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      obtain ⟨w, hwA, hwx⟩ : ∃ w ∈ A, w ≠ x := by
        by_cases hyx : y = x
        · exact ⟨z, hzA, fun hzx => hyz (hyx.trans hzx.symm)⟩
        · exact ⟨y, hyA, hyx⟩
      unfold distinctDistancesFrom
      refine Finset.card_pos.mpr ⟨dist w x, ?_⟩
      simp only [Finset.mem_image, Finset.mem_erase]
      exact ⟨w, ⟨hwx, hwA⟩, rfl⟩
    calc #A = ∑ _x ∈ A, 1 := by simp
      _ ≤ ∑ x ∈ A, distinctDistancesFrom A x := Finset.sum_le_sum h1
