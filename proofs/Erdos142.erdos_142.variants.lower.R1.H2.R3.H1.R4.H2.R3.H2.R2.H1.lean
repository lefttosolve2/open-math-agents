import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R2
import Mathlib

/-!
# Two counting identities

Step H1 of reduction R1.H2.R3.H1.R4.H2.R3.H2.R2 of Erdős 142 (reduction by @drdedge): (1) for
d > 0 the number of j in [1, M] with a + d j in S equals the size of the intersection of S with
the image of [1, M] under j ↦ a + d j; (2) |S| is the sum of the sizes of its three residue
classes modulo 3. Elementary bookkeeping.

Proof. (1) The intersection is the image of the filtered set under the injective map
j ↦ a + d j. (2) Partition S by x mod 3.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R2.H1 := by
  constructor
  · intro S a d M hd
    have hinj : Function.Injective (fun j : ℕ => a + d * j) := by
      intro i j hij
      have h1 : d * i = d * j := Nat.add_left_cancel hij
      exact Nat.eq_of_mul_eq_mul_left hd h1
    have heq : ((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S
        = ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).image (fun j => a + d * j) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hx⟩
        exact ⟨j, ⟨hj, hx⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hx⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, hx⟩
    rw [heq, Finset.card_image_of_injective _ hinj]
  · intro S
    have h := Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ => x % 3) (s := S)
      (t := Finset.range 3)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x (by norm_num)))
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
