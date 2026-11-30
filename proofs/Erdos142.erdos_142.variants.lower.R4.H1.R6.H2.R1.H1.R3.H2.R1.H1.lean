import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3_H2_R1

/-!
# Occupied progression indices versus actual progression points

For a positive common difference `q`, the map `i ↦ a + (i - 1) * q` is injective on the
one-based index interval `Icc 1 M`. Hence the indices whose progression point lies in `S`
are in bijection with the intersection of the progression image with `S`, so both
cardinalities agree.
-/

open Finset

theorem oma_card_identity : ∀ (S : Finset ℕ) (a q M : ℕ), 0 < q →
    ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card =
      (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card := by
  intro S a q M hq
  set f : ℕ → ℕ := fun i => a + (i - 1) * q with hf
  have hinj : Set.InjOn f ↑((Finset.Icc 1 M).filter (fun i => f i ∈ S)) := by
    intro i hi j hj hfij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hj
    have hmul : (i - 1) * q = (j - 1) * q := by
      have h : a + (i - 1) * q = a + (j - 1) * q := hfij
      exact Nat.add_left_cancel h
    have hcancel : i - 1 = j - 1 := Nat.mul_right_cancel hq hmul
    omega
  rw [← Finset.filter_mem_eq_inter]
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injOn hinj]

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3_H2_R1.H1 :=
  oma_card_identity
