import OMAStatements.S_mo_476743
import Mathlib

namespace OMA.Aux_mo_476743
open OMA.S_mo_476743

lemma part1 : ∀ T : Tensor, assemble (evenPart T) (oddPart T) = T := by
  intro T
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma comp0 (e o : Entries 4) : sliceMap e o 0 =
    star (e 0 * star (o 0) + o 1 * star (e 1) + o 2 * star (e 2) + e 3 * star (o 3)) := by
  simp [sliceMap]
  ring

lemma comp1 (e o : Entries 4) : sliceMap e o 1 =
    star (e 0 * star (o 1) + o 0 * star (e 1) + o 2 * star (e 3) + e 2 * star (o 3)) := by
  simp [sliceMap]
  ring

lemma comp2 (e o : Entries 4) : sliceMap e o 2 =
    star (e 0 * star (o 2) + o 0 * star (e 2) + o 1 * star (e 3) + e 1 * star (o 3)) := by
  simp [sliceMap]
  ring

lemma part2 : ∀ e o : Entries 4, AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker := by
  intro e o
  rw [LinearMap.mem_ker]
  have h0 := comp0 e o
  have h1 := comp1 e o
  have h2 := comp2 e o
  have hA : (∑ i, ∑ j, assemble e o i j 0 * star (assemble e o i j 1)) =
      e 0 * star (o 0) + o 1 * star (e 1) + o 2 * star (e 2) + e 3 * star (o 3) := by
    simp [assemble, Fin.sum_univ_two]; ring
  have hB : (∑ i, ∑ k, assemble e o i 0 k * star (assemble e o i 1 k)) =
      e 0 * star (o 1) + o 0 * star (e 1) + o 2 * star (e 3) + e 2 * star (o 3) := by
    simp [assemble, Fin.sum_univ_two]; ring
  have hC : (∑ j, ∑ k, assemble e o 0 j k * star (assemble e o 1 j k)) =
      e 0 * star (o 2) + o 0 * star (e 2) + o 1 * star (e 3) + e 1 * star (o 3) := by
    simp [assemble, Fin.sum_univ_two]; ring
  unfold AllOrthogonal
  rw [hA, hB, hC]
  constructor
  · rintro ⟨a, b, c⟩
    funext i
    fin_cases i
    · show sliceMap e o 0 = 0
      rw [h0, a]; simp
    · show sliceMap e o 1 = 0
      rw [h1, b]; simp
    · show sliceMap e o 2 = 0
      rw [h2, c]; simp
  · intro h
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    rw [h0] at a
    rw [h1] at b
    rw [h2] at c
    simp only [Pi.zero_apply, star_eq_zero] at a b c
    exact ⟨a, b, c⟩

lemma part3 : ∀ e : Entries 4, 2 ≤ Module.finrank ℝ (sliceMap e).ker := by
  intro e
  have h := LinearMap.finrank_range_add_finrank_ker (sliceMap e)
  have h1 : Module.finrank ℝ (LinearMap.range (sliceMap e)) ≤ Module.finrank ℝ (Entries 3) :=
    Submodule.finrank_le _
  have h4 : Module.finrank ℝ (Entries 4) = 8 := by
    simp [Entries, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have h3 : Module.finrank ℝ (Entries 3) = 6 := by
    simp [Entries, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  omega

lemma nb (x y p q r s : ℂ) (h : x * y + p * q + r * s = 0) :
    ‖x‖ * ‖y‖ ≤ ‖p‖ * ‖q‖ + ‖r‖ * ‖s‖ := by
  have h' : x * y = -(p * q + r * s) := by linear_combination h
  calc ‖x‖ * ‖y‖ = ‖x * y‖ := (norm_mul _ _).symm
    _ = ‖p * q + r * s‖ := by rw [h', norm_neg]
    _ ≤ ‖p * q‖ + ‖r * s‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_mul]

lemma inj (e : Entries 4) (h : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) (u : Entries 3)
    (hu : sliceMap e (completeOdd u 0) = 0) : u = 0 := by
  have a := congrFun hu 0
  have b := congrFun hu 1
  have c := congrFun hu 2
  simp [sliceMap, completeOdd] at a b c
  have a' := nb (starRingEnd ℂ (e 0)) (u 0) (e 1) (starRingEnd ℂ (u 1)) (e 2) (starRingEnd ℂ (u 2)) (by linear_combination a)
  have b' := nb (starRingEnd ℂ (e 0)) (u 1) (e 1) (starRingEnd ℂ (u 0)) (e 3) (starRingEnd ℂ (u 2)) (by linear_combination b)
  have c' := nb (starRingEnd ℂ (e 0)) (u 2) (e 2) (starRingEnd ℂ (u 0)) (e 3) (starRingEnd ℂ (u 1)) (by linear_combination c)
  simp only [Complex.norm_conj] at a' b' c'
  have n0 := norm_nonneg (u 0)
  have n1 := norm_nonneg (u 1)
  have n2 := norm_nonneg (u 2)
  have hS : ‖u 0‖ + ‖u 1‖ + ‖u 2‖ ≤ 0 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 h) hc, norm_nonneg (e 1), norm_nonneg (e 2), norm_nonneg (e 3)]
  have z0 : u 0 = 0 := norm_le_zero_iff.1 (by linarith)
  have z1 : u 1 = 0 := norm_le_zero_iff.1 (by linarith)
  have z2 : u 2 = 0 := norm_le_zero_iff.1 (by linarith)
  funext i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2

lemma split (u : Entries 3) (w : ℂ) :
    completeOdd u w = completeOdd u 0 + completeOdd 0 w := by
  funext i
  fin_cases i <;> simp [completeOdd]

lemma part4 : ∀ e : Entries 4, ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖ →
      ∀ w : ℂ, ∃! u : Entries 3, AllOrthogonal (assemble e (completeOdd u w)) := by
  intro e h w
  let ι : Entries 3 →ₗ[ℝ] Entries 4 :=
    { toFun := fun u => completeOdd u 0
      map_add' := by
        intro u v
        funext i
        fin_cases i <;> simp [completeOdd]
      map_smul' := by
        intro c v
        funext i
        fin_cases i <;> simp [completeOdd] }
  let L : Entries 3 →ₗ[ℝ] Entries 3 := (sliceMap e).comp ι
  have hL : ∀ u, L u = sliceMap e (completeOdd u 0) := fun u => rfl
  have key : ∀ u, sliceMap e (completeOdd u w) = L u + sliceMap e (completeOdd 0 w) := by
    intro u
    rw [split u w, map_add, hL]
  have Linj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact inj e h u (by rw [← hL]; exact hu)
  haveI : FiniteDimensional ℝ (Entries 3) := inferInstanceAs (FiniteDimensional ℝ (Fin 3 → ℂ))
  have Lsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 Linj
  obtain ⟨u, hu⟩ := Lsurj (-(sliceMap e (completeOdd 0 w)))
  refine ⟨u, ?_, ?_⟩
  · show AllOrthogonal (assemble e (completeOdd u w))
    rw [part2, LinearMap.mem_ker, key, hu]
    simp
  · intro u' hu'
    rw [part2, LinearMap.mem_ker, key] at hu'
    apply Linj
    rw [hu]
    exact eq_neg_of_add_eq_zero_left hu'

end OMA.Aux_mo_476743

theorem OMA.solution : type_of% @OMA.S_mo_476743.main :=
  ⟨OMA.Aux_mo_476743.part1, OMA.Aux_mo_476743.part2, OMA.Aux_mo_476743.part3, OMA.Aux_mo_476743.part4⟩
