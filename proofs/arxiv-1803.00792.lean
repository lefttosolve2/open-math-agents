import OMAStatements.S_arxiv_1803_00792
import Mathlib

/-!
Reservoir part: term by term, a flip at site i changes at most one of the two factors, so
flip(x) flip(y) - x y = x (flip(y) - y) + y (flip(x) - x).
Bulk part: with a = E x - η x and b = E y - η y for the exchanged configuration E,
E x E y - η x η y = η x b + η y a + a b, and a b vanishes unless the pair (i, j) is (x, y) or
(y, x), where it equals -(η y - η x)^2. The kernel is symmetric, which gives the correction term.
-/

open OMA.S_arxiv_1803_00792 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00792.main := by
  intro N _ γ c α β _ _ _ _ _ _ η _ x y hxy
  dsimp only
  have hyx : y ≠ x := Ne.symm hxy
  have hres : ∀ (Z : Set ℤ) (ρ : ℝ),
      reservoir (kernel γ c) Z ρ (fun ξ => ξ x * ξ y) η
        = η x * reservoir (kernel γ c) Z ρ (fun ξ => ξ y) η
          + η y * reservoir (kernel γ c) Z ρ (fun ξ => ξ x) η := by
    intro Z ρ
    simp only [reservoir]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold OMA.S_arxiv_1803_00792.flip
    by_cases hxi : x = i
    · rw [if_pos hxi, if_neg (fun h => hxy (hxi.trans h.symm))]
      ring
    · rw [if_neg hxi]
      by_cases hyi : y = i
      · rw [if_pos hyi]
        ring
      · rw [if_neg hyi]
        ring
  have hsplit : ∑ i : Site N, ∑ j : Site N, kernel γ c (siteNumber i - siteNumber j)
        * (exchange η i j x * exchange η i j y - η x * η y)
      = η x * ∑ i : Site N, ∑ j : Site N, kernel γ c (siteNumber i - siteNumber j)
          * (exchange η i j y - η y)
        + η y * ∑ i : Site N, ∑ j : Site N, kernel γ c (siteNumber i - siteNumber j)
          * (exchange η i j x - η x)
        + ∑ i : Site N, ∑ j : Site N, kernel γ c (siteNumber i - siteNumber j)
          * ((exchange η i j x - η x) * (exchange η i j y - η y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hz : ∀ i ∈ (Finset.univ : Finset (Site N)), i ≠ x ∧ i ≠ y →
      ∑ j : Site N, kernel γ c (siteNumber i - siteNumber j)
          * ((exchange η i j x - η x) * (exchange η i j y - η y)) = 0 := by
    intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    unfold exchange
    have hxi : x ≠ i := fun h => hi.1 h.symm
    have hyi : y ≠ i := fun h => hi.2 h.symm
    rw [if_neg hxi, if_neg hyi]
    by_cases hxj : x = j
    · rw [if_pos hxj, if_neg (fun h => hxy (hxj.trans h.symm))]
      ring
    · rw [if_neg hxj]
      ring
  have hzx : ∀ j ∈ (Finset.univ : Finset (Site N)), j ≠ y →
      kernel γ c (siteNumber x - siteNumber j)
          * ((exchange η x j x - η x) * (exchange η x j y - η y)) = 0 := by
    intro j _ hjy
    unfold exchange
    rw [if_neg hyx, if_neg (Ne.symm hjy)]
    ring
  have hzy : ∀ j ∈ (Finset.univ : Finset (Site N)), j ≠ x →
      kernel γ c (siteNumber y - siteNumber j)
          * ((exchange η y j x - η x) * (exchange η y j y - η y)) = 0 := by
    intro j _ hjx
    unfold exchange
    rw [if_neg hxy, if_neg (Ne.symm hjx)]
    ring
  have hk : kernel γ c (siteNumber x - siteNumber y)
      = kernel γ c (siteNumber y - siteNumber x) := by
    rw [← neg_sub]
    unfold kernel
    simp only [neg_eq_zero, Int.cast_neg, abs_neg]
  have ex1 : exchange η x y x = η y := by
    unfold exchange
    rw [if_pos rfl]
  have ex2 : exchange η x y y = η x := by
    unfold exchange
    rw [if_neg hyx, if_pos rfl]
  have ex3 : exchange η y x x = η y := by
    unfold exchange
    rw [if_neg hxy, if_pos rfl]
  have ex4 : exchange η y x y = η x := by
    unfold exchange
    rw [if_pos rfl]
  have hsum : ∑ i : Site N, ∑ j : Site N, kernel γ c (siteNumber i - siteNumber j)
        * ((exchange η i j x - η x) * (exchange η i j y - η y))
      = -(2 * kernel γ c (siteNumber y - siteNumber x) * (η y - η x) ^ 2) := by
    rw [Finset.sum_eq_add_of_mem x y (Finset.mem_univ _) (Finset.mem_univ _) hxy hz,
      Finset.sum_eq_single y hzx (fun h => absurd (Finset.mem_univ y) h),
      Finset.sum_eq_single x hzy (fun h => absurd (Finset.mem_univ x) h),
      hk, ex1, ex2, ex3, ex4]
    ring
  refine ⟨?_, hres _ _, hres _ _⟩
  simp only [bulk]
  rw [hsplit, hsum]
  ring
