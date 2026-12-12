import OMAReductions.R_mo_454332_R1
import Mathlib

-- For each j ≠ i take a linear form vanishing at x j and equal to 1 at x i
-- (a 2x2 minor of the pair, normalised); the product over j ≠ i is the separator.
open MvPolynomial in
theorem OMA.solution : OMA.R_mo_454332_R1.H3 := by
  classical
  intro K _ n q x hx i
  have hlin : ∀ j : Fin q, ∃ g : MvPolynomial (Fin n) K,
      g.IsHomogeneous 1 ∧ (j ≠ i → eval (x j) g = 0 ∧ eval (x i) g = 1) := by
    intro j
    by_cases hji : j = i
    · exact ⟨0, isHomogeneous_zero _ _ _, fun h => absurd hji h⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin n, x j k ≠ 0 := by
      by_contra! hz
      exact hx.1 j (funext hz)
    obtain ⟨l, hl⟩ : ∃ l : Fin n, x j k * x i l - x j l * x i k ≠ 0 := by
      by_contra! hz
      apply hx.2 i j (Ne.symm hji) (x i k / x j k)
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hk]
      linear_combination hz l
    obtain ⟨d, hd⟩ : ∃ d : K, d = x j k * x i l - x j l * x i k := ⟨_, rfl⟩
    rw [← hd] at hl
    refine ⟨C (d⁻¹ * x j k) * X l - C (d⁻¹ * x j l) * X k,
      (isHomogeneous_C_mul_X _ l).sub (isHomogeneous_C_mul_X _ k), fun _ => ⟨?_, ?_⟩⟩
    · simp only [map_sub, map_mul, eval_C, eval_X]
      ring
    · simp only [map_sub, map_mul, eval_C, eval_X]
      rw [show d⁻¹ * x j k * x i l - d⁻¹ * x j l * x i k
          = d⁻¹ * (x j k * x i l - x j l * x i k) by ring, ← hd, inv_mul_cancel₀ hl]
  choose g hg using hlin
  have hhom : (∏ j ∈ Finset.univ.erase i, g j).IsHomogeneous (q - 1) := by
    have h := IsHomogeneous.prod (Finset.univ.erase i) g (fun _ => 1) (fun j _ => (hg j).1)
    simpa using h
  refine ⟨⟨∏ j ∈ Finset.univ.erase i, g j, hhom⟩, fun j => ?_⟩
  show eval (x j) (∏ j ∈ Finset.univ.erase i, g j) = _
  rw [map_prod]
  by_cases hji : j = i
  · rw [if_pos hji, hji]
    exact Finset.prod_eq_one fun t ht => ((hg t).2 (Finset.ne_of_mem_erase ht)).2
  · rw [if_neg hji]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ((hg j).2 hji).1
