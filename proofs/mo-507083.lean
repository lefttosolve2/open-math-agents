import OMAStatements.S_mo_507083
import Mathlib

/-!
Take F = prod (L j - t) + prod (L j + t). At t = 0 both products agree, and on each hyperplane
L i = -t or L i = t one product vanishes. If F factored into real linear forms, evaluating at the
complex point (1, 0, 4 I), where F vanishes, forces c = 0 or a factor with a i = d i = 0, so the
factorisation vanishes at (1, 0, 1), whereas F takes the value 34 there.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  refine ⟨∏ j, (L j - t) + ∏ j, (L j + t), ?_, ?_, ?_⟩
  · intro a b
    simp [L, x, y, t, Fin.prod_univ_four]
    ring
  · intro z i
    constructor
    · intro h
      have h0 : eval z (∏ j, (L j + t)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h
      rw [map_add, h0, add_zero, map_prod]
    · intro h
      have h0 : eval z (∏ j, (L j - t)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h
      rw [map_add, h0, zero_add, map_prod]
  · rintro ⟨c, a, b, d, hF⟩
    have key : ∀ w : Fin 3 → ℂ, aeval w (∏ j, (L j - t) + ∏ j, (L j + t)) =
        (c : ℂ) * ∏ i, ((a i : ℂ) * w 0 + (b i : ℂ) * w 1 + (d i : ℂ) * w 2) := by
      intro w
      rw [hF]
      simp [x, y, t]
    have e1 : aeval (![1, 0, 4 * Complex.I] : Fin 3 → ℂ) (∏ j, (L j - t) + ∏ j, (L j + t)) = 0 := by
      simp [L, x, y, t, Fin.prod_univ_four]
      linear_combination (512 * Complex.I ^ 2) * Complex.I_sq
    have e2 : aeval (![1, 0, 1] : Fin 3 → ℂ) (∏ j, (L j - t) + ∏ j, (L j + t)) = 34 := by
      simp [L, x, y, t, Fin.prod_univ_four]
      norm_num
    rw [key] at e1 e2
    rcases mul_eq_zero.1 e1 with hc | hp
    · rw [hc, zero_mul] at e2
      norm_num at e2
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hp
      have hre := congrArg Complex.re hi
      have him := congrArg Complex.im hi
      simp at hre him
      have hz : ∏ i, ((a i : ℂ) * (![1, 0, 1] : Fin 3 → ℂ) 0 + (b i : ℂ) * (![1, 0, 1] : Fin 3 → ℂ) 1
          + (d i : ℂ) * (![1, 0, 1] : Fin 3 → ℂ) 2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hre, him])
      rw [hz, mul_zero] at e2
      norm_num at e2
