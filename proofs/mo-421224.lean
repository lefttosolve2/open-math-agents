import OMAStatements.S_mo_421224
import Mathlib

namespace Mo421224

open OMA.S_mo_421224 MvPolynomial

private def n0 : Freq := ![1, 0, 0]

private lemma n0_ne_neg : n0 ≠ -n0 := by
  intro h
  have := congrFun h 0
  simp [n0] at this

private noncomputable def tCounter : Field := fun n =>
  if n = n0 then X 1 ^ 3
  else if n = -n0 then X 2 ^ 3
  else 0

private lemma conjP_X1_cube : conjP (X 1 ^ 3 : P) = X 2 ^ 3 := by
  simp [conjP, map_pow, rename_X]

private lemma conjP_X2_cube : conjP (X 2 ^ 3 : P) = X 1 ^ 3 := by
  simp [conjP, map_pow, rename_X]

private lemma conjP_zero : conjP (0 : P) = 0 := by
  simp [conjP]

private lemma tCounter_tensor : Tensor 3 tCounter := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold tCounter
    split_ifs
    · simpa using (isHomogeneous_X ℂ (1 : Fin 3)).pow 3
    · simpa using (isHomogeneous_X ℂ (2 : Fin 3)).pow 3
    · exact isHomogeneous_zero (Fin 3) ℂ 3
  · intro n
    by_cases h1 : n = n0
    · subst h1
      simp [tCounter, n0_ne_neg.symm, conjP_X1_cube]
    · by_cases h2 : n = -n0
      · subst h2
        simp [tCounter, h1, conjP_X2_cube]
      · have h3 : -n ≠ n0 := fun h => h2 (by rw [← neg_neg n, h])
        have h4 : -n ≠ -n0 := fun h => h1 (neg_injective h)
        simp [tCounter, h1, h2, h3, h4, conjP_zero]
  · intro d r
    refine ⟨(2 : ℝ) ^ r * max ‖coeff d (X 1 ^ 3 : P)‖ ‖coeff d (X 2 ^ 3 : P)‖, fun n => ?_⟩
    unfold tCounter
    split_ifs with h1 h2
    · subst h1
      have hsum : (1 + ∑ j : Fin 3, |(n0 j : ℝ)|) = 2 := by
        simp [n0, Fin.sum_univ_three]
        norm_num
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · subst h2
      have hsum : (1 + ∑ j : Fin 3, |((-n0) j : ℝ)|) = 2 := by
        simp [n0, Fin.sum_univ_three]
        norm_num
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · simp only [coeff_zero, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (le_trans (norm_nonneg _) (le_max_left _ _))

private lemma tCounter_lap (n : Freq) : lap (tCounter n) = 0 := by
  unfold tCounter lap
  split_ifs
  · simp [pderiv_X]
  · simp [pderiv_X, show (3 : P) = C 3 from rfl]
  · simp

private lemma symbol_n0 : symbol n0 = X 0 := by
  simp [symbol, n0]

private lemma codazzi_lap_zero (c : P) (hdeg : c.IsHomogeneous 3) (hlap : lap c = 0)
    (h1 : pderiv 1 c = 0) (h2 : pderiv 2 c = 0) : c = 0 := by
  -- Every monomial d in c.support has d 1 = 0 and d 2 = 0 (since char ℂ = 0)
  have hd12 : ∀ d : Fin 3 →₀ ℕ, coeff d c ≠ 0 → d 1 = 0 ∧ d 2 = 0 := by
    intro d hd
    constructor
    · by_contra hne
      let d' : Fin 3 →₀ ℕ := d - Finsupp.single 1 1
      have hcoef := congrArg (coeff d') h1
      rw [coeff_zero, coeff_pderiv] at hcoef
      have hadd : d' + Finsupp.single 1 1 = d := by
        ext i
        by_cases hi : i = 1
        · subst hi; simp [d']; omega
        · simp [d', hi]
      rw [hadd] at hcoef
      have hcast : ((d' 1 : ℂ) + 1) ≠ 0 := by
        have hnat : d' 1 + 1 = d 1 := by simp [d']; omega
        exact_mod_cast (show d' 1 + 1 ≠ 0 by omega)
      rcases mul_eq_zero.mp hcoef with h | h
      · exact hd h
      · exact hcast h
    · by_contra hne
      let d' : Fin 3 →₀ ℕ := d - Finsupp.single 2 1
      have hcoef := congrArg (coeff d') h2
      rw [coeff_zero, coeff_pderiv] at hcoef
      have hadd : d' + Finsupp.single 2 1 = d := by
        ext i
        by_cases hi : i = 2
        · subst hi; simp [d']; omega
        · simp [d', hi]
      rw [hadd] at hcoef
      have hcast : ((d' 2 : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (show d' 2 + 1 ≠ 0 by omega)
      rcases mul_eq_zero.mp hcoef with h | h
      · exact hd h
      · exact hcast h
  -- Since c is homogeneous of degree 3, any d in support has d 0 = 3, contradicted by lap c = 0
  ext d
  rw [coeff_zero]
  by_contra hd
  obtain ⟨hd1, hd2⟩ := hd12 d hd
  have hsum : d 0 + d 1 + d 2 = 3 := by
    have := hdeg hd
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hd0 : d 0 = 3 := by omega
  have hlap0 : pderiv 0 (pderiv 0 c) = 0 := by
    rw [lap, h2, map_zero, mul_zero, add_zero] at hlap
    exact hlap
  have hcoef := congrArg (coeff (Finsupp.single 0 1)) hlap0
  rw [coeff_zero, coeff_pderiv, coeff_pderiv] at hcoef
  have heq : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 0 1 + Finsupp.single 0 1 = d := by
    ext i
    fin_cases i
    · simp [hd0]
    · simp [hd1]
    · simp [hd2]
  rw [heq] at hcoef
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hcoef
  norm_num at hcoef
  exact hd hcoef

private theorem disproof_main :
    ¬ (∀ k ≥ 3, ∀ t : Field, Tensor k t → (∀ n, lap (t n) = 0) →
      ∃ a c : Field, Tensor (k-1) a ∧ Tensor k c ∧ (∀ n, lap (c n) = 0) ∧ Codazzi c ∧
        ∀ n, ∃ q : P, t n = C Complex.I * symbol n * a n + metric * q + c n) := by
  intro h
  obtain ⟨a, c, _, hcT, hclap, hcCod, hdecomp⟩ := h 3 (le_rfl) tCounter tCounter_tensor tCounter_lap
  obtain ⟨q, hq⟩ := hdecomp n0
  have hc1 : pderiv 1 (c n0) = 0 := by
    have := hcCod n0 0 1
    simp [symbol_n0, pderiv_X] at this
    exact this
  have hc2 : pderiv 2 (c n0) = 0 := by
    have := hcCod n0 0 2
    simp [symbol_n0, pderiv_X] at this
    exact this
  have hcn0 : c n0 = 0 := codazzi_lap_zero (c n0) (hcT.1 n0) (hclap n0) hc1 hc2
  have heval := congrArg (eval ![0, 1, 0]) hq
  simp [tCounter, symbol_n0, metric, hcn0] at heval

end Mo421224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421224.main) := Mo421224.disproof_main
