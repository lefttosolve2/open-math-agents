import OMAStatements.S_mo_266357
open OMA.S_mo_266357
namespace OMAAux_S_mo_266357
lemma best (a b : ℝ) (hb : 0 ≤ b) (hab : b < a) (X : Mat) (hdet : X.det = 0)
    (herr : errorSq !![a, 0; 0, b] X ≤ b^2) : X = !![a, 0; 0, 0] := by
  obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h0 : X 0 0 * v 0 + X 0 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hXv 0
  have h1 : X 1 0 * v 0 + X 1 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hXv 1
  have herr' : (a - X 0 0)^2 + (X 0 1)^2 + (X 1 0)^2 + (b - X 1 1)^2 ≤ b^2 := by
    simpa [errorSq] using herr
  have cs : ∀ p q : ℝ, (p * v 0 + q * v 1)^2 ≤ (p^2+q^2) * ((v 0)^2 + (v 1)^2) := by
    intro p q
    nlinarith [sq_nonneg (p * v 1 - q * v 0)]
  have e0 : a * v 0 = (a - X 0 0) * v 0 + (- X 0 1) * v 1 := by linear_combination h0
  have e1 : b * v 1 = (- X 1 0) * v 0 + (b - X 1 1) * v 1 := by linear_combination h1
  have c0 := cs (a - X 0 0) (- X 0 1)
  have c1 := cs (- X 1 0) (b - X 1 1)
  rw [← e0] at c0
  rw [← e1] at c1
  have hn : 0 ≤ (v 0)^2 + (v 1)^2 := by positivity
  have key : (a^2 - b^2) * (v 0)^2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right herr' hn]
  have hv0 : v 0 = 0 := by
    have hab2 : 0 < a^2 - b^2 := by nlinarith
    have : (v 0)^2 ≤ 0 := by nlinarith
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm this (sq_nonneg _))
  have hv1 : v 1 ≠ 0 := by
    intro h
    apply hv
    funext i
    fin_cases i
    · exact hv0
    · exact h
  have x01 : X 0 1 = 0 := by simpa [hv0, hv1] using h0
  have x11 : X 1 1 = 0 := by simpa [hv0, hv1] using h1
  rw [x01, x11] at herr'
  have x00 : X 0 0 = a := by
    have : (a - X 0 0)^2 ≤ 0 := by nlinarith [sq_nonneg (X 1 0)]
    have := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm this (sq_nonneg _))
    linarith
  have x10 : X 1 0 = 0 := by
    have : (X 1 0)^2 ≤ 0 := by nlinarith [sq_nonneg (a - X 0 0)]
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm this (sq_nonneg _))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x00, x01, x10, x11]
theorem main_aux : ∀ F : Mat → Mat,
    (∀ Y, (F Y).det = 0 ∧
      ∀ X : Mat, X.det = 0 → errorSq Y (F Y) ≤ errorSq Y X) →
    ¬ DifferentiableAt ℝ F (1 : Mat)  := by
  intro F hF hd
  have hc : ContinuousAt F 1 := hd.continuousAt
  have path : Continuous (fun t : ℝ => (!![1 + t, 0; 0, 1] : Mat)) := by
    refine continuous_matrix (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have h1 : (!![1 + (0:ℝ), 0; 0, 1] : Mat) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hg : ContinuousAt (fun t : ℝ => F !![1 + t, 0; 0, 1] 0 0) 0 := by
    have h2 : ContinuousAt F (!![1 + (0:ℝ), 0; 0, 1]) := by
      rw [h1]; exact hc
    have h3 : Continuous (fun x : Mat => x 0 0) := continuous_id.matrix_elem 0 0
    exact h3.continuousAt.comp (h2.comp (f := fun t : ℝ => (!![1 + t, 0; 0, 1] : Mat)) path.continuousAt)
  have right : ∀ t ∈ Set.Ioo (0:ℝ) 1, F !![1 + t, 0; 0, 1] 0 0 = 1 + t := by
    intro t ht
    have hm := (hF !![1 + t, 0; 0, 1]).2 !![1 + t, 0; 0, 0] (by simp [Matrix.det_fin_two_of])
    have he : errorSq !![1 + t, 0; 0, 1] !![1 + t, 0; 0, 0] = 1^2 := by simp [errorSq]
    rw [he] at hm
    rw [best (1 + t) 1 zero_le_one (by linarith [ht.1]) _ (hF _).1 hm]
    simp
  have left : ∀ t ∈ Set.Ioo (-1:ℝ) 0, F !![1 + t, 0; 0, 1] 0 0 = 0 := by
    intro t ht
    have hm := (hF !![1 + t, 0; 0, 1]).2 !![0, 0; 0, 1] (by simp [Matrix.det_fin_two_of])
    have he : errorSq !![1 + t, 0; 0, 1] !![0, 0; 0, 1] = (1 + t)^2 := by simp [errorSq]
    rw [he] at hm
    set X := F !![1 + t, 0; 0, 1] with hX
    have hdet : X.det = 0 := (hF _).1
    have := best 1 (1 + t) (by linarith [ht.1]) (by linarith [ht.2]) !![X 1 1, X 1 0; X 0 1, X 0 0]
      (by
        rw [Matrix.det_fin_two_of]
        rw [Matrix.det_fin_two] at hdet
        linear_combination hdet)
      (by
        simp [errorSq] at hm ⊢
        linarith)
    have := congrFun (congrFun this 1) 1
    simpa using this
  have r : F !![1 + (0:ℝ), 0; 0, 1] 0 0 = 1 := by
    have l1 := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have l2 : Filter.Tendsto (fun t : ℝ => 1 + t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have : Filter.Tendsto (fun t : ℝ => 1 + t) (nhds 0) (nhds (1 + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique l1 (l2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact (right t ht).symm
  have l : F !![1 + (0:ℝ), 0; 0, 1] 0 0 = 0 := by
    have l1 := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0:ℝ)))
    refine tendsto_nhds_unique l1 (Filter.Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with t ht
    exact (left t ht).symm
  rw [r] at l
  exact one_ne_zero l
end OMAAux_S_mo_266357

theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by exact @OMAAux_S_mo_266357.main_aux
