import OMAStatements.S_mo_423694

open MeasureTheory OMA.S_mo_423694
open scoped Matrix

private theorem mass_continuous {L : ℕ} (N : ℕ) (i : Fin L) :
    Continuous (mass N i) := by
  unfold mass
  apply continuous_finsetSum
  intro j _
  have h : Continuous (fun U : Matrices L => U i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact h.norm.pow 2

private theorem mass_range {L : ℕ} (N : ℕ) (i : Fin L) (U : Matrices L) :
    0 ≤ mass N i U ∧ mass N i U ≤ (L : ℝ) := by
  constructor
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · calc
      mass N i U ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < N), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have hmat := Matrix.mem_unitaryGroup_iff.mp U.property
        have hentry := congrArg (fun A : Matrix (Fin L) (Fin L) ℂ => A i i) hmat
        change ((U : Matrix (Fin L) (Fin L) ℂ) *
          (U : Matrix (Fin L) (Fin L) ℂ)ᴴ) i i = _ at hentry
        rw [Matrix.mul_apply] at hentry
        have hrowC : ((∑ k : Fin L, ‖U i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
          simpa [Matrix.conjTranspose_apply, Complex.mul_conj'] using hentry
        have hrow : (∑ k : Fin L, ‖U i k‖ ^ 2) = 1 := by exact_mod_cast hrowC
        rw [← hrow]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (‖U i k‖)) (Finset.mem_univ j)
      _ ≤ L := by
        have hcard : (Finset.univ.filter (fun j : Fin L => j.val < N)).card ≤ L := by
          simpa using (Finset.card_le_card (Finset.filter_subset
            (fun j : Fin L => j.val < N) Finset.univ))
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
          (show ((Finset.univ.filter (fun j : Fin L => j.val < N)).card : ℝ) ≤ L by
            exact_mod_cast hcard)

private def swapRows {L : ℕ} (i j : Fin L) : Matrices L :=
  ⟨(Equiv.swap i j).permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩

private theorem swapRows_apply {L : ℕ} (i j k l : Fin L) (U : Matrices L) :
    (swapRows i j * U) k l = U (Equiv.swap i j k) l := by
  change ((Equiv.swap i j).permMatrix ℂ * (U : Matrix (Fin L) (Fin L) ℂ)) k l = _
  exact congrFun (Matrix.permMatrix_mulVec (σ := Equiv.swap i j)
    (v := fun r => U r l)) k

theorem OMA.solution : type_of% @OMA.S_mo_423694.main := by
  intro N i j hij μ _ _ _
  let L : ℕ := 2 * N
  let D (U : Matrices L) := mass N i U - mass N j U
  let W := weight N i j
  let a : ℝ := 4 * (L : ℝ) / 3
  have ha : 0 ≤ a := by positivity
  have hW (U : Matrices L) : W U = Real.exp (-a * D U) := rfl
  have hDc : Continuous D := (mass_continuous N i).sub (mass_continuous N j)
  have hWc : Continuous W := by
    change Continuous (fun U : Matrices L => Real.exp (-a * D U))
    fun_prop
  have hDb (U : Matrices L) : |D U| ≤ (L : ℝ) := by
    have hi := mass_range N i U
    have hj := mass_range N j U
    apply abs_le.mpr
    dsimp [D]
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
  let B : ℝ := Real.exp (a * (L : ℝ))
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hWb (U : Matrices L) : W U ≤ B := by
    rw [hW]
    apply Real.exp_le_exp.mpr
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hDb U)) ha
  have hWi : Integrable W μ := by
    refine (integrable_const B).mono' hWc.aestronglyMeasurable ?_
    exact ae_of_all _ (fun U => by
      have hp : 0 < W U := by rw [hW]; exact Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_pos hp]
      exact hWb U)
  have hposZ : 0 < ∫ U, W U ∂μ := by
    have hpos (U : Matrices L) : 0 < W U := by rw [hW]; exact Real.exp_pos _
    rw [integral_pos_iff_support_of_nonneg (fun U => (hpos U).le) hWi]
    have hsupp : Function.support W = Set.univ := by
      ext U
      simp [Function.mem_support, (hpos U).ne']
    simp [hsupp]
  have hmi (k : Fin L) : Integrable (fun U => mass N k U * W U) μ := by
    refine (integrable_const ((L : ℝ) * B)).mono'
      ((mass_continuous N k).mul hWc).aestronglyMeasurable ?_
    refine ae_of_all _ (fun U => ?_)
    have hk := mass_range N k U
    have hp : 0 ≤ W U := by rw [hW]; exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.1 hp)]
    exact mul_le_mul hk.2 (hWb U) hp (Nat.cast_nonneg L)
  let F (U : Matrices L) := D U * W U
  have hFdef : F = fun U => mass N i U * W U - mass N j U * W U := by
    funext U
    simp [F, D, sub_mul]
  have hFi : Integrable F μ := by
    rw [hFdef]
    exact (hmi i).sub (hmi j)
  let S := swapRows i j
  have hswap (U : Matrices L) : D (S * U) = -D U := by
    unfold D mass
    simp [S, swapRows_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hswapF (U : Matrices L) : F U + F (S * U) ≤ 0 := by
    unfold F
    rw [hW, hW, hswap]
    rw [show D U * Real.exp (-a * D U) +
      -D U * Real.exp (-a * -D U) =
      D U * (Real.exp (-a * D U) - Real.exp (-a * -D U)) by ring]
    by_cases h : 0 ≤ D U
    · apply mul_nonpos_of_nonneg_of_nonpos h
      apply sub_nonpos.mpr
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ha h]
    · apply mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
      apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ha (neg_nonneg.mpr (le_of_not_ge h))]
  have hsumNonpos : (∫ U, F U + F (S * U) ∂μ) ≤ 0 :=
    integral_nonpos hswapF
  rw [integral_add hFi (hFi.comp_mul_left S), integral_mul_left_eq_self F S] at hsumNonpos
  have hord : biasedMean N i j i μ ≤ biasedMean N i j j μ := by
    unfold biasedMean
    change (∫ U, mass N i U * W U ∂μ) / (∫ U, W U ∂μ) ≤
      (∫ U, mass N j U * W U ∂μ) / (∫ U, W U ∂μ)
    apply div_le_div_of_nonneg_right _ hposZ.le
    rw [hFdef, integral_sub (hmi i) (hmi j)] at hsumNonpos
    linarith
  linarith [neg_le_abs (biasedMean N i j i μ - 3 / 4),
    le_abs_self (biasedMean N i j j μ - 1 / 4)]
