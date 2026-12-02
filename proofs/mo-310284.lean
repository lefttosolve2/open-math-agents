import OMAStatements.S_mo_310284

open MeasureTheory Finset

theorem OMA.solution : type_of% @OMA.S_mo_310284.main := by
  classical
  intro D ι _ _ _ _ _ μ _ w hw u f he
  let b (i : ι) := ∫ y, u i y * f y ∂μ
  have hi {g : D → ℝ} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : D) : f x + ∑ i, w i * u i x * b i = 0 := by
    have h := he x
    simp_rw [sum_mul, mul_assoc] at h
    have hint (i : ι) : Integrable (fun y => w i * (u i x * (u i y * f y))) μ := hi (by fun_prop)
    rw [integral_finsetSum _ (fun i _ => hint i)] at h
    simpa [integral_const_mul, b, mul_assoc] using h
  have hfun : (fun x => f x ^ 2 + ∑ i, (w i*b i)*(u i x * f x)) = 0 := by
    funext x
    have hh := congrArg (fun z : ℝ => z*f x) (hpoint x)
    simp only [add_mul, sum_mul, zero_mul] at hh
    change _ = (0:ℝ)
    convert hh using 1
    simp only [sq]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have hint := congrArg (fun g : D → ℝ => ∫ x, g x ∂μ) hfun
  have hfi : Integrable (fun x => f x ^ 2) μ := hi (by fun_prop)
  have hwi (i : ι) : Integrable (fun x => (w i*b i)*(u i x*f x)) μ := hi (by fun_prop)
  simp only [Pi.zero_apply, integral_zero, integral_add hfi (integrable_finsetSum _ (fun i _ => hwi i)),
    integral_finsetSum _ (fun i _ => hwi i), integral_const_mul] at hint
  have hsum : ∑ i, w i*b i*b i ≤ 0 := by
    change (∫ x, f x ^ 2 ∂μ) + ∑ i, w i*b i*b i = 0 at hint
    have hnon : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
    linarith
  have hn (i : ι) : 0 ≤ w i*b i*b i := by nlinarith [mul_nonneg (hw i) (sq_nonneg (b i))]
  have hz (i : ι) : w i*b i = 0 := by
    have h := (single_le_sum (fun j _ => hn j) (mem_univ i)).trans hsum
    rcases mul_eq_zero.mp (le_antisymm h (hn i)) with h | h
    · exact h
    · rw [h,mul_zero]
  ext x
  have h := hpoint x
  simp only [mul_right_comm (w _) _ (b _), hz, zero_mul, sum_const_zero, add_zero] at h
  exact h
