import OMAStatements.S_mo_310284

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_310284.main := by
  classical
  intro D ι _ _ _ _ _ μ _ w hw u f h
  let c (i : ι) := ∫ x, u i x * f x ∂μ
  have hInt (g : D → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hInter (a : ι → ℝ) :
      (∫ x, (∑ i, a i * (u i x * f x)) ∂μ) = ∑ i, a i * c i := by
    rw [integral_finsetSum Finset.univ (fun i _ => hInt _ (by fun_prop))]
    simp only [integral_const_mul, c]
  have hEq (x : D) : f x + ∑ i, w i * u i x * c i = 0 := by
    have hh : (fun y => (∑ i, w i * u i x * u i y) * f y) =
        (fun y => ∑ i, (w i * u i x) * (u i y * f y)) := by
      funext y
      simp only [Finset.sum_mul, mul_assoc]
    have hf := h x
    rw [hh, hInter] at hf
    exact hf
  have hId (x : D) : f x * f x = -∑ i, (w i * c i) * (u i x * f x) := by
    have hh : f x = -(∑ i, w i * u i x * c i) := eq_neg_of_add_eq_zero_left (hEq x)
    nth_rw 1 [hh]
    rw [neg_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSquare : (∫ x, f x * f x ∂μ) = -(∑ i, w i * c i ^ 2) := by
    simp_rw [hId, integral_neg, hInter]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSum : ∑ i, w i * c i ^ 2 = 0 := by
    have hn : 0 ≤ ∫ x, f x * f x ∂μ := integral_nonneg fun x => mul_self_nonneg (f x)
    have hp : 0 ≤ ∑ i, w i * c i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    linarith
  ext x
  change f x = 0
  have hz (i : ι) : w i * c i = 0 := by
    have hi := Finset.single_le_sum (f := fun j => w j * c j ^ 2)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ i)
    rw [hSum] at hi
    rcases mul_eq_zero.mp (le_antisymm hi (mul_nonneg (hw i) (sq_nonneg _))) with hwi | hci
    · simp [hwi]
    · have hc : c i = 0 := by nlinarith [sq_nonneg (c i)]
      simp [hc]
  simpa only [mul_right_comm (w _) (u _ x) (c _), hz, zero_mul,
    Finset.sum_const_zero, add_zero] using hEq x
