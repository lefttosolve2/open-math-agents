import OMAStatements.S_arxiv_2403_03158
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α hα0 hα2
  have hF : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun x : ℝ => ((1 - x ^ α) * (-(α * (α - 1)) * x ^ (α - 2))
          + α ^ 2 * (x ^ (α - 1)) ^ 2) * (2 - x) ^ 2
        + 2 * ((1 - x ^ α) * (-α * x ^ (α - 1))) * (2 - x) + (1 - x ^ α) ^ 2)
      ((3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2))
        - (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) r := by
    intro r hr
    have hA : HasDerivAt (fun x : ℝ => x ^ α) (α * r ^ (α - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hB : HasDerivAt (fun x : ℝ => x ^ (α - 1)) ((α - 1) * r ^ (α - 2)) r := by
      have h := Real.hasDerivAt_rpow_const (x := r) (p := α - 1) (Or.inl hr.ne')
      rwa [show α - 1 - 1 = α - 2 by ring] at h
    have hC : HasDerivAt (fun x : ℝ => x ^ (α - 2)) ((α - 2) * r ^ (α - 3)) r := by
      have h := Real.hasDerivAt_rpow_const (x := r) (p := α - 2) (Or.inl hr.ne')
      rwa [show α - 2 - 1 = α - 3 by ring] at h
    have hu : HasDerivAt (fun x : ℝ => 1 - x ^ α) (-(α * r ^ (α - 1))) r := hA.const_sub 1
    have hs : HasDerivAt (fun x : ℝ => 2 - x) (-1) r := (hasDerivAt_id' r).const_sub 2
    have h1 : HasDerivAt (fun x : ℝ => (1 - x ^ α) * (-(α * (α - 1)) * x ^ (α - 2)))
        (-(α * r ^ (α - 1)) * (-(α * (α - 1)) * r ^ (α - 2))
          + (1 - r ^ α) * (-(α * (α - 1)) * ((α - 2) * r ^ (α - 3)))) r :=
      hu.mul (hC.const_mul _)
    have h2 : HasDerivAt (fun x : ℝ => α ^ 2 * (x ^ (α - 1)) ^ 2)
        (α ^ 2 * (((2:ℕ):ℝ) * (r ^ (α - 1)) ^ (2 - 1) * ((α - 1) * r ^ (α - 2)))) r :=
      (hB.pow 2).const_mul _
    have h3 : HasDerivAt (fun x : ℝ => (2 - x) ^ 2)
        (((2:ℕ):ℝ) * (2 - r) ^ (2 - 1) * (-1)) r := hs.pow 2
    have h4 : HasDerivAt (fun x : ℝ => ((1 - x ^ α) * (-(α * (α - 1)) * x ^ (α - 2))
          + α ^ 2 * (x ^ (α - 1)) ^ 2) * (2 - x) ^ 2)
        ((-(α * r ^ (α - 1)) * (-(α * (α - 1)) * r ^ (α - 2))
            + (1 - r ^ α) * (-(α * (α - 1)) * ((α - 2) * r ^ (α - 3)))
            + α ^ 2 * (((2:ℕ):ℝ) * (r ^ (α - 1)) ^ (2 - 1) * ((α - 1) * r ^ (α - 2))))
              * (2 - r) ^ 2
          + ((1 - r ^ α) * (-(α * (α - 1)) * r ^ (α - 2)) + α ^ 2 * (r ^ (α - 1)) ^ 2)
              * (((2:ℕ):ℝ) * (2 - r) ^ (2 - 1) * (-1))) r :=
      (h1.add h2).mul h3
    have h5a : HasDerivAt (fun x : ℝ => (1 - x ^ α) * (-α * x ^ (α - 1)))
        (-(α * r ^ (α - 1)) * (-α * r ^ (α - 1))
          + (1 - r ^ α) * (-α * ((α - 1) * r ^ (α - 2)))) r :=
      hu.mul (hB.const_mul _)
    have h5 : HasDerivAt (fun x : ℝ => 2 * ((1 - x ^ α) * (-α * x ^ (α - 1))) * (2 - x))
        (2 * (-(α * r ^ (α - 1)) * (-α * r ^ (α - 1))
            + (1 - r ^ α) * (-α * ((α - 1) * r ^ (α - 2)))) * (2 - r)
          + 2 * ((1 - r ^ α) * (-α * r ^ (α - 1))) * (-1)) r :=
      (h5a.const_mul 2).mul hs
    have h6 : HasDerivAt (fun x : ℝ => (1 - x ^ α) ^ 2)
        (((2:ℕ):ℝ) * (1 - r ^ α) ^ (2 - 1) * (-(α * r ^ (α - 1)))) r := hu.pow 2
    have h7 := (h4.add h5).add h6
    refine h7.congr_deriv ?_
    have e1 : (2 - 1 : ℕ) = 1 := rfl
    rw [e1]
    push_cast
    ring
  have hcont : ∀ r ∈ Set.uIcc (1:ℝ) 2, ContinuousWithinAt
      (fun r : ℝ => (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2))
        - (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2)
      (Set.uIcc (1:ℝ) 2) r := by
    intro r hr
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    have cA : ContinuousAt (fun x : ℝ => x ^ α) r := Real.continuousAt_rpow_const _ _ (Or.inl hr0)
    have cB : ContinuousAt (fun x : ℝ => x ^ (α - 1)) r :=
      Real.continuousAt_rpow_const _ _ (Or.inl hr0)
    have cC : ContinuousAt (fun x : ℝ => x ^ (α - 2)) r :=
      Real.continuousAt_rpow_const _ _ (Or.inl hr0)
    have cD : ContinuousAt (fun x : ℝ => x ^ (α - 3)) r :=
      Real.continuousAt_rpow_const _ _ (Or.inl hr0)
    have c : ContinuousAt (fun r : ℝ => (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2))
        - (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) r :=
      (((continuousAt_const.mul (continuousAt_const.mul cB)).mul
        (continuousAt_const.mul cC)).sub
        ((continuousAt_const.sub cA).mul (continuousAt_const.mul cD))).mul
        ((continuousAt_const.sub continuousAt_id).pow 2)
    exact c.continuousWithinAt
  have key : (∫ r in (1 : ℝ)..2, (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2))
      - (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2)
      = (1 - (2:ℝ) ^ α) ^ 2 - α ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hF r (by
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hr
        linarith [hr.1]))
      (ContinuousOn.intervalIntegrable hcont)]
    simp only [Real.one_rpow]
    ring
  rw [key]
  have h2α : (1:ℝ) < 2 ^ α := Real.one_lt_rpow (by norm_num) hα0
  nlinarith [mul_pos (sub_pos.mpr h2α) (sub_pos.mpr h2α)]
