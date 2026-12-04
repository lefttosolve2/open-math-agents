import OMAStatements.S_mo_175866
import Mathlib

open OMA.S_mo_175866 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  constructor
  · constructor
    · rintro ⟨l, hl⟩
      by_cases hall : ∀ i, l i = 0
      · refine ⟨fun _ => 0, fun _ => 0, fun i k => ?_⟩
        have h1 : P i ⬝ᵥ P i = 0 := by
          have h0 := hl i i
          unfold covariance at h0
          rw [h0, hall i, mul_zero]
        have h2 : P i = 0 := dotProduct_self_eq_zero.1 h1
        rw [h2]
        simp
      · push_neg at hall
        obtain ⟨j, hj⟩ := hall
        refine ⟨fun i => l i / l j, P j, fun i k => ?_⟩
        have hv : (P i - (l i / l j) • P j) ⬝ᵥ (P i - (l i / l j) • P j) = 0 := by
          have hii := hl i i
          have hij := hl i j
          have hji := hl j i
          have hjj := hl j j
          unfold covariance at hii hij hji hjj
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hii, hij, hji, hjj]
          field_simp
          ring
        have h2 := dotProduct_self_eq_zero.1 hv
        have h3 := congrFun h2 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        linarith
    · rintro ⟨a, u, hP⟩
      refine ⟨fun i => a i * Real.sqrt (u ⬝ᵥ u), fun i j => ?_⟩
      unfold covariance
      have huu : 0 ≤ u ⬝ᵥ u := by
        show 0 ≤ ∑ k, u k * u k
        exact Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)
      have hPi : ∀ i, P i = a i • u := fun i => funext fun k => hP i k
      rw [hPi i, hPi j, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hs : Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) = u ⬝ᵥ u := Real.mul_self_sqrt huu
      linear_combination (-(a i * a j)) * hs
  · rintro j hj ⟨l, hl⟩ i k
    have hjj := hl j j
    have hlj : l j ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hjj
      rw [hjj] at hj
      exact lt_irrefl _ hj
    have hs : Real.sqrt (covariance P j j) * Real.sqrt (covariance P j j) = covariance P j j :=
      Real.mul_self_sqrt hj.le
    rw [div_mul_div_comm, hs, hl i k, hl i j, hl k j, hjj]
    field_simp
