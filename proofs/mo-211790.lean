import OMAStatements.S_mo_211790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hw hmin
  refine ⟨?_, ?_⟩
  · intro x hx hsum
    have hle : ∀ i, x i ≤ 1 := by
      intro i
      have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
          (Finset.mem_univ i)
      rw [hsum] at h1
      nlinarith [hx i]
    calc m = m * ∑ i, x i ^ 2 := by rw [hsum, mul_one]
      _ = ∑ i, m * x i ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i, w i * x i := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := hle i
        have h2 := hx i
        have h3 := hmin i
        have h4 : m * x i ^ 2 ≤ m * x i := by
          apply mul_le_mul_of_nonneg_left _ hm
          nlinarith
        have h5 : m * x i ≤ w i * x i := mul_le_mul_of_nonneg_right h3 h2
        linarith
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = i₀ <;> simp [h]
    · simp
    · simp [hw]
