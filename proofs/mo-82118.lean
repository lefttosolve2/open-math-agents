import OMAStatements.S_mo_82118
import Mathlib

/-!
The integral against a probability mass function on a finite type is the finite weighted sum.
The response always lies between 0 and 1, because the exponential factor z lies in (0, 1] and
the weight m / (m + 1) lies in [0, 1]. So the terms left out of the partial sum are bounded in
absolute value by their binomial weights.
-/

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A E
  have hE : E = ∑ m, OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m :=
    PMF.integral_eq_sum _ _
  have hw : ∀ m, 0 ≤ OMA.S_mo_82118.weight n p hp m := fun _ => ENNReal.toReal_nonneg
  have hresp : ∀ m : ℕ, |OMA.S_mo_82118.response second r γ m| ≤ 1 := by
    intro m
    by_cases hm : m = 0
    · have h0 : OMA.S_mo_82118.response second r γ m = 0 := if_pos hm
      rw [h0, abs_zero]
      exact zero_le_one
    · obtain ⟨z, hz⟩ : ∃ z : ℝ,
          z = Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ) := ⟨_, rfl⟩
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have ht : (0 : ℝ) ≤ ((m : ℝ) + 1) / m * r :=
        mul_nonneg (div_nonneg (by positivity) hmpos.le) hr.le
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) :=
        Real.one_le_rpow (by norm_num) ht
      have hz0 : 0 ≤ z := by
        rw [hz]
        exact (Real.exp_pos _).le
      have hz1 : z ≤ 1 := by
        rw [hz, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
      have hw0 : (0 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
      have hw1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        linarith
      cases second with
      | false =>
        have h0 : OMA.S_mo_82118.response false r γ m = (m : ℝ) / ((m : ℝ) + 1) * z := by
          rw [hz]
          exact if_neg hm
        rw [h0, abs_of_nonneg (mul_nonneg hw0 hz0)]
        exact mul_le_one₀ hw1 hz0 hz1
      | true =>
        have h0 : OMA.S_mo_82118.response true r γ m
            = (m : ℝ) / ((m : ℝ) + 1) * (z ^ (m - 1) - z ^ m) := by
          rw [hz]
          exact if_neg hm
        have hd0 : 0 ≤ z ^ (m - 1) - z ^ m :=
          sub_nonneg.mpr (pow_le_pow_of_le_one hz0 hz1 (Nat.sub_le m 1))
        have hd1 : z ^ (m - 1) - z ^ m ≤ 1 := by
          have h3 : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz0 hz1
          have h4 : 0 ≤ z ^ m := pow_nonneg hz0 m
          linarith
        rw [h0, abs_of_nonneg (mul_nonneg hw0 hd0)]
        exact mul_le_one₀ hw1 hd0 hd1
  refine ⟨hE, ?_⟩
  rw [hE, ← Finset.sum_add_sum_compl A, add_sub_cancel_left]
  calc |∑ m ∈ Aᶜ, OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m|
      ≤ ∑ m ∈ Aᶜ, |OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Aᶜ, OMA.S_mo_82118.weight n p hp m := Finset.sum_le_sum fun m _ => by
        rw [abs_mul, abs_of_nonneg (hw m)]
        exact mul_le_of_le_one_right (hw m) (hresp m)
