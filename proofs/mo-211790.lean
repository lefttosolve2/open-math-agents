import OMAStatements.S_mo_211790

namespace OMA.P_mo_211790

theorem solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hwi₀ hw
  constructor
  · intro x hx hsum
    have hle1 : ∀ i : Fin n, x i ≤ 1 := by
      intro i
      have hsq : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      rw [hsum] at hsq
      nlinarith [hx i]
    calc m = m * (∑ i : Fin n, x i ^ 2) := by rw [hsum, mul_one]
      _ = ∑ i : Fin n, m * x i ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, m * x i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by nlinarith [hx i, hle1 i]) hm
      _ ≤ ∑ i : Fin n, w i * x i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hw i) (hx i)
  · refine ⟨Pi.single i₀ (1 : ℝ), fun i => ?_, ?_, ?_⟩
    · by_cases hi : i = i₀ <;> simp [hi]
    · simp [Pi.single_apply]
    · simp [Pi.single_apply, hwi₀]

end OMA.P_mo_211790

theorem OMA.solution : type_of% @OMA.S_mo_211790.main :=
  OMA.P_mo_211790.solution
