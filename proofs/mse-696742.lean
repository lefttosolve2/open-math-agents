import OMAStatements.S_mse_696742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_696742.main := by
  intro n v
  have hS : ∀ i, |v i| ≤ ∑ j, |v j| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  have hS0 : (0 : ℝ) ≤ ∑ j, |v j| := Finset.sum_nonneg (fun j _ => abs_nonneg (v j))
  constructor
  · intro i
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
  · have h2 : ∑ j, v j ^ 2 ≤ (∑ j, |v j|) ^ 2 := by
      calc ∑ j, v j ^ 2 = ∑ j, |v j| * |v j| :=
            Finset.sum_congr rfl (fun j _ => by rw [← sq_abs, sq])
        _ ≤ ∑ j, |v j| * ∑ k, |v k| :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _))
        _ = (∑ j, |v j|) ^ 2 := by rw [← Finset.sum_mul, sq]
    calc Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt ((∑ j, |v j|) ^ 2) := Real.sqrt_le_sqrt h2
      _ = ∑ j, |v j| := Real.sqrt_sq hS0
