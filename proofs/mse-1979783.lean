import OMAStatements.S_mse_1979783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1979783.main := by
  have hmono : StrictMono (fun x : ℝ => x ^ 15 + 7 * x ^ 3 - 5) := by
    intro a b hab
    have h1 := Odd.strictMono_pow (R := ℝ) (⟨7, by norm_num⟩ : Odd 15) hab
    have h2 := Odd.strictMono_pow (R := ℝ) (⟨1, by norm_num⟩ : Odd 3) hab
    simp only at h1 h2 ⊢
    linarith
  have hc0 : Continuous (fun x : ℝ => x ^ 15 + 7 * x ^ 3 - 5) := by fun_prop
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc0.continuousOn (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 15 + 7 * x ^ 3 - 5) 0) ((fun x : ℝ => x ^ 15 + 7 * x ^ 3 - 5) 1) by norm_num)
  have hc' : c ^ 15 + 7 * c ^ 3 - 5 = 0 := hc
  refine ⟨c, hc', fun y hy => hmono.injective ?_⟩
  show y ^ 15 + 7 * y ^ 3 - 5 = c ^ 15 + 7 * c ^ 3 - 5
  rw [hy, hc']
