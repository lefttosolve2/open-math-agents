import OMAStatements.S_mse_2583053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2583053.main := by
  have hm : StrictMono (fun x : ℝ => x ^ 7 + x ^ 5 + x ^ 3 + x) :=
    (((Odd.strictMono_pow (⟨3, by norm_num⟩ : Odd 7)).add (Odd.strictMono_pow (⟨2, by norm_num⟩ : Odd 5))).add (Odd.strictMono_pow (⟨1, by norm_num⟩ : Odd 3))).add strictMono_id
  refine ⟨hm.injective, ?_⟩
  have hc : Continuous (fun x : ℝ => x ^ 7 + x ^ 5 + x ^ 3 + x) := by fun_prop
  apply hc.surjective
  · refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    have h7 := pow_nonneg hx 7
    have h5 := pow_nonneg hx 5
    have h3 := pow_nonneg hx 3
    show x ≤ x ^ 7 + x ^ 5 + x ^ 3 + x
    linarith
  · refine Filter.tendsto_atBot_mono' Filter.atBot ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_le_atBot 0] with x hx
    have h7 : x ^ 7 ≤ 0 := Odd.pow_nonpos ⟨3, by norm_num⟩ hx
    have h5 : x ^ 5 ≤ 0 := Odd.pow_nonpos ⟨2, by norm_num⟩ hx
    have h3 : x ^ 3 ≤ 0 := Odd.pow_nonpos ⟨1, by norm_num⟩ hx
    show x ^ 7 + x ^ 5 + x ^ 3 + x ≤ x
    linarith
