import OMAStatements.S_mse_1789414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1789414.main := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x + Real.cos x + Real.exp x) (1 + -Real.sin x + Real.exp x) x :=
    fun x => ((hasDerivAt_id' x).add (Real.hasDerivAt_cos x)).add (Real.hasDerivAt_exp x)
  have hmono : StrictMono (fun x : ℝ => x + Real.cos x + Real.exp x) :=
    strictMono_of_deriv_pos fun x => by
      rw [(hd x).deriv]
      linarith [Real.sin_le_one x, Real.exp_pos x]
  have hcont : Continuous (fun x : ℝ => x + Real.cos x + Real.exp x) := by fun_prop
  have hlo : (-2 : ℝ) + Real.cos (-2) + Real.exp (-2) ≤ 0 := by
    have h1 := Real.cos_le_one (-2)
    have h2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hhi : (0 : ℝ) ≤ 0 + Real.cos 0 + Real.exp 0 := by
    rw [Real.cos_zero, Real.exp_zero]
    norm_num
  obtain ⟨c, _, hc⟩ : ∃ c ∈ Set.Icc (-2 : ℝ) 0, c + Real.cos c + Real.exp c = 0 :=
    intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨c, hc, fun y hy => hmono.injective (hy.trans hc.symm)⟩
