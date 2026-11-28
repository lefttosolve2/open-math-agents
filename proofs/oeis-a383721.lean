import OMAStatements.S_oeis_a383721
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383721.main) := by
  intro h
  have hc : ContinuousOn (fun x : ℝ => OMA.S_oeis_a383721.area 1 x) (Set.Icc 3 4) := by
    unfold OMA.S_oeis_a383721.area
    apply Continuous.continuousOn
    fun_prop
  have h3 : OMA.S_oeis_a383721.area 1 3 = 2 * Real.sqrt 17 := by
    unfold OMA.S_oeis_a383721.area
    norm_num
  have h4 : OMA.S_oeis_a383721.area 1 4 = 0 := by
    unfold OMA.S_oeis_a383721.area
    norm_num
  have hs : (4 : ℝ) < 2 * Real.sqrt 17 := by
    have : (2 : ℝ) < Real.sqrt 17 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4) hc
    (show (1 : ℝ) ∈ Set.Icc (OMA.S_oeis_a383721.area 1 4) (OMA.S_oeis_a383721.area 1 3) by
      rw [h3, h4]; constructor <;> linarith)
  have hx4 : x ≠ 4 := by
    rintro rfl
    simp only at hfx
    rw [h4] at hfx
    norm_num at hfx
  have hx3 : x ≠ 3 := by
    rintro rfl
    simp only at hfx
    rw [h3] at hfx
    linarith
  have hlt : x < 4 := lt_of_le_of_ne hx.2 hx4
  have hgt : 3 < x := lt_of_le_of_ne hx.1 (Ne.symm hx3)
  obtain ⟨m, hm, hxm⟩ := h 1 (by norm_num) x (by linarith) (by push_cast; linarith) 1
    (by simpa using hfx)
  have h1 : (3 : ℝ) < m := by rw [← hxm]; exact hgt
  have h2 : (m : ℝ) < 4 := by rw [← hxm]; exact hlt
  have h1' : 3 < m := by exact_mod_cast h1
  have h2' : m < 4 := by exact_mod_cast h2
  omega
