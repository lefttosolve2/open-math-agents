import OMAStatements.S_mo_330387

open MeasureTheory Set
namespace D7Convolution

noncomputable def cut (s : ℝ) : ℝ := (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) s
noncomputable def F (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, cut s

lemma hint (a b : ℝ) : IntervalIntegrable cut volume a b := by
  rw [intervalIntegrable_iff]
  exact ((intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).def').indicator
    measurableSet_Iic

lemma below (t : ℝ) (ht : t ≤ 1) : F t = t := by
  unfold F
  calc
    _ = ∫ s in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      change min 0 t ≤ s ∧ s ≤ max 0 t at hs
      have hs1 : s ≤ 1 := hs.2.trans (max_le (by norm_num) ht)
      simp only [cut, indicator_of_mem (show s ∈ Iic (1 : ℝ) from hs1)]
    _ = t := by simp

lemma above (t : ℝ) (ht : 1 ≤ t) : F t = 1 := by
  have hz : (∫ s in (1 : ℝ)..t, cut s) = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    calc
      _ = ∫ s in Ioc (1 : ℝ) t, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        simp only [cut, indicator_of_notMem (show s ∉ Iic (1 : ℝ) by
          exact not_le.mpr hs.1)]
      _ = 0 := by simp
  have he := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 t)
  change F 1 + (∫ s in (1 : ℝ)..t, cut s) = F t at he
  rw [below 1 le_rfl, hz, add_zero] at he
  exact he.symm

lemma formula (t : ℝ) : F t = min t 1 := by
  rcases le_total t 1 with h | h
  · rw [below t h, min_eq_left h]
  · rw [above t h, min_eq_right h]

lemma kink : ¬ DifferentiableAt ℝ F 1 := by
  intro h
  have hf : DifferentiableAt ℝ F ((0 : ℝ)+1) := by simpa using h
  have hshift : DifferentiableAt ℝ (fun s : ℝ => F (s+1)) 0 :=
    hf.comp 0 (differentiableAt_id.add_const 1)
  have hg : DifferentiableAt ℝ (fun s : ℝ => s-2*(F (s+1)-1)) 0 :=
    differentiableAt_id.sub ((hshift.sub_const 1).const_mul 2)
  have he : (fun s : ℝ => s-2*(F (s+1)-1)) = (abs : ℝ → ℝ) := by
    funext s
    rw [formula]
    by_cases hs : s ≤ 0
    · rw [min_eq_left (by linarith : s+1 ≤ 1), abs_of_nonpos hs]
      ring
    · rw [min_eq_right (by linarith : 1 ≤ s+1), abs_of_pos (by linarith : 0 < s)]
      ring
  rw [he] at hg
  exact not_differentiableAt_abs_zero hg

theorem whole : type_of% @OMA.S_mo_330387.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact below t ht.2
  · intro t ht
    exact above t ht
  · exact kink

end D7Convolution

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := D7Convolution.whole
