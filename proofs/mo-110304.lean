import OMAStatements.S_mo_110304
import Mathlib

namespace W209

noncomputable def th (s : ℝ) : ℝ := s + s ^ 2 / 2

lemma hth (s : ℝ) : HasDerivAt th (1 + s) s := by
  unfold th
  exact ((hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by norm_num)

end W209

open W209 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro h
  have hF : OMA.S_mo_110304.Frenet 1
      (fun s => ![Real.cos (th s), Real.sin (th s), 0])
      (fun s => ![-Real.sin (th s), Real.cos (th s), 0])
      (fun _ => ![0, 0, 1]) (fun s => 1 + s) (fun _ => 0) := by
    intro s hs
    refine ⟨by linarith [hs.1], ?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_110304.dot, Fin.sum_univ_succ]; nlinarith [Real.cos_sq_add_sin_sq (th s)]
    · simp [OMA.S_mo_110304.dot, Fin.sum_univ_succ]; nlinarith [Real.cos_sq_add_sin_sq (th s)]
    · simp [OMA.S_mo_110304.dot, Fin.sum_univ_succ]; ring
    · funext i; fin_cases i <;> simp [OMA.S_mo_110304.cross]; nlinarith [Real.cos_sq_add_sin_sq (th s)]
    · intro i
      fin_cases i
      · refine ⟨?_, ?_, ?_⟩
        · change HasDerivAt (fun t => Real.cos (th t)) ((1 + s) * (-Real.sin (th s))) s
          exact (hth s).cos.congr_deriv (by ring)
        · change HasDerivAt (fun t => -Real.sin (th t)) (-(1 + s) * Real.cos (th s) + 0 * 0) s
          exact (hth s).sin.neg.congr_deriv (by ring)
        · exact hasDerivAt_const s (0:ℝ) |>.congr_deriv (by simp)
      · refine ⟨?_, ?_, ?_⟩
        · change HasDerivAt (fun t => Real.sin (th t)) ((1 + s) * Real.cos (th s)) s
          exact (hth s).sin.congr_deriv (by ring)
        · change HasDerivAt (fun t => Real.cos (th t)) (-(1 + s) * Real.sin (th s) + 0 * 0) s
          exact (hth s).cos.congr_deriv (by ring)
        · exact hasDerivAt_const s (0:ℝ) |>.congr_deriv (by simp)
      · refine ⟨?_, ?_, ?_⟩
        · exact hasDerivAt_const s (0:ℝ) |>.congr_deriv (by simp)
        · exact hasDerivAt_const s (0:ℝ) |>.congr_deriv (by simp)
        · exact hasDerivAt_const s (1:ℝ) |>.congr_deriv (by simp)
  have hchord : OMA.S_mo_110304.chord 1 (fun s => ![Real.cos (th s), Real.sin (th s), 0]) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    simp only [OMA.S_mo_110304.chord, Pi.zero_apply] at h1
    have hpos : 0 < ∫ s in (0:ℝ)..1, ![Real.cos (th s), Real.sin (th s), 0] 0 := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
      · apply Continuous.intervalIntegrable
        simp only [Matrix.cons_val_zero]
        unfold th; fun_prop
      · intro x hx
        simp only [Matrix.cons_val_zero]
        apply Real.cos_pos_of_mem_Ioo
        unfold th
        constructor <;> nlinarith [hx.1, hx.2, Real.pi_gt_three]
      · norm_num
    linarith
  have hmk : MonotoneOn (fun s : ℝ => 1 + s) (Set.Icc 0 1) := fun a _ b _ hab => by simp; linarith
  have hmt : MonotoneOn (fun _ : ℝ => (0:ℝ)) (Set.Icc 0 1) := fun a _ b _ _ => le_rfl
  have := (h 1 _ _ _ _ _ one_pos hF hmk hmt hchord).2 (by rfl) 1 ⟨zero_le_one, le_rfl⟩
  norm_num at this

