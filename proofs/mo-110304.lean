import OMAStatements.S_mo_110304
import Mathlib

open OMA.S_mo_110304 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro h
  have hθ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s + s ^ 2 / 2) (1 + s) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s :=
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by norm_num)
    exact (hasDerivAt_id s).add h2
  have hc : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.cos (s + s ^ 2 / 2))
      (-Real.sin (s + s ^ 2 / 2) * (1 + s)) s := fun s => (hθ s).cos
  have hs : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.sin (s + s ^ 2 / 2))
      (Real.cos (s + s ^ 2 / 2) * (1 + s)) s := fun s => (hθ s).sin
  have hns : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -Real.sin (s + s ^ 2 / 2))
      (-(Real.cos (s + s ^ 2 / 2) * (1 + s))) s := fun s => (hs s).neg
  have hF : Frenet (1 / 2)
      (fun s => ![Real.cos (s + s ^ 2 / 2), Real.sin (s + s ^ 2 / 2), 0])
      (fun s => ![-Real.sin (s + s ^ 2 / 2), Real.cos (s + s ^ 2 / 2), 0])
      (fun _ => ![0, 0, 1]) (fun s => 1 + s) (fun _ => 0) := by
    intro s hs'
    have hsq := Real.sin_sq_add_cos_sq (s + s ^ 2 / 2)
    refine ⟨by linarith [hs'.1], ?_, ?_, ?_, ?_, ?_⟩
    · simp [dot, Fin.sum_univ_three]; nlinarith
    · simp [dot, Fin.sum_univ_three]; nlinarith
    · simp [dot, Fin.sum_univ_three]; ring
    · ext i; fin_cases i <;> simp [cross] <;> nlinarith
    · intro i
      fin_cases i
      · refine ⟨?_, ?_, ?_⟩
        · simpa using (hc s).congr_deriv (by ring)
        · simpa using (hns s).congr_deriv (by ring)
        · simpa using hasDerivAt_const s (0 : ℝ)
      · refine ⟨?_, ?_, ?_⟩
        · simpa using (hs s).congr_deriv (by ring)
        · simpa using (hc s).congr_deriv (by ring)
        · simpa using hasDerivAt_const s (0 : ℝ)
      · refine ⟨?_, ?_, ?_⟩
        · simpa using hasDerivAt_const s (0 : ℝ)
        · simpa using hasDerivAt_const s (0 : ℝ)
        · simpa using hasDerivAt_const s (1 : ℝ)
  have hchord : chord (1 / 2)
      (fun s => ![Real.cos (s + s ^ 2 / 2), Real.sin (s + s ^ 2 / 2), 0]) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    simp only [chord, Matrix.cons_val_zero, Pi.zero_apply] at h1
    have hpos : 0 < ∫ s in (0 : ℝ)..(1 / 2), Real.cos (s + s ^ 2 / 2) := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
      · apply Continuous.intervalIntegrable
        fun_prop
      · intro x hx
        apply Real.cos_pos_of_mem_Ioo
        have hx1 := hx.1
        have hx2 := hx.2
        constructor <;> nlinarith [Real.pi_gt_three]
      · norm_num
    linarith
  have key := h (1 / 2) _ _ _ _ _ (by norm_num) hF
    (fun a _ b _ hab => by simpa using hab) (fun a _ b _ _ => le_refl _) hchord
  have := (key.2 rfl (1 / 2) ⟨by norm_num, le_refl _⟩).1
  norm_num at this
