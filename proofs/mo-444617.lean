import OMAStatements.S_mo_444617

open Polynomial OMA.S_mo_444617

private noncomputable def f : ℂ[X] := X ^ 2
private noncomputable def g : ℂ[X] := X + X ^ 2

private theorem comp_eq : f.comp g = X ^ 2 + C (2 : ℂ) * X ^ 3 + X ^ 4 := by
  simp only [f, g, pow_comp, X_comp]
  norm_num
  rw [map_ofNat]
  ring

private theorem fc (n : ℕ) : f.coeff n = if n = 2 then 1 else 0 := by
  simp [f, coeff_X_pow]

private theorem gc (n : ℕ) : g.coeff n = (if n = 1 then 1 else 0) + (if n = 2 then 1 else 0) := by
  simp [g, coeff_X, coeff_X_pow, eq_comm (a := 1)]

private theorem qc (n : ℕ) : (f.comp g).coeff n =
    (if n = 2 then 1 else 0) + 2 * (if n = 3 then 1 else 0) + (if n = 4 then 1 else 0) := by
  simp [comp_eq, coeff_add, coeff_C_mul, coeff_X_pow]

private theorem hg (w : ℂ → ℝ) : Height w g 0 (w 1) := by
  refine ⟨⟨1, by simp [gc], by simp [gc]⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [gc] at hn ⊢
  by_cases h1 : n = 1
  · subst n; simp
  by_cases h2 : n = 2
  · subst n; simp
  · simp [h1, h2] at hn

private theorem hf (w : ℂ → ℝ) (x : ℝ) : Height w f x (w 1 + 2 * x) := by
  refine ⟨⟨2, by simp [fc], by simp [fc]⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [fc] at hn ⊢
  by_cases h : n = 2
  · subst n; simp
  · simp [h] at hn

private theorem hq (w : ℂ → ℝ) (h : w 1 ≤ w 2) : Height w (f.comp g) 0 (w 2) := by
  refine ⟨⟨3, by norm_num [qc], by norm_num [qc]⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [qc] at hn ⊢
  by_cases h2 : n = 2
  · subst n; simpa using h
  by_cases h3 : n = 3
  · subst n; simp
  by_cases h4 : n = 4
  · subst n; simpa using h
  · simp [h2, h3, h4] at hn

theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  refine ⟨f, g, by simp [fc], by simp [gc], ?_, ?_, ?_⟩
  · intro p hp n hn
    rcases hp with rfl | hp
    · rw [fc] at hn ⊢
      by_cases h : n = 2 <;> simp_all
    · obtain rfl : p = g := hp
      rw [gc] at hn ⊢
      by_cases h1 : n = 1
      · subst n; simp
      by_cases h2 : n = 2
      · subst n; simp
      · simp [h1, h2] at hn
  · exact ⟨1, 3, 2, by simpa using hg Complex.re, by convert hf Complex.re 1 using 1 <;> norm_num,
      by simpa using hq Complex.re (by norm_num), by norm_num⟩
  · have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    exact ⟨0, 0, Real.log 2, by simpa using hg (fun c => Real.log ‖c‖),
      by simpa using hf (fun c => Real.log ‖c‖) 0,
      by simpa [hn] using hq (fun c => Real.log ‖c‖) (by simpa [hn] using hh.le), hh.ne⟩
