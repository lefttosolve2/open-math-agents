import OMAStatements.S_mo_349424

open MeasureTheory Set Real OMA.S_mo_349424
namespace OMA.X_mo_349424

def pair : Fin 2 → ℂ := ![1,-1]

theorem short {δ : ℝ} (hδ : 0<δ) (hD : 2*δ≤1) : shortMean 2 pair δ = 2*δ^2 := by
  let L := (2*δ)⁻¹
  have hL : 1≤L := (one_le_inv₀ (by positivity)).mpr hD
  let S := Ico (-L) (1-L)
  let U := Ioc (0:ℝ) 1
  have eq (x : ℝ) : ‖(δ:ℂ) * ∑ n : Fin 2, if x ≤ (n.val:ℝ) ∧ (n.val:ℝ) ≤ x+L then pair n else 0‖^2 =
      S.indicator (fun _ => δ^2) x + U.indicator (fun _ => δ^2) x := by
    simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,pair,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,S,U,Set.indicator_apply,mem_Ico,mem_Ioc]
    have hl0 : (0≤x+L) ↔ -L≤x := by constructor <;> intro h <;> linarith
    have hl1 : (1≤x+L) ↔ 1-L≤x := by constructor <;> intro h <;> linarith
    simp only [hl0,hl1]
    by_cases a : x≤0 <;> by_cases b : x≤1 <;> by_cases c : -L≤x <;> by_cases d : 1-L≤x <;>
      first | exfalso; linarith | simp [a,b,c,d,lt_iff_not_ge,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  unfold shortMean
  change (∫ x : ℝ, ‖(δ:ℂ) * ∑ n : Fin 2, if x ≤ (n.val:ℝ) ∧ (n.val:ℝ) ≤ x+L then pair n else 0‖^2) = _
  simp_rw [eq]
  have hS : MeasurableSet S := measurableSet_Ico
  have hU : MeasurableSet U := measurableSet_Ioc
  rw [integral_add ((integrableOn_const (by simp [S, Real.volume_Ico])).integrable_indicator hS)
        ((integrableOn_const (by simp [U, Real.volume_Ioc])).integrable_indicator hU),
      integral_indicator hS,integral_indicator hU,setIntegral_const,setIntegral_const,
      Real.volume_real_Ico_of_le (by linarith),Real.volume_real_Ioc_of_le (by norm_num)]
  simp [smul_eq_mul]
  ring

theorem arc {δ : ℝ} (hδ : 0<δ) : arcMean 2 pair δ ≤ (2*π*δ)^2*(2*δ) := by
  unfold arcMean
  apply (le_abs_self _).trans
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ)
    (f := fun θ : ℝ => ‖∑ n : Fin 2, pair n * Complex.exp (Complex.I * ↑(2*π*(n.val:ℝ)*θ))‖^2)
    (C := (2*π*δ)^2) (by
      intro θ ht
      rw [uIoc_of_le (by linarith)] at ht
      have hθ : |θ|≤δ := abs_le.mpr ⟨ht.1.le,ht.2⟩
      simp [pair,Fin.sum_univ_two,Real.norm_eq_abs]
      have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*π*θ)
      rw [norm_sub_rev] at hh
      have hb : ‖(1:ℂ)-Complex.exp (Complex.I*↑(2*π*θ))‖ ≤ 2*π*δ := by
        apply hh.trans
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0<2*π)]
        exact mul_le_mul_of_nonneg_left hθ (by positivity)
      simpa [sub_eq_add_neg,Complex.ofReal_mul,mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) hb 2)
  rw [abs_of_nonneg (by linarith : 0≤δ - -δ),show δ - -δ = 2*δ by ring] at h
  exact h

end OMA.X_mo_349424

open OMA.X_mo_349424 in
theorem OMA.solution : type_of% @OMA.S_mo_349424.main := by
  rintro ⟨C,hC,h⟩
  let K := 1+4*C*π^2
  let δ := 1/(2*K)
  have hk : 1≤K := by dsimp [K]; linarith [mul_nonneg hC (sq_nonneg π)]
  have hkpos : 0<K := by linarith
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hd : 2*δ≤1 := by dsimp [δ]; field_simp; linarith
  have hb := (h 2 pair δ hδ).trans (mul_le_mul_of_nonneg_left (arc hδ) hC)
  rw [short hδ hd] at hb
  have h' : 1 ≤ (4*C*π^2)*δ := by
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hδ)).mp
    nlinarith only [hb]
  dsimp [δ] at h'
  rw [mul_one_div,le_div_iff₀ (by positivity)] at h'
  dsimp [K] at h'
  nlinarith [mul_nonneg hC (sq_nonneg π)]
