import OMAStatements.S_mo_287800
import Mathlib

namespace W275_287800

open OMA.S_mo_287800

noncomputable def gm (e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![e, e⁻¹]

noncomputable def Qf (e : ℝ) (v : Fin 2 → ℤ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (v i : ℝ) * gm e i j * (v j : ℝ)

lemma Qf_eq (e : ℝ) (v : Fin 2 → ℤ) :
    Qf e v = e * (v 0 : ℝ) ^ 2 + e⁻¹ * (v 1 : ℝ) ^ 2 := by
  simp [Qf, gm, Fin.sum_univ_two, Matrix.diagonal]
  ring

lemma norm_sq_le (v : Fin 2 → ℤ) : ‖v‖ ^ 2 ≤ (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by
  rw [EisensteinSeries.norm_eq_max_natAbs]
  have h0 : (((v 0).natAbs : ℕ) : ℝ) ^ 2 = (v 0 : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h1 : (((v 1).natAbs : ℕ) : ℝ) ^ 2 = (v 1 : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rcases le_total (v 0).natAbs (v 1).natAbs with h | h
  · rw [max_eq_right h, h1]; nlinarith [sq_nonneg (v 0 : ℝ)]
  · rw [max_eq_left h, h0]; nlinarith [sq_nonneg (v 1 : ℝ)]

lemma v_ne (v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}) : 0 < ‖v.1‖ := by
  rw [norm_pos_iff]
  intro h
  have := v.2
  rw [h] at this
  simp at this

lemma summ {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    Summable (fun v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1} => ((Qf e v.1) ^ 2)⁻¹) := by
  have hs : Summable (fun v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1} =>
      (e ^ 2)⁻¹ * ‖v.1‖ ^ (-(4 : ℝ))) :=
    ((EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)).subtype
      {v : Fin 2 → ℤ | Int.gcd (v 0) (v 1) = 1}).mul_left _
  refine hs.of_nonneg_of_le (fun v => ?_) (fun v => ?_)
  · positivity
  · have hn := v_ne v
    have hq := norm_sq_le v.1
    rw [Real.rpow_neg hn.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← mul_inv]
    have hei : 1 ≤ e⁻¹ := by rw [le_inv_comm₀ zero_lt_one he]; simpa using he1
    have hQ : e * ‖v.1‖ ^ 2 ≤ Qf e v.1 := by
      rw [Qf_eq]
      nlinarith [sq_nonneg (v.1 1 : ℝ)]
    have hpos : 0 < e * ‖v.1‖ ^ 2 := by positivity
    apply inv_anti₀ (by positivity)
    have : (e * ‖v.1‖ ^ 2) ^ 2 ≤ (Qf e v.1) ^ 2 := pow_le_pow_left₀ hpos.le hQ 2
    calc e ^ 2 * ‖v.1‖ ^ 4 = (e * ‖v.1‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := this

lemma zeta_eq (e : ℝ) :
    zetaOne (gm e) 2 = (1 / 2 : ℂ) *
      ((∑' v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}, ((Qf e v.1) ^ 2)⁻¹ : ℝ) : ℂ) := by
  unfold zetaOne
  rw [Complex.ofReal_tsum]
  congr 1
  refine tsum_congr (fun v => ?_)
  rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  simp [Qf]

end W275_287800

open W275_287800 OMA.S_mo_287800 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287800.main) := by
  intro h
  obtain ⟨c, α, hc⟩ := h 2 (by norm_num)
  set e : ℝ := 1 / (2 * |c| + 2) with he_def
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he_def, div_le_one (by positivity)]; linarith [abs_nonneg c]
  have hpd : (gm e).PosDef := by
    unfold gm
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> simp [he]
  have hdet : (gm e).det = 1 := by
    simp [gm, Matrix.det_diagonal, Fin.prod_univ_two, he.ne']
  have hb := hc (gm e) hpd
  rw [hdet, Real.one_rpow, mul_one, zeta_eq] at hb
  set T := ∑' v : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}, ((Qf e v.1) ^ 2)⁻¹ with hT
  have hTnn : 0 ≤ T := tsum_nonneg (fun v => by positivity)
  have hnorm : ‖(1 / 2 : ℂ) * (T : ℂ)‖ = T / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hTnn]; simp; ring
  rw [hnorm] at hb
  let v0 : {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1} := ⟨![1, 0], by simp⟩
  have hle : ((Qf e v0.1) ^ 2)⁻¹ ≤ T :=
    (summ he he1).le_tsum v0 (fun j _ => by positivity)
  have hq0 : Qf e v0.1 = e := by rw [Qf_eq]; simp [v0]
  rw [hq0] at hle
  have hinv : (e ^ 2)⁻¹ = (2 * |c| + 2) ^ 2 := by rw [he_def]; field_simp
  rw [hinv] at hle
  nlinarith [abs_nonneg c, le_abs_self c]

