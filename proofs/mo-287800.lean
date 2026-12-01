import OMAStatements.S_mo_287800
import Mathlib

open OMA.S_mo_287800

private abbrev V := Fin 2 → ℤ
private abbrev P := {v : V // Int.gcd (v 0) (v 1) = 1}
private noncomputable def Q (t : ℝ) (v : V) : ℝ := (v 0 : ℝ)^2 / t + (v 1 : ℝ)^2 * t

private lemma summQ (t : ℝ) (ht : 1 ≤ t) : Summable fun v : V => ((Q t v)^2)⁻¹ := by
  have ht' : 0 < t := by linarith
  have h := (EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)).mul_left (t^2)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h
  intro v
  simp only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]
  by_cases hv : v = 0
  · subst v; simp [Q]
  have hn := norm_pos_iff.mpr hv
  have hh : ‖v‖ ≤ max |(v 0 : ℝ)| |(v 1 : ℝ)| := by
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i; fin_cases i <;> simp [Int.norm_eq_abs]
  have hk : ‖v‖ ^ 2 ≤ (v 0 : ℝ)^2 + (v 1 : ℝ)^2 := by
    rcases le_max_iff.mp hh with h0 | h1
    · nlinarith [sq_le_sq' (by linarith [abs_nonneg (v 0 : ℝ)] : -|(v 0 : ℝ)| ≤ ‖v‖) h0, sq_abs (v 0 : ℝ), sq_nonneg (v 1 : ℝ)]
    · nlinarith [sq_le_sq' (by linarith [abs_nonneg (v 1 : ℝ)] : -|(v 1 : ℝ)| ≤ ‖v‖) h1, sq_abs (v 1 : ℝ), sq_nonneg (v 0 : ℝ)]
  have hq : ‖v‖ ^ 2 ≤ Q t v * t := by
    unfold Q; rw [add_mul, div_mul_cancel₀ _ ht'.ne']
    nlinarith [mul_nonneg (sq_nonneg (v 1 : ℝ)) (show 0 ≤ t^2-1 by nlinarith [sq_nonneg (t-1)])]
  have hp : 0 < Q t v := by by_contra! h'; nlinarith [mul_nonpos_of_nonpos_of_nonneg h' ht'.le, sq_pos_of_pos hn]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_le_sq' (by nlinarith [mul_pos hp ht', sq_nonneg ‖v‖] : -(Q t v * t) ≤ ‖v‖ ^ 2) hq]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287800.main) := by
  intro H
  obtain ⟨c, a, h⟩ := H 2 (by norm_num)
  let t : ℝ := |c| + 2
  have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg c]
  have ht' : 0 < t := by linarith
  let g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![t⁻¹,t]
  have hg : g.PosDef := by apply Matrix.PosDef.diagonal; intro i; fin_cases i <;> simp [ht']
  have hd : g.det = 1 := by simp [g, Matrix.det_diagonal, Fin.prod_univ_two, ht'.ne']
  have hb := h g hg
  rw [hd, Real.one_rpow, mul_one] at hb
  let f : P → ℝ := fun v => ((Q t v.val)^2)⁻¹
  have hz : zetaOne g 2 = (1/2 : ℂ) * ((∑' v, f v : ℝ) : ℂ) := by
    rw [zetaOne, Complex.ofReal_tsum]
    congr 1
    apply tsum_congr; intro v
    simp [g, Fin.sum_univ_two, Matrix.diagonal, f, Q, Complex.cpow_neg, Complex.cpow_ofNat, div_eq_mul_inv] <;> ring
  have hs : Summable f := (summQ t ht).subtype _
  let e : P := ⟨![1,0], by decide⟩
  have hl := hs.le_tsum e (fun v _ => by dsimp [f]; positivity)
  have he : f e = t^2 := by simp [e, f, Q, inv_pow]
  rw [he] at hl
  rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [sq_nonneg t])] at hb
  norm_num at hb
  dsimp [t] at hl
  nlinarith [le_abs_self c, abs_nonneg c, sq_nonneg |c|]
