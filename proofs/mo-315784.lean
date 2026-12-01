import OMAStatements.S_mo_315784
import Mathlib

namespace OMA.MO315784
open OMA.S_mo_315784
open Filter Topology Matrix

noncomputable def E11 : A 2 := Matrix.diagonal ![1, 0]

noncomputable def E22h : A 2 := Matrix.diagonal ![0, 1 / 2]

noncomputable def xx (m : ℕ) : ℕ → A 2 := Pi.single m E11

noncomputable def yy : ℕ → A 2 := Pi.single 0 E22h

lemma E11_sq : E11ᴴ * E11 = E11 := by
  unfold E11
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

lemma E22h_sq : E22hᴴ * E22h = Matrix.diagonal ![0, 1 / 4] := by
  unfold E22h
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> norm_num

lemma pinorm (c : ℂ) (hc : ‖c‖ ≤ 1) : ‖(![1, c] : Fin 2 → ℂ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) ?_
  · fin_cases i <;> simp [hc]
  · simpa using norm_le_pi_norm (![1, c] : Fin 2 → ℂ) 0

open scoped Matrix.Norms.L2Operator in
lemma cnorm_diag (c : ℂ) (hc : ‖c‖ ≤ 1) : cnorm 2 (Matrix.diagonal ![1, c]) = 1 := by
  unfold cnorm
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal, pinorm c hc]

lemma mem_xx (m : ℕ) : Mem 2 (xx m) := by
  refine summable_of_ne_finset_zero (s := {m}) fun k hk => ?_
  have hk' : k ≠ m := by simpa using hk
  simp [xx, Pi.single_eq_of_ne hk']

lemma mem_yy : Mem 2 yy := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  have hk' : k ≠ 0 := by simpa using hk
  simp [yy, Pi.single_eq_of_ne hk']

lemma ip_xx (m : ℕ) : ip 2 (xx m) (xx m) = E11 := by
  unfold ip
  rw [tsum_eq_single m (fun k hk => by simp [xx, Pi.single_eq_of_ne hk])]
  simp [xx, E11_sq]

lemma nrm_xx (m : ℕ) : nrm 2 (xx m) = 1 := by
  unfold nrm
  rw [ip_xx, E11, cnorm_diag 0 (by simp), Real.sqrt_one]

lemma ip_sub (m : ℕ) (hm : 1 ≤ m) :
    ip 2 (xx m - yy) (xx m - yy) = Matrix.diagonal ![1, 1 / 4] := by
  have h0m : (0 : ℕ) ≠ m := by omega
  unfold ip
  rw [tsum_eq_sum (s := {0, m}) (fun k hk => by
    have h1 : k ≠ 0 := fun h => hk (by simp [h])
    have h2 : k ≠ m := fun h => hk (by simp [h])
    simp [xx, yy, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2])]
  rw [Finset.sum_pair h0m]
  simp only [xx, yy, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0m,
    Pi.single_eq_of_ne h0m.symm, zero_sub, sub_zero, Matrix.conjTranspose_neg, neg_mul_neg,
    E11_sq, E22h_sq]
  unfold E11
  rw [Matrix.diagonal_add]
  congr 1
  funext i
  fin_cases i <;> simp

lemma nrm_sub (m : ℕ) (hm : 1 ≤ m) : nrm 2 (xx m - yy) = 1 := by
  unfold nrm
  rw [ip_sub m hm, cnorm_diag (1 / 4) (by norm_num), Real.sqrt_one]

lemma entry_tendsto (y : ℕ → A 2) (hy : Mem 2 y) (i j : Fin 2) :
    Tendsto (fun k => y k i j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ((y k)ᴴ * y k) j j) atTop (𝓝 0) := by
    have h := hy.tendsto_atTop_zero
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h j) j
  have hb : ∀ k, ‖y k i j‖ ^ 2 ≤ ‖((y k)ᴴ * y k) j j‖ := by
    intro k
    have e : ((y k)ᴴ * y k) j j = ((∑ l, ‖y k l j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    rw [e, Complex.norm_of_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun l => ‖y k l j‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h2 : Tendsto (fun k => ‖y k i j‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _) hb (tendsto_zero_iff_norm_tendsto_zero.mp h1)
  have h3 : Tendsto (fun k => Real.sqrt (‖y k i j‖ ^ 2)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h
    exact h
  simp only [Real.sqrt_sq (norm_nonneg _)] at h3
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h3

lemma weak_null (y : ℕ → A 2) (hy : Mem 2 y) :
    Tendsto (fun m => ip 2 y (xx m)) atTop (𝓝 0) := by
  have e : ∀ m, ip 2 y (xx m) = (y m)ᴴ * E11 := by
    intro m
    unfold ip
    rw [tsum_eq_single m (fun k hk => by simp [xx, Pi.single_eq_of_ne hk])]
    simp [xx]
  simp only [e]
  have hy0 : Tendsto y atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => entry_tendsto y hy i j
  have hc : Continuous fun a : A 2 => aᴴ * E11 :=
    (continuous_id.matrix_conjTranspose).matrix_mul continuous_const
  have h := (hc.tendsto 0).comp hy0
  simp only [Matrix.conjTranspose_zero, zero_mul] at h
  exact h

lemma yy_ne : yy ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (congrFun h 0) 1) 1
  simp [yy, E22h] at h1

end OMA.MO315784

open OMA.MO315784 OMA.S_mo_315784 Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315784.main) := by
  intro h
  have h1 := h 2 xx mem_xx weak_null yy mem_yy yy_ne
  have e1 : liminf (fun m => nrm 2 (xx m)) atTop = 1 := by
    simp only [nrm_xx]
    exact liminf_const 1
  have e2 : liminf (fun m => nrm 2 (xx m - yy)) atTop = 1 := by
    rw [liminf_congr (eventually_atTop.mpr ⟨1, fun m hm => nrm_sub m hm⟩)]
    exact liminf_const 1
  rw [e1, e2] at h1
  exact lt_irrefl _ h1
