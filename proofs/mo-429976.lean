import OMAStatements.S_mo_429976
import Mathlib

namespace Aux429976

open Filter Topology OMA.S_mo_429976

noncomputable def a (x : ℝ) : ℝ := -1/4 - x^2 / (16 * (1 - x))

noncomputable def b (n : ℕ) : ℝ := a ((n : ℝ)⁻¹)

noncomputable def Q : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => Q (n + 1) * (2 * (n : ℝ) + 3) / (4 * ((n : ℝ) + 1))

noncomputable def H (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / (2 * (k : ℝ) + 1)

theorem b_zero : b 0 = -1/4 := by simp [b, a]

theorem b_one : b 1 = -1/4 := by simp [b, a]

theorem b_add_two (m : ℕ) : b (m + 2) = -1/4 - 1 / (16 * ((m : ℝ) + 2) * ((m : ℝ) + 1)) := by
  have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (1 : ℝ) - ((m : ℝ) + 2)⁻¹ = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
    field_simp; ring
  simp only [b, a]
  push_cast
  rw [h3]
  field_simp

theorem Q_pos : ∀ n, 0 < Q n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => simp [Q]
  | more n _ ih =>
    rw [Q]
    positivity

theorem key : ∀ n, convergentPair b n = (Q n * (1 - H n / 4), Q n) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [convergentPair, Q, H]
  | one => simp [convergentPair, Q, H, b_zero]; norm_num
  | more n ih0 ih1 =>
    rw [convergentPair]
    simp only [ih0, ih1]
    rcases n with _ | m
    · simp [Q, H, b_one, Finset.sum_range_succ]; norm_num
    · have hQ : Q (m + 1 + 2) = Q (m + 2) * (2 * ((m : ℝ) + 1) + 3) / (4 * (((m : ℝ) + 1) + 1)) := by
        rw [Q]; push_cast; ring
      have hQ2 : Q (m + 2) = Q (m + 1) * (2 * (m : ℝ) + 3) / (4 * ((m : ℝ) + 1)) := by
        rw [Q]
      have hb : b (m + 1 + 1) = -1/4 - 1 / (16 * ((m : ℝ) + 2) * ((m : ℝ) + 1)) := b_add_two m
      have hH1 : H (m + 1 + 1) = H (m + 1) + 1 / (2 * ((m : ℝ) + 1) + 1) := by
        simp [H, Finset.sum_range_succ]
      have hH2 : H (m + 1 + 2) = H (m + 1) + 1 / (2 * ((m : ℝ) + 1) + 1) + 1 / (2 * ((m : ℝ) + 2) + 1) := by
        simp [H, Finset.sum_range_succ]
      have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h3 : 2 * ((m : ℝ) + 1) + 1 ≠ 0 := by positivity
      have h4 : 2 * ((m : ℝ) + 2) + 1 ≠ 0 := by positivity
      rw [hQ, hb, hH1, hH2, show m + 1 + 1 = m + 2 from rfl, hQ2]
      ext
      · simp only
        field_simp
        ring
      · simp only
        field_simp
        ring

theorem H_tendsto : Tendsto H atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have h2 : Tendsto (fun n => (1/2 : ℝ) * ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) h
  refine tendsto_atTop_mono (fun n => ?_) h2
  rw [H, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_mul_div_comm, one_mul]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem a_analytic : AnalyticAt ℝ a 0 := by
  unfold a
  fun_prop (disch := norm_num)

theorem lim_cubic : Tendsto (fun n : ℕ =>
    (n : ℝ)^3 * (b n + 1/4 + 1/(16 * (n : ℝ)^2))) atTop (𝓝 (-1/16)) := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => -1/16 - (1/16 : ℝ) * ((n : ℝ) - 1)⁻¹) atTop (𝓝 (-1/16 - 1/16 * 0)) :=
    tendsto_const_nhds.sub (h0.const_mul _)
  rw [mul_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [b_add_two]
  have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]
  field_simp
  ring

end Aux429976

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429976.main) := by
  intro h
  have hb : ∀ n, Aux429976.b n ≠ 0 := by
    intro n
    rcases n with _ | _ | m
    · rw [Aux429976.b_zero]; norm_num
    · rw [Aux429976.b_one]; norm_num
    · rw [Aux429976.b_add_two]
      have : (0 : ℝ) < 1 / (16 * ((m : ℝ) + 2) * ((m : ℝ) + 1)) := by positivity
      linarith
  have hQ : ∀ n, (OMA.S_mo_429976.convergentPair Aux429976.b n).2 ≠ 0 := by
    intro n
    rw [Aux429976.key]
    exact (Aux429976.Q_pos n).ne'
  obtain ⟨L, hL⟩ := h Aux429976.b hb hQ ⟨Aux429976.a, Aux429976.a_analytic, fun n => rfl⟩
    ⟨_, Aux429976.lim_cubic⟩
  have hbot : Filter.Tendsto (fun n => (OMA.S_mo_429976.convergentPair Aux429976.b n).1 /
      (OMA.S_mo_429976.convergentPair Aux429976.b n).2) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun n => 1 - Aux429976.H n / 4) Filter.atTop Filter.atBot := by
      have h2 : Filter.Tendsto (fun n => Aux429976.H n / 4) Filter.atTop Filter.atTop :=
        Aux429976.H_tendsto.atTop_div_const (by norm_num)
      exact Filter.tendsto_atBot_add_const_left _ 1 (Filter.tendsto_neg_atTop_atBot.comp h2) |>.congr
        (fun n => by simp [sub_eq_add_neg])
    refine h1.congr (fun n => ?_)
    rw [Aux429976.key]
    simp only
    rw [mul_div_cancel_left₀ _ (Aux429976.Q_pos n).ne']
  exact not_tendsto_nhds_of_tendsto_atBot hbot L hL
