import OMAStatements.S_mo_429976

open Filter OMA.S_mo_429976
open scoped Topology

noncomputable section

private def a (x : ℝ) : ℝ := -(4 - x ^ 2)⁻¹
private def b (n : ℕ) : ℝ := a ((n : ℝ)⁻¹)
private def r (n : ℕ) : ℝ := (n + 1 : ℕ) / (2 * (n : ℝ) + 1)
private def P (n : ℕ) : ℝ := (convergentPair b n).1
private def Q (n : ℕ) : ℝ := (convergentPair b n).2
private def C (n : ℕ) : ℝ := P n / Q n

private lemma r_pos (n : ℕ) : 0 < r n := by
  unfold r
  positivity

private lemma r_step (n : ℕ) : r (n + 1) * r n = r n + b (n + 1) := by
  push_cast [r, b, a]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hh : 3 + (n : ℝ) * 8 + (n : ℝ) ^ 2 * 4 ≠ 0 := by positivity
  field_simp
  ring_nf
  field_simp [hh]
  ring

private lemma Q_step (n : ℕ) : Q (n + 1) = r n * Q n := by
  induction n with
  | zero => norm_num [Q, convergentPair, r]
  | succ n ih =>
    change Q (n + 1) + b (n + 1) * Q n = r (n + 1) * Q (n + 1)
    rw [ih, ← add_mul, ← r_step, mul_assoc]

private lemma Q_pos (n : ℕ) : 0 < Q n := by
  induction n with
  | zero => norm_num [Q, convergentPair]
  | succ n ih => rw [Q_step]; exact mul_pos (r_pos n) ih

private lemma C_step (n : ℕ) :
    C (n + 2) - C (n + 1) = ((n : ℝ) + 1) / (n + 2) * (C (n + 1) - C n) := by
  have hP (m : ℕ) : P m = C m * Q m := by
    unfold C
    field_simp [(Q_pos m).ne']
  have hQ := Q_step (n + 1)
  have hc : C (n + 2) * r (n + 1) = C (n + 1) + (r (n + 1) - 1) * C n := by
    apply (mul_right_cancel₀ (Q_pos (n + 1)).ne')
    rw [mul_assoc, ← hQ, ← hP, add_mul, ← hP]
    change P (n + 1) + b (n + 1) * P n = _
    have hb : b (n + 1) = (r (n + 1) - 1) * r n := by
      linarith only [r_step n]
    rw [Q_step n, hb, hP n]
    ring
  have hid : ((n : ℝ) + 1) / (n + 2) = (1 - r (n + 1)) / r (n + 1) := by
    push_cast [r]
    field_simp
    ring
  rw [hid]
  field_simp [(r_pos (n + 1)).ne']
  linear_combination hc

private lemma C_difference (n : ℕ) : C (n + 1) - C n = -(1/4) / (n + 1 : ℕ) := by
  induction n with
  | zero => norm_num [C, P, Q, b, a, convergentPair]
  | succ n ih =>
    rw [C_step, ih]
    push_cast
    field_simp <;> ring

private lemma C_harmonic (n : ℕ) : C n = 1 - (harmonic n : ℝ) / 4 := by
  induction n with
  | zero => norm_num [C, P, Q, convergentPair]
  | succ n ih =>
    have h := C_difference n
    rw [ih] at h
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast at *
    simp only [div_eq_mul_inv] at h ⊢
    linarith

private lemma analytic_a : AnalyticAt ℝ a 0 := by
  unfold a
  apply AnalyticAt.neg
  exact (analyticAt_const.sub (analyticAt_id.pow 2)).inv (by norm_num)

private lemma asymptotic_b : Tendsto (fun n : ℕ =>
    (n : ℝ)^3 * (b n + 1/4 + 1/(16 * (n : ℝ)^2))) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcont : ContinuousAt (fun x : ℝ => -x / (64 - 16 * x ^ 2)) 0 := by
    fun_prop (disch := norm_num)
  have h : Tendsto (fun x : ℝ => -x / (64 - 16 * x ^ 2)) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto
  apply (h.comp h₀).congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h₁ : -16 + (n : ℝ)^2 * 64 ≠ 0 := by nlinarith
  have h₂ : -1 + (n : ℝ)^2 * 4 ≠ 0 := by nlinarith
  dsimp [Function.comp, b, a]
  field_simp
  ring_nf
  field_simp [h₁, h₂]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429976.main) := by
  intro h
  have hb : ∀ n, b n ≠ 0 := by
    intro n
    rcases n with _ | n
    · norm_num [b, a]
    · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      dsimp [b, a]
      have hbound : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
      have hpos : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      exact neg_ne_zero.mpr (inv_ne_zero (by nlinarith))
  obtain ⟨L, hL⟩ := h b hb (fun n => (Q_pos n).ne') ⟨a, analytic_a, fun _ => rfl⟩
    ⟨0, asymptotic_b⟩
  change Tendsto C atTop (𝓝 L) at hL
  have hh : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
    have hg := Real.tendsto_harmonic_sub_log
    have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hf := hg.add_atTop hl
    simpa only [Function.comp_apply, sub_add_cancel] using hf
  have hfin : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop (𝓝 ((1 - L) * 4)) := by
    apply ((tendsto_const_nhds.sub hL).mul_const 4).congr
    intro n
    rw [C_harmonic]
    ring
  exact not_tendsto_atTop_of_tendsto_nhds hfin hh
