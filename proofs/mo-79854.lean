import OMAStatements.S_mo_79854

namespace OMA.X_mo_79854
open MeasureTheory Filter Matrix
open scoped Topology

theorem entry_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c) : ∀ k : ℕ, ∀ i j, |(M ^ (k+1)) i j| ≤ (m:ℝ)^k * c^(k+1) := by
  intro k
  induction k with
  | zero => intro i j; simpa using h i j
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    calc |∑ l, (M ^ (k+1)) i l * M l j| ≤ ∑ l, |(M ^ (k+1)) i l * M l j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin m, (m:ℝ)^k * c^(k+1) * c := by
          apply Finset.sum_le_sum; intro l _
          rw [abs_mul]
          exact mul_le_mul (ih i l) (h l j) (abs_nonneg _) (by positivity)
      _ = (m:ℝ)^(k+1) * c^(k+1+1) := by
          simp [Finset.sum_const, Finset.card_univ]; ring

theorem trace_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c) (p : ℕ) : |(M ^ (p+1)).trace| ≤ (m:ℝ)^(p+1) * c^(p+1) := by
  unfold Matrix.trace
  calc |∑ i, (M ^ (p+1)).diag i| ≤ ∑ i, |(M ^ (p+1)).diag i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (m:ℝ)^p * c^(p+1) := by
        apply Finset.sum_le_sum; intro i _; exact entry_bound M c hc h p i i
    _ = (m:ℝ)^(p+1) * c^(p+1) := by simp [Finset.sum_const, Finset.card_univ]; ring

end OMA.X_mo_79854

open MeasureTheory Filter Matrix OMA.X_mo_79854
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p _hint
  have key : ∀ n : ℕ, ∀ ω, ‖((OMA.S_mo_79854.scaled (sample ω) (n+1))^(p+1)).trace /
      (n+1 : ℕ)‖ ≤ D^(p+1) / ((n:ℝ)+1) := by
    intro n ω
    have hm : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
    have hb := trace_bound (OMA.S_mo_79854.scaled (sample ω) (n+1)) (D / ((n+1 : ℕ) : ℝ))
      (by positivity) (by
        intro i j
        unfold OMA.S_mo_79854.scaled
        rw [abs_div, abs_of_pos hm]
        exact div_le_div_of_nonneg_right (by rw [abs_of_nonneg dist_nonneg]; exact diam _ _) hm.le) p
    rw [div_pow, mul_div_assoc', mul_div_cancel_left₀ _ (by positivity)] at hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hm]
    push_cast at hb ⊢
    exact div_le_div_of_nonneg_right hb (by positivity)
  have hlim : Tendsto (fun n : ℕ => D^(p+1) / ((n:ℝ)+1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := this.const_mul (D^(p+1))
    simp only [mul_zero, mul_one_div] at h2
    exact h2
  refine squeeze_zero_norm (fun n => ?_) hlim
  calc ‖∫ ω, ((OMA.S_mo_79854.scaled (sample ω) (n+1))^(p+1)).trace / (n+1 : ℕ) ∂μ‖
      ≤ D^(p+1) / ((n:ℝ)+1) * (μ Set.univ).toReal := norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall (key n))
    _ = D^(p+1) / ((n:ℝ)+1) := by simp
