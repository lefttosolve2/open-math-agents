import OMAStatements.S_arxiv_2602_05622
import Mathlib

open Filter Topology

lemma OMA.harm_key (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ))
      (-Real.log (1 - x)) := by
  have hx : |x| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hpos : ∀ N : ℕ, (0 : ℝ) ≤ harmonic N := fun N => by
    have : (0 : ℚ) ≤ harmonic N := by unfold harmonic; positivity
    exact_mod_cast this
  have hnn : ∀ n : ℕ, 0 ≤ x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ) := fun n => by
    have h1 := hpos (n + 1)
    have h2 : 0 ≤ 1 - x := by linarith
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ) =
      ∑ n ∈ Finset.range N, x ^ (n + 1) / ((n : ℝ) + 1) - (harmonic N : ℝ) * x ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, harmonic_succ]
      push_cast
      field_simp
      ring
  simp only [hpart]
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one hx).tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => (harmonic N : ℝ) * x ^ (N + 1)) atTop (𝓝 0) := by
    have hb : ∀ N : ℕ, (harmonic N : ℝ) ≤ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [harmonic_succ]; push_cast
        have : ((N : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
        linarith
    refine squeeze_zero (g := fun N : ℕ => (N : ℝ) * x ^ N * x)
      (fun N => mul_nonneg (hpos N) (by positivity)) (fun N => ?_) ?_
    · show (harmonic N : ℝ) * x ^ (N + 1) ≤ (N : ℝ) * x ^ N * x
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb N) (by positivity)) hx0.le
    · simpa using (tendsto_self_mul_const_pow_of_abs_lt_one hx).mul_const x
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  exact h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp0 hp1 hα1 hα2 hα3 hτ
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have e : 1 - (1 - p) = p := by ring
  refine ⟨?_, ?_, ?_⟩
  · have k1 := OMA.harm_key p hp0 hp1
    have k2 := OMA.harm_key (1 - p) hq0 hq1
    rw [e] at k2
    have k3 := (k1.sub k2).mul_left τ
    have hf : (fun n : ℕ =>
        τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ)) =
        fun i : ℕ => τ * (p ^ (i + 1) * (1 - p) * (harmonic (i + 1) : ℝ) -
          (1 - p) ^ (i + 1) * p * (harmonic (i + 1) : ℝ)) := by
      funext n; ring
    have hv : τ * Real.log (p / (1 - p)) = τ * (-Real.log (1 - p) - -Real.log p) := by
      rw [Real.log_div hp0.ne' hq0.ne']; ring
    rw [hf, hv]
    exact k3
  · have g1 : HasSum (fun n : ℕ => p ^ (n + 1)) (p / (1 - p)) := by
      have := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left p
      simpa [pow_succ', div_eq_mul_inv] using this
    have g2 : HasSum (fun n : ℕ => (1 - p) ^ (n + 1)) ((1 - p) / p) := by
      have := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (1 - p)
      rw [e] at this
      simpa [pow_succ', div_eq_mul_inv] using this
    exact g1.add g2
  · have hα' : 0 < 1 - α := by linarith
    have h : p / (1 - p) + (1 - p) / p ≤ 1 / (1 - α) := by
      rw [div_add_div _ _ hq0.ne' hp0.ne', div_le_div_iff₀ (by positivity) hα']
      have hsq : 0 ≤ p * p + (1 - p) * (1 - p) := by positivity
      rcases le_total p (1 - p) with hpq | hpq
      · nlinarith [mul_le_mul_of_nonneg_left hα1 hsq,
          mul_nonneg (mul_nonneg hp0.le hp0.le) (sub_nonneg.mpr hpq)]
      · have hα2' : 1 - α ≤ 1 - p := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hα2' hsq,
          mul_nonneg (mul_nonneg hq0.le hq0.le) (sub_nonneg.mpr hpq)]
    linarith
