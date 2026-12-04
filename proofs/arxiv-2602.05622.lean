import OMAStatements.S_arxiv_2602_05622

namespace OMA.P_arxiv_2602_05622

open OMA.S_arxiv_2602_05622 Filter Finset
open scoped BigOperators Topology

private lemma hasSum_geom_harmonic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => q ^ (n + 1) * (1 - q) * (harmonic (n + 1) : ℝ)) (-Real.log (1 - q)) := by
  -- Show partial sum ∑_{n < N} q^(n+1) * (1 - q) * H_{n+1} = (∑_{k < N} q^(k+1) / (k+1)) - q^(N+1) * H_N
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, q ^ (n + 1) * (1 - q) * (harmonic (n + 1) : ℝ)) =
        (∑ k ∈ Finset.range N, q ^ (k + 1) / ((k : ℝ) + 1)) - q ^ (N + 1) * (harmonic N : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hH : (harmonic (N + 1) : ℝ) = (harmonic N : ℝ) + 1 / ((N : ℝ) + 1) := by
        rw [harmonic_succ]
        push_cast
        ring
      rw [hH]
      ring
  have hlog : HasSum (fun k : ℕ => q ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - q)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := q) (by rw [abs_of_pos hq0]; exact hq1)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have htail : Tendsto (fun N : ℕ => q ^ (N + 1) * (harmonic N : ℝ)) atTop (𝓝 0) := by
    have hH_le : ∀ N : ℕ, (harmonic N : ℝ) ≤ (N : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [harmonic_succ]
        push_cast
        have h1 : ((N : ℝ) + 1)⁻¹ ≤ 1 := by
          rw [← one_div, div_le_one (by positivity)]
          linarith
        linarith
    have hH_nonneg : ∀ N : ℕ, 0 ≤ (harmonic N : ℝ) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [harmonic_succ]
        push_cast
        positivity
    have hupper : Tendsto (fun N : ℕ => q ^ (N + 1) * (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) * q ^ N) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one hq0.le hq1
      have h2 := (tendsto_const_nhds (x := q)).mul h1
      rw [mul_zero] at h2
      refine h2.congr fun N => ?_
      rw [pow_succ]; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun N => mul_nonneg (pow_nonneg hq0.le _) (hH_nonneg N))
      (fun N => mul_le_mul_of_nonneg_left (hH_le N) (pow_nonneg hq0.le _))
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [hpart]
    have h1 := hlog.tendsto_sum_nat.sub htail
    rwa [sub_zero] at h1
  · intro n
    have hH_nn : 0 ≤ (harmonic (n + 1) : ℝ) := by
      have h0 : ∀ m : ℕ, 0 ≤ (harmonic m : ℝ) := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [harmonic_succ]; push_cast; positivity
      exact h0 (n + 1)
    have h1q : 0 ≤ 1 - q := by linarith
    positivity

theorem solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp0 hp1 h1α hpα hα1 hτ
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Logistic gap HasSum
    have h1 := hasSum_geom_harmonic hp0 hp1
    have h2 := hasSum_geom_harmonic h1p0 h1p1
    have hsub := h1.sub h2
    have hmul := hsub.mul_left τ
    have hlog_eq : τ * (-Real.log (1 - p) - -Real.log (1 - (1 - p))) =
        τ * Real.log (p / (1 - p)) := by
      rw [sub_sub_cancel, Real.log_div hp0.ne' h1p0.ne']
      ring
    rw [hlog_eq] at hmul
    refine hmul.congr_fun fun n => ?_
    ring
  · -- Geometric tail HasSum
    have hg1 : HasSum (fun n : ℕ => p ^ (n + 1)) (p / (1 - p)) := by
      have h := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left p
      have heq : p * (1 - p)⁻¹ = p / (1 - p) := (div_eq_mul_inv p (1 - p)).symm
      rw [heq] at h
      exact h.congr_fun fun n => by rw [pow_succ']
    have hg2 : HasSum (fun n : ℕ => (1 - p) ^ (n + 1)) ((1 - p) / p) := by
      have h := (hasSum_geometric_of_lt_one h1p0.le h1p1).mul_left (1 - p)
      have heq : (1 - p) * (1 - (1 - p))⁻¹ = (1 - p) / p := by
        rw [sub_sub_cancel, div_eq_mul_inv]
      rw [heq] at h
      exact h.congr_fun fun n => by rw [pow_succ']
    exact hg1.add hg2
  · -- Algebraic bound
    have h1α_pos : 0 < 1 - α := by linarith
    have hα_ge : (1 / 2 : ℝ) ≤ α := by linarith
    have hprod_le : α * (1 - α) ≤ p * (1 - p) := by nlinarith
    have hsum_eq : p / (1 - p) + (1 - p) / p = 1 / (p * (1 - p)) - 2 := by
      field_simp [hp0.ne', h1p0.ne']
      ring
    rw [hsum_eq]
    have h1 : 1 / (p * (1 - p)) ≤ 1 / (α * (1 - α)) :=
      one_div_le_one_div_of_le (by positivity) hprod_le
    have h2 : 1 / (α * (1 - α)) - 2 ≤ 1 / (1 - α) := by
      have hα_pos : 0 < α := by linarith
      rw [sub_le_iff_le_add]
      have hdiff : 1 / (1 - α) + 2 - 1 / (α * (1 - α)) = (2 * α - 1) * (1 - α) / (α * (1 - α)) := by
        field_simp [hα_pos.ne', h1α_pos.ne']
        ring
      have hnn : 0 ≤ (2 * α - 1) * (1 - α) / (α * (1 - α)) := by
        have : 0 ≤ 2 * α - 1 := by linarith
        positivity
      linarith
    linarith

end OMA.P_arxiv_2602_05622

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main :=
  OMA.P_arxiv_2602_05622.solution
