import OMAStatements.S_mo_384717
import Mathlib

open OMA.S_mo_384717 in
theorem OMA.mo384717_lower {n : ℕ} (f : Domain n → ℝ) (p : FormalMultilinearSeries ℝ (Domain n) ℝ)
    (d : ℕ) (c : ℝ) (hsum : ∀ x, HasSum (fun k => p k (fun _ => x)) (f x))
    (hd : ∀ x, c * ‖x‖ ^ d ≤ p d (fun _ => x))
    (hk : ∀ k > d, ∀ x, 0 ≤ p k (fun _ => x)) (x : Domain n) :
    c * ‖x‖ ^ d - ∑ k ∈ Finset.range d, ‖p k‖ * ‖x‖ ^ k ≤ f x := by
  have h1 := sum_le_hasSum (Finset.range (d + 1)) (fun i hi => by
    simp only [Finset.mem_range, not_lt] at hi
    exact hk i (by omega) x) (hsum x)
  rw [Finset.sum_range_succ] at h1
  have h2 : ∀ k ∈ Finset.range d, -(‖p k‖ * ‖x‖ ^ k) ≤ p k (fun _ => x) := by
    intro k _
    have := (p k).le_opNorm (fun _ => x)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (p k (fun _ => x))]
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_neg_distrib] at h3
  linarith [hd x]

theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd0 hc hf hsum hd hk
  rw [isProperMap_iff_isCompact_preimage]
  have hcont : Continuous f := hf.continuous
  refine ⟨hcont, fun K hK => ?_⟩
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hK.isBounded
  set A := ∑ k ∈ Finset.range d, ‖p k‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  set R := max 1 ((A + |M| + 1) / c)
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hcont)
    ((Metric.isBounded_closedBall (x := 0) (r := R)).subset ?_)
  intro x hx
  simp only [Set.mem_preimage] at hx
  have hfx : f x ≤ M := by
    have := hM hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  set t := ‖x‖
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hlt.le
  have ht2 : (A + |M| + 1) / c ≤ t := (le_max_right _ _).trans hlt.le
  have hct : A + |M| + 1 ≤ c * t := by
    rw [div_le_iff₀ hc] at ht2; linarith
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hlow := OMA.mo384717_lower f p (d' + 1) c hsum hd (fun k hk' => hk k hk') x
  have hsumle : ∑ k ∈ Finset.range (d' + 1), ‖p k‖ * t ^ k ≤ A * t ^ d' := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk' => ?_
    simp only [Finset.mem_range] at hk'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega)) (norm_nonneg _)
  have hpow : 1 ≤ t ^ d' := one_le_pow₀ ht1
  have hM' : M ≤ |M| := le_abs_self M
  have hlow' : c * t ^ (d' + 1) - ∑ k ∈ Finset.range (d' + 1), ‖p k‖ * t ^ k ≤ f x := hlow
  have e1 : c * t ^ (d' + 1) = (c * t) * t ^ d' := by ring
  have hM1 : 0 ≤ |M| := abs_nonneg M
  nlinarith [mul_le_mul_of_nonneg_right hct (by linarith : (0 : ℝ) ≤ t ^ d'),
    mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ |M| + 1)]
