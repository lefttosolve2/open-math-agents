import OMAStatements.S_mo_313455
import Mathlib

open Filter
open scoped Topology

namespace OMA.P_mo_313455

variable {m : ℕ}


/-- A critical point of a concave differentiable function is a global maximum. -/
lemma crit_max {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hc : ConcaveOn ℝ Set.univ g) {x : (EuclideanSpace ℝ (Fin m))}
    (hd : DifferentiableAt ℝ g x) (h0 : fderiv ℝ g x = 0) (z : (EuclideanSpace ℝ (Fin m))) : g z ≤ g x := by
  set φ : ℝ → ℝ := fun t => g (x + t • (z - x)) with hφ
  have hline : HasDerivAt (fun t : ℝ => x + t • (z - x)) (z - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
  have hφd : HasDerivAt φ (fderiv ℝ g x (z - x)) 0 := by
    have h1 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (z - x)) := by
      simpa using hd.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline
  rw [h0] at hφd
  simp only [zero_apply] at hφd
  have hsl := hφd.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g z - g x ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hcon := hc.2 (Set.mem_univ x) (Set.mem_univ z) (show (0 : ℝ) ≤ 1 - t by linarith)
      ht0.le (show 1 - t + t = 1 by ring)
    have heq : (1 - t) • x + t • z = x + t • (z - x) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq] at hcon
    simp only [smul_eq_mul] at hcon ⊢
    simp only [hφ, zero_add, zero_smul, add_zero]
    rw [le_inv_mul_iff₀ ht0]
    linarith
  have := ge_of_tendsto hsl hev
  linarith

lemma grad_cont {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (fun x => ‖gradient g x‖) := by
  have h1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have h2 : Continuous (fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ g x)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp h1
  exact continuous_norm.comp h2

lemma grad_zero {g : (EuclideanSpace ℝ (Fin m)) → ℝ} {x : (EuclideanSpace ℝ (Fin m))} (h : ‖gradient g x‖ = 0) : fderiv ℝ g x = 0 := by
  have h' : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ g x) = 0 := norm_eq_zero.mp h
  simpa using h'

lemma lemA {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 1 g) (hc : ConcaveOn ℝ Set.univ g) {z : (EuclideanSpace ℝ (Fin m))}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, η ≤ g z - g x → c ≤ ‖gradient g x‖ := by
  set S := K ∩ {x | η ≤ g z - g x}
  have hS : IsCompact S := hK.inter_right
    (isClosed_le continuous_const (continuous_const.sub hg.continuous))
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx hx' => ?_⟩
    have : x ∈ S := ⟨hx, hx'⟩
    rw [h] at this
    exact absurd this (Set.notMem_empty x)
  · obtain ⟨x0, hx0, hmin⟩ := hS.exists_isMinOn h (grad_cont hg).continuousOn
    refine ⟨‖gradient g x0‖, ?_, fun x hx hx' => hmin ⟨hx, hx'⟩⟩
    rcases (norm_nonneg (gradient g x0)).lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      have hd : DifferentiableAt ℝ g x0 := (hg.differentiable one_ne_zero) x0
      have := crit_max hc hd (grad_zero hzero.symm) z
      have := hx0.2
      simp only [Set.mem_ofPred_eq] at this
      linarith

lemma lemB {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 1 g) {z : (EuclideanSpace ℝ (Fin m))} (hz : ∀ x, g x ≤ g z)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) {c : ℝ} (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, c ≤ ‖gradient g x‖ → η ≤ g z - g x := by
  set S := K ∩ {x | c ≤ ‖gradient g x‖}
  have hS : IsCompact S := hK.inter_right (isClosed_le continuous_const (grad_cont hg))
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx hx' => ?_⟩
    have : x ∈ S := ⟨hx, hx'⟩
    rw [h] at this
    exact absurd this (Set.notMem_empty x)
  · obtain ⟨x0, hx0, hmin⟩ :=
      hS.exists_isMinOn h (continuous_const.sub hg.continuous).continuousOn
    refine ⟨g z - g x0, ?_, fun x hx hx' => hmin ⟨hx, hx'⟩⟩
    rcases (sub_nonneg.mpr (hz x0)).lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      have hmax : IsLocalMax g x0 :=
        Filter.Eventually.of_forall fun w => by linarith [hz w]
      have h0 := hmax.fderiv_eq_zero
      have hgr : gradient g x0 = 0 := by
        simp [gradient, h0]
      have := hx0.2
      simp only [Set.mem_ofPred_eq, hgr, norm_zero] at this
      linarith

end OMA.P_mo_313455

open OMA.P_mo_313455 in
theorem OMA.solution : type_of% @OMA.S_mo_313455.main := by
  intro m r g y hr hg hc hzex hb hstep htend
  obtain ⟨z, hz⟩ := hzex
  set K := closure (Set.range y) with hKdef
  have hK : IsCompact K := hb.isCompact_closure
  have hyK : ∀ k, y k ∈ K := fun k => subset_closure (Set.mem_range_self k)
  set e : ℕ → ℝ := fun k => g (y (k + 1)) - g (OMA.S_mo_313455.step r g (y k)) with he
  set ψ : ℕ → ℝ := fun k => g z - g (y k) with hψ
  set φ : ℕ → ℝ := fun k => ‖gradient g (y k)‖ with hφ
  have hψnn : ∀ k, 0 ≤ ψ k := fun k => sub_nonneg.mpr (hz _)
  have hrec : ∀ k, ψ (k + 1) < ψ k - r * φ k ^ 2 - e k := by
    intro k
    have := hstep k
    simp only [hψ, hφ, he]
    linarith
  -- ψ tends to 0
  have hψt : Tendsto ψ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨c, hc0, hcA⟩ := lemA hg hc (z := z) hK (half_pos hε)
    set d := r * c ^ 2 with hd
    have hd0 : 0 < d := by positivity
    have hmin : 0 < min (d / 2) (ε / 2) := lt_min (half_pos hd0) (half_pos hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) _ hmin
    have heN : ∀ k ≥ N, |e k| < min (d / 2) (ε / 2) := by
      intro k hk
      have := hN k hk
      simpa [he, Real.dist_eq] using this
    have hbig : ∀ k ≥ N, ε / 2 ≤ ψ k → ψ (k + 1) < ψ k - d / 2 := by
      intro k hk h
      have hcφ : c ≤ φ k := hcA (y k) (hyK k) h
      have h1 : d ≤ r * φ k ^ 2 := by
        have : c ^ 2 ≤ φ k ^ 2 := pow_le_pow_left₀ hc0.le hcφ 2
        simp only [hd]; nlinarith
      have h2 := heN k hk
      have h3 : |e k| < d / 2 := lt_of_lt_of_le h2 (min_le_left _ _)
      have h4 := neg_abs_le (e k)
      linarith [hrec k]
    have hsmall : ∀ k ≥ N, ψ k < ε / 2 → ψ (k + 1) < ε := by
      intro k hk h
      have h2 := heN k hk
      have h3 : |e k| < ε / 2 := lt_of_lt_of_le h2 (min_le_right _ _)
      have h4 := neg_abs_le (e k)
      have h5 : 0 ≤ r * φ k ^ 2 := by positivity
      linarith [hrec k]
    -- some k0 ≥ N has ψ k0 < ε / 2
    have hex : ∃ k0 ≥ N, ψ k0 < ε / 2 := by
      by_contra hcon
      push Not at hcon
      have hdec : ∀ j : ℕ, ψ (N + j) ≤ ψ N - j * (d / 2) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have := hbig (N + j) (by omega) (hcon (N + j) (by omega))
          rw [show N + (j + 1) = N + j + 1 by omega]
          push_cast
          linarith
      obtain ⟨j, hj⟩ := exists_nat_gt (ψ N / (d / 2))
      have h1 := hdec j
      have h2 := hψnn (N + j)
      have h3 : ψ N < j * (d / 2) := by
        rwa [div_lt_iff₀ (half_pos hd0)] at hj
      linarith
    obtain ⟨k0, hk0N, hk0⟩ := hex
    refine ⟨k0, fun k hk => ?_⟩
    have hall : ∀ k ≥ k0, ψ k < ε := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => linarith
      | succ k hk ih =>
        by_cases h : ψ k < ε / 2
        · exact hsmall k (by omega) h
        · push Not at h
          have := hbig k (by omega) h
          linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψnn k)]
    exact hall k hk
  -- gradient tends to 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη0, hηB⟩ := lemB hg hz hK hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hψt) η hη0
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψnn k)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hcon
  push Not at hcon
  have := hηB (y k) (hyK k) hcon
  simp only [hψ] at h1
  linarith
