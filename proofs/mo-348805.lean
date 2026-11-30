import OMAStatements.S_mo_348805
import Mathlib

namespace OMA.S_mo_348805_Proof

open OMA.S_mo_348805

private abbrev I01 := Set.Icc (0 : ℝ) 1

private lemma koopmanOp_apply (T : C(I01, I01)) (f : C(I01, ℂ)) (x : I01) :
    (koopmanOp T f) x = f (T x) := rfl

private lemma one_mem_spectrum_koopmanOp (T : C(I01, I01)) :
    (1 : ℂ) ∈ spectrum ℂ (koopmanOp T) := by
  rw [spectrum.mem_iff]
  intro hu
  rcases hu with ⟨u, hu⟩
  have h1 : (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) 1 - koopmanOp T) (1 : C(I01, ℂ)) = 0 := by
    ext x
    simp [koopmanOp_apply]
  have h2 : (1 : C(I01, ℂ)) = 0 := by
    have := congrArg (fun L : C(I01, ℂ) →L[ℂ] C(I01, ℂ) => L (1 : C(I01, ℂ))) u.inv_mul
    change (↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ)) ((↑u : C(I01, ℂ) →L[ℂ] C(I01, ℂ)) 1) = 1 at this
    rw [hu, h1, map_zero] at this
    exact this.symm
  have h3 := congrArg (fun f : C(I01, ℂ) => f ⟨0, by norm_num⟩) h2
  simp at h3

private lemma norm_le_one_of_mem_spectrum_koopmanOp (T : C(I01, I01)) {z : ℂ}
    (hz : z ∈ spectrum ℂ (koopmanOp T)) : ‖z‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hzne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hgt
    linarith
  have hinv_lt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt
  have hsumm : ∀ (h : C(I01, ℂ)) (x : I01),
      Summable (fun k : ℕ => z⁻¹ ^ (k + 1) * h (T^[k] x)) := by
    intro h x
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z⁻¹‖ ^ k * (‖z⁻¹‖ * ‖h‖))
      ((summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_right _) fun k => ?_
    rw [norm_mul, norm_pow, pow_succ]
    have : ‖z⁻¹‖ ^ k * ‖z⁻¹‖ * ‖h (T^[k] x)‖ ≤ ‖z⁻¹‖ ^ k * ‖z⁻¹‖ * ‖h‖ :=
      mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _)
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    linarith
  let Rfun : C(I01, ℂ) → C(I01, ℂ) := fun h =>
    ⟨fun x => ∑' k : ℕ, z⁻¹ ^ (k + 1) * h (T^[k] x),
      continuous_tsum (u := fun k : ℕ => ‖z⁻¹‖ ^ k * (‖z⁻¹‖ * ‖h‖))
        (fun k => continuous_const.mul (h.continuous.comp (T.continuous.iterate k)))
        ((summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_right _)
        (fun k x => by
          rw [norm_mul, norm_pow, pow_succ]
          have : ‖z⁻¹‖ ^ k * ‖z⁻¹‖ * ‖h (T^[k] x)‖ ≤ ‖z⁻¹‖ ^ k * ‖z⁻¹‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _)
              (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
          linarith)⟩
  let C : ℝ := (1 - ‖z⁻¹‖)⁻¹ * ‖z⁻¹‖
  have hCnonneg : 0 ≤ C :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hinv_lt.le)) (norm_nonneg _)
  let R : C(I01, ℂ) →L[ℂ] C(I01, ℂ) :=
    LinearMap.mkContinuous
      { toFun := Rfun
        map_add' := fun h₁ h₂ => by
          ext x
          simp only [Rfun, ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
          exact (hsumm h₁ x).tsum_add (hsumm h₂ x)
        map_smul' := fun c h => by
          ext x
          simp only [Rfun, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          have hrew : (fun k : ℕ => z⁻¹ ^ (k + 1) * (c * h (T^[k] x))) =
              fun k => c * (z⁻¹ ^ (k + 1) * h (T^[k] x)) := by ext k; ring
          rw [hrew, tsum_mul_left] }
      C
      (fun h => by
        refine (ContinuousMap.norm_le _ (mul_nonneg hCnonneg (norm_nonneg h))).2 fun x => ?_
        dsimp only [Rfun, ContinuousMap.coe_mk, C]
        refine (norm_tsum_le_tsum_norm (hsumm h x).norm).trans ?_
        have hle : ∑' k : ℕ, ‖z⁻¹ ^ (k + 1) * h (T^[k] x)‖ ≤
            ∑' k : ℕ, ‖z⁻¹‖ ^ k * (‖z⁻¹‖ * ‖h‖) := by
          refine Summable.tsum_le_tsum ?_ (hsumm h x).norm
            ((summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_right _)
          intro k
          rw [norm_mul, norm_pow, pow_succ]
          have : ‖z⁻¹‖ ^ k * ‖z⁻¹‖ * ‖h (T^[k] x)‖ ≤ ‖z⁻¹‖ ^ k * ‖z⁻¹‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _)
              (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
          linarith
        rw [tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg _) hinv_lt] at hle
        linarith)
  have hmul_right : (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T) * R = 1 := by
    ext h x
    change z * (∑' k : ℕ, z⁻¹ ^ (k + 1) * h (T^[k] x)) -
      (∑' k : ℕ, z⁻¹ ^ (k + 1) * h (T^[k] (T x))) = h x
    rw [← tsum_mul_left]
    have h1 : (fun k : ℕ => z * (z⁻¹ ^ (k + 1) * h (T^[k] x))) =
        fun k => z⁻¹ ^ k * h (T^[k] x) := by
      ext k
      rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hzne, one_mul]
    have h2 : (fun k : ℕ => z⁻¹ ^ (k + 1) * h (T^[k] (T x))) =
        fun k => z⁻¹ ^ (k + 1) * h (T^[k + 1] x) := by
      ext k
      rw [← Function.iterate_succ_apply]
    rw [h1, h2]
    have hsumm0 : Summable (fun k : ℕ => z⁻¹ ^ k * h (T^[k] x)) := by
      simpa only [← h1] using (hsumm h x).mul_left z
    rw [hsumm0.tsum_eq_zero_add]
    simp
  have hmul_left : R * (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T) = 1 := by
    ext f x
    let g := (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T) f
    change ∑' k : ℕ, z⁻¹ ^ (k + 1) * g (T^[k] x) = f x
    have hterm : ∀ k : ℕ, z⁻¹ ^ (k + 1) * g (T^[k] x) =
        z⁻¹ ^ k * f (T^[k] x) - z⁻¹ ^ (k + 1) * f (T^[k + 1] x) := by
      intro k
      have hg : g (T^[k] x) = z * f (T^[k] x) - f (T^[k + 1] x) := by
        simp [g, koopmanOp_apply, Algebra.algebraMap_eq_smul_one, ← Function.iterate_succ_apply']
      rw [hg, mul_sub]
      congr 1
      rw [pow_succ', mul_comm z⁻¹ _, mul_assoc, ← mul_assoc z⁻¹ z, inv_mul_cancel₀ hzne, one_mul]
    have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, z⁻¹ ^ (k + 1) * g (T^[k] x) =
        f x - z⁻¹ ^ M * f (T^[M] x) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, hterm M]
        ring
    have htend : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, z⁻¹ ^ (k + 1) * g (T^[k] x))
        Filter.atTop (nhds (f x)) := by
      simp_rw [hpart]
      have h0 : Filter.Tendsto (fun M : ℕ => z⁻¹ ^ M * f (T^[M] x)) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_)
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z⁻¹) hinv_lt).mul_const ‖f‖)
        rw [norm_mul, norm_pow, norm_inv, inv_pow]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _)
          (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) _))
      simpa using h0.const_sub (f x)
    exact tendsto_nhds_unique (hsumm g x).hasSum.tendsto_sum_nat htend
  rw [spectrum.mem_iff] at hz
  exact hz ⟨⟨algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T, R, hmul_right, hmul_left⟩, rfl⟩

private lemma spectralRadius_koopmanOp (T : C(I01, I01)) :
    spectralRadius ℂ (koopmanOp T) = 1 := by
  apply le_antisymm
  · rw [spectralRadius]
    refine iSup₂_le fun z hz => ?_
    have hle : ‖z‖ ≤ 1 := norm_le_one_of_mem_spectrum_koopmanOp T hz
    exact_mod_cast hle
  · rw [spectralRadius]
    have h1 := one_mem_spectrum_koopmanOp T
    refine le_iSup₂_of_le (1 : ℂ) h1 ?_
    simp

private lemma mem_peripheralSpectrum_koopmanOp (T : C(I01, I01)) (z : ℂ) :
    z ∈ peripheralSpectrum (koopmanOp T) ↔ z ∈ spectrum ℂ (koopmanOp T) ∧ ‖z‖ = 1 := by
  change (z ∈ spectrum ℂ (koopmanOp T) ∧ (‖z‖₊ : ENNReal) = spectralRadius ℂ (koopmanOp T)) ↔ _
  rw [spectralRadius_koopmanOp]
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    have h' : ‖z‖₊ = 1 := by exact_mod_cast h
    exact congrArg NNReal.toReal h'
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    have h' : ‖z‖₊ = 1 := by
      ext
      simpa using h
    exact_mod_cast h'

private lemma bump_of_closed {F : Set I01} (hFne : F.Nonempty) (hFcl : IsClosed F)
    {z : I01} (hz : z ∉ F) :
    ∃ g : C(I01, ℂ), g z = 1 ∧ (∀ x ∈ F, g x = 0) ∧ (∀ x, ‖g x‖ ≤ 1) := by
  have hdpos : 0 < Metric.infDist z F := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hFcl.isOpen_compl z hz
    have hle : ε ≤ Metric.infDist z F := (Metric.le_infDist hFne).2 fun y hy => by
      by_contra hlt
      push Not at hlt
      exact hball (by simpa [Metric.mem_ball, dist_comm] using hlt) hy
    exact lt_of_lt_of_le hε hle
  let gR : I01 → ℝ := fun x => min 1 (Metric.infDist x F / Metric.infDist z F)
  have hgR_cont : Continuous gR :=
    continuous_const.min ((Metric.continuous_infDist_pt F).div_const _)
  refine ⟨⟨fun x => (gR x : ℂ), Complex.continuous_ofReal.comp hgR_cont⟩, ?_, ?_, ?_⟩
  · simp [gR, div_self hdpos.ne']
  · intro x hx
    simp [gR, Metric.infDist_zero_of_mem hx]
  · intro x
    rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ gR x :=
      le_min zero_le_one (div_nonneg Metric.infDist_nonneg hdpos.le)
    rw [abs_of_nonneg hnonneg]
    exact min_le_left _ _

private lemma exists_pow_mul_lt_one (C : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ N : ℕ, C * r ^ (N + 1) < 1 := by
  have htend : Filter.Tendsto (fun N : ℕ => C * r ^ (N + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => r ^ (N + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using h1.const_mul C
  exact (htend.eventually (gt_mem_nhds zero_lt_one)).exists

private lemma case_descending (T : C(I01, I01))
    (hdesc : ∀ n : ℕ, (T^[n + 1] '' Set.univ) ≠ (T^[n] '' Set.univ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (r : ℂ) ∈ spectrum ℂ (koopmanOp T) := by
  rw [spectrum.mem_iff]
  intro hu
  rcases hu with ⟨u, hu⟩
  obtain ⟨N, hN⟩ := exists_pow_mul_lt_one ‖(↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ))‖ hr0 hr1
  have hsub : (T^[N + 1] '' Set.univ) ⊆ (T^[N] '' Set.univ) := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨T x, trivial, (Function.iterate_succ_apply T N x).symm⟩
  have hssub : (T^[N + 1] '' Set.univ) ⊂ (T^[N] '' Set.univ) :=
    ssubset_iff_subset_ne.mpr ⟨hsub, hdesc N⟩
  obtain ⟨y, ⟨x₀, -, rfl⟩, hy_not⟩ := Set.exists_of_ssubset hssub
  let F : Set I01 := (T^[N + 1] '' Set.univ) ∪ Set.range (fun k : Fin N => T^[k.1] x₀)
  have hFne : F.Nonempty := ⟨T^[N + 1] x₀, Or.inl ⟨x₀, trivial, rfl⟩⟩
  have hFcl : IsClosed F := by
    refine IsClosed.union ?_ (Set.finite_range _).isClosed
    exact (isCompact_univ.image (T.continuous.iterate (N + 1))).isClosed
  have hz_not : T^[N] x₀ ∉ F := by
    rintro (h1 | ⟨⟨k, hk⟩, h2⟩)
    · exact hy_not h1
    · dsimp only at h2
      refine hy_not ⟨T^[N - k - 1] x₀, trivial, ?_⟩
      have hadd : (N + 1) + (N - k - 1) = (N - k) + N := by omega
      calc T^[N + 1] (T^[N - k - 1] x₀)
          = T^[(N + 1) + (N - k - 1)] x₀ := (Function.iterate_add_apply T _ _ x₀).symm
        _ = T^[(N - k) + N] x₀ := by rw [hadd]
        _ = T^[N - k] (T^[N] x₀) := Function.iterate_add_apply T _ _ x₀
        _ = T^[N - k] (T^[k] x₀) := by rw [← h2]
        _ = T^[(N - k) + k] x₀ := (Function.iterate_add_apply T _ _ x₀).symm
        _ = T^[N] x₀ := by rw [Nat.sub_add_cancel hk.le]
  obtain ⟨g, hgz, hgF, hgnorm⟩ := bump_of_closed hFne hFcl hz_not
  let iterC : ℕ → C(I01, I01) := fun k => ⟨T^[k], T.continuous.iterate k⟩
  let f : C(I01, ℂ) := ∑ k ∈ Finset.range (N + 1), ((r : ℂ) ^ (N - k)) • (g.comp (iterC k))
  have hf_eval : ∀ x : I01, f x = ∑ k ∈ Finset.range (N + 1), (r : ℂ) ^ (N - k) * g (T^[k] x) := by
    intro x
    simp [f, iterC]
  have hf_x0 : f x₀ = 1 := by
    rw [hf_eval x₀, Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range N, (r : ℂ) ^ (N - k) * g (T^[k] x₀) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k < N := Finset.mem_range.mp hk
      have hmem : T^[k] x₀ ∈ F := Or.inr ⟨⟨k, hklt⟩, rfl⟩
      rw [hgF _ hmem, mul_zero]
    rw [hzero, zero_add, Nat.sub_self, pow_zero, one_mul, hgz]
  have hfnorm_ge : 1 ≤ ‖f‖ := by
    have h := ContinuousMap.norm_coe_le_norm f x₀
    rw [hf_x0, norm_one] at h
    exact h
  have hdiff_eq : (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f =
      ((r : ℂ) ^ (N + 1)) • g := by
    ext x
    have hlhs : ((algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f) x =
        (r : ℂ) * f x - f (T x) := by
      simp [koopmanOp_apply, Algebra.algebraMap_eq_smul_one]
    rw [hlhs, hf_eval x, hf_eval (T x)]
    have hfTx : ∑ k ∈ Finset.range (N + 1), (r : ℂ) ^ (N - k) * g (T^[k] (T x)) =
        ∑ k ∈ Finset.range (N + 1), (r : ℂ) ^ (N - k) * g (T^[k + 1] x) :=
      Finset.sum_congr rfl fun k _ => by rw [← Function.iterate_succ_apply]
    rw [hfTx, Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ]
    have hlast : g (T^[N + 1] x) = 0 := hgF _ (Or.inl ⟨x, trivial, rfl⟩)
    rw [hlast, mul_zero, add_zero]
    have hsum_eq : ∑ k ∈ Finset.range N, (r : ℂ) * ((r : ℂ) ^ (N - (k + 1)) * g (T^[k + 1] x)) =
        ∑ k ∈ Finset.range N, (r : ℂ) ^ (N - k) * g (T^[k + 1] x) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < N := Finset.mem_range.mp hk
      have hexp : N - k = (N - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    rw [hsum_eq, Nat.sub_zero, ← mul_assoc, ← pow_succ']
    simp [sub_eq_add_neg]
  have hdiff_norm :
      ‖(algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f‖ ≤ r ^ (N + 1) := by
    rw [hdiff_eq]
    refine (ContinuousMap.norm_le _ (pow_nonneg hr0.le _)).2 fun x => ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
    exact mul_le_of_le_one_right (pow_nonneg hr0.le _) (hgnorm x)
  have hcontra : ‖f‖ ≤ ‖(↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ))‖ * r ^ (N + 1) := by
    have hrec : (↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ))
        ((algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f) = f := by
      have := congrArg (fun L : C(I01, ℂ) →L[ℂ] C(I01, ℂ) => L f) u.inv_mul
      change (↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ)) ((↑u : C(I01, ℂ) →L[ℂ] C(I01, ℂ)) f) = f at this
      rwa [hu] at this
    calc ‖f‖
        = ‖(↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ))
            ((algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f)‖ := by
          rw [hrec]
      _ ≤ ‖(↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ))‖ *
            ‖(algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ))‖ * r ^ (N + 1) :=
          mul_le_mul_of_nonneg_left hdiff_norm (ContinuousLinearMap.opNorm_nonneg _)
  linarith

private lemma iterate_mul_fixed {α : Type*} (f : α → α) {x : α} {p : ℕ}
    (hp : f^[p] x = x) (q : ℕ) : f^[p * q] x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hp]

private lemma exists_backward_orbits (T : C(I01, I01)) {L : Set I01}
    (hTL : T '' L = L) {a₀ b₀ : I01} (ha₀ : a₀ ∈ L) (hb₀ : b₀ ∈ L)
    (hne : a₀ ≠ b₀) (hTeq : T a₀ = T b₀) :
    ∃ (a b : ℕ → I01),
      T (a 0) = T (b 0) ∧
      (∀ k, T (a (k + 1)) = a k) ∧
      (∀ k, T (b (k + 1)) = b k) ∧
      (∀ k, a k ≠ b 0) ∧
      (∀ k, b (k + 1) ≠ b 0) := by
  have hnotboth : ¬ ((∃ p ≥ 1, T^[p] a₀ = a₀) ∧ (∃ q ≥ 1, T^[q] b₀ = b₀)) := by
    rintro ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqb⟩⟩
    have hpq : 1 ≤ p * q := Nat.mul_pos hp hq
    have ha' : T^[p * q] a₀ = a₀ := iterate_mul_fixed T hpa q
    have hb' : T^[p * q] b₀ = b₀ := by
      rw [Nat.mul_comm]
      exact iterate_mul_fixed T hqb p
    have heq : T^[p * q] a₀ = T^[p * q] b₀ := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p * q ≠ 0)
      rw [hm, Function.iterate_succ_apply, Function.iterate_succ_apply, hTeq]
    exact hne (ha'.symm.trans (heq.trans hb'))
  suffices hmain : ∀ {u₀ v₀ : I01}, u₀ ∈ L → v₀ ∈ L → u₀ ≠ v₀ → T u₀ = T v₀ →
      (∀ q ≥ 1, T^[q] v₀ ≠ v₀) →
      ∃ (a b : ℕ → I01),
        T (a 0) = T (b 0) ∧
        (∀ k, T (a (k + 1)) = a k) ∧
        (∀ k, T (b (k + 1)) = b k) ∧
        (∀ k, a k ≠ b 0) ∧
        (∀ k, b (k + 1) ≠ b 0) by
    by_cases hper_b : ∃ q ≥ 1, T^[q] b₀ = b₀
    · have hnonper_a : ∀ p ≥ 1, T^[p] a₀ ≠ a₀ := fun p hp hpa => hnotboth ⟨⟨p, hp, hpa⟩, hper_b⟩
      exact hmain hb₀ ha₀ hne.symm hTeq.symm hnonper_a
    · push Not at hper_b
      exact hmain ha₀ hb₀ hne hTeq hper_b
  intro u₀ v₀ hu₀ hv₀ huv hTuv hv_nonper
  have hpre_ex : ∀ x : L, ∃ y : L, T y.1 = x.1 := by
    intro ⟨x, hx⟩
    rw [← hTL] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  choose pre hpre using hpre_ex
  let b : ℕ → I01 := fun k => (pre^[k] ⟨v₀, hv₀⟩).1
  have hb0 : b 0 = v₀ := rfl
  have hb_step : ∀ k, T (b (k + 1)) = b k := by
    intro k
    simp only [b, Function.iterate_succ_apply']
    exact hpre _
  have hb_iter : ∀ k, T^[k] (b k) = v₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, hb_step k, ih]
  have hb_ne : ∀ k, b (k + 1) ≠ b 0 := by
    intro k heq
    rw [hb0] at heq
    have hfix : T^[k + 1] v₀ = v₀ := by
      simpa [heq] using hb_iter (k + 1)
    exact hv_nonper (k + 1) (Nat.succ_pos k) hfix
  by_cases hu_per : ∃ p ≥ 1, T^[p] u₀ = u₀
  · rcases hu_per with ⟨p, hp, hpu⟩
    let a : ℕ → I01 := fun k => T^[(p - k % p) % p] u₀
    have ha0 : a 0 = u₀ := by
      simp [a, Nat.zero_mod, Nat.mod_self]
    have ha_step : ∀ k, T (a (k + 1)) = a k := by
      intro k
      simp only [a]
      rw [← Function.iterate_succ_apply' T]
      set m := k % p
      have hm : m < p := Nat.mod_lt k hp
      by_cases hm1 : m + 1 < p
      · have hk1 : (k + 1) % p = m + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
          exact Nat.mod_eq_of_lt hm1
        have hsub1 : (p - (m + 1)) % p = p - (m + 1) := Nat.mod_eq_of_lt (by omega)
        rw [hk1, hsub1]
        by_cases hm0 : m = 0
        · rw [hm0, Nat.sub_zero, Nat.mod_self]
          have h1 : (p - 1).succ = p := by omega
          rw [h1, hpu, Function.iterate_zero_apply]
        · have hsub2 : (p - m) % p = p - m := Nat.mod_eq_of_lt (by omega)
          have h1 : (p - (m + 1)).succ = p - m := by omega
          rw [hsub2, h1]
      · have hmp : m + 1 = p := by omega
        have hk1 : (k + 1) % p = 0 := by
          have : (k + 1) % p = (m + 1) % p := by
            simp [m, Nat.add_mod]
          rw [this, hmp, Nat.mod_self]
        rw [hk1, Nat.sub_zero, Nat.mod_self]
        by_cases hp1 : p = 1
        · have hm0 : m = 0 := by omega
          rw [hm0, hp1]
          rw [hp1] at hpu
          simpa using hpu
        · have hsub : p - m = 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have ha_ne : ∀ k, a k ≠ b 0 := by
      intro k heq
      rw [hb0] at heq
      have hfix : T^[p] (a k) = a k := by
        simp only [a]
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hpu]
      rw [heq] at hfix
      exact hv_nonper p hp hfix
    exact ⟨a, b, by rw [ha0, hb0, hTuv], ha_step, hb_step, ha_ne, hb_ne⟩
  · push Not at hu_per
    let a : ℕ → I01 := fun k => (pre^[k] ⟨u₀, hu₀⟩).1
    have ha0 : a 0 = u₀ := rfl
    have ha_step : ∀ k, T (a (k + 1)) = a k := by
      intro k
      simp only [a, Function.iterate_succ_apply']
      exact hpre _
    have ha_iter : ∀ k, T^[k] (a k) = u₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, ha_step k, ih]
    have ha_ne : ∀ k, a k ≠ b 0 := by
      intro k heq
      rw [hb0] at heq
      cases k with
      | zero => exact huv heq
      | succ k =>
        have h1 : T^[k + 1] v₀ = u₀ := by
          simpa [heq] using ha_iter (k + 1)
        have h2 : T^[k + 1] u₀ = u₀ := by
          rw [Function.iterate_succ_apply, hTuv, ← Function.iterate_succ_apply, h1]
        exact hu_per (k + 1) (Nat.succ_pos k) h2
    exact ⟨a, b, by rw [ha0, hb0, hTuv], ha_step, hb_step, ha_ne, hb_ne⟩

private lemma case_stabilize_noninj (T : C(I01, I01)) {L : Set I01}
    (hTL : T '' L = L) {a₀ b₀ : I01} (ha₀ : a₀ ∈ L) (hb₀ : b₀ ∈ L)
    (hne : a₀ ≠ b₀) (hTeq : T a₀ = T b₀)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (r : ℂ) ∈ spectrum ℂ (koopmanOp T) := by
  obtain ⟨a, b, hT0, ha_step, hb_step, ha_ne, hb_ne⟩ :=
    exists_backward_orbits T hTL ha₀ hb₀ hne hTeq
  let μ : C(I01, ℂ) → ℂ := fun f => ∑' k : ℕ, (r : ℂ) ^ k * (f (a k) - f (b k))
  have hsumm : ∀ f : C(I01, ℂ), Summable (fun k : ℕ => (r : ℂ) ^ k * (f (a k) - f (b k))) := by
    intro f
    refine Summable.of_norm_bounded (g := fun k : ℕ => r ^ k * (2 * ‖f‖))
      ((summable_geometric_of_lt_one hr0.le hr1).mul_right _) fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0.le _)
    calc ‖f (a k) - f (b k)‖
        ≤ ‖f (a k)‖ + ‖f (b k)‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (ContinuousMap.norm_coe_le_norm f _)
          (ContinuousMap.norm_coe_le_norm f _)
      _ = 2 * ‖f‖ := by ring
  have hμ_vanish : ∀ f : C(I01, ℂ),
      μ ((algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f) = 0 := by
    intro f
    have hsplit : μ ((algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f) =
        (r : ℂ) * μ f - μ (koopmanOp T f) := by
      have h1 : Summable (fun k : ℕ => (r : ℂ) * ((r : ℂ) ^ k * (f (a k) - f (b k)))) :=
        (hsumm f).mul_left (r : ℂ)
      have h2 := hsumm (koopmanOp T f)
      have hterm : ∀ k : ℕ,
          (r : ℂ) ^ k * (((algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f) (a k) -
            ((algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T) f) (b k)) =
          (r : ℂ) * ((r : ℂ) ^ k * (f (a k) - f (b k))) -
            (r : ℂ) ^ k * ((koopmanOp T f) (a k) - (koopmanOp T f) (b k)) := by
        intro k
        change (r : ℂ) ^ k * ((r : ℂ) * f (a k) - (koopmanOp T f) (a k) -
          ((r : ℂ) * f (b k) - (koopmanOp T f) (b k))) = _
        ring
      simp only [μ, hterm]
      rw [h1.tsum_sub h2, tsum_mul_left]
    rw [hsplit]
    have hΦ : μ (koopmanOp T f) = (r : ℂ) * μ f := by
      simp only [μ]
      rw [(hsumm (koopmanOp T f)).tsum_eq_zero_add]
      have h0 : (r : ℂ) ^ 0 * ((koopmanOp T f) (a 0) - (koopmanOp T f) (b 0)) = 0 := by
        simp [koopmanOp_apply, hT0]
      rw [h0, zero_add]
      have hshift : ∀ k : ℕ,
          (r : ℂ) ^ (k + 1) * ((koopmanOp T f) (a (k + 1)) - (koopmanOp T f) (b (k + 1))) =
          (r : ℂ) * ((r : ℂ) ^ k * (f (a k) - f (b k))) := by
        intro k
        simp only [koopmanOp_apply, ha_step k, hb_step k, pow_succ', mul_assoc]
      simp_rw [hshift]
      rw [tsum_mul_left]
    rw [hΦ, sub_self]
  obtain ⟨N, hN⟩ := exists_pow_mul_lt_one (4 / (1 - r)) hr0 hr1
  have htail_lt : 2 * r ^ (N + 1) / (1 - r) < 1 / 2 := by
    have : 4 / (1 - r) * r ^ (N + 1) = 2 * (2 * r ^ (N + 1) / (1 - r)) := by ring
    linarith
  let S : Set I01 :=
    Set.range (fun k : Fin (N + 1) => a k.1) ∪ Set.range (fun k : Fin N => b (k.1 + 1))
  have hSne : S.Nonempty := ⟨a 0, Or.inl ⟨⟨0, Nat.succ_pos N⟩, rfl⟩⟩
  have hScl : IsClosed S :=
    ((Set.finite_range _).isClosed).union ((Set.finite_range _).isClosed)
  have hb0_not : b 0 ∉ S := by
    rintro (⟨⟨k, _⟩, hk⟩ | ⟨⟨k, _⟩, hk⟩)
    · exact ha_ne k hk
    · exact hb_ne k hk
  obtain ⟨g, hgb0, hgS, hgnorm⟩ := bump_of_closed hSne hScl hb0_not
  have hμg_ne : μ g ≠ 0 := by
    have hsplit := (hsumm g).sum_add_tsum_nat_add (N + 1)
    have hfin : ∑ k ∈ Finset.range (N + 1), (r : ℂ) ^ k * (g (a k) - g (b k)) = -1 := by
      rw [Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range N, (r : ℂ) ^ (k + 1) * (g (a (k + 1)) - g (b (k + 1))) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hklt : k < N := Finset.mem_range.mp hk
        have ha_mem : a (k + 1) ∈ S := Or.inl ⟨⟨k + 1, by omega⟩, rfl⟩
        have hb_mem : b (k + 1) ∈ S := Or.inr ⟨⟨k, hklt⟩, rfl⟩
        rw [hgS _ ha_mem, hgS _ hb_mem, sub_self, mul_zero]
      have ha0_mem : a 0 ∈ S := Or.inl ⟨⟨0, Nat.succ_pos N⟩, rfl⟩
      rw [hrest, zero_add, pow_zero, one_mul, hgS _ ha0_mem, hgb0, zero_sub]
    have htail_summ : Summable (fun k : ℕ =>
        (r : ℂ) ^ (k + (N + 1)) * (g (a (k + (N + 1))) - g (b (k + (N + 1))))) :=
      (hsumm g).comp_injective (add_left_injective (N + 1))
    have htail_norm :
        ‖∑' k : ℕ, (r : ℂ) ^ (k + (N + 1)) * (g (a (k + (N + 1))) - g (b (k + (N + 1))))‖ ≤
        2 * r ^ (N + 1) / (1 - r) := by
      have hgeom : Summable (fun k : ℕ => r ^ (k + (N + 1)) * 2) := by
        have : (fun k : ℕ => r ^ (k + (N + 1)) * 2) = fun k => (2 * r ^ (N + 1)) * r ^ k := by
          ext k; rw [pow_add]; ring
        rw [this]
        exact (summable_geometric_of_lt_one hr0.le hr1).mul_left _
      have hle : ‖∑' k : ℕ, (r : ℂ) ^ (k + (N + 1)) *
            (g (a (k + (N + 1))) - g (b (k + (N + 1))))‖ ≤
          ∑' k : ℕ, r ^ (k + (N + 1)) * 2 := by
        refine (norm_tsum_le_tsum_norm htail_summ.norm).trans ?_
        refine Summable.tsum_le_tsum ?_ htail_summ.norm hgeom
        intro k
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0.le _)
        calc ‖g (a (k + (N + 1))) - g (b (k + (N + 1)))‖
            ≤ ‖g (a (k + (N + 1)))‖ + ‖g (b (k + (N + 1)))‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hgnorm _) (hgnorm _)
          _ = 2 := by norm_num
      have hval : ∑' k : ℕ, r ^ (k + (N + 1)) * 2 = 2 * r ^ (N + 1) / (1 - r) := by
        have : (fun k : ℕ => r ^ (k + (N + 1)) * 2) = fun k => (2 * r ^ (N + 1)) * r ^ k := by
          ext k; rw [pow_add]; ring
        rw [this, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
      exact hle.trans hval.le
    intro hzero
    have hμeq : μ g = -1 + ∑' k : ℕ, (r : ℂ) ^ (k + (N + 1)) *
        (g (a (k + (N + 1))) - g (b (k + (N + 1)))) := by
      dsimp only [μ]
      rw [← hsplit, hfin]
    rw [hzero] at hμeq
    have h1eq : (1 : ℂ) = ∑' k : ℕ, (r : ℂ) ^ (k + (N + 1)) *
        (g (a (k + (N + 1))) - g (b (k + (N + 1)))) := by
      calc (1 : ℂ) = 1 + 0 := (add_zero 1).symm
        _ = 1 + (-1 + ∑' k : ℕ, (r : ℂ) ^ (k + (N + 1)) *
            (g (a (k + (N + 1))) - g (b (k + (N + 1))))) := by rw [hμeq]
        _ = ∑' k : ℕ, (r : ℂ) ^ (k + (N + 1)) *
            (g (a (k + (N + 1))) - g (b (k + (N + 1)))) := by ring
    have h1le : (1 : ℝ) ≤ 2 * r ^ (N + 1) / (1 - r) := by
      have := htail_norm
      rw [← h1eq, norm_one] at this
      exact this
    linarith
  rw [spectrum.mem_iff]
  intro hu
  rcases hu with ⟨u, hu⟩
  have hrec : (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) (r : ℂ) - koopmanOp T)
      ((↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ)) g) = g := by
    have := congrArg (fun L : C(I01, ℂ) →L[ℂ] C(I01, ℂ) => L g) u.mul_inv
    change (↑u : C(I01, ℂ) →L[ℂ] C(I01, ℂ)) ((↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ)) g) = g at this
    rwa [hu] at this
  have h0 := hμ_vanish ((↑u⁻¹ : C(I01, ℂ) →L[ℂ] C(I01, ℂ)) g)
  rw [hrec] at h0
  exact hμg_ne h0

private lemma sum_tele_range (g : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (g j - g (j + 1)) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma case_stabilize_inj (T : C(I01, I01)) (n : ℕ)
    (hstab : (T^[n + 1] '' Set.univ) = (T^[n] '' Set.univ))
    (hinj : Set.InjOn T (T^[n] '' Set.univ))
    {z : ℂ} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    z ∉ spectrum ℂ (koopmanOp T) := by
  have hzne : z ≠ 0 := norm_pos_iff.mp hz0
  let L : Set I01 := T^[n] '' Set.univ
  have hTL : T '' L = L := by
    have h1 : T '' L = T^[n + 1] '' Set.univ := by
      ext y
      simp only [L, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, Function.iterate_succ_apply' T n x⟩
      · rintro ⟨x, rfl⟩
        exact ⟨T^[n] x, ⟨x, rfl⟩, (Function.iterate_succ_apply' T n x).symm⟩
    exact h1.trans hstab
  have hLcomp : IsCompact L := isCompact_univ.image (T.continuous.iterate n)
  have : CompactSpace L := isCompact_iff_compactSpace.mp hLcomp
  have hTmem : ∀ y : L, T y.1 ∈ L := fun y => by
    have h : T y.1 ∈ T '' L := ⟨y.1, y.2, rfl⟩
    rwa [hTL] at h
  let TL : L → L := fun y => ⟨T y.1, hTmem y⟩
  have hTL_cont : Continuous TL :=
    (T.continuous.comp continuous_subtype_val).subtype_mk _
  have hTL_bij : Function.Bijective TL := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
    · intro y
      have hy : y.1 ∈ T '' L := by rw [hTL]; exact y.2
      rcases hy with ⟨x, hx, hTx⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hTx⟩
  let eL : L ≃ₜ L := hTL_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective TL hTL_bij)
  let S : L → L := eL.symm
  have hS_cont : Continuous S := eL.symm.continuous
  have hTS : ∀ y : L, T (S y).1 = y.1 := fun y =>
    congrArg Subtype.val (eL.apply_symm_apply y)
  have hST : ∀ y : L, S ⟨T y.1, hTmem y⟩ = y := fun y =>
    eL.symm_apply_apply y
  let v : C(I01, ℂ) → L → ℂ := fun h y =>
    -∑' k : ℕ, z ^ k * h (S^[k + 1] y).1
  have hv_summ : ∀ (h : C(I01, ℂ)) (y : L),
      Summable (fun k : ℕ => z ^ k * h (S^[k + 1] y).1) := by
    intro h y
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ ^ k * ‖h‖)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_right _) fun k => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _)
      (pow_nonneg (norm_nonneg z) _)
  have hv_cont : ∀ h : C(I01, ℂ), Continuous (v h) := by
    intro h
    refine Continuous.neg ?_
    refine continuous_tsum (u := fun k : ℕ => ‖z‖ ^ k * ‖h‖) ?_
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_right _) ?_
    · intro k
      exact continuous_const.mul (h.continuous.comp (continuous_subtype_val.comp (hS_cont.iterate (k + 1))))
    · intro k y
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _)
        (pow_nonneg (norm_nonneg z) _)
  have hv_norm : ∀ (h : C(I01, ℂ)) (y : L), ‖v h y‖ ≤ (1 - ‖z‖)⁻¹ * ‖h‖ := by
    intro h y
    dsimp only [v]
    rw [norm_neg]
    refine (norm_tsum_le_tsum_norm (hv_summ h y).norm).trans ?_
    have hle : ∑' k : ℕ, ‖z ^ k * h (S^[k + 1] y).1‖ ≤ ∑' k : ℕ, ‖z‖ ^ k * ‖h‖ := by
      refine Summable.tsum_le_tsum ?_ (hv_summ h y).norm
        ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_right _)
      intro k
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _)
        (pow_nonneg (norm_nonneg z) _)
    rw [tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg z) hz1] at hle
    exact hle
  have hv_add : ∀ (h₁ h₂ : C(I01, ℂ)) (y : L), v (h₁ + h₂) y = v h₁ y + v h₂ y := by
    intro h₁ h₂ y
    simp only [v, ContinuousMap.add_apply, mul_add]
    rw [(hv_summ h₁ y).tsum_add (hv_summ h₂ y), neg_add]
  have hv_smul : ∀ (c : ℂ) (h : C(I01, ℂ)) (y : L), v (c • h) y = c * v h y := by
    intro c h y
    simp only [v, ContinuousMap.smul_apply, smul_eq_mul]
    have hrew : (fun k : ℕ => z ^ k * (c * h (S^[k + 1] y).1)) =
        fun k : ℕ => c * (z ^ k * h (S^[k + 1] y).1) := by
      ext k; ring
    rw [hrew, tsum_mul_left, mul_neg]
  have hv_eq : ∀ (h : C(I01, ℂ)) (y : L), z * v h y - v h ⟨T y.1, hTmem y⟩ = h y.1 := by
    intro h y
    dsimp only [v]
    have hshift : ∀ k : ℕ, S^[k + 1] ⟨T y.1, hTmem y⟩ = S^[k] y := by
      intro k
      rw [Function.iterate_succ_apply, hST y]
    simp_rw [hshift]
    have hsumm' : Summable (fun k : ℕ => z ^ k * h (S^[k] y).1) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ ^ k * ‖h‖)
        ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_right _) fun k => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _)
        (pow_nonneg (norm_nonneg z) _)
    rw [hsumm'.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, Function.iterate_zero_apply, pow_succ', mul_assoc]
    rw [tsum_mul_left]
    ring
  have hv_left : ∀ (f : C(I01, ℂ)) (y : L),
      v ((algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T) f) y = f y.1 := by
    intro f y
    let g := (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T) f
    have hterm : ∀ k : ℕ, z ^ k * g (S^[k + 1] y).1 =
        z ^ (k + 1) * f (S^[k + 1] y).1 - z ^ k * f (S^[k] y).1 := by
      intro k
      have h1 : g (S^[k + 1] y).1 = z * f (S^[k + 1] y).1 - f (T (S^[k + 1] y).1) := by
        simp [g, koopmanOp_apply, Algebra.algebraMap_eq_smul_one]
      have h2 : T (S^[k + 1] y).1 = (S^[k] y).1 := by
        rw [Function.iterate_succ_apply', hTS]
      rw [h1, h2, pow_succ']
      ring
    have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, z ^ k * g (S^[k + 1] y).1 =
        z ^ M * f (S^[M] y).1 - f y.1 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, hterm M]
        ring
    have htend : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, z ^ k * g (S^[k + 1] y).1)
        Filter.atTop (nhds (-f y.1)) := by
      simp_rw [hpart]
      have h0 : Filter.Tendsto (fun M : ℕ => z ^ M * f (S^[M] y).1) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_)
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz1).mul_const ‖f‖)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _)
          (pow_nonneg (norm_nonneg z) _)
      simpa using h0.sub_const (f y.1)
    have htsum : ∑' k : ℕ, z ^ k * g (S^[k + 1] y).1 = -f y.1 :=
      tendsto_nhds_unique (hv_summ g y).hasSum.tendsto_sum_nat htend
    dsimp only [v]
    rw [htsum, neg_neg]
  let Tn : I01 → L := fun x => ⟨T^[n] x, ⟨x, trivial, rfl⟩⟩
  have hTn_cont : Continuous Tn := (T.continuous.iterate n).subtype_mk _
  let Rfun : C(I01, ℂ) → C(I01, ℂ) := fun h =>
    ⟨fun x => z⁻¹ ^ n * v h (Tn x) + ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j] x),
      (continuous_const.mul ((hv_cont h).comp hTn_cont)).add
        (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (h.continuous.comp (T.continuous.iterate j)))⟩
  let C : ℝ := ‖z⁻¹‖ ^ n * (1 - ‖z‖)⁻¹ + ∑ j ∈ Finset.range n, ‖z⁻¹‖ ^ (j + 1)
  have hCnonneg : 0 ≤ C := by
    refine add_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (inv_nonneg.mpr (sub_nonneg.mpr hz1.le))) ?_
    exact Finset.sum_nonneg fun j _ => pow_nonneg (norm_nonneg _) _
  let R : C(I01, ℂ) →L[ℂ] C(I01, ℂ) :=
    LinearMap.mkContinuous
      { toFun := Rfun
        map_add' := fun h₁ h₂ => by
          ext x
          simp only [Rfun, ContinuousMap.coe_mk, ContinuousMap.add_apply, hv_add, mul_add,
            Finset.sum_add_distrib]
          ring
        map_smul' := fun c h => by
          ext x
          change z⁻¹ ^ n * v (c • h) (Tn x) +
              ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * (c * h (T^[j] x)) =
            c * (z⁻¹ ^ n * v h (Tn x) +
              ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j] x))
          rw [hv_smul, mul_add, Finset.mul_sum]
          have hsum : ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * (c * h (T^[j] x)) =
              ∑ j ∈ Finset.range n, c * (z⁻¹ ^ (j + 1) * h (T^[j] x)) :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [hsum]
          ring }
      C
      (fun h => by
        refine (ContinuousMap.norm_le _ (mul_nonneg hCnonneg (norm_nonneg h))).2 fun x => ?_
        dsimp only [Rfun, ContinuousMap.coe_mk, C]
        calc ‖z⁻¹ ^ n * v h (Tn x) + ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j] x)‖
            ≤ ‖z⁻¹ ^ n * v h (Tn x)‖ + ‖∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j] x)‖ :=
              norm_add_le _ _
          _ ≤ ‖z⁻¹‖ ^ n * ((1 - ‖z‖)⁻¹ * ‖h‖) +
                ∑ j ∈ Finset.range n, ‖z⁻¹‖ ^ (j + 1) * ‖h‖ := by
              refine add_le_add ?_ ?_
              · rw [norm_mul, norm_pow]
                exact mul_le_mul_of_nonneg_left (hv_norm h (Tn x)) (pow_nonneg (norm_nonneg _) _)
              · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                rw [norm_mul, norm_pow]
                exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _)
                  (pow_nonneg (norm_nonneg _) _)
          _ = (‖z⁻¹‖ ^ n * (1 - ‖z‖)⁻¹ + ∑ j ∈ Finset.range n, ‖z⁻¹‖ ^ (j + 1)) * ‖h‖ := by
              rw [← Finset.sum_mul]
              ring)
  have hmul_right : (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T) * R = 1 := by
    ext h x
    change z * (z⁻¹ ^ n * v h (Tn x) + ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j] x)) -
      (z⁻¹ ^ n * v h (Tn (T x)) + ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j] (T x))) = h x
    have hTnTx : Tn (T x) = ⟨T (Tn x).1, hTmem (Tn x)⟩ :=
      Subtype.ext ((Function.iterate_succ_apply T n x).symm.trans
        (Function.iterate_succ_apply' T n x))
    rw [hTnTx]
    have hsum1 : z * ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j] x) =
        ∑ j ∈ Finset.range n, z⁻¹ ^ j * h (T^[j] x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hzne, one_mul]
    have hsum2 : ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j] (T x)) =
        ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j + 1] x) :=
      Finset.sum_congr rfl fun j _ => by rw [← Function.iterate_succ_apply]
    have hdiff_sum : (∑ j ∈ Finset.range n, z⁻¹ ^ j * h (T^[j] x)) -
        (∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * h (T^[j + 1] x)) =
        h x - z⁻¹ ^ n * h (T^[n] x) := by
      rw [← Finset.sum_sub_distrib]
      simpa using sum_tele_range (fun j => z⁻¹ ^ j * h (T^[j] x)) n
    have hv_term : z * (z⁻¹ ^ n * v h (Tn x)) - z⁻¹ ^ n * v h ⟨T (Tn x).1, hTmem (Tn x)⟩ =
        z⁻¹ ^ n * h (T^[n] x) := by
      calc z * (z⁻¹ ^ n * v h (Tn x)) - z⁻¹ ^ n * v h ⟨T (Tn x).1, hTmem (Tn x)⟩
          = z⁻¹ ^ n * (z * v h (Tn x) - v h ⟨T (Tn x).1, hTmem (Tn x)⟩) := by ring
        _ = z⁻¹ ^ n * h (Tn x).1 := by rw [hv_eq h (Tn x)]
        _ = z⁻¹ ^ n * h (T^[n] x) := rfl
    rw [mul_add, hsum1, hsum2]
    linear_combination hv_term + hdiff_sum
  have hmul_left : R * (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T) = 1 := by
    ext f x
    let g := (algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T) f
    change z⁻¹ ^ n * v g (Tn x) + ∑ j ∈ Finset.range n, z⁻¹ ^ (j + 1) * g (T^[j] x) = f x
    rw [hv_left f (Tn x)]
    have hg_eval : ∀ j : ℕ, z⁻¹ ^ (j + 1) * g (T^[j] x) =
        z⁻¹ ^ j * f (T^[j] x) - z⁻¹ ^ (j + 1) * f (T^[j + 1] x) := by
      intro j
      have h1 : g (T^[j] x) = z * f (T^[j] x) - f (T^[j + 1] x) := by
        simp [g, koopmanOp_apply, Algebra.algebraMap_eq_smul_one, ← Function.iterate_succ_apply']
      rw [h1, mul_sub]
      congr 1
      rw [pow_succ', mul_comm (z⁻¹) _, mul_assoc, ← mul_assoc z⁻¹ z, inv_mul_cancel₀ hzne, one_mul]
    simp_rw [hg_eval]
    have htele : ∑ j ∈ Finset.range n, (z⁻¹ ^ j * f (T^[j] x) - z⁻¹ ^ (j + 1) * f (T^[j + 1] x)) =
        f x - z⁻¹ ^ n * f (T^[n] x) := by
      simpa using sum_tele_range (fun j => z⁻¹ ^ j * f (T^[j] x)) n
    rw [htele]
    change z⁻¹ ^ n * f (T^[n] x) + (f x - z⁻¹ ^ n * f (T^[n] x)) = f x
    ring
  rw [spectrum.mem_iff, not_not]
  exact ⟨⟨algebraMap ℂ (C(I01, ℂ) →L[ℂ] C(I01, ℂ)) z - koopmanOp T, R, hmul_right, hmul_left⟩, rfl⟩

private lemma setDist_eq_zero_of_real_interval (T : C(I01, I01))
    (hspec : ∀ r : ℝ, 0 < r → r < 1 → (r : ℂ) ∈ spectrum ℂ (koopmanOp T)) :
    setDist (peripheralSpectrum (koopmanOp T))
      (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let r : ℝ := max (1 / 2) (1 - ε / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have h1mem : (1 : ℂ) ∈ peripheralSpectrum (koopmanOp T) :=
    (mem_peripheralSpectrum_koopmanOp T 1).2 ⟨one_mem_spectrum_koopmanOp T, norm_one⟩
  have hrmem : (r : ℂ) ∈ spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T) := by
    refine ⟨hspec r hr0 hr1, fun h => ?_⟩
    have hnorm := ((mem_peripheralSpectrum_koopmanOp T (r : ℂ)).1 h).2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hnorm
    linarith
  have hbd : BddBelow (Set.image2 dist (peripheralSpectrum (koopmanOp T))
      (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T))) :=
    ⟨0, by rintro _ ⟨a, -, b, -, rfl⟩; exact dist_nonneg⟩
  have hle : setDist (peripheralSpectrum (koopmanOp T))
      (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) ≤ dist (1 : ℂ) (r : ℂ) :=
    csInf_le hbd ⟨1, h1mem, (r : ℂ), hrmem, rfl⟩
  have hdist : dist (1 : ℂ) (r : ℂ) ≤ ε := by
    rw [Complex.dist_eq, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1)]
    have : 1 - ε / 2 ≤ r := le_max_right _ _
    linarith
  exact hle.trans hdist

end OMA.S_mo_348805_Proof

open OMA.S_mo_348805 OMA.S_mo_348805_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_348805.main := by
  rintro ⟨T, -, -, hpos, hlt⟩
  by_cases hstab : ∃ n : ℕ, (T^[n + 1] '' Set.univ) = (T^[n] '' Set.univ)
  · rcases hstab with ⟨n, hn⟩
    by_cases hinj : Set.InjOn T (T^[n] '' Set.univ)
    · have hno : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → z ∉ spectrum ℂ (koopmanOp T) :=
        fun z hz0 hz1 => case_stabilize_inj T n hn hinj hz0 hz1
      let A := peripheralSpectrum (koopmanOp T)
      let B := spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)
      by_cases hB : B.Nonempty
      · have h1A : (1 : ℂ) ∈ A :=
          (mem_peripheralSpectrum_koopmanOp T 1).2 ⟨one_mem_spectrum_koopmanOp T, norm_one⟩
        have hne : (Set.image2 dist A B).Nonempty := by
          rcases hB with ⟨b, hb⟩
          exact ⟨dist 1 b, 1, h1A, b, hb, rfl⟩
        have hge : 1 ≤ setDist A B := by
          refine le_csInf hne ?_
          rintro _ ⟨a, ha, b, hb, rfl⟩
          have ha1 : ‖a‖ = 1 := ((mem_peripheralSpectrum_koopmanOp T a).1 ha).2
          have hb_spec : b ∈ spectrum ℂ (koopmanOp T) := hb.1
          have hb_le : ‖b‖ ≤ 1 := norm_le_one_of_mem_spectrum_koopmanOp T hb_spec
          have hb_ne1 : ‖b‖ ≠ 1 := fun h =>
            hb.2 ((mem_peripheralSpectrum_koopmanOp T b).2 ⟨hb_spec, h⟩)
          have hb_lt1 : ‖b‖ < 1 := lt_of_le_of_ne hb_le hb_ne1
          have hb_eq0 : b = 0 := by
            by_contra hne0
            exact hno b (norm_pos_iff.mpr hne0) hb_lt1 hb_spec
          rw [hb_eq0, dist_zero_right, ha1]
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hB
        have : setDist A B = 0 := by simp [setDist, hB]
        linarith
    · have hTL : T '' (T^[n] '' Set.univ) = T^[n] '' Set.univ := by
        have h1 : T '' (T^[n] '' Set.univ) = T^[n + 1] '' Set.univ := by
          ext y
          simp only [Set.mem_image, Set.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
            exact ⟨x, Function.iterate_succ_apply' T n x⟩
          · rintro ⟨x, rfl⟩
            exact ⟨T^[n] x, ⟨x, rfl⟩, (Function.iterate_succ_apply' T n x).symm⟩
        exact h1.trans hn
      have hex : ∃ a₀ ∈ T^[n] '' Set.univ, ∃ b₀ ∈ T^[n] '' Set.univ, a₀ ≠ b₀ ∧ T a₀ = T b₀ := by
        unfold Set.InjOn at hinj
        push Not at hinj
        rcases hinj with ⟨a₀, ha₀, b₀, hb₀, hTeq, hne⟩
        exact ⟨a₀, ha₀, b₀, hb₀, hne, hTeq⟩
      rcases hex with ⟨a₀, ha₀, b₀, hb₀, hne, hTeq⟩
      have hle := setDist_eq_zero_of_real_interval T fun r hr0 hr1 =>
        case_stabilize_noninj T hTL ha₀ hb₀ hne hTeq hr0 hr1
      linarith
  · push Not at hstab
    have hle := setDist_eq_zero_of_real_interval T fun r hr0 hr1 =>
      case_descending T hstab hr0 hr1
    linarith
