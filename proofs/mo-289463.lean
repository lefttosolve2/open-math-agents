import OMAStatements.S_mo_289463
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.D289463

noncomputable def P : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance instProbP : IsProbabilityMeasure P := ⟨by simp [P]⟩

def A (n : ℕ) : Set ℝ := Set.Icc 0 (1 / ((n : ℝ) + 1))

noncomputable def f (n : ℕ) : ℝ → ℝ := (A n).indicator 1

lemma f_meas (n : ℕ) : AEStronglyMeasurable (f n) P :=
  (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable

noncomputable def X (n : ℕ) : ℝ →ₘ[P] ℝ := AEEqFun.mk (f n) (f_meas n)

lemma P_A_le (n : ℕ) : P (A n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  calc P (A n) ≤ volume (A n) := Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by simp [A, Real.volume_Icc]

lemma P_A_pos (n : ℕ) : 0 < P (A n) := by
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 : A n ∩ Set.Icc 0 1 = A n := by
    apply Set.inter_eq_left.mpr
    exact Set.Icc_subset_Icc le_rfl h1
  rw [P, Measure.restrict_apply (show MeasurableSet (A n) from measurableSet_Icc), h2, A,
    Real.volume_Icc, sub_zero]
  exact ENNReal.ofReal_pos.mpr (by positivity)

lemma hae (n : ℕ) : ∀ᵐ ω ∂P, (X n : ℝ → ℝ) ω = f n ω ∧ ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) ω = 0 := by
  filter_upwards [AEEqFun.coeFn_mk (f n) (f_meas n),
    (AEEqFun.coeFn_zero : ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) =ᵐ[P] 0)] with ω h1 h2
  exact ⟨h1, h2⟩

lemma X_ne (n : ℕ) : X n ≠ 0 := by
  intro h
  have h0 : P (A n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae n] with ω ⟨h1, h2⟩ hω
    rw [h] at h1
    rw [h2] at h1
    simp [f, hω] at h1
  exact absurd h0 (P_A_pos n).ne'

lemma key1 (n : ℕ) (S : Set ℝ)
    (hS : ∀ ω ∈ S, (X n : ℝ → ℝ) ω ≠ ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) ω) :
    P S ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  refine le_trans (measure_mono_ae ?_) (P_A_le n)
  filter_upwards [hae n] with ω ⟨h1, h2⟩ hω
  by_contra hA
  have hA' : ω ∉ A n := hA
  have hω' : ω ∈ S := hω
  apply hS ω hω'
  rw [h1, h2]
  simp [f, hA']

lemma key2 (n : ℕ) (K r : ℝ) (hr : 0 < r) (hK : r⁻¹ ≤ K) :
    P {ω | K < r⁻¹ * |(X n : ℝ → ℝ) ω - ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) ω|} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae n] with ω ⟨h1, h2⟩
  simp only [not_lt]
  rw [h1, h2, sub_zero]
  have hf : |f n ω| ≤ 1 := by
    unfold f
    by_cases hω : ω ∈ A n <;> simp [hω]
  have hr' : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  calc r⁻¹ * |f n ω| ≤ r⁻¹ * 1 := mul_le_mul_of_nonneg_left hf hr'
    _ = r⁻¹ := mul_one _
    _ ≤ K := hK

lemma hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [ENNReal.ofReal_zero] at h

lemma hTIM : TendstoInMeasure P (fun n => (X n : ℝ → ℝ)) atTop
    ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun n => key1 n _ ?_)
  intro ω hω heq
  have hω' : ε ≤ edist ((X n : ℝ → ℝ) ω) (((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) ω) := hω
  rw [heq, edist_self] at hω'
  exact absurd hω' (not_le.mpr hε)

end OMA.D289463

open OMA.D289463
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by
  intro h
  obtain ⟨d, h1, h2⟩ := h ℝ inferInstance P inferInstance
  have hDpos : ∀ n, 0 < d.dist (X n) 0 := fun n => (@dist_pos _ d _ _).mpr (X_ne n)
  have hDlim : Tendsto (fun n => d.dist (X n) 0) atTop (𝓝 0) := (h1 X 0).mpr hTIM
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ n, r n = d.dist (X n) 0 * (1 / ((n : ℝ) + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hrpos : ∀ n, 0 < r n := fun n => by
    rw [hr]
    exact mul_pos (hDpos n) (by positivity)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have h3 := hDlim.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h3
    exact h3.congr (fun n => (hr n).symm)
  have hiff := h2 X 0 r hTIM hrpos hrlim
  have hdef2 : OMA.S_mo_289463.RateDef2 P (fun n => (X n : ℝ → ℝ))
      ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) r := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hSnn : 0 ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
      Finset.sum_nonneg (fun i _ => (inv_pos.mpr (hrpos i)).le)
    refine ⟨∑ i ∈ Finset.range N, (r i)⁻¹ + 1, by linarith, fun n => ?_⟩
    by_cases hn : n < N
    · have hle : (r n)⁻¹ ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
        Finset.single_le_sum (f := fun i => (r i)⁻¹)
          (fun i _ => (inv_pos.mpr (hrpos i)).le) (Finset.mem_range.mpr hn)
      have hz := key2 n (∑ i ∈ Finset.range N, (r i)⁻¹ + 1) (r n) (hrpos n) (by linarith)
      rw [hz]
      exact ENNReal.ofReal_pos.mpr hε
    · have hn' : N ≤ n := not_lt.mp hn
      refine lt_of_le_of_lt (key1 n _ ?_) ?_
      · intro ω hω heq
        have hω' : ∑ i ∈ Finset.range N, (r i)⁻¹ + 1 <
            (r n)⁻¹ * |(X n : ℝ → ℝ) ω - ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) ω| := hω
        rw [heq, sub_self, abs_zero, mul_zero] at hω'
        linarith
      · rw [ENNReal.ofReal_lt_ofReal_iff hε]
        have hnN : (N : ℝ) ≤ n := Nat.cast_le.mpr hn'
        have h4 : 1 / ε < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ hε] at h4
        rw [div_lt_iff₀ (by positivity)]
        linarith
  obtain ⟨C, hC⟩ := hiff.mpr hdef2
  obtain ⟨M, hM⟩ := eventually_atTop.mp hC
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have h5 := hM (max M m) (le_max_left _ _)
  have h6 : (r (max M m))⁻¹ * d.dist (X (max M m)) 0 = ((max M m : ℕ) : ℝ) + 1 := by
    rw [hr]
    have := (hDpos (max M m)).ne'
    field_simp
  rw [h6] at h5
  have h7 : (m : ℝ) ≤ ((max M m : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  linarith
