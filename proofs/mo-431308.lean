import OMAStatements.S_mo_431308
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace W212

noncomputable def kk (n : ℕ) (t : ℝ) : ℂ :=
  Set.indicator (Iio (1 / ((n : ℝ) + 2))) (fun _ => (((n : ℝ) + 2 : ℝ) : ℂ)) t

lemma inter_eq (n : ℕ) : Ico (0 : ℝ) 1 ∩ Iio (1 / ((n : ℝ) + 2)) = Ico 0 (1 / ((n : ℝ) + 2)) := by
  have h : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  ext t; simp only [mem_inter_iff, mem_Ico, mem_Iio]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩

lemma kk_int (n : ℕ) : IntegrableOn (kk n) (Ico (0 : ℝ) 1) := by
  unfold kk
  refine IntegrableOn.indicator ?_ measurableSet_Iio
  exact integrableOn_const (by simp) 

lemma kk_integral (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, kk n t) = 1 := by
  unfold kk
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, inter_eq, setIntegral_const]
  have hp : (0:ℝ) < (n:ℝ) + 2 := by positivity
  rw [Measure.real]
  simp only [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (le_of_lt (by positivity : (0:ℝ) < 1 / ((n:ℝ)+2)))]
  rw [Complex.real_smul]
  push_cast
  field_simp
  exact div_self (by exact_mod_cast hp.ne')

lemma kk_norm_integral (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, ‖kk n t‖) = 1 := by
  unfold kk
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, inter_eq, setIntegral_const]
  have hp : (0:ℝ) < (n:ℝ) + 2 := by positivity
  rw [Measure.real]
  simp only [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (le_of_lt (by positivity : (0:ℝ) < 1 / ((n:ℝ)+2)))]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, smul_eq_mul]
  field_simp

lemma kk_tail (n : ℕ) (δ : ℝ) (h : 1 / ((n : ℝ) + 2) ≤ δ) :
    OMA.S_mo_431308.tail kk n δ = 0 := by
  unfold OMA.S_mo_431308.tail
  apply setIntegral_eq_zero_of_forall_eq_zero
  rintro t ⟨⟨h0, _⟩, h1, _⟩
  rw [abs_of_nonneg h0] at h1
  unfold kk
  rw [Set.indicator_of_notMem (by simp only [mem_Iio, not_lt]; linarith), norm_zero]

end W212

theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨W212.kk, 1/2, ⟨W212.kk_int, W212.kk_integral, ⟨1, fun n => (W212.kk_norm_integral n).le⟩, ?_⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ) + 2) ≤ δ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      filter_upwards [eventually_ge_atTop N] with n hn
      have : (1/δ) < (n:ℝ) + 2 := by
        have : (N:ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ.1] at this
      linarith
    filter_upwards [hev] with n hn
    exact (W212.kk_tail n δ hn).symm
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ, eventually_ge_atTop 1] with n ⟨h1, _⟩ hn
    refine (W212.kk_tail n (δ n) ?_).symm
    refine le_trans ?_ h1.le
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hs : (n:ℝ) ^ (1/2:ℝ) ≤ (n:ℝ) := by
      calc (n:ℝ) ^ (1/2:ℝ) ≤ (n:ℝ) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
        _ = n := Real.rpow_one _
    have hpos : (0:ℝ) < (n:ℝ) ^ (1/2:ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [div_le_div_iff₀ (by positivity) hpos]
    linarith
