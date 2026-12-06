import OMAStatements.S_mo_255393
import Mathlib

/-!
# Proof of `OMA.S_mo_255393.main`

For any real `Y, L` and `t > 0`, the oscillatory exponential factor has unit norm, so
`‖integrand Y L t‖ = t ^ (-2 : ℝ)`. If `integrand Y L` were integrable on `Ioo 0 1`, then
`t ↦ t ^ (-2 : ℝ)` would be integrable on `Ioo 0 1` with finite integral `I`. Choosing `N ≥ 2`
with `I < N`, comparing on `Ioo 0 (1 / N) ⊆ Ioo 0 1` where `t ^ (-2 : ℝ) ≥ N ^ 2` gives
`N = (1 / N) * N ^ 2 ≤ ∫ t in Ioo 0 (1 / N), t ^ (-2 : ℝ) ≤ I`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hnorm : ∀ t : ℝ, 0 < t → ‖OMA.S_mo_255393.integrand Y L t‖ = t ^ (-2 : ℝ) := by
    intro t ht
    rw [OMA.S_mo_255393.integrand, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, one_div, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← Real.rpow_natCast t 2,
      ← Real.rpow_neg ht.le]
    norm_num
  refine ⟨hnorm, ?_⟩
  intro hint
  have hint_norm :
      MeasureTheory.IntegrableOn (fun t : ℝ => ‖OMA.S_mo_255393.integrand Y L t‖)
        (Set.Ioo (0 : ℝ) 1) :=
    hint.norm
  have hint_rpow :
      MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    hint_norm.congr_fun (fun t ht => hnorm t ht.1) measurableSet_Ioo
  obtain ⟨M, hM⟩ := exists_nat_gt (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-2 : ℝ))
  let N : ℕ := max M 2
  have hN2 : 2 ≤ N := le_max_right M 2
  have hNpos : (0 : ℝ) < N := by positivity
  have hN1 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (by omega : 1 ≤ N)
  let s : Set ℝ := Set.Ioo (0 : ℝ) (1 / (N : ℝ))
  have hs_sub : s ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right hN1
  have hvol : MeasureTheory.volume s = ENNReal.ofReal (1 / (N : ℝ)) := by
    simp [s, Real.volume_Ioo]
  have hs_fin : MeasureTheory.volume s ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ => (N : ℝ) ^ 2) s :=
    MeasureTheory.integrableOn_const hs_fin
  have hmono_on :
      ∫ t in s, (N : ℝ) ^ 2 ≤ ∫ t in s, t ^ (-2 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on hconst_int (hint_rpow.mono_set hs_sub)
      measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have htN : t < 1 / (N : ℝ) := ht.2
    have hinv : (N : ℝ) ≤ t⁻¹ := by
      rw [le_inv_comm₀ hNpos ht0, ← one_div]
      exact htN.le
    calc
      (N : ℝ) ^ 2 ≤ (t⁻¹) ^ 2 := by
        exact pow_le_pow_left₀ hNpos.le hinv 2
      _ = t ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast t⁻¹ 2, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
        norm_num
  have hmono_set :
      ∫ t in s, t ^ (-2 : ℝ) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-2 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_set hint_rpow ?_ (Filter.Eventually.of_forall hs_sub)
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo
      fun t ht => Real.rpow_nonneg ht.1.le (-2)
  have hconst_val : ∫ _ in s, (N : ℝ) ^ 2 = (N : ℝ) := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, hvol,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp
  have hNM : (M : ℝ) ≤ N := by exact_mod_cast le_max_left M 2
  linarith
