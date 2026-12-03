import OMAStatements.S_mo_164141
import Mathlib

namespace Aux164141

open MeasureTheory Set Filter OMA.S_mo_164141

noncomputable def S (n : ℕ) : Set ℝ := Ioc 0 (1 / ((n : ℝ) + 1))

noncomputable def V (n : ℕ) : ℝ → ℝ := (S n).indicator (fun _ => (n : ℝ) + 1)

lemma S_meas (n : ℕ) : MeasurableSet (S n) := measurableSet_Ioc

lemma inv_le_pi (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ Real.pi := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  linarith [Real.pi_gt_three]

lemma S_sub (n : ℕ) : S n ⊆ domain := Ioc_subset_Ioc_right (inv_le_pi n)

lemma int_ind (n : ℕ) (c : ℝ) :
    ∫ x in domain, (S n).indicator (fun _ => c) x = c / ((n : ℝ) + 1) := by
  rw [setIntegral_indicator (S_meas n), inter_eq_right.mpr (S_sub n), setIntegral_const]
  unfold S
  rw [Real.volume_real_Ioc_of_le (by positivity)]
  simp only [sub_zero, smul_eq_mul]
  ring

lemma V_nonneg (n : ℕ) (x : ℝ) : 0 ≤ V n x :=
  indicator_nonneg (fun _ _ => by positivity) x

lemma V_sq (n : ℕ) (x : ℝ) :
    (V n x) ^ 2 = (S n).indicator (fun _ => ((n : ℝ) + 1) ^ 2) x := by
  unfold V
  by_cases hx : x ∈ S n <;> simp [hx]

lemma int_V (n : ℕ) : ∫ x in domain, V n x = 1 := by
  unfold V
  rw [int_ind]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact div_self (by positivity)

lemma int_Vsq (n : ℕ) : ∫ x in domain, (V n x) ^ 2 = (n : ℝ) + 1 := by
  simp_rw [V_sq]
  rw [int_ind]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  field_simp

lemma dom_ne_top : volume domain ≠ ⊤ := by
  unfold domain
  exact measure_Ioc_lt_top.ne

lemma V_int (n : ℕ) : IntegrableOn (V n) domain := by
  unfold V
  exact (integrableOn_const dom_ne_top).indicator (S_meas n)

lemma V_memLp (n : ℕ) : MemLp (V n) 2 (volume.restrict domain) := by
  unfold V
  refine memLp_indicator_const 2 (S_meas n) _ (Or.inr ?_)
  have h : volume (S n) < ⊤ := by
    unfold S
    exact measure_Ioc_lt_top
  exact ((Measure.restrict_apply_le _ _).trans_lt h).ne

lemma prim_bd (n : ℕ) (x : ℝ) (hx : x ∈ domain) :
    0 ≤ primitive 0 (V n) x ∧ primitive 0 (V n) x ≤ 1 := by
  unfold primitive
  rw [zero_add]
  constructor
  · exact integral_nonneg (fun t => V_nonneg n t)
  · calc ∫ t in Ioc 0 x, V n t ≤ ∫ t in domain, V n t :=
          setIntegral_mono_set (V_int n) (ae_of_all _ (V_nonneg n))
            (LE.le.eventuallyLE (Ioc_subset_Ioc_right hx.2))
      _ = 1 := int_V n

lemma norm_tendsto : Tendsto (fun n => sobolevNorm ((fun _ : ℕ => (0 : ℝ)) n) (V n)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) h1
  unfold sobolevNorm
  apply Real.sqrt_le_sqrt
  rw [int_Vsq]
  have h2 : 0 ≤ ∫ x in domain, (primitive 0 (V n) x) ^ 2 :=
    integral_nonneg (fun x => sq_nonneg _)
  linarith

lemma F1_le (n : ℕ) :
    (∫ x in domain, (primitive 0 (V n) x) ^ 2) / 2 ≤ (∫ _x in domain, (1 : ℝ)) / 2 := by
  have : ∫ x in domain, (primitive 0 (V n) x) ^ 2 ≤ ∫ _x in domain, (1 : ℝ) := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ (fun x => sq_nonneg _)
    · exact integrableOn_const dom_ne_top
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun x hx => ?_))
      have h := prim_bd n x hx
      show (primitive 0 (V n) x) ^ 2 ≤ 1
      nlinarith [h.1, h.2]
  linarith

lemma F2_le (n : ℕ) :
    ∫ x in domain, Real.sqrt ((V n x) ^ 2 + (primitive 0 (V n) x) ^ 2)
      ≤ 1 + ∫ _x in domain, (1 : ℝ) := by
  have h1 : ∫ x in domain, Real.sqrt ((V n x) ^ 2 + (primitive 0 (V n) x) ^ 2)
      ≤ ∫ x in domain, (V n x + 1) := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ (fun x => Real.sqrt_nonneg _)
    · exact (V_int n).add (integrableOn_const dom_ne_top)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun x hx => ?_))
      have h := prim_bd n x hx
      have hv := V_nonneg n x
      show Real.sqrt ((V n x) ^ 2 + (primitive 0 (V n) x) ^ 2) ≤ V n x + 1
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith [h.1, h.2]
  have h2 : ∫ x in domain, (V n x + 1) = 1 + ∫ _x in domain, (1 : ℝ) := by
    rw [integral_add (V_int n) (integrableOn_const dom_ne_top), int_V]
  linarith

end Aux164141

open Aux164141 OMA.S_mo_164141 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_164141.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have ht := h (fun _ => 0) V V_memLp norm_tendsto
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht ((∫ _x in domain, (1 : ℝ)) / 2 + 1)).exists
    have := F1_le n
    simp only at hn
    linarith
  · intro h
    have ht := h (fun _ => 0) V V_memLp norm_tendsto
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht (1 + (∫ _x in domain, (1 : ℝ)) + 1)).exists
    have := F2_le n
    simp only at hn
    linarith
