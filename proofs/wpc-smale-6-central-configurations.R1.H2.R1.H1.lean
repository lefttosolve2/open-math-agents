import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1
import Mathlib

/-! Central configurations are invariant under complex affine maps `q ↦ c q + d` (`c ≠ 0`) and under
rescaling the masses: the mutual-force sum scales by `c / (M ‖c‖^3)` and the centre of mass moves
affinely, so the real multiplier becomes `l / (M ‖c‖^3)`. For `n ≥ 3` write `n = k + 3`, normalize
the masses to total `1` and the configuration by `p = (q - q 0) / (q 1 - q 0)`, so `p 0 = 0`, `p 1 = 1`;
the finite set `T` from the hypothesis then contains `p`, and `q = (q 1 - q 0) p + q 0`. -/

namespace Smale6H1

open OMA.S_wpc_smale_6_central_configurations Finset

theorem com_eq {n : ℕ} (m : Fin n → ℝ) (hM : 0 < ∑ i, m i) (q : Fin n → ℂ) (c d : ℂ) :
    centreOfMass (fun i => m i / ∑ j, m j) (fun i => c * q i + d) =
      c * centreOfMass m q + d := by
  have hs : ∑ i, m i / ∑ j, m j = 1 := by rw [← Finset.sum_div, div_self hM.ne']
  have hM' : ((∑ i, m i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold centreOfMass
  rw [hs]
  simp only [inv_one, one_smul, Complex.real_smul]
  have e1 : ∑ k, ((m k / ∑ j, m j : ℝ) : ℂ) * (c * q k + d) =
      (c / ((∑ j, m j : ℝ) : ℂ)) * ∑ k, (m k : ℂ) * q k +
        (d / ((∑ j, m j : ℝ) : ℂ)) * ∑ k, (m k : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast
    ring
  rw [e1]
  have e2 : ∑ k, (m k : ℂ) = ((∑ j, m j : ℝ) : ℂ) := by push_cast; rfl
  rw [e2]
  push_cast at hM' ⊢
  field_simp

theorem cc_transfer {n : ℕ} (m : Fin n → ℝ) (hM : 0 < ∑ i, m i) (q : Fin n → ℂ) (c d : ℂ)
    (hc : c ≠ 0) (h : IsCentralConfiguration m q) :
    IsCentralConfiguration (fun i => m i / ∑ j, m j) (fun i => c * q i + d) := by
  obtain ⟨hinj, l, hl⟩ := h
  refine ⟨fun i j e => hinj (mul_left_cancel₀ hc (add_right_cancel e)), ?_⟩
  set M := ∑ j, m j with hMdef
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  refine ⟨l / (M * ‖c‖ ^ 3), fun i => ?_⟩
  rw [com_eq m hM q c d]
  have hterm : ∀ j ∈ univ.erase i,
      ((m j / M) / ‖c * q j + d - (c * q i + d)‖ ^ 3) • (c * q j + d - (c * q i + d)) =
        (c / ((M : ℂ) * (‖c‖ : ℂ) ^ 3)) * ((m j / ‖q j - q i‖ ^ 3) • (q j - q i)) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hq : ‖q j - q i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun e => hji (hinj e)))
    have e3 : c * q j + d - (c * q i + d) = c * (q j - q i) := by ring
    rw [e3, norm_mul, Complex.real_smul, Complex.real_smul]
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hl i]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp
  ring

end Smale6H1

open Smale6H1 OMA.S_wpc_smale_6_central_configurations in
theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H1 := by
  intro h n m hm hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hM : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  obtain ⟨T, hT⟩ := h k (fun i => m i / ∑ j, m j) (fun i => div_pos (hm i) hM)
    (by rw [← Finset.sum_div, div_self hM.ne'])
  refine ⟨T, fun q hq => ?_⟩
  have h01 : q 1 - q 0 ≠ 0 := by
    intro e
    have := hq.1 (sub_eq_zero.mp e)
    simp [Fin.ext_iff] at this
  have hp := cc_transfer m hM q (q 1 - q 0)⁻¹ (-((q 1 - q 0)⁻¹ * q 0)) (inv_ne_zero h01) hq
  have hpT := hT _ hp (by simp) (by
    show (q 1 - q 0)⁻¹ * q 1 + -((q 1 - q 0)⁻¹ * q 0) = 1
    rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ h01])
  refine ⟨_, hpT, q 1 - q 0, q 0, h01, fun i => ?_⟩
  field_simp
  ring
