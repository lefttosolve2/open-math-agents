import OMAStatements.S_arxiv_2404_07210
import Mathlib

namespace OMA.PTail

open Finset

theorem layerBound_nonneg (a b : ℝ) (d j : ℕ) :
    0 ≤ OMA.S_arxiv_2404_07210.layerBound a b d j := by
  unfold OMA.S_arxiv_2404_07210.layerBound
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem final_step (v : ℕ) (β T m : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hT : 0 ≤ T) (hm : 0 ≤ m)
    (hmv : ((v : ℝ) + 1) * m ^ β ≤ T ^ β) :
    m ^ (1 - β) * T ^ β ≤ ((v : ℝ) + 1) ^ (1 - 1 / β) * T := by
  have hv : (0 : ℝ) < (v : ℝ) + 1 := by positivity
  have hs0 : 0 ≤ ((v : ℝ) + 1) ^ (-1 / β) * T := mul_nonneg (Real.rpow_nonneg hv.le _) hT
  have hsβ : (((v : ℝ) + 1) ^ (-1 / β) * T) ^ β = ((v : ℝ) + 1)⁻¹ * T ^ β := by
    rw [Real.mul_rpow (Real.rpow_nonneg hv.le _) hT, ← Real.rpow_mul hv.le]
    congr 1
    rw [show -1 / β * β = -1 by field_simp, Real.rpow_neg_one]
  have hmβ : m ^ β ≤ (((v : ℝ) + 1) ^ (-1 / β) * T) ^ β := by
    rw [hsβ, inv_mul_eq_div, le_div_iff₀ hv]
    linarith [hmv]
  have hms : m ≤ ((v : ℝ) + 1) ^ (-1 / β) * T := (Real.rpow_le_rpow_iff hm hs0 hβ).1 hmβ
  have h1 : m ^ (1 - β) ≤ (((v : ℝ) + 1) ^ (-1 / β) * T) ^ (1 - β) :=
    Real.rpow_le_rpow hm hms (by linarith)
  calc m ^ (1 - β) * T ^ β ≤ (((v : ℝ) + 1) ^ (-1 / β) * T) ^ (1 - β) * T ^ β :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT _)
    _ = ((v : ℝ) + 1) ^ (1 - 1 / β) * T := by
        rw [Real.mul_rpow (Real.rpow_nonneg hv.le _) hT, ← Real.rpow_mul hv.le, mul_assoc,
          ← Real.rpow_add' hT (by simp : (1 - β) + β ≠ 0)]
        congr 1
        · congr 1
          field_simp
          ring
        · simp

end OMA.PTail

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07210.main := by
  intro ι _ layer kept c v j d a b β hd ha hβ hβ1 hsub hcard hle hsum
  have hT : 0 ≤ OMA.S_arxiv_2404_07210.layerBound a b d j := OMA.PTail.layerBound_nonneg a b d j
  have hv : (0 : ℝ) < (v : ℝ) + 1 := by positivity
  rcases (layer \ kept).eq_empty_or_nonempty with hD | hD
  · rw [hD, Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg hv.le _) hT
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (layer \ kept) (fun i => ‖c i‖) hD
    have hi₀' := Finset.mem_sdiff.1 hi₀
    have hssub : kept ⊂ layer :=
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hi₀'.2 (h ▸ hi₀'.1)⟩
    have hlt := Finset.card_lt_card hssub
    have hkv : kept.card = v := by omega
    have hm : 0 ≤ ‖c i₀‖ := norm_nonneg _
    have hins : insert i₀ kept ⊆ layer := Finset.insert_subset hi₀'.1 hsub
    have h1 : ∑ i ∈ insert i₀ kept, ‖c i‖ ^ β ≤ ∑ i ∈ layer, ‖c i‖ ^ β :=
      Finset.sum_le_sum_of_subset_of_nonneg hins
        (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    rw [Finset.sum_insert hi₀'.2] at h1
    have h2 : ∑ k ∈ kept, ‖c i₀‖ ^ β ≤ ∑ k ∈ kept, ‖c k‖ ^ β :=
      Finset.sum_le_sum (fun k hk => Real.rpow_le_rpow hm (hle i₀ hi₀ k hk) hβ.le)
    rw [Finset.sum_const, hkv, nsmul_eq_mul] at h2
    have hmv : ((v : ℝ) + 1) * ‖c i₀‖ ^ β ≤ OMA.S_arxiv_2404_07210.layerBound a b d j ^ β := by
      rw [add_mul, one_mul]
      linarith
    have h3 : ∑ i ∈ layer \ kept, ‖c i‖ ≤
        ∑ i ∈ layer \ kept, ‖c i₀‖ ^ (1 - β) * ‖c i‖ ^ β := by
      apply Finset.sum_le_sum
      intro i hi
      have hx : 0 ≤ ‖c i‖ := norm_nonneg _
      calc ‖c i‖ = ‖c i‖ ^ ((1 - β) + β) := by
            rw [show (1 - β) + β = 1 by ring, Real.rpow_one]
        _ = ‖c i‖ ^ (1 - β) * ‖c i‖ ^ β := Real.rpow_add' hx (by simp)
        _ ≤ ‖c i₀‖ ^ (1 - β) * ‖c i‖ ^ β :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hx (hmax i hi) (by linarith)) (Real.rpow_nonneg hx _)
    rw [← Finset.mul_sum] at h3
    have h4 : ∑ i ∈ layer \ kept, ‖c i‖ ^ β ≤ ∑ i ∈ layer, ‖c i‖ ^ β :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    have h5 : ‖c i₀‖ ^ (1 - β) * ∑ i ∈ layer \ kept, ‖c i‖ ^ β ≤
        ‖c i₀‖ ^ (1 - β) * OMA.S_arxiv_2404_07210.layerBound a b d j ^ β :=
      mul_le_mul_of_nonneg_left (h4.trans hsum) (Real.rpow_nonneg hm _)
    exact h3.trans (h5.trans (OMA.PTail.final_step v β _ _ hβ hβ1 hT hm hmv))
