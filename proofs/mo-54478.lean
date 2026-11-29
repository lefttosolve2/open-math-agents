import OMAStatements.S_mo_54478
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_54478.main := by
  intro r hr O
  have hopen : ∀ n : ℕ+, IsOpen (O n) := fun n => isOpen_iUnion (fun k => isOpen_Ioo)
  have hvol : ∀ n : ℕ+, volume (O n) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ)) := by
    intro n
    have hterm : ∀ m : ℕ, 2 * (1 / 2 : ℝ) ^ ((m + 1) + (n : ℕ))
        = (2 * (1 / 2 : ℝ) ^ (n : ℕ)) / 2 / 2 ^ m := by
      intro m
      rw [pow_add, pow_succ]
      simp only [one_div, inv_pow]
      field_simp
    calc volume (O n)
        ≤ ∑' k : ℕ+, volume (Set.Ioo ((r k : ℝ) - (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))
            ((r k : ℝ) + (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))) := measure_iUnion_le _
      _ = ∑' k : ℕ+, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ))) := by
          congr 1
          ext k
          rw [Real.volume_Ioo]
          congr 1
          ring
      _ = ∑' m : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ ((m + 1) + (n : ℕ))) := by
          rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
          rfl
      _ = ENNReal.ofReal (∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ ((m + 1) + (n : ℕ))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)]
          simp only [hterm]
          exact summable_geometric_two' _
      _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ)) := by
          simp only [hterm]
          rw [tsum_geometric_two']
  have hmem : ∀ x : ℚ, (x : ℝ) ∈ ⋂ n : ℕ+, O n := by
    intro x
    obtain ⟨k, hk⟩ := hr x
    simp only [Set.mem_iInter]
    intro n
    simp only [O, Set.mem_iUnion]
    refine ⟨k, ?_⟩
    rw [hk]
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)) := by positivity
    constructor <;> linarith
  have hnull : volume (⋂ n : ℕ+, O n) = 0 := by
    refine le_antisymm ?_ bot_le
    have ht : Filter.Tendsto (fun n : ℕ+ => ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul 2
      have h2 := (ENNReal.tendsto_ofReal h1)
      simp only [ENNReal.ofReal_zero] at h2
      have hc : Filter.Tendsto (fun n : ℕ+ => (n : ℕ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.2 fun b => ⟨b.succPNat, fun a ha => by
          have h3 : ((b.succPNat : ℕ+) : ℕ) ≤ (a : ℕ) := PNat.coe_le_coe _ _ |>.2 ha
          simp at h3
          omega⟩
      exact h2.comp hc
    refine ge_of_tendsto' ht (fun n => ?_)
    exact (measure_mono (Set.iInter_subset _ n)).trans (hvol n)
  refine ⟨fun n => ⟨hopen n, hvol n⟩, ?_, hnull, hmem⟩
  exact IsGδ.iInter_of_isOpen hopen
