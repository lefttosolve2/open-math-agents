import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13
import Mathlib

open Filter Finset Topology in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H2 := by
  intro a ε hε ha hanti hsum
  set f : ℕ → ℝ := fun j => (j : ℝ) ^ ε * a j with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ha j)
  set s : ℕ → ℝ := fun n => ∑ i ∈ range n, f i with hs
  have hstend : Tendsto s atTop (𝓝 (∑' i, f i)) := hsum.hasSum.tendsto_sum_nat
  have hm : Tendsto (fun j : ℕ => j - j / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨2 * b, fun j hj => by omega⟩)
  have h1 : Tendsto (fun j => s (j + 1)) atTop (𝓝 (∑' i, f i)) :=
    hstend.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun j => s (j - j / 2)) atTop (𝓝 (∑' i, f i)) := hstend.comp hm
  have h3 : Tendsto (fun j => (2 : ℝ) ^ (1 + ε) * (s (j + 1) - s (j - j / 2))) atTop (𝓝 0) := by
    have := (h1.sub h2).const_mul ((2 : ℝ) ^ (1 + ε))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun j =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ha j)) ?_ h3
  filter_upwards [eventually_ge_atTop 1] with j hj
  set m := j - j / 2 with hmdef
  have hmle : m ≤ j + 1 := by omega
  have hdiff : s (j + 1) - s m = ∑ i ∈ Ico m (j + 1), f i := (Finset.sum_Ico_eq_sub f hmle).symm
  have hjpos : (0 : ℝ) < (j : ℝ) / 2 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hmr : (j : ℝ) / 2 ≤ m := by
    have : j ≤ 2 * m := by omega
    have h' : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hterm : ∀ i ∈ Ico m (j + 1), ((j : ℝ) / 2) ^ ε * a j ≤ f i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    have hir : (j : ℝ) / 2 ≤ i := hmr.trans (by exact_mod_cast hi1)
    have hai : a j ≤ a i := hanti (by omega)
    exact mul_le_mul (Real.rpow_le_rpow hjpos.le hir hε) hai (ha j)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsumge : ((Ico m (j + 1)).card : ℝ) * (((j : ℝ) / 2) ^ ε * a j) ≤ ∑ i ∈ Ico m (j + 1), f i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hterm
  have hcard : (j : ℝ) / 2 ≤ ((Ico m (j + 1)).card : ℝ) := by
    rw [Nat.card_Ico]
    have : j ≤ 2 * (j + 1 - m) := by omega
    have h' : (j : ℝ) ≤ 2 * ((j + 1 - m : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hc0 : 0 ≤ ((j : ℝ) / 2) ^ ε * a j := mul_nonneg (Real.rpow_nonneg hjpos.le _) (ha j)
  have hkey : ((j : ℝ) / 2) ^ (1 + ε) * a j ≤ s (j + 1) - s m := by
    rw [hdiff, Real.rpow_add hjpos, Real.rpow_one]
    calc (j : ℝ) / 2 * ((j : ℝ) / 2) ^ ε * a j = (j : ℝ) / 2 * (((j : ℝ) / 2) ^ ε * a j) := by ring
      _ ≤ ((Ico m (j + 1)).card : ℝ) * (((j : ℝ) / 2) ^ ε * a j) :=
          mul_le_mul_of_nonneg_right hcard hc0
      _ ≤ _ := hsumge
  have hsplit : (j : ℝ) ^ (1 + ε) = (2 : ℝ) ^ (1 + ε) * ((j : ℝ) / 2) ^ (1 + ε) := by
    rw [← Real.mul_rpow (by norm_num) hjpos.le]
    congr 1
    ring
  rw [hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg (by norm_num) _)
