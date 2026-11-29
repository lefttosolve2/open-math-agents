import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H2 := by
  classical
  intro U Δ hΔ
  have hinc : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hs3 : ∀ s ∈ Δ, (∑ v ∈ U, if v ∈ s then 1 else 0) = 3 := by
      intro s hs
      obtain ⟨hsU, hscard⟩ := Finset.mem_powersetCard.mp (hΔ hs)
      have hfil : U.filter (fun v => v ∈ s) = s := by
        ext v
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hv => hsU hv
      rw [← Finset.card_filter, hfil, hscard]
    rw [Finset.sum_congr rfl hs3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hinc_r : (∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ)) = 3 * (Δ.card : ℝ) := by
    exact_mod_cast hinc
  have hcs : (∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ)) ^ 2 ≤
      (U.card : ℝ) * ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hreal : (9 : ℝ) * (Δ.card : ℝ) ^ 2 ≤
      (U.card : ℝ) * ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) ^ 2 := by
    calc (9 : ℝ) * (Δ.card : ℝ) ^ 2 = (3 * (Δ.card : ℝ)) ^ 2 := by ring
      _ = (∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ)) ^ 2 := by rw [hinc_r]
      _ ≤ (U.card : ℝ) * ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) ^ 2 := hcs
  exact_mod_cast hreal
