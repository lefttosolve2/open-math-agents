import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1
import Mathlib

open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro V c huniq L
  let M := V.filter (fun r => ¬ c < r)
  have hpt : ∀ p ∈ V, (V.filter (fun r => r ∣ 1 + p)).card - 1 ≤
      (M.filter (fun r => r ∣ 1 + p)).card + ((L.filter (fun r => r ∣ 1 + p)).card - 1) := by
    intro p _
    let Fp := V.filter (fun r => r ∣ 1 + p)
    have hpart := Finset.card_filter_add_card_filter_not (s := Fp) (fun r => c < r)
    have hL : Fp.filter (fun r => c < r) = L.filter (fun r => r ∣ 1 + p) := by
      ext r; simp [Fp, L]; tauto
    have hM : Fp.filter (fun r => ¬ c < r) = M.filter (fun r => r ∣ 1 + p) := by
      ext r; simp [Fp, M]; tauto
    rw [hL, hM] at hpart
    change Fp.card - 1 ≤ _
    omega
  have hsum1 : ∑ p ∈ V, ((V.filter (fun r => r ∣ 1 + p)).card - 1) ≤
      (∑ p ∈ V, (M.filter (fun r => r ∣ 1 + p)).card) +
        ∑ p ∈ V, ((L.filter (fun r => r ∣ 1 + p)).card - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hsumM : ∑ p ∈ V, (M.filter (fun r => r ∣ 1 + p)).card ≤ c + 1 := by
    have hswap : ∑ p ∈ V, (M.filter (fun r => r ∣ 1 + p)).card =
        ∑ r ∈ M, (V.filter (fun p => r ∣ 1 + p)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hle1 : ∑ r ∈ M, (V.filter (fun p => r ∣ 1 + p)).card ≤ M.card := by
      calc
        ∑ r ∈ M, (V.filter (fun p => r ∣ 1 + p)).card ≤ ∑ _r ∈ M, 1 :=
          Finset.sum_le_sum fun r hr => huniq r (Finset.mem_filter.mp hr).1
        _ = M.card := by simp
    have hsub : M ⊆ Finset.range (c + 1) := fun r hr => by
      have := (Finset.mem_filter.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    exact hle1.trans ((Finset.card_le_card hsub).trans (by simp))
  omega
