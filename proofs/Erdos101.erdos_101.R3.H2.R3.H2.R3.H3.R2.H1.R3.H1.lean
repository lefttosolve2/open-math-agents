import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H1

Credit: @DPS0340
-/

namespace W16P_Erdos101_R3H2R3H2R3H3R2H1R3H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H1 := by
  intro N F v c n hn hvN h2N hF h3n
  have hF_pos : 0 < F.card := by
    by_contra h0
    have hF0 : F.card = 0 := by omega
    rw [hF0, mul_zero] at h3n
    nlinarith
  have hF_le : F.card ≤ (N.powersetCard 2).card := by
    refine Finset.card_le_card_of_injOn (fun s => s.erase v) ?_ ?_
    · intro s hs
      obtain ⟨hs3, hvs, hsub⟩ := hF s (Finset.mem_coe.mp hs)
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hsub, by rw [Finset.card_erase_of_mem hvs, hs3]⟩)
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have hv₁ := (hF s₁ (Finset.mem_coe.mp hs₁)).2.1
      have hv₂ := (hF s₂ (Finset.mem_coe.mp hs₂)).2.1
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
  rw [Finset.card_powersetCard] at hF_le
  have hN2 : 2 ≤ N.card := by
    by_contra hlt
    have hch0 : N.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  have h2F_lt : 2 * F.card < N.card ^ 2 := by
    have hch : 2 * N.card.choose 2 = N.card * (N.card - 1) := by
      have := Nat.choose_two_right N.card
      have heven : 2 ∣ N.card * (N.card - 1) := Nat.even_mul_pred_self N.card |>.two_dvd
      omega
    have hlt : N.card * (N.card - 1) < N.card ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have h8F_lt : 8 * F.card < n ^ 2 := by
    have h4N : 4 * N.card ^ 2 ≤ n ^ 2 := by nlinarith
    omega
  have hc25 : 25 ≤ c := by
    have h24 : 24 * F.card < c * F.card := by omega
    by_contra hlt
    have : c * F.card ≤ 24 * F.card := Nat.mul_le_mul_right F.card (by omega)
    omega
  refine ⟨hc25, ?_⟩
  have hsum : ∑ w ∈ N, (F.filter (fun s => w ∈ s)).card = 2 * F.card := by
    calc ∑ w ∈ N, (F.filter (fun s => w ∈ s)).card
        = ∑ w ∈ N, ∑ s ∈ F, (if w ∈ s then 1 else 0) := by
            simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ s ∈ F, ∑ w ∈ N, (if w ∈ s then 1 else 0) := Finset.sum_comm
      _ = ∑ s ∈ F, (N.filter (· ∈ s)).card := by
            apply Finset.sum_congr rfl; intro s _; rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      _ = ∑ s ∈ F, 2 := by
            apply Finset.sum_congr rfl; intro s hs
            obtain ⟨hs3, hvs, hsub⟩ := hF s hs
            have heq : N.filter (· ∈ s) = s.erase v := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hxN, hxs⟩; exact ⟨fun h => hvN (h ▸ hxN), hxs⟩
              · rintro ⟨hxv, hxs⟩; exact ⟨hsub (Finset.mem_erase.mpr ⟨hxv, hxs⟩), hxs⟩
            rw [heq, Finset.card_erase_of_mem hvs, hs3]
      _ = 2 * F.card := by simp [mul_comm]
  have hN_ne : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hwN, hw_max⟩ := Finset.exists_max_image N (fun w => (F.filter (fun s => w ∈ s)).card) hN_ne
  refine ⟨w, hwN, ?_⟩
  have h2F_le : 2 * F.card ≤ N.card * (F.filter (fun s => w ∈ s)).card := by
    rw [← hsum]
    calc ∑ u ∈ N, (F.filter (fun s => u ∈ s)).card
        ≤ ∑ _u ∈ N, (F.filter (fun s => w ∈ s)).card := Finset.sum_le_sum fun u hu => hw_max u hu
      _ = N.card * (F.filter (fun s => w ∈ s)).card := by simp [mul_comm]
  have hmul : 12 * n ^ 2 ≤ n * (c * (F.filter (fun s => w ∈ s)).card) := by
    calc 12 * n ^ 2 = 4 * (3 * n ^ 2) := by ring
      _ ≤ 4 * (c * F.card) := Nat.mul_le_mul_left 4 h3n
      _ = 2 * c * (2 * F.card) := by ring
      _ ≤ 2 * c * (N.card * (F.filter (fun s => w ∈ s)).card) := Nat.mul_le_mul_left _ h2F_le
      _ = (2 * N.card) * (c * (F.filter (fun s => w ∈ s)).card) := by ring
      _ ≤ n * (c * (F.filter (fun s => w ∈ s)).card) := Nat.mul_le_mul_right _ h2N
  have h12n : n * (12 * n) ≤ n * (c * (F.filter (fun s => w ∈ s)).card) := by
    calc n * (12 * n) = 12 * n ^ 2 := by ring
      _ ≤ n * (c * (F.filter (fun s => w ∈ s)).card) := hmul
  exact Nat.le_of_mul_le_mul_left h12n hn

end W16P_Erdos101_R3H2R3H2R3H3R2H1R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H1 :=
  W16P_Erdos101_R3H2R3H2R3H3R2H1R3H1.sol
