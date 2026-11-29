import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R3.H1 := by
  intro k N S hk hS hfree
  -- each block {k*b+1, ..., k*b+k} (b < m) is a k-AP of step 1, so it holds at most k-1 points of S
  set m := (N + k - 1) / k with hm
  have hcover : S ⊆ (Finset.range m).biUnion (fun b => (Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S)) := by
    intro x hx
    have hx1 := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_biUnion]
    refine ⟨(x - 1) / k, ?_, ?_⟩
    · rw [Finset.mem_range, hm]
      have e : (N + k - 1) / k = (N - 1) / k + 1 := by
        rw [show N + k - 1 = N - 1 + k by omega, Nat.add_div_right _ (by omega)]
      have : (x - 1) / k ≤ (N - 1) / k := Nat.div_le_div_right (by omega)
      omega
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hx⟩
      · have := Nat.div_mul_le_self (x - 1) k
        rw [mul_comm]; omega
      · have h3 := Nat.div_add_mod (x - 1) k
        have h4 := Nat.mod_lt (x - 1) (by omega : 0 < k)
        omega
  have hblock : ∀ b, ((Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S)).card ≤ k - 1 := by
    intro b
    by_contra hc
    push Not at hc
    have hsub : (Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S) = Finset.Icc (k * b + 1) (k * b + k) := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      simp only [Nat.card_Icc]
      omega
    apply hfree
    refine ⟨k * b + 1, 1, by norm_num, fun i hi => ?_⟩
    have : k * b + 1 + i * 1 ∈ (Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S) := by
      rw [hsub, Finset.mem_Icc]; omega
    exact (Finset.mem_filter.mp this).2
  have hc := Finset.card_le_card hcover
  have hb := Finset.card_biUnion_le (s := Finset.range m) (t := fun b => (Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S))
  have hs : ∑ b ∈ Finset.range m, ((Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S)).card ≤ m * (k - 1) := by
    calc _ ≤ ∑ b ∈ Finset.range m, (k - 1) := Finset.sum_le_sum (fun b _ => hblock b)
      _ = m * (k - 1) := by simp
  have hmk : k * m ≤ N + k - 1 := by rw [hm]; exact Nat.mul_div_le (N + k - 1) k
  calc k * S.card ≤ k * (m * (k - 1)) := Nat.mul_le_mul_left k (hc.trans (hb.trans hs))
    _ = (k * m) * (k - 1) := by ring
    _ ≤ (N + k - 1) * (k - 1) := Nat.mul_le_mul_right _ hmk
    _ = (k - 1) * (N + k - 1) := by ring
