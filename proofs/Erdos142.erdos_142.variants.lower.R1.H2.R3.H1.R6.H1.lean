import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.H1 := by
  classical
  intro M S hM hS hS2
  set r : ℕ → ℕ := fun d => (S.filter (fun x => x + d ∈ S)).card with hr
  have hsum : 2 * ∑ d ∈ Icc 1 M, r d = S.card * (S.card - 1) :=
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.sum_diff_rep_eq hS
  have hpos : 0 < S.card * (S.card - 1) := Nat.mul_pos (by omega) (by omega)
  have hSM : S.card ≤ M := by
    have := card_le_card hS
    simpa using this
  have hrle : ∀ d, r d ≤ M := fun d => (card_le_card (filter_subset _ _)).trans hSM
  constructor
  · obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image (Icc 1 M) r ⟨1, mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    refine ⟨d₀, hd₀, ?_⟩
    have h1 : ∑ d ∈ Icc 1 M, r d ≤ ∑ _d ∈ Icc 1 M, r d₀ := sum_le_sum hmax
    rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at h1
    calc S.card * (S.card - 1) = 2 * ∑ d ∈ Icc 1 M, r d := hsum.symm
      _ ≤ 2 * (M * r d₀) := Nat.mul_le_mul_left 2 h1
      _ = 2 * M * r d₀ := by ring
  · set L := Nat.log 2 M with hL
    set F := (Icc 1 M).filter (fun d => r d ≠ 0) with hF
    set W : ℕ → Finset ℕ := fun j => F.filter (fun d => Nat.log 2 (r d) = j) with hW
    have hF_sum : ∑ d ∈ F, r d = ∑ d ∈ Icc 1 M, r d :=
      Finset.sum_filter_of_ne (fun d _ h => h)
    have hmaps : ∀ d ∈ F, Nat.log 2 (r d) ∈ range (L + 1) := by
      intro d _
      rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right (hrle d))
    have hfib : ∑ j ∈ range (L + 1), ∑ d ∈ W j, r d = ∑ d ∈ F, r d :=
      Finset.sum_fiberwise_of_maps_to hmaps r
    have hWprop : ∀ j, ∀ d ∈ W j, 2 ^ j ≤ r d ∧ r d < 2 * 2 ^ j := by
      intro j d hd
      obtain ⟨hdF, hdj⟩ := mem_filter.mp hd
      have hne := (mem_filter.mp hdF).2
      rw [← hdj]
      refine ⟨Nat.pow_log_le_self 2 hne, ?_⟩
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (r d)
      rw [pow_succ] at this
      omega
    have hinner : ∀ j, ∑ d ∈ W j, r d ≤ (W j).card * (2 * 2 ^ j) := by
      intro j
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun d hd => (hWprop j d hd).2.le)
    obtain ⟨j₀, -, hjmax⟩ := Finset.exists_max_image (range (L + 1))
      (fun j => (W j).card * 2 ^ j) ⟨0, mem_range.mpr (by omega)⟩
    have htotal : ∑ d ∈ Icc 1 M, r d ≤ (L + 1) * (2 * ((W j₀).card * 2 ^ j₀)) := by
      rw [← hF_sum, ← hfib]
      calc ∑ j ∈ range (L + 1), ∑ d ∈ W j, r d
          ≤ ∑ j ∈ range (L + 1), (W j).card * (2 * 2 ^ j) := sum_le_sum fun j _ => hinner j
        _ ≤ ∑ _j ∈ range (L + 1), 2 * ((W j₀).card * 2 ^ j₀) := by
            refine sum_le_sum fun j hj => ?_
            have := hjmax j hj
            calc (W j).card * (2 * 2 ^ j) = 2 * ((W j).card * 2 ^ j) := by ring
              _ ≤ 2 * ((W j₀).card * 2 ^ j₀) := Nat.mul_le_mul_left 2 this
        _ = (L + 1) * (2 * ((W j₀).card * 2 ^ j₀)) := by
            rw [sum_const, card_range, smul_eq_mul]
    have hmain : S.card * (S.card - 1) ≤ 4 * (L + 1) * (W j₀).card * 2 ^ j₀ := by
      calc S.card * (S.card - 1) = 2 * ∑ d ∈ Icc 1 M, r d := hsum.symm
        _ ≤ 2 * ((L + 1) * (2 * ((W j₀).card * 2 ^ j₀))) := Nat.mul_le_mul_left 2 htotal
        _ = 4 * (L + 1) * (W j₀).card * 2 ^ j₀ := by ring
    have hWne : (W j₀).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hempty
      have h0 : S.card * (S.card - 1) ≤ 0 := by simpa [hempty] using hmain
      exact absurd h0 (not_le.mpr hpos)
    obtain ⟨d₁, hd₁⟩ := hWne
    refine ⟨W j₀, 2 ^ j₀, ?_, Nat.one_le_two_pow, ?_, hmain, ?_⟩
    · intro d hd
      exact (mem_filter.mp (mem_filter.mp hd).1).1
    · exact (hWprop j₀ d₁ hd₁).1.trans (hrle d₁)
    · intro d hd
      exact hWprop j₀ d hd
