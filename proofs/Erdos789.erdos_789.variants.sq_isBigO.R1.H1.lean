import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1
import Mathlib

open Erdos789 in
theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H1 := by
  unfold OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H1
  rintro ⟨K, hK, h⟩
  have bdd : ∀ n : ℕ, BddAbove {m | IsSubsetSumSeparatingCard n m} := by
    intro n
    refine ⟨n, fun m hm => ?_⟩
    have hcard : ((Finset.range n).image (fun i : ℕ => (i : ℤ))).card = n := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨B, hBA, hmB, -⟩ := hm _ hcard
    exact le_trans hmB (hcard ▸ Finset.card_le_card hBA)
  have key : ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, n ≤ K * m ^ 2 ∧ m ≤ subsetSumThreshold n := by
    intro n hn
    have hex : ∃ m : ℕ, n ≤ K * m ^ 2 := ⟨n, by nlinarith⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    apply le_csSup (bdd n)
    intro A hA
    obtain ⟨B, hBA, hle, hsep⟩ := h A (by omega)
    refine ⟨B, hBA, Nat.find_min' hex (hA ▸ hle), ?_⟩
    intro T hT S hS _ _ hsum
    have hd := hsep (T \ S) (Finset.sdiff_subset.trans hT) (S \ T)
      (Finset.sdiff_subset.trans hS) disjoint_sdiff_sdiff
    have e1 := Finset.sum_sdiff (Finset.inter_subset_left : T ∩ S ⊆ T) (f := fun a : ℤ => a)
    have e2 := Finset.sum_sdiff (Finset.inter_subset_right : T ∩ S ⊆ S) (f := fun a : ℤ => a)
    rw [Finset.sdiff_inter_self_left] at e1
    rw [Finset.inter_comm, Finset.sdiff_inter_self_left] at e2
    have hc := hd (by rw [Finset.inter_comm] at e1; linarith)
    have c1 := Finset.card_sdiff_add_card_inter T S
    have c2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at c2
    omega
  apply Asymptotics.IsBigO.of_bound (Real.sqrt K)
  rw [Filter.eventually_atTop]
  refine ⟨2, fun n hn => ?_⟩
  obtain ⟨m, hm, hmle⟩ := key n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (n : ℝ) ≤ (K : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast hm
  calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((K : ℝ) * (m : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt K * (m : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_sq (Nat.cast_nonneg m)]
    _ ≤ Real.sqrt K * (subsetSumThreshold n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hmle) (Real.sqrt_nonneg _)
