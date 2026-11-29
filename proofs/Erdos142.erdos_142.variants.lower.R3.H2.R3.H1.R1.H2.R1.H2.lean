import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos142_Up73456

open Erdos142 Finset
open scoped BigOperators Classical

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1.H2 := by
  intro p M hp hM hMp E hE
  have hp_pos : 0 < p := hp.pos
  haveI : NeZero p := ⟨hp_pos.ne'⟩
  let S : ZMod p → Finset ℕ := fun x => (Finset.Icc 1 M).filter (fun n => x + (n : ZMod p) ∈ E)
  have hsum : ∑ x : ZMod p, (S x).card = M * E.card := by
    have h1 : ∑ x : ZMod p, (S x).card =
        ∑ x : ZMod p, ∑ n ∈ Finset.Icc 1 M, if x + (n : ZMod p) ∈ E then 1 else 0 := by
      apply Finset.sum_congr rfl; intro x _
      exact Finset.card_filter _ _
    rw [h1, Finset.sum_comm]
    have hinner : ∀ n ∈ Finset.Icc 1 M,
        (∑ x : ZMod p, if x + (n : ZMod p) ∈ E then 1 else 0) = E.card := by
      intro n _
      have heq : (∑ x : ZMod p, if x + (n : ZMod p) ∈ E then 1 else 0) =
          ∑ y : ZMod p, if y ∈ E then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight (n : ZMod p)) (fun y => if y ∈ E then 1 else 0)
      rw [heq]; simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc,
      show M + 1 - 1 = M by omega, smul_eq_mul]
  have hex : ∃ x : ZMod p, M * E.card ≤ p * (S x).card := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (ZMod p)).Nonempty := Finset.univ_nonempty
    have hlt : ∑ x : ZMod p, p * (S x).card < ∑ _x : ZMod p, M * E.card :=
      Finset.sum_lt_sum_of_nonempty hne (fun x _ => hno x)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hlt
    nlinarith
  obtain ⟨x, hx⟩ := hex
  have hSsub : S x ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
  have hSfree : (S x : Set ℕ).IsAPOfLengthFree 4 := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have ht1 : t = {a} := by
        rw [heq]; ext z
        simp only [smul_zero, add_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by decide, rfl⟩
      rw [ht1] at hcard
      simp only [ENat.card_eq_coe_natCard, Nat.card_unique, Nat.cast_one] at hcard
      norm_num at hcard
    have hmemS : ∀ i < 4, a + i * d ∈ S x := by
      intro i hi
      have hmemt : a + i * d ∈ t := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
      exact Finset.mem_coe.mp (ht hmemt)
    have h0 := Finset.mem_Icc.mp (hSsub (by simpa using hmemS 0 (by decide)))
    have h1 := Finset.mem_Icc.mp (hSsub (by simpa using hmemS 1 (by decide)))
    have hd_lt : d < p := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro hdz
      have hdiv : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hdz
      have hle := Nat.le_of_dvd hd_pos hdiv
      omega
    apply hE
    refine ⟨x + (a : ZMod p), (d : ZMod p), hd_ne, ?_⟩
    intro i hi
    have hmem := (Finset.mem_filter.mp (hmemS i hi)).2
    have hcast : x + ((a + i * d : ℕ) : ZMod p) = x + (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      push_cast; ring
    rwa [← hcast]
  have hle_r : (S x).card ≤ r 4 M := by
    apply le_csSup
    · refine ⟨M, ?_⟩
      rintro _ ⟨T, hT, -, rfl⟩
      exact (Finset.card_le_card hT).trans_eq (by simp [Nat.card_Icc])
    · exact ⟨S x, hSsub, hSfree, rfl⟩
  exact hx.trans (Nat.mul_le_mul_left p hle_r)

end OMA.Proof_Erdos142_Up73456

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1.H2 :=
  OMA.Proof_Erdos142_Up73456.solution_aux
