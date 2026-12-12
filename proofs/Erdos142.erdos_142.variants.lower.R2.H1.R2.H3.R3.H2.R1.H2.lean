import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos142_Up73418

open Finset
open scoped BigOperators Classical

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1.H2 := by
  intro k m L hk hL hLm E hE
  have hm_pos : 0 < m := lt_of_lt_of_le hL hLm
  haveI : NeZero m := ⟨hm_pos.ne'⟩
  let S : ZMod m → Finset ℕ := fun x => (Finset.range L).filter (fun r => x + (r : ZMod m) ∈ E)
  have hsum : ∑ x : ZMod m, (S x).card = E.card * L := by
    have h1 : ∑ x : ZMod m, (S x).card =
        ∑ x : ZMod m, ∑ r ∈ Finset.range L, if x + (r : ZMod m) ∈ E then 1 else 0 := by
      apply Finset.sum_congr rfl; intro x _
      exact Finset.card_filter _ _
    rw [h1, Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range L,
        (∑ x : ZMod m, if x + (r : ZMod m) ∈ E then 1 else 0) = E.card := by
      intro r _
      have heq : (∑ x : ZMod m, if x + (r : ZMod m) ∈ E then 1 else 0) =
          ∑ y : ZMod m, if y ∈ E then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight (r : ZMod m)) (fun y => if y ∈ E then 1 else 0)
      rw [heq]
      simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hex : ∃ x : ZMod m, E.card * L ≤ (S x).card * m := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (ZMod m)).Nonempty := Finset.univ_nonempty
    have hlt : ∑ x : ZMod m, (S x).card * m < ∑ _x : ZMod m, E.card * L :=
      Finset.sum_lt_sum_of_nonempty hne (fun x _ => hno x)
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hlt
    nlinarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨S x, Finset.filter_subset _ _, hx, ?_⟩
  rintro ⟨a, d, hd, hap⟩
  have h0 := hap 0 (by omega)
  have h1 := hap 1 (by omega)
  have ha_lt : a < L := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp h0).1
    simpa using this
  have had_lt : a + d < L := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    simpa using this
  have hd_lt : d < m := by omega
  have hd_ne : (d : ZMod m) ≠ 0 := by
    intro hdz
    have hdiv : m ∣ d := (ZMod.natCast_eq_zero_iff d m).mp hdz
    have hle := Nat.le_of_dvd hd hdiv
    omega
  apply hE
  refine ⟨x + (a : ZMod m), (d : ZMod m), hd_ne, ?_⟩
  intro i hi
  have hmem := (Finset.mem_filter.mp (hap i hi)).2
  have hcast : x + ((a + i * d : ℕ) : ZMod m) = x + (a : ZMod m) + (i : ZMod m) * (d : ZMod m) := by
    push_cast; ring
  rwa [← hcast]

end OMA.Proof_Erdos142_Up73418

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1.H2 :=
  OMA.Proof_Erdos142_Up73418.solution_aux
