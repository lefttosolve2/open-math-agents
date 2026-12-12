import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1_H2_R1

-- Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7.H3.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Popular-Difference Averaging in `ZMod p`

We prove `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1_H2_R1.H1` via exact
double-counting over nonzero shifts `d ∈ (univ : Finset (ZMod p)).erase 0`.
-/

namespace OMA.R_Erdos142_R7_H3_R1_H2_R1_H1Helper

open Finset
open scoped Classical

theorem popular_diff_zmod :
    ∀ p : ℕ, p.Prime →
      ∀ E : Finset (ZMod p), 2 ≤ E.card →
        ∃ d : ZMod p, d ≠ 0 ∧
          E.card * (E.card - 1) ≤
            (p - 1) * (E.filter (fun x => x + d ∈ E)).card := by
  intro p hp E _
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hScard : S.card = p - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hSpos : 0 < S.card := by have := hp.two_le; omega
  have hSne : S.Nonempty := Finset.card_pos.mp hSpos
  have hsum : ∑ d ∈ S, (E.filter (fun x => x + d ∈ E)).card = E.card * (E.card - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ E,
        ∑ d ∈ S, (if x + d ∈ E then 1 else 0) = E.card - 1 := by
      intro x hx
      rw [← Finset.card_filter]
      have hbij : S.filter (fun d => x + d ∈ E) = (E.erase x).image (fun y => y - x) := by
        ext d
        simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_image]
        constructor
        · rintro ⟨hd0, hxd⟩
          refine ⟨x + d, ⟨?_, hxd⟩, by ring⟩
          intro h
          apply hd0
          linear_combination h
        · rintro ⟨y, ⟨hyx, hyE⟩, rfl⟩
          refine ⟨sub_ne_zero.mpr hyx, ?_⟩
          simpa [add_sub_cancel] using hyE
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by linear_combination h),
        Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  obtain ⟨d, hdS, hdmax⟩ := Finset.exists_max_image S
    (fun d => (E.filter (fun x => x + d ∈ E)).card) hSne
  have hle : ∑ d' ∈ S, (E.filter (fun x => x + d' ∈ E)).card ≤
      S.card * (E.filter (fun x => x + d ∈ E)).card := by
    calc ∑ d' ∈ S, (E.filter (fun x => x + d' ∈ E)).card
        ≤ ∑ _d' ∈ S, (E.filter (fun x => x + d ∈ E)).card :=
          Finset.sum_le_sum fun d' hd' => hdmax d' hd'
      _ = S.card * (E.filter (fun x => x + d ∈ E)).card := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [hsum, hScard] at hle
  exact ⟨d, (Finset.mem_erase.mp hdS).1, hle⟩

end OMA.R_Erdos142_R7_H3_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1_H2_R1.H1 :=
  OMA.R_Erdos142_R7_H3_R1_H2_R1_H1Helper.popular_diff_zmod
