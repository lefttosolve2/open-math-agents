import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3
import Mathlib

namespace E101W46323H2
open EuclideanGeometry Finset
open scoped Classical

lemma line_eq_of_mem_lwp4 {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 S)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hfinL : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hfinab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact hfinab.trans hfinL.symm

lemma shadow_card_eq {S Wi W3 : Finset (EuclideanSpace ℝ (Fin 2))}
    {B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {r₀ : EuclideanSpace ℝ (Fin 2)} (hr₀ : r₀ ∈ W3) (hd : Disjoint Wi W3)
    (hlwp : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set _))
    (hWi1 : ∀ L ∈ B, (Wi.filter (fun p => p ∈ L)).card = 1) :
    (Wi.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
      (B.filter (fun L => r₀ ∈ L)).card := by
  classical
  let Br := B.filter (fun L => r₀ ∈ L)
  have hset : Wi.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L) =
      Br.biUnion (fun L => Wi.filter (fun p => p ∈ L)) := by
    ext p
    simp only [Br, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hpW, L, hLB, hrL, hpL⟩
      exact ⟨L, ⟨hLB, hrL⟩, ⟨hpW, hpL⟩⟩
    · rintro ⟨L, ⟨hLB, hrL⟩, ⟨hpW, hpL⟩⟩
      exact ⟨hpW, L, hLB, hrL, hpL⟩
  rw [hset, Finset.card_biUnion]
  · have h1 : ∀ L ∈ Br, (Wi.filter (fun p => p ∈ L)).card = 1 :=
      fun L hL => hWi1 L (Finset.mem_filter.mp hL).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  · intro L1 hL1 L2 hL2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Br, Finset.mem_coe, Finset.mem_filter] at hp1 hp2 hL1 hL2
    have hpr : p ≠ r₀ := fun heq => Finset.disjoint_left.mp hd hp1.1 (heq ▸ hr₀)
    have e1 := line_eq_of_mem_lwp4 (hlwp L1 hL1.1) hp1.2 hL1.2 hpr
    have e2 := line_eq_of_mem_lwp4 (hlwp L2 hL2.1) hp2.2 hL2.2 hpr
    exact hne (e1.symm.trans e2)

end E101W46323H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H2 := by
  classical
  intro η hη S W0 W1 W3 hS1 hW0 hW1 hW3 d03 d13 B hBcard hB
  have hSr_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS1
  have hB_pos_r : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hBcard
  have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB_pos_r)
  obtain ⟨L₀, hL₀⟩ := hB_ne
  have hW3_ne : W3.Nonempty := by
    have hc1 : 0 < (W3.filter (fun p => p ∈ L₀)).card := by rw [(hB L₀ hL₀).2.2.2]; omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hc1
    exact ⟨r, (Finset.mem_filter.mp hr).1⟩
  obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_max_image W3
    (fun r => (B.filter (fun L => r ∈ L)).card) hW3_ne
  have hinc_nat : ∑ r ∈ W3, (B.filter (fun L => r ∈ L)).card = B.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ L ∈ B, (∑ r ∈ W3, if r ∈ L then 1 else 0) = 1 := by
      intro L hL
      have h := (hB L hL).2.2.2
      rwa [Finset.card_filter] at h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_le_nat : B.card ≤ W3.card * (B.filter (fun L => r₀ ∈ L)).card := by
    rw [← hinc_nat]
    calc ∑ r ∈ W3, (B.filter (fun L => r ∈ L)).card
        ≤ ∑ _r ∈ W3, (B.filter (fun L => r₀ ∈ L)).card := Finset.sum_le_sum hmax
      _ = W3.card * (B.filter (fun L => r₀ ∈ L)).card := by simp
  have hW3_le : W3.card ≤ S.card := Finset.card_le_card hW3
  have hB_le_S : B.card ≤ S.card * (B.filter (fun L => r₀ ∈ L)).card :=
    hsum_le_nat.trans (Nat.mul_le_mul_right _ hW3_le)
  have hdeg_lb : η * (S.card : ℝ) ≤ ((B.filter (fun L => r₀ ∈ L)).card : ℝ) := by
    apply le_of_mul_le_mul_left _ hSr_pos
    calc (S.card : ℝ) * (η * (S.card : ℝ)) = η * (S.card : ℝ) ^ 2 := by ring
      _ ≤ (B.card : ℝ) := hBcard
      _ ≤ (S.card : ℝ) * ((B.filter (fun L => r₀ ∈ L)).card : ℝ) := by exact_mod_cast hB_le_S
  refine ⟨r₀, hr₀, hdeg_lb,
    E101W46323H2.shadow_card_eq hr₀ d03 (fun L hL => (hB L hL).1) (fun L hL => (hB L hL).2.1),
    E101W46323H2.shadow_card_eq hr₀ d13 (fun L hL => (hB L hL).1) (fun L hL => (hB L hL).2.2.1)⟩
