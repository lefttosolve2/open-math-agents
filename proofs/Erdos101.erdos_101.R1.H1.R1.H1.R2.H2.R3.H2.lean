import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3
import Mathlib

/-!
# Proofs of `H1` and `H2` for `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R3`
Cubic cherry-energy bound (`9 * n^3 ≤ s^2 * ∑ deg^2`) and high-degree marked-core /
heavy-marked line retention.
Credit: @DPS0340
-/

namespace ScratchR1H1R1H1R2H2R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma four_card {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma pencil_le_card {T : Finset ℝ²} {G : Finset (AffineSubspace ℝ ℝ²)}
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p : ℝ²} :
    (G.filter (fun L => p ∈ L)).card ≤ T.card := by
  let P := G.filter (fun L => p ∈ L)
  have hex : ∀ L ∈ P, ∃ q ∈ T, q ∈ L ∧ q ≠ p := by
    intro L hL
    have hLG : L ∈ G := (Finset.mem_filter.mp hL).1
    have h4 := four_card (hG L hLG)
    have h2 : 1 < (T.filter (fun q => q ∈ L)).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    obtain ⟨haT, haL⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbT, hbL⟩ := Finset.mem_filter.mp hb
    by_cases hap : a = p
    · exact ⟨b, hbT, hbL, fun hbp => hab (hap.trans hbp.symm)⟩
    · exact ⟨a, haT, haL, hap⟩
  let pick : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : L ∈ P then Classical.choose (hex L h) else p
  have hinj : Set.InjOn pick (P : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1 := Classical.choose_spec (hex L1 hL1)
    have h2 := Classical.choose_spec (hex L2 hL2)
    have hqeq : Classical.choose (hex L1 hL1) = Classical.choose (hex L2 hL2) := by
      dsimp only [pick] at heq
      rwa [dif_pos (Finset.mem_coe.mp hL1), dif_pos (Finset.mem_coe.mp hL2)] at heq
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp hL2).2
    have hL1eq : line[ℝ, p, Classical.choose (hex L1 hL1)] = L1 := by
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hG L1 (Finset.mem_filter.mp hL1).1
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL1 h1.2.1 h1.2.2.symm
    have hL2eq : line[ℝ, p, Classical.choose (hex L1 hL1)] = L2 := by
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hG L2 (Finset.mem_filter.mp hL2).1
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL2 (hqeq ▸ h2.2.1) h1.2.2.symm
    exact hL1eq.symm.trans hL2eq
  have himg : P.image pick ⊆ T := by
    intro q hq
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hq
    simp only [pick, dif_pos hL]
    exact (Classical.choose_spec (hex L hL)).1
  calc P.card = (P.image pick).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card himg

theorem h1 :
    ∀ s n : ℕ, 0 < s → ∀ V : Finset ℝ², V.card ≤ n →
      ∀ G : Finset (AffineSubspace ℝ ℝ²), n ^ 2 ≤ s * G.card →
        (∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card) →
        9 * n ^ 3 ≤ s ^ 2 * ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card ^ 2 := by
  intro s n hs V hVn G hGcard hG3
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hinc : 3 * G.card ≤ ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card := by
    calc 3 * G.card = ∑ _L ∈ G, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ G, (V.filter (fun p => p ∈ L)).card := Finset.sum_le_sum fun L hL => hG3 L hL
      _ = ∑ L ∈ G, ∑ p ∈ V, (if p ∈ L then 1 else 0) :=
          Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
      _ = ∑ p ∈ V, ∑ L ∈ G, (if p ∈ L then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card :=
          Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
  have hreal : (9 * (n : ℝ) ^ 3) ≤
      (s : ℝ) ^ 2 * ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have h3n2 : 3 * (n : ℝ) ^ 2 ≤ (s : ℝ) * ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ) := by
      have h1 : (n : ℝ) ^ 2 ≤ (s : ℝ) * (G.card : ℝ) := by exact_mod_cast hGcard
      have h2 : 3 * (G.card : ℝ) ≤ ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast hinc
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hcs : (∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ)) ^ 2 ≤
        (V.card : ℝ) * ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := V)
        (f := fun p => ((G.filter (fun L => p ∈ L)).card : ℝ))
    have hVle : (V.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hVn
    have hsqnn : 0 ≤ ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcsn : (∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ)) ^ 2 ≤
        (n : ℝ) * ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ) ^ 2 :=
      le_trans hcs (mul_le_mul_of_nonneg_right hVle hsqnn)
    have hs2 : (3 * (n : ℝ) ^ 2) ^ 2 ≤
        (s : ℝ) ^ 2 * ((n : ℝ) * ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ) ^ 2) := by
      have h1 : (3 * (n : ℝ) ^ 2) ^ 2 ≤
          ((s : ℝ) * ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ)) ^ 2 := by
        have hnn : 0 ≤ 3 * (n : ℝ) ^ 2 := by positivity
        nlinarith
      have hs2nn : (0 : ℝ) ≤ (s : ℝ) ^ 2 := sq_nonneg _
      calc (3 * (n : ℝ) ^ 2) ^ 2
          ≤ (s : ℝ) ^ 2 * (∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ)) ^ 2 := by linarith
        _ ≤ (s : ℝ) ^ 2 * ((n : ℝ) * ∑ p ∈ V, ((G.filter (fun L => p ∈ L)).card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcsn hs2nn
    nlinarith
  exact_mod_cast hreal

theorem h2 :
    ∀ s n : ℕ, 0 < s → ∀ T V : Finset ℝ², V ⊆ T → T.card ≤ n →
      ∀ G : Finset (AffineSubspace ℝ ℝ²), n ^ 2 ≤ s * G.card →
        (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ 3 ≤ (V.filter (fun p => p ∈ L)).card) →
        ∃ Vhi ⊆ V, ∃ Ghi ⊆ G,
          2 * n ≤ s * Vhi.card ∧
          2 * n ^ 2 ≤ 3 * s * Ghi.card ∧
          (∀ p ∈ Vhi, n ≤ s * (G.filter (fun L => p ∈ L)).card) ∧
          ∀ L ∈ Ghi, ∃ p ∈ Vhi, p ∈ L := by
  intro s n hs T V hVT hTn G hGcard hGprop
  let Vhi := V.filter (fun p => n ≤ s * (G.filter (fun L => p ∈ L)).card)
  let Vlo := V.filter (fun p => ¬ (n ≤ s * (G.filter (fun L => p ∈ L)).card))
  let Ghi := G.filter (fun L => ∃ p ∈ Vhi, p ∈ L)
  let Glo := G.filter (fun L => ¬ ∃ p ∈ Vhi, p ∈ L)
  have hV_le : V.card ≤ n := le_trans (Finset.card_le_card hVT) hTn
  have hVlo_sum : s * ∑ p ∈ Vlo, (G.filter (fun L => p ∈ L)).card ≤ n ^ 2 := by
    calc s * ∑ p ∈ Vlo, (G.filter (fun L => p ∈ L)).card
        = ∑ p ∈ Vlo, s * (G.filter (fun L => p ∈ L)).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _p ∈ Vlo, n := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt := (Finset.mem_filter.mp hp).2
          omega
      _ = Vlo.card * n := by simp
      _ ≤ n * n := Nat.mul_le_mul_right n (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hV_le)
      _ = n ^ 2 := by ring
  refine ⟨Vhi, Finset.filter_subset _ _, Ghi, Finset.filter_subset _ _, ?_, ?_,
    fun p hp => (Finset.mem_filter.mp hp).2, fun L hL => (Finset.mem_filter.mp hL).2⟩
  · by_cases hn0 : n = 0
    · subst hn0; simp
    have hinc : 3 * G.card ≤ ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card := by
      calc 3 * G.card = ∑ _L ∈ G, 3 := by simp [mul_comm]
        _ ≤ ∑ L ∈ G, (V.filter (fun p => p ∈ L)).card :=
            Finset.sum_le_sum fun L hL => (hGprop L hL).2
        _ = ∑ L ∈ G, ∑ p ∈ V, (if p ∈ L then 1 else 0) :=
            Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
        _ = ∑ p ∈ V, ∑ L ∈ G, (if p ∈ L then 1 else 0) := Finset.sum_comm
        _ = ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card :=
            Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
    have hsplit : ∑ p ∈ V, (G.filter (fun L => p ∈ L)).card =
        (∑ p ∈ Vhi, (G.filter (fun L => p ∈ L)).card) +
        ∑ p ∈ Vlo, (G.filter (fun L => p ∈ L)).card :=
      (Finset.sum_filter_add_sum_filter_not V _ _).symm
    have hVhi_sum : ∑ p ∈ Vhi, (G.filter (fun L => p ∈ L)).card ≤ Vhi.card * n := by
      calc ∑ p ∈ Vhi, (G.filter (fun L => p ∈ L)).card
          ≤ ∑ _p ∈ Vhi, n := Finset.sum_le_sum fun p _ =>
              le_trans (pencil_le_card (fun L hL => (hGprop L hL).1)) hTn
        _ = Vhi.card * n := by simp
    have h2n2 : 2 * n * n ≤ (s * Vhi.card) * n := by
      have h1 : 3 * n ^ 2 ≤ s * (3 * G.card) := by nlinarith
      have h2 : s * (3 * G.card) ≤ s * (Vhi.card * n) + s * ∑ p ∈ Vlo, (G.filter (fun L => p ∈ L)).card := by
        have := Nat.mul_le_mul_left s hinc
        rw [hsplit, mul_add] at this
        have hhi := Nat.mul_le_mul_left s hVhi_sum
        omega
      nlinarith
    exact Nat.le_of_mul_le_mul_right h2n2 (Nat.pos_of_ne_zero hn0)
  · have hGlo_inc : 3 * Glo.card ≤ ∑ p ∈ Vlo, (G.filter (fun L => p ∈ L)).card := by
      calc 3 * Glo.card = ∑ _L ∈ Glo, 3 := by simp [mul_comm]
        _ ≤ ∑ L ∈ Glo, (Vlo.filter (fun p => p ∈ L)).card := by
            refine Finset.sum_le_sum fun L hL => ?_
            obtain ⟨hLG, hLno⟩ := Finset.mem_filter.mp hL
            have hsub : V.filter (fun p => p ∈ L) ⊆ Vlo.filter (fun p => p ∈ L) := by
              intro p hp
              obtain ⟨hpV, hpL⟩ := Finset.mem_filter.mp hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpV, ?_⟩, hpL⟩
              intro hdeg
              exact hLno ⟨p, Finset.mem_filter.mpr ⟨hpV, hdeg⟩, hpL⟩
            exact le_trans (hGprop L hLG).2 (Finset.card_le_card hsub)
        _ = ∑ L ∈ Glo, ∑ p ∈ Vlo, (if p ∈ L then 1 else 0) :=
            Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
        _ = ∑ p ∈ Vlo, ∑ L ∈ Glo, (if p ∈ L then 1 else 0) := Finset.sum_comm
        _ = ∑ p ∈ Vlo, (Glo.filter (fun L => p ∈ L)).card :=
            Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
        _ ≤ ∑ p ∈ Vlo, (G.filter (fun L => p ∈ L)).card := by
            refine Finset.sum_le_sum fun p _ => Finset.card_le_card fun L hL => by
              obtain ⟨hLlo, hpL⟩ := Finset.mem_filter.mp hL
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hLlo).1, hpL⟩
    have hsplitG : Ghi.card + Glo.card = G.card :=
      Finset.card_filter_add_card_filter_not (s := G) (p := fun L => ∃ p ∈ Vhi, p ∈ L)
    have h3Glo : 3 * s * Glo.card ≤ s * G.card := by
      have h1 : s * (3 * Glo.card) ≤ n ^ 2 :=
        le_trans (Nat.mul_le_mul_left s hGlo_inc) hVlo_sum
      nlinarith
    have h2G : 2 * s * G.card ≤ 3 * s * Ghi.card := by nlinarith
    nlinarith

end ScratchR1H1R1H1R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3.H2 := ScratchR1H1R1H1R2H2R3.h2
