import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3
import Mathlib

namespace E101P51199
open EuclideanGeometry Finset
open scoped Classical

abbrev P2 := EuclideanSpace ℝ (Fin 2)

lemma line_eq_of_mem_lwp4 {S : Set P2}
    {L : AffineSubspace ℝ P2}
    (hL : L ∈ linesWithPointsFor 4 S)
    {a b : P2} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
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

lemma lwp4_erase {U : Finset P2} {p : P2} {l : AffineSubspace ℝ P2}
    (hl : l ∈ linesWithPointsFor 4 (U : Set P2)) (hpl : p ∉ l) :
    l ∈ linesWithPointsFor 4 ((U.erase p : Finset P2) : Set P2) := by
  obtain ⟨⟨x, hxU, y, hyU, hxy, heql⟩, hncard⟩ := hl
  have hxl : x ∈ l := heql ▸ left_mem_affineSpan_pair ℝ x y
  have hyl : y ∈ l := heql ▸ right_mem_affineSpan_pair ℝ x y
  have hxp : x ≠ p := fun e => hpl (e ▸ hxl)
  have hyp : y ≠ p := fun e => hpl (e ▸ hyl)
  have hxU' : x ∈ ((U.erase p : Finset P2) : Set P2) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxp, Finset.mem_coe.mp hxU⟩)
  have hyU' : y ∈ ((U.erase p : Finset P2) : Set P2) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyp, Finset.mem_coe.mp hyU⟩)
  have hinter : (l : Set P2) ∩ ((U.erase p : Finset P2) : Set P2) =
      (l : Set P2) ∩ (U : Set P2) := by
    ext z
    simp only [Set.mem_inter_iff, Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff,
      SetLike.mem_coe, Finset.mem_coe]
    constructor
    · rintro ⟨hzl, hzU, _⟩
      exact ⟨hzl, hzU⟩
    · rintro ⟨hzl, hzU⟩
      exact ⟨hzl, hzU, fun e => hpl (e ▸ hzl)⟩
  exact ⟨⟨x, hxU', y, hyU', hxy, heql⟩, hinter.symm ▸ hncard⟩

lemma deg_le_card {U : Finset P2} {L : Finset (AffineSubspace ℝ P2)}
    (hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set P2)) (p₀ : P2) :
    (L.filter (p₀ ∈ ·)).card ≤ U.card := by
  have hsub : L.filter (p₀ ∈ ·) ⊆ U.image (fun u => line[ℝ, p₀, u]) := by
    intro l hl
    obtain ⟨hlL, hp₀l⟩ := Finset.mem_filter.mp hl
    have hlwp := hL4 l hlL
    have hU4 : (U.filter (fun u => u ∈ l)).card = 4 := by
      have hnc := hlwp.2
      have hset : ((U.filter (fun u => u ∈ l) : Finset P2) : Set P2) =
          (l : Set P2) ∩ (U : Set P2) := by
        ext x
        simp [and_comm]
      rw [← Set.ncard_coe_finset, hset]
      exact hnc
    have hnot_sub : ¬ U.filter (fun u => u ∈ l) ⊆ ({p₀} : Finset P2) := by
      intro hs
      have hle := Finset.card_le_card hs
      rw [hU4, Finset.card_singleton] at hle
      omega
    obtain ⟨u, hu_mem, hup₀⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨huU, hul⟩ := Finset.mem_filter.mp hu_mem
    have hp₀u : p₀ ≠ u := fun heq => hup₀ (Finset.mem_singleton.mpr heq.symm)
    exact Finset.mem_image.mpr ⟨u, huU, line_eq_of_mem_lwp4 hlwp hp₀l hul hp₀u⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma peel (m N : ℕ) (T : Finset P2) (A : Finset (AffineSubspace ℝ P2)) :
    ∀ k : ℕ, ∀ (U : Finset P2) (L : Finset (AffineSubspace ℝ P2)),
      U.card = k → U ⊆ T → L ⊆ A →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set P2)) →
      N ^ 2 + N * U.card ≤ 2 * m * L.card →
      ∃ (U' : Finset P2) (L' : Finset (AffineSubspace ℝ P2)),
        U' ⊆ T ∧ L' ⊆ A ∧ N ^ 2 ≤ 2 * m * L'.card ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (U' : Set P2)) ∧
        (∀ p ∈ U', N ≤ 2 * m * (L'.filter (p ∈ ·)).card) := by
  intro k
  induction k with
  | zero =>
    intro U L hcard hUT hLA hL4 hinv
    have hUempty : U = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨U, L, hUT, hLA, Nat.le_of_add_right_le hinv, hL4, ?_⟩
    intro p hp
    rw [hUempty] at hp
    exact False.elim (Finset.notMem_empty p hp)
  | succ k ih =>
    intro U L hcard hUT hLA hL4 hinv
    by_cases hgood : ∀ p ∈ U, N ≤ 2 * m * (L.filter (p ∈ ·)).card
    · exact ⟨U, L, hUT, hLA, Nat.le_of_add_right_le hinv, hL4, hgood⟩
    · push Not at hgood
      obtain ⟨p, hpU, hlt⟩ := hgood
      let U₁ := U.erase p
      let L₁ := L.filter (fun l => p ∉ l)
      have hU₁card : U₁.card = k := by
        dsimp only [U₁]
        rw [Finset.card_erase_of_mem hpU, hcard, Nat.add_sub_cancel]
      have hLpart : (L.filter (p ∈ ·)).card + L₁.card = L.card := by
        simpa [L₁] using Finset.sum_filter_add_sum_filter_not L (p ∈ ·) (fun _ => (1 : ℕ))
      have hinv₁ : N ^ 2 + N * U₁.card ≤ 2 * m * L₁.card := by
        have h1 : N ^ 2 + N * (k + 1) ≤ 2 * m * ((L.filter (p ∈ ·)).card + L₁.card) := by
          rwa [← hcard, hLpart]
        have h2 : N ^ 2 + N * k + N = N ^ 2 + N * (k + 1) := by ring
        have h3 : 2 * m * ((L.filter (p ∈ ·)).card + L₁.card) =
            2 * m * (L.filter (p ∈ ·)).card + 2 * m * L₁.card := by ring
        rw [hU₁card]
        linarith
      exact ih U₁ L₁ hU₁card ((Finset.erase_subset p U).trans hUT)
        ((Finset.filter_subset _ L).trans hLA)
        (fun l hl => lwp4_erase (hL4 l (Finset.mem_filter.mp hl).1) (Finset.mem_filter.mp hl).2)
        hinv₁

end E101P51199

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3.H1 := by
  open scoped Classical in
  intro m hm T A hA4 hdense
  by_cases hT0 : T.card = 0
  · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
    · simp [hT0]
    · simp [hT0]
    · intro l hl
      exact False.elim (Finset.notMem_empty l hl)
    · intro p hp
      exact False.elim (Finset.notMem_empty p hp)
  · have hTpos : 0 < T.card := Nat.pos_of_ne_zero hT0
    have hinit : T.card ^ 2 + T.card * T.card ≤ 2 * m * A.card := by
      have hsq : T.card ^ 2 + T.card * T.card = 2 * T.card ^ 2 := by ring
      have h2 : 2 * T.card ^ 2 ≤ 2 * (m * A.card) := Nat.mul_le_mul_left 2 hdense
      linarith
    obtain ⟨U, L, hUT, hLA, hLcard, hL4, hdeg⟩ :=
      E101P51199.peel m T.card T A T.card T A rfl (Finset.Subset.refl _)
        (Finset.Subset.refl _) hA4 hinit
    have hLpos : 0 < L.card := by
      have hsq_pos : 0 < T.card ^ 2 := by positivity
      have hmul_pos : 0 < 2 * m * L.card := lt_of_lt_of_le hsq_pos hLcard
      exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hmul_pos)
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hLpos
    obtain ⟨⟨p₀, hp₀U_set, _⟩, _⟩ := hL4 l₀ hl₀
    have hp₀U : p₀ ∈ U := Finset.mem_coe.mp hp₀U_set
    have hUcard : T.card ≤ 2 * m * U.card := calc
      T.card ≤ 2 * m * (L.filter (p₀ ∈ ·)).card := hdeg p₀ hp₀U
      _ ≤ 2 * m * U.card := Nat.mul_le_mul_left (2 * m) (E101P51199.deg_le_card hL4 p₀)
    exact ⟨U, L, hUT, hLA, hUcard, hLcard, hL4, hdeg⟩
