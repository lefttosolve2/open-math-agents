import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1
import Mathlib

/-! Remove the at-most-one-per-coordinate family of vertical four-point lines,
retaining half the original positive density. -/

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1
-- Credit: @stoyanov-x
-- H1 := ∀ η : ℝ, 0 < η → ∃ N : ℕ,     ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →       W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →       Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →       Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →       NonCollinearFor 5 (S : Set ℝ²) →       ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →         (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧           (W0.filter (fun p => p ∈ L)).card = 1 ∧           (W1.filter (fun p => p ∈ L)).card = 1 ∧           (W2.filter (fun p => p ∈ L)).card = 1 ∧           (W3.filter (fun p => p ∈ L)).card = 1) →         ∃ B' ⊆ B, (η / 2) * (S.card : ℝ) ^ 2 ≤ B'.card ∧           ∀ L ∈ B', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0

open EuclideanGeometry
open scoped Classical

namespace ScratchErdos101Nonvertical

private def bad (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module, h0]
    ring
  · intro hu0
    have h1 : q 1 - p 1 ≠ 0 := by
      intro h
      apply hpq
      ext i
      fin_cases i
      · exact h0
      · change p 1 = q 1
        linarith
    refine ⟨(u 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    fin_cases i
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      change (1 - (u 1 - p 1) / (q 1 - p 1)) * p 0 +
        ((u 1 - p 1) / (q 1 - p 1)) * q 0 = u 0
      rw [hu0, ← h0]
      ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      change (1 - (u 1 - p 1) / (q 1 - p 1)) * p 1 +
        ((u 1 - p 1) / (q 1 - p 1)) * q 1 = u 1
      field_simp [h1]
      ring

private lemma eq_vertical_of_bad {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hrep : ∀ L ∈ B, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = line[ℝ, p, q])
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ B) (hbad : bad S L) :
    (L : Set ℝ²) =
      {u : ℝ² | u 0 = (Classical.choose hbad) 0} := by
  rcases Classical.choose_spec hbad with ⟨hpS, q, hqS, hpL, hqL, hpq, hx⟩
  obtain ⟨r, hrS, s, hsS, hrs, hLrs⟩ := hrep L hL
  have hpL' : Classical.choose hbad ∈ line[ℝ, r, s] := by
    rw [← hLrs]
    exact hpL
  have hqL' : q ∈ line[ℝ, r, s] := by
    rw [← hLrs]
    exact hqL
  have hline : line[ℝ, Classical.choose hbad, q] = line[ℝ, r, s] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hpL' hqL' hpq
  have hLrsSet : (L : Set ℝ²) = (line[ℝ, r, s] : Set ℝ²) :=
    congrArg (fun X : AffineSubspace ℝ ℝ² => (X : Set ℝ²)) hLrs
  have hlineSet :
      (line[ℝ, Classical.choose hbad, q] : Set ℝ²) =
        (line[ℝ, r, s] : Set ℝ²) :=
    congrArg (fun X : AffineSubspace ℝ ℝ² => (X : Set ℝ²)) hline
  exact hLrsSet.trans (hlineSet.symm.trans (vertical_line_eq hpq hx))

end ScratchErdos101Nonvertical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H1 := by
  intro η hη
  refine ⟨⌈2 / η⌉₊ + 1, ?_⟩
  intro S W0 W1 W2 W3 hN hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hcap B hBcard hB
  classical
  have hNpos : 0 < ⌈2 / η⌉₊ + 1 := by positivity
  have hSpos : 0 < S.card := hNpos.trans_le hN
  have hceil : 2 / η ≤ (⌈2 / η⌉₊ : ℝ) := Nat.le_ceil _
  have hNreal : ((⌈2 / η⌉₊ + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hN
  have hdens : 2 < η * (S.card : ℝ) := by
    have hceil_lt : (⌈2 / η⌉₊ : ℝ) < (S.card : ℝ) := by
      have hNreal' : (⌈2 / η⌉₊ : ℝ) + 1 ≤ (S.card : ℝ) := by
        simpa using hNreal
      linarith
    have hsmall : 2 / η < (S.card : ℝ) := hceil.trans_lt hceil_lt
    simpa [mul_comm] using (div_lt_iff₀ hη).mp hsmall
  have hmass : (S.card : ℝ) ≤ η / 2 * (S.card : ℝ) ^ 2 := by
    have hs : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    nlinarith
  have hrep : ∀ L ∈ B, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = line[ℝ, p, q] := by
    intro L hL
    have hdet :
        (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L) ∧
          ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := by
      simpa [EuclideanGeometry.linesWithPointsFor] using (hB L hL).1
    obtain ⟨r, hr, s, hs, hrs, hLs⟩ := hdet.1
    exact ⟨r, hr, s, hs, hrs, hLs.symm⟩
  let badSet : Finset (AffineSubspace ℝ ℝ²) :=
    B.filter (fun L => ScratchErdos101Nonvertical.bad S L)
  let good : Finset (AffineSubspace ℝ ℝ²) :=
    B.filter (fun L => ¬ ScratchErdos101Nonvertical.bad S L)
  let pOf : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : L ∈ badSet then
      Classical.choose (Finset.mem_filter.mp h).2
    else 0
  have hpOf_mem (L : AffineSubspace ℝ ℝ²) (hL : L ∈ badSet) : pOf L ∈ S := by
    dsimp [pOf]
    rw [dif_pos hL]
    exact (Classical.choose_spec (Finset.mem_filter.mp hL).2).1
  have hpOf_vertical (L : AffineSubspace ℝ ℝ²) (hL : L ∈ badSet) :
      (L : Set ℝ²) = {u : ℝ² | u 0 = (pOf L) 0} := by
    dsimp [pOf]
    rw [dif_pos hL]
    exact ScratchErdos101Nonvertical.eq_vertical_of_bad hrep
      (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2
  have hpOf_inj : Set.InjOn pOf (badSet : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have hvert₁ := hpOf_vertical L₁ hL₁
    have hvert₂ := hpOf_vertical L₂ hL₂
    have hcoord : (pOf L₁) 0 = (pOf L₂) 0 := congrArg (fun p : ℝ² => p 0) heq
    have hset : (L₁ : Set ℝ²) = L₂ := by
      rw [hvert₁, hvert₂, hcoord]
    exact SetLike.ext' hset
  have hbadcard : badSet.card ≤ S.card := by
    exact Finset.card_le_card_of_injOn pOf
      (by intro L hL; exact hpOf_mem L hL) hpOf_inj
  have hpart : good.card + badSet.card = B.card := by
    dsimp [good, badSet]
    have h := Finset.card_filter_add_card_filter_not (s := B)
      (p := fun L => ScratchErdos101Nonvertical.bad S L)
    rw [Nat.add_comm] at h
    exact h
  have hpartR : (good.card : ℝ) + (badSet.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast hpart
  have hbadR : (badSet.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hbadcard
  have hgoodcard : (η / 2) * (S.card : ℝ) ^ 2 ≤ good.card := by
    have hBreal : η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      exact_mod_cast hBcard
    nlinarith
  refine ⟨good, Finset.filter_subset _ _, hgoodcard, ?_⟩
  intro L hL p hpS q hqS hpL hqL hpq hx
  exact (Finset.mem_filter.mp hL).2 ⟨p, hpS, q, hqS, hpL, hqL, hpq, hx⟩

