import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R4.H2.R1.H1`

Minimum-degree pruning of the triple family. Among subfamilies `X ⊆ T`, take one that
maximizes `|X| - δ n · (number of distinct first, second and third coordinates used by X)`,
with `δ = ρ/6`. If some triple of the maximizer had fewer than `δ n` triples sharing one of
its coordinates, deleting that coordinate fibre would raise the potential. The maximizer
keeps at least `ρ n² - 3 δ n²  = (ρ/2) n²` triples.
-/

namespace OMAProofR2H1R4H2R1H1

open EuclideanGeometry
open scoped Classical

/-- Minimum-degree pruning by maximizing `|X| - c * (number of coordinate values used)`. -/
lemma prune {α β : Type*} (proj : Fin 3 → α → β) (T : Finset α) (c B : ℝ) (hc : 0 ≤ c)
    (hB : ∀ k, ((T.image (proj k)).card : ℝ) ≤ B) :
    ∃ X ⊆ T, (T.card : ℝ) - c * (3 * B) ≤ X.card ∧
      ∀ e ∈ X, ∀ k, c ≤ ((X.filter (fun f => proj k f = proj k e)).card : ℝ) := by
  let g : Finset α → ℝ := fun X => (X.card : ℝ) - c * ∑ k, ((X.image (proj k)).card : ℝ)
  obtain ⟨X, hXmem, hmax⟩ := T.powerset.exists_max_image g ⟨T, Finset.mem_powerset_self T⟩
  have hXT : X ⊆ T := Finset.mem_powerset.mp hXmem
  refine ⟨X, hXT, ?_, ?_⟩
  · have h1 : g T ≤ g X := hmax T (Finset.mem_powerset_self T)
    have h2 : 0 ≤ c * ∑ k, ((X.image (proj k)).card : ℝ) :=
      mul_nonneg hc (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have h3 : ∑ k, ((T.image (proj k)).card : ℝ) ≤ 3 * B := by
      rw [Fin.sum_univ_three]; linarith [hB 0, hB 1, hB 2]
    have h4 := mul_le_mul_of_nonneg_left h3 hc
    simp only [g] at h1
    linarith
  · intro e he k
    by_contra hlt
    push Not at hlt
    set X' := X.filter (fun f => ¬ proj k f = proj k e) with hX'
    have hX'mem : X' ∈ T.powerset :=
      Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hXT)
    have hsplit : (X.filter (fun f => proj k f = proj k e)).card + X'.card = X.card :=
      Finset.card_filter_add_card_filter_not _
    have hle : ∀ j, (X'.image (proj j)).card ≤ (X.image (proj j)).card := fun j =>
      Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
    have hk : (X'.image (proj k)).card + 1 ≤ (X.image (proj k)).card := by
      have hsub : X'.image (proj k) ⊆ (X.image (proj k)).erase (proj k e) := by
        intro y hy
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hfX, hfe⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_erase.mpr ⟨hfe, Finset.mem_image_of_mem _ hfX⟩
      have hmem : proj k e ∈ X.image (proj k) := Finset.mem_image_of_mem _ he
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at this
      have hpos : 0 < (X.image (proj k)).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hsum : (∑ j, (X'.image (proj j)).card) + 1 ≤ ∑ j, (X.image (proj j)).card := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have h0 := hle 0
      have h1 := hle 1
      have h2 := hle 2
      fin_cases k <;> simp at hk <;> omega
    have hsumR : (∑ j, ((X'.image (proj j)).card : ℝ)) + 1 ≤ ∑ j, ((X.image (proj j)).card : ℝ) := by
      exact_mod_cast hsum
    have hsplitR : ((X.filter (fun f => proj k f = proj k e)).card : ℝ) + (X'.card : ℝ) =
        (X.card : ℝ) := by exact_mod_cast hsplit
    have hgX' : g X' ≤ g X := hmax X' hX'mem
    simp only [g] at hgX'
    have hm : c * ((∑ j, ((X'.image (proj j)).card : ℝ)) + 1) ≤
        c * ∑ j, ((X.image (proj j)).card : ℝ) := mul_le_mul_of_nonneg_left hsumR hc
    nlinarith

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1.H1 := by
  intro ρ hρ
  refine ⟨ρ / 2, ρ / 6, by positivity, by positivity, 0, ?_⟩
  intro V _ _ V0 V1 V2 _ _ _ _ _ _ T hT _ _
  let proj : Fin 3 → (V × V × V) → V := ![fun e => e.1, fun e => e.2.1, fun e => e.2.2]
  have hc : 0 ≤ ρ / 6 * (V.card : ℝ) := by positivity
  obtain ⟨X, hXT, hXcard, hXdeg⟩ := prune proj T (ρ / 6 * (V.card : ℝ)) (V.card : ℝ) hc
    (fun k => by
      first
        | exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_coe V)))
  refine ⟨X, hXT, ?_, ?_⟩
  · have e1 : ρ / 6 * (V.card : ℝ) * (3 * V.card) = ρ / 2 * (V.card : ℝ) ^ 2 := by ring
    linarith
  · intro e he
    have h0 := hXdeg e he 0
    have h1 := hXdeg e he 1
    have h2 := hXdeg e he 2
    simp only [proj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · convert h0 using 3
      all_goals first
        | exact Finset.filter_congr_decidable _ _ _
        | (ext f; simp only [Finset.mem_filter]; done)
        | (congr; done)
    · convert h1 using 3
      all_goals first
        | exact Finset.filter_congr_decidable _ _ _
        | (ext f; simp only [Finset.mem_filter]; done)
        | (congr; done)
    · convert h2 using 3
      all_goals first
        | exact Finset.filter_congr_decidable _ _ _
        | (ext f; simp only [Finset.mem_filter]; done)
        | (congr; done)

end OMAProofR2H1R4H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1.H1 := OMAProofR2H1R4H2R1H1.main
