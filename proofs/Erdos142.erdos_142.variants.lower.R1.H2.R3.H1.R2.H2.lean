import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H2:
-- Finite averaging step on [1, N] by grouping pairs (x, y) in U x A by x + N - y.
-- Credit: @jktcv2kz4f-cyber

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.H2 := by
  classical
  intro N hN A U hA hU
  let Hit : ℕ → Finset ℕ := fun k => U.filter (fun x => ∃ y ∈ A, x + N = y + k)
  have hsum : U.card * A.card ≤ ∑ k ∈ Finset.range (2 * N), (Hit k).card := by
    have hcount : ∀ x ∈ U, A.card ≤ ((Finset.range (2 * N)).filter (fun k => x ∈ Hit k)).card := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hU hx)
      apply Finset.card_le_card_of_injOn (fun y => x + N - y)
      · intro y hy
        have hyI := Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hy))
        rw [Finset.mem_coe, Finset.mem_filter]
        dsimp only
        refine ⟨Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, y, Finset.mem_coe.mp hy, by omega⟩⟩
      · intro y1 hy1 y2 hy2 heq
        have h1 := Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hy1))
        have h2 := Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hy2))
        dsimp at heq
        omega
    have hswap : (∑ k ∈ Finset.range (2 * N), (Hit k).card) =
        ∑ x ∈ U, ((Finset.range (2 * N)).filter (fun k => x ∈ Hit k)).card := by
      simp_rw [Finset.card_eq_sum_ones]
      have h1 : ∀ k ∈ Finset.range (2 * N), (∑ _x ∈ Hit k, (1 : ℕ)) =
          ∑ x ∈ U, if x ∈ Hit k then 1 else 0 := by
        intro k _
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp [Hit]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
    rw [hswap]
    calc U.card * A.card = ∑ _x ∈ U, A.card := by simp
      _ ≤ ∑ x ∈ U, ((Finset.range (2 * N)).filter (fun k => x ∈ Hit k)).card :=
          Finset.sum_le_sum hcount
  have hne : (Finset.range (2 * N)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (2 * N)) (fun k => (Hit k).card) hne
  have hbest : U.card * A.card ≤ 2 * N * (Hit k).card := by
    calc U.card * A.card ≤ ∑ j ∈ Finset.range (2 * N), (Hit j).card := hsum
      _ ≤ ∑ _j ∈ Finset.range (2 * N), (Hit k).card := Finset.sum_le_sum fun j hj => hmax j hj
      _ = 2 * N * (Hit k).card := by simp
  refine ⟨N, k, U \ Hit k, Finset.sdiff_subset, ?_, ?_⟩
  · have hpart : (U \ Hit k).card + (Hit k).card = U.card := by
      have hsub : Hit k ⊆ U := Finset.filter_subset _ _
      exact Finset.card_sdiff_add_card_eq_card hsub
    have hpartR : ((U \ Hit k).card : ℝ) + ((Hit k).card : ℝ) = (U.card : ℝ) := by
      exact_mod_cast hpart
    have hbestR : (U.card : ℝ) * (A.card : ℝ) ≤ 2 * (N : ℝ) * ((Hit k).card : ℝ) := by
      exact_mod_cast hbest
    have h2N : (0 : ℝ) < 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hdiv : (A.card : ℝ) / (2 * (N : ℝ)) * (U.card : ℝ) ≤ ((Hit k).card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2N]
      linarith
    linarith
  · intro x hx hnot
    have hxHit : x ∈ Hit k := by
      by_contra h
      exact hnot (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    exact (Finset.mem_filter.mp hxHit).2
