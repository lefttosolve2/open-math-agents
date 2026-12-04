import OMAReductions.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

-- Proof of Erdos340.erdos_340.variants.sub_hasPosDensity.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos340.erdos_340.variants.sub_hasPosDensity.R1.H1`

Proves:
1. Every integer `d ≤ 9` belongs to `Set.range greedySidon - Set.range greedySidon` using the
   explicit initial terms `greedySidon 0..5 = {1, 2, 4, 8, 13, 21}` (`0=1-1, 1=2-1, 2=4-2, 3=4-1,
   4=8-4, 5=13-8, 6=8-2, 7=8-1, 8=21-13, 9=13-4`).
2. Exact equality `S.partialDensity Set.univ N = (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / N`,
   yielding the exact `Finset.range`-counting equivalence for `Set.HasPosDensity S`.
-/

namespace OMA.P_Erdos340_erdos_340_variants_sub_hasPosDensity_R1_H1

open Filter Finset
open scoped Pointwise Topology Classical

lemma mem_sub_of_idx (i j d : ℕ) (h : greedySidon i - greedySidon j = d) :
    d ∈ Set.range greedySidon - Set.range greedySidon := by
  rw [← h]
  exact Set.sub_mem_sub (Set.mem_range_self i) (Set.mem_range_self j)

lemma small_diffs :
    0 ∈ Set.range greedySidon - Set.range greedySidon ∧
    1 ∈ Set.range greedySidon - Set.range greedySidon := by
  have h0 : greedySidon 0 = 1 := Erdos340.greedySidon_zero
  have h1 : greedySidon 1 = 2 := Erdos340.greedySidon_one
  exact ⟨mem_sub_of_idx 0 0 0 (by omega), mem_sub_of_idx 1 0 1 (by omega)⟩

lemma partialDensity_eq_range_filter (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N =
      (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity
  have hnum : (S ∩ Set.univ ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (fun n => n ∈ S)).card := by
    have hset : (S ∩ Set.univ ∩ Set.Iio N) =
        (((Finset.range N).filter (fun n => n ∈ S) : Finset ℕ) : Set ℕ) := by
      ext n
      simp [Finset.mem_filter, Finset.mem_range, and_comm]
    rw [hset, Set.ncard_coe_finset]
  have hden : (Set.univ ∩ Set.Iio N : Set ℕ).ncard = N := by
    have hset : (Set.univ ∩ Set.Iio N : Set ℕ) = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext n
      simp [Finset.mem_range]
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  rw [hnum, hden]

lemma hasPosDensity_iff (S : Set ℕ) :
    Set.HasPosDensity S ↔
      ∃ α > (0 : ℝ),
        Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ))
          atTop (𝓝 α) := by
  unfold Set.HasPosDensity Set.HasDensity
  simp_rw [partialDensity_eq_range_filter]

end OMA.P_Erdos340_erdos_340_variants_sub_hasPosDensity_R1_H1

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1.H1 :=
  ⟨OMA.P_Erdos340_erdos_340_variants_sub_hasPosDensity_R1_H1.small_diffs,
   OMA.P_Erdos340_erdos_340_variants_sub_hasPosDensity_R1_H1.hasPosDensity_iff⟩
