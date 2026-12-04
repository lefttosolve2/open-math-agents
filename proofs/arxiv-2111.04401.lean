import OMAStatements.S_arxiv_2111_04401
import Mathlib

namespace OMA.D211144

open Finset Set Function OMA.S_arxiv_2111_04401

lemma tsupport_fsum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) :
    tsupport (∑ i ∈ s, g i) ⊆ ⋃ i ∈ (↑s : Set ι), tsupport (g i) := by
  apply closure_minimal
  · intro x hx
    have hx' : ∑ i ∈ s, g i x ≠ 0 := by simpa [Finset.sum_apply] using hx
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    exact Set.mem_biUnion (Finset.mem_coe.mpr hi) (subset_tsupport _ hne)
  · exact Set.Finite.isClosed_biUnion s.finite_toSet (fun i _ => isClosed_tsupport _)

lemma ind_sum {ι : Type*} (U : Set ℝ) (s : Finset ι) (g : ι → ℝ → ℝ) :
    U.indicator (∑ i ∈ s, g i) = ∑ i ∈ s, U.indicator (g i) := by
  funext x
  by_cases hx : x ∈ U <;> simp [hx, Finset.sum_apply]

theorem key_main : type_of% @OMA.S_arxiv_2111_04401.main := by
  intro n m cells B smooth hcells hpoly hsm hsum wB wQ
  have hwB : wB = ∑ i ∈ smooth, B i := by
    funext x; simp [wB, partitionWeight, Finset.sum_apply]
  have hwBc : ContDiffOn ℝ 1 wB (Icc 0 1) := by
    exact ContDiffOn.sum (fun i hi => hsm i hi)
  have hcompl : ∀ x ∈ Icc (0:ℝ) 1, wQ x = ∑ i ∈ smoothᶜ, B i x := by
    intro x hx
    simp only [wQ, wB, partitionWeight]
    rw [← hsum x hx, ← Finset.sum_add_sum_compl smooth (fun i => B i x)]
    ring
  refine ⟨hwBc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_const.sub hwBc
  · intro j
    choose p hp using fun i => hpoly i j
    refine ⟨∑ i ∈ smooth, p i, fun x hx => ?_⟩
    simp only [wB, partitionWeight, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl (fun i _ => hp i hx)
  · intro j
    choose p hp using fun i => hpoly i j
    refine ⟨1 - ∑ i ∈ smooth, p i, fun x hx => ?_⟩
    simp only [wQ, wB, partitionWeight, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_finset_sum]
    rw [Finset.sum_congr rfl (fun i _ => hp i hx)]
  · rw [hwB, ind_sum]
    exact tsupport_fsum smooth _
  · have : (Icc (0:ℝ) 1).indicator wQ = (Icc (0:ℝ) 1).indicator (∑ i ∈ smoothᶜ, B i) := by
      apply Set.indicator_congr
      intro x hx
      rw [hcompl x hx, Finset.sum_apply]
    rw [this, ind_sum]
    exact tsupport_fsum smoothᶜ _
  · intro x _
    simp only [wQ]
    ring

end OMA.D211144

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := OMA.D211144.key_main
