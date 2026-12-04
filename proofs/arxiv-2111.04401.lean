import OMAStatements.S_arxiv_2111_04401

open Set Finset Function
open scoped BigOperators

namespace OMA.X_arxiv_2111_04401

open OMA.S_arxiv_2111_04401

theorem support_weight {n : ℕ} (B : Fin n → ℝ → ℝ)
    (s : Finset (Fin n)) (I : Set ℝ) :
    tsupport (I.indicator (partitionWeight B s)) ⊆
      ⋃ i ∈ (↑s : Set (Fin n)), tsupport (I.indicator (B i)) := by
  classical
  apply closure_minimal _ (isClosed_biUnion_finset fun _ _ => isClosed_closure)
  intro x hx
  by_contra hout
  have hzero (i : Fin n) (hi : i ∈ s) : I.indicator (B i) x = 0 := by
    by_contra hne
    exact hout (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, subset_closure hne⟩⟩)
  change I.indicator (partitionWeight B s) x ≠ 0 at hx
  apply hx
  by_cases hxI : x ∈ I
  · rw [indicator_of_mem hxI, partitionWeight]
    exact Finset.sum_eq_zero fun i hi => by
      simpa only [indicator_of_mem hxI] using hzero i hi
  · exact indicator_of_notMem hxI _

theorem polynomial_weight {n m : ℕ} (cells : Fin m → Set ℝ) (B : Fin n → ℝ → ℝ)
    (s : Finset (Fin n)) (hpoly : ∀ i, PolynomialOnCells cells (B i)) :
    PolynomialOnCells cells (partitionWeight B s) := by
  intro j
  choose p hp using fun i => hpoly i j
  refine ⟨∑ i ∈ s, p i, fun x hx => ?_⟩
  change (∑ i ∈ s, B i x) = (∑ i ∈ s, p i).eval x
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => hp i hx

end OMA.X_arxiv_2111_04401

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  classical
  intro n m cells B smooth hcells hpoly hdiff hunity
  let I := Set.Icc (0 : ℝ) 1
  let wB := OMA.S_arxiv_2111_04401.partitionWeight B smooth
  have hdB : ContDiffOn ℝ 1 wB I := ContDiffOn.sum hdiff
  have hpB := OMA.X_arxiv_2111_04401.polynomial_weight cells B smooth hpoly
  have hcomp : EqOn (fun x => 1 - wB x)
      (OMA.S_arxiv_2111_04401.partitionWeight B smoothᶜ) I := by
    intro x hx
    have h := smooth.sum_compl_add_sum (fun i => B i x)
    rw [hunity x hx] at h
    change 1 - (∑ i ∈ smooth, B i x) = ∑ i ∈ smoothᶜ, B i x
    linarith
  have hind : I.indicator (fun x => 1 - wB x) =
      I.indicator (OMA.S_arxiv_2111_04401.partitionWeight B smoothᶜ) := by
    funext x
    by_cases hx : x ∈ I
    · simpa only [indicator_of_mem hx] using hcomp hx
    · simp only [indicator_of_notMem hx]
  refine ⟨hdB, contDiffOn_const.sub hdB, hpB, ?_,
    OMA.X_arxiv_2111_04401.support_weight B smooth I, ?_, ?_⟩
  · intro j
    obtain ⟨p, hp⟩ := hpB j
    refine ⟨1 - p, fun x hx => ?_⟩
    change 1 - wB x = (1 - p).eval x
    rw [Polynomial.eval_sub, Polynomial.eval_one]
    exact congrArg (fun y : ℝ => 1 - y) (hp hx)
  · change tsupport (I.indicator (fun x => 1 - wB x)) ⊆ _
    rw [hind]
    exact OMA.X_arxiv_2111_04401.support_weight B smoothᶜ I
  · intro x _
    change wB x + (1 - wB x) = 1
    ring
