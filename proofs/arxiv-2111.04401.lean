import OMAStatements.S_arxiv_2111_04401
import Mathlib

theorem OMA.aux_support {n : ℕ} (B : Fin n → ℝ → ℝ) (w : ℝ → ℝ) (T : Set (Fin n))
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, w x ≠ 0 → ∃ i ∈ T, B i x ≠ 0) :
    tsupport ((Set.Icc (0:ℝ) 1).indicator w) ⊆
      ⋃ i ∈ T, tsupport ((Set.Icc (0:ℝ) 1).indicator (B i)) := by
  have hsub : Function.support ((Set.Icc (0:ℝ) 1).indicator w) ⊆
      ⋃ i ∈ T, Function.support ((Set.Icc (0:ℝ) 1).indicator (B i)) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hxI : x ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hxI] at hx
      obtain ⟨i, hiT, hi⟩ := h x hxI hx
      refine Set.mem_biUnion hiT ?_
      rw [Function.mem_support, Set.indicator_of_mem hxI]
      exact hi
    · rw [Set.indicator_of_notMem hxI] at hx
      exact absurd rfl hx
  have hfin : T.Finite := Set.toFinite T
  calc tsupport ((Set.Icc (0:ℝ) 1).indicator w)
      = closure (Function.support ((Set.Icc (0:ℝ) 1).indicator w)) := rfl
    _ ⊆ closure (⋃ i ∈ T, Function.support ((Set.Icc (0:ℝ) 1).indicator (B i))) :=
        closure_mono hsub
    _ = ⋃ i ∈ T, closure (Function.support ((Set.Icc (0:ℝ) 1).indicator (B i))) :=
        hfin.closure_biUnion _
    _ = ⋃ i ∈ T, tsupport ((Set.Icc (0:ℝ) 1).indicator (B i)) := rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  intro n m cells B smooth hc hpoly hsm hsum wB wQ
  have hwB : ∀ x, wB x = ∑ i ∈ smooth, B i x := fun x => rfl
  have hwQ : ∀ x, wQ x = 1 - ∑ i ∈ smooth, B i x := fun x => rfl
  have h1 : ContDiffOn ℝ 1 wB (Set.Icc 0 1) := by
    show ContDiffOn ℝ 1 (fun x => ∑ i ∈ smooth, B i x) (Set.Icc 0 1)
    exact ContDiffOn.sum (fun i hi => hsm i hi)
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ContDiffOn ℝ 1 (fun x => (1:ℝ) - wB x) (Set.Icc 0 1)
    exact contDiffOn_const.sub h1
  · intro j
    choose p hp using fun i => hpoly i j
    refine ⟨∑ i ∈ smooth, p i, ?_⟩
    intro x hx
    show wB x = Polynomial.eval x (∑ i ∈ smooth, p i)
    rw [hwB, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun i _ => hp i hx
  · intro j
    choose p hp using fun i => hpoly i j
    refine ⟨1 - ∑ i ∈ smooth, p i, ?_⟩
    intro x hx
    show wQ x = Polynomial.eval x (1 - ∑ i ∈ smooth, p i)
    rw [hwQ, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hp i hx
  · apply OMA.aux_support
    intro x hx hne
    rw [hwB] at hne
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨i, Finset.mem_coe.mpr hi, hne'⟩
  · apply OMA.aux_support
    intro x hx hne
    have hs := Finset.sum_add_sum_compl smooth (fun i => B i x)
    rw [hsum x hx] at hs
    have hq : wQ x = ∑ i ∈ smoothᶜ, B i x := by rw [hwQ]; linarith
    rw [hq] at hne
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨i, Finset.mem_coe.mpr hi, hne'⟩
  · intro x hx
    show wB x + (1 - wB x) = 1
    ring
