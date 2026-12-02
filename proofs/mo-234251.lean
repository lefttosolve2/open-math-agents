import OMAStatements.S_mo_234251
import Mathlib

namespace OMA.W235

noncomputable def pt (N : ℕ) (j : Fin N) : ℝ := ((j : ℝ) + 1) / (4 * ((N : ℝ) + 1))

lemma pt_pos (N : ℕ) (j : Fin N) : 0 < pt N j := by
  unfold pt; positivity

lemma pt_le (N : ℕ) (j : Fin N) : pt N j ≤ 1 / 4 := by
  unfold pt
  rw [div_le_iff₀ (by positivity)]
  have : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  nlinarith

lemma pt_inj (N : ℕ) (j k : Fin N) (h : pt N j = pt N k) : j = k := by
  unfold pt at h
  have hp : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
  rw [div_left_inj' hp.ne'] at h
  exact Fin.ext (by exact_mod_cast (by linarith : (j : ℝ) = k))

def pairs (N : ℕ) (j : Fin N) : Set ℝ := {pt N j, 1 - pt N j}

def rest (N : ℕ) : Set ℝ := Set.Icc 0 1 \ ⋃ j, pairs N j

def blk (N : ℕ) : Fin (N + 1) → Set ℝ := Fin.cases (rest N) (pairs N)

lemma pairs_sub (N : ℕ) (j : Fin N) : pairs N j ⊆ Set.Icc 0 1 := by
  have h1 := pt_pos N j; have h2 := pt_le N j
  intro x hx
  rcases hx with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith

lemma pairs_disj (N : ℕ) (j k : Fin N) (h : j ≠ k) : Disjoint (pairs N j) (pairs N k) := by
  rw [Set.disjoint_left]
  have h1 := pt_le N j; have h2 := pt_le N k
  have h3 := pt_pos N j; have h4 := pt_pos N k
  intro x hx hy
  simp only [pairs, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy
  · exact h (pt_inj N j k hy)
  · linarith
  · linarith
  · exact h (pt_inj N j k (by linarith))

lemma isPart (N : ℕ) : OMA.S_mo_234251.IsPartition (blk N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨0, ⟨⟨le_refl _, zero_le_one⟩, ?_⟩⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hj
      have h1 := pt_le N j; have h3 := pt_pos N j
      simp only [pairs, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with hj | hj <;> linarith
    · exact ⟨pt N j, by simp [blk, pairs]⟩
  · intro i k hik
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => exact absurd rfl hik
      | succ k =>
        simp only [blk, Fin.cases_zero, Fin.cases_succ, rest]
        exact Set.disjoint_sdiff_left.mono_right (Set.subset_iUnion (pairs N) k)
    | succ j =>
      induction k using Fin.cases with
      | zero =>
        simp only [blk, Fin.cases_zero, Fin.cases_succ, rest]
        exact (Set.disjoint_sdiff_left.mono_right (Set.subset_iUnion (pairs N) j)).symm
      | succ k =>
        simp only [blk, Fin.cases_succ]
        exact pairs_disj N j k (fun h => hik (by rw [h]))
  · apply Set.Subset.antisymm
    · intro x hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      induction i using Fin.cases with
      | zero => exact hi.1
      | succ j => exact pairs_sub N j hi
    · intro x hx
      rw [Set.mem_iUnion]
      by_cases h : x ∈ ⋃ j, pairs N j
      · rw [Set.mem_iUnion] at h
        obtain ⟨j, hj⟩ := h
        exact ⟨j.succ, hj⟩
      · exact ⟨0, hx, h⟩

end OMA.W235

open OMA.W235 in
theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * V)
  refine ⟨N + 1, blk N, isPart N, ?_⟩
  rw [Fin.sum_univ_succ]
  have hr : 0 ≤ sSup (blk N 0) - sInf (blk N 0) := by
    have hne : (blk N 0).Nonempty := (isPart N).1 0
    have hb : BddAbove (blk N 0) := ⟨1, fun x hx => hx.1.2⟩
    have hb' : BddBelow (blk N 0) := ⟨0, fun x hx => hx.1.1⟩
    obtain ⟨x, hx⟩ := hne
    linarith [csInf_le hb' hx, le_csSup hb hx]
  have hp : ∀ j : Fin N, 1 / 2 ≤ sSup (blk N j.succ) - sInf (blk N j.succ) := by
    intro j
    have h1 := pt_le N j
    simp only [blk, Fin.cases_succ, pairs]
    rw [csSup_pair, csInf_pair, max_eq_right (by linarith), min_eq_left (by linarith)]
    linarith
  have hs : (N : ℝ) * (1 / 2) ≤ ∑ j : Fin N, (sSup (blk N j.succ) - sInf (blk N j.succ)) := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
    simpa using this
  linarith
