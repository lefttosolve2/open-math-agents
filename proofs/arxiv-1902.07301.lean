import OMAStatements.S_arxiv_1902_07301
import Mathlib

open OMA.S_arxiv_1902_07301

lemma OMA.aux_1902 {P : Type} [PartialOrder P] (I : LowerSet P) (p : P) :
    Maximal (· ∈ row I) p ↔ Minimal (· ∉ I) p :=
  (setOfPred_minimal_antichain (· ∉ I)).maximal_mem_lowerClosure_iff_mem

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  intro P _ _ δ hδ I k hk hI
  haveI : DecidableEq (LowerSet P) := Classical.decEq _
  let w : LowerSet P → ℝ := fun J => ∑ i ∈ Finset.range k, if (row^[i]) I = J then (1:ℝ) else 0
  have hsum : ∀ f : LowerSet P → ℝ,
      ∑ J, w J * f J = ∑ i ∈ Finset.range k, f ((row^[i]) I) := by
    intro f
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h1 : ∑ J, w J = (k : ℝ) := by
    have h := hsum (fun _ => 1)
    simpa using h
  have hw := hδ w (fun J => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) (by
    intro p
    rw [hsum, hsum]
    have e : ∀ i, enter p ((row^[i]) I) = leave p ((row^[i+1]) I) := by
      intro i
      rw [Function.iterate_succ_apply']
      unfold enter leave
      by_cases h : Minimal (· ∉ (row^[i]) I) p
      · have h' := (OMA.aux_1902 _ p).mpr h
        rw [if_pos h, if_pos h']
      · have h' : ¬ Maximal (· ∈ row ((row^[i]) I)) p := fun hh => h ((OMA.aux_1902 _ p).mp hh)
        rw [if_neg h, if_neg h']
    have s1 := Finset.sum_range_succ (fun i => leave p ((row^[i]) I)) k
    have s2 := Finset.sum_range_succ' (fun i => leave p ((row^[i]) I)) k
    simp only [hI, Function.iterate_zero, id_eq] at s1 s2
    have s3 : ∑ i ∈ Finset.range k, enter p ((row^[i]) I)
        = ∑ i ∈ Finset.range k, leave p ((row^[i+1]) I) :=
      Finset.sum_congr rfl (fun i _ => e i)
    linarith)
  rw [hsum, h1] at hw
  rw [hw, mul_comm]
