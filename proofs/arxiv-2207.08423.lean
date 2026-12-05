import OMAStatements.S_arxiv_2207_08423
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b hn hm hh ha hb
  unfold OMA.S_arxiv_2207_08423.kernel
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hne : h ≠ 0 := ne_of_gt hh
  have symm (x : ℝ) :
      OMA.S_arxiv_2207_08423.legendre k x = (-1 : ℝ)^k *
        OMA.S_arxiv_2207_08423.legendre k (1-x) := by
    unfold OMA.S_arxiv_2207_08423.legendre
    simpa using (Polynomial.shiftedLegendre_eval_symm k (1-x))
  have e1 : 1 - (h-a)/(2*h) = (h+a)/(2*h) := by field_simp [hne]; ring
  have e2 : 1 - (h+b)/(2*h) = (h-b)/(2*h) := by field_simp [hne]; ring
  have e3 : 1 - (h-b)/(2*h) = (h+b)/(2*h) := by field_simp [hne]; ring
  have e4 : 1 - (h+a)/(2*h) = (h-a)/(2*h) := by field_simp [hne]; ring
  have ha' := symm ((h-a)/(2*h))
  have hb' := symm ((h+b)/(2*h))
  have hc' := symm ((h-b)/(2*h))
  have hd' := symm ((h+a)/(2*h))
  rw [e1] at ha'
  rw [e2] at hb'
  rw [e3] at hc'
  rw [e4] at hd'
  rw [ha', hb', hc', hd']
  ring_nf
  simp [← pow_add]
  norm_num
