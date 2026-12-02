import OMAStatements.S_mo_378708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  have key : (∑ v ∈ s, (α * v.1 + β * v.2)) = ∑ v ∈ s, -(α * v.1 + β * v.2) := by
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      have h1 := (hs v).1 (Finset.mem_coe.1 hv)
      refine Finset.mem_coe.2 ((hs _).2 ?_)
      simp only [Prod.fst_neg, Prod.snd_neg]
      linarith [h1]
    · intro v hv
      have h1 := (hs v).1 (Finset.mem_coe.1 hv)
      refine Finset.mem_coe.2 ((hs _).2 ?_)
      simp only [Prod.fst_neg, Prod.snd_neg]
      linarith [h1]
    · intro v _; simp
    · intro v _; simp
    · intro v _; simp only [Prod.fst_neg, Prod.snd_neg]; ring
  rw [Finset.sum_neg_distrib] at key
  linarith
