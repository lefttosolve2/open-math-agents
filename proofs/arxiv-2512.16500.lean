import OMAStatements.S_arxiv_2512_16500
import Mathlib

open OMA.S_arxiv_2512_16500 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x₀ x₀' y₀ k hk s
  ext v
  simp only [Set.mem_preimage, filtration, Set.mem_setOf_eq]
  constructor
  · intro h n hn p'
    rw [← Finsupp.mapDomain_comp]
    exact h n hn (fun i => k.val (p' i))
  · intro h n hn p
    choose p' hp' using fun i => hk (p i)
    obtain rfl : p = fun i => k.val (p' i) := funext fun i => (hp' i).symm
    have h1 := h n hn p'
    rw [← Finsupp.mapDomain_comp] at h1
    exact h1
