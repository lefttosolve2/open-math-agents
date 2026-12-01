import OMAStatements.S_arxiv_2610_39309

-- Proof of arxiv-2610.39309: if b = u + v with u, v ∈ S nonzero, then b * c = u * c + v * c with
-- u * c, v * c ∈ S, both nonzero in a domain since c ≠ 0; so b * c is not an atom.

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39309.main := by
  intro R _ _ S b c hb hc hb0 hc0 hnb hbc
  apply hnb
  refine ⟨hb0, fun u v hu hv huv => ?_⟩
  rcases hbc.2 (u * c) (v * c) (S.mul_mem hu hc) (S.mul_mem hv hc) (by rw [huv, add_mul]) with h | h
  · left; exact (mul_eq_zero.mp h).resolve_right hc0
  · right; exact (mul_eq_zero.mp h).resolve_right hc0
