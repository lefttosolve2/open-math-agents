import OMAStatements.S_arxiv_2607_03020

-- Proof of arxiv-2607.03020: (r ++ l).prod = r.prod * l.prod is the conjugate
-- r.prod * (l.prod * r.prod) * r.prod⁻¹ of (l ++ r).prod ∈ K, and K is normal.

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_03020.main := by
  intro G _ K _ l r h
  rw [List.prod_append] at h ⊢
  have := ‹K.Normal›.conj_mem _ h r.prod
  simpa [mul_assoc] using this
