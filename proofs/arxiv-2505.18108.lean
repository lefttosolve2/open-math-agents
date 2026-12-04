import OMAStatements.S_arxiv_2505_18108

open OMA.S_arxiv_2505_18108

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c
  dsimp
  have h : adoIdeal (N := N) (adoRelations u x y w c) d (fun m => Polynomial.X ^ (2 * m) - 1) ≤
      adoIdeal (N := N) (adoRelations u x y w c) d (fun m => Polynomial.cyclotomic (2 * m) ℤ) := by
    unfold adoIdeal
    apply iInf_mono
    intro m
    apply sup_le_sup_left
    apply Ideal.span_singleton_le_span_singleton.mpr
    exact map_dvd (Polynomial.eval₂RingHom (Int.castRingHom R) (d : R))
      (Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * m.val) ℤ)
  exact ⟨h, Ideal.Quotient.factor_surjective h⟩
