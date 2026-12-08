import OMAStatements.S_arxiv_2206_05177

open MvPolynomial OMA.S_arxiv_2206_05177

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177.main := by
  intro N i hi f h
  have inj := IsFractionRing.injective (MvPolynomial (Fin N) Kqt)
    (FractionRing (MvPolynomial (Fin N) Kqt))
  have hne : ∀ p, eval (fun j : Fin N => if j.1 = i + 1 then 1 else 0) p ≠ 0 → emb N p ≠ 0 :=
    fun p hp h0 => hp (by rw [inj (h0.trans (map_zero _).symm)]; exact map_zero _)
  simp only [heckeT] at h
  rcases mul_eq_zero.1 (add_eq_left.1 h) with h | h
  · exact absurd h (div_ne_zero (hne _ (by simp)) (hne _ (by simp)))
  · exact inj (sub_eq_zero.1 h)
