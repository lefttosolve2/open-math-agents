import OMAStatements.S_arxiv_2404_05306
import Mathlib

open OMA.S_arxiv_2404_05306

/- Formalization of the factorization criterion in Theorem 3.4 of
Drton, Henckel, Hollering and Misra, arXiv:2404.05306. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05306.main := by
  classical
  intro n k m E _ _ i j K _ _ _ _ f _ hfac
  have vanishes (t : Parameters E → ℝ) :
      ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det = 0 ↔
        ∃ l, MvPolynomial.eval t (f l) = 0 := by
    have ev := congrArg (MvPolynomial.eval t) hfac
    rw [RingHom.map_det, map_prod] at ev
    change ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det =
      ∏ l, MvPolynomial.eval t (f l) at ev
    simp [ev, Finset.prod_eq_zero_iff]
  ext A
  constructor
  · rintro ⟨hpos, ⟨t, rfl⟩, hdet⟩
    obtain ⟨l, hl⟩ := (vanishes t).mp hdet
    exact ⟨Set.mem_iUnion.mpr ⟨l, t, hl, rfl⟩, hpos⟩
  · rintro ⟨h, hpos⟩
    obtain ⟨l, t, hl, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨hpos, ⟨t, rfl⟩, (vanishes t).mpr ⟨l, hl⟩⟩
