import OMAStatements.S_arxiv_2505_18108
import Mathlib

/-!
The cyclotomic polynomial of index `2 * m` divides `X ^ (2 * m) - 1`, and evaluation at `d` keeps
divisibility. So at each level the principal ideal used for the refined ideal lies in the one used
for the specialized ideal, and the same holds for the joins with the common relations and for the
intersections over all levels. The map between quotients induced by an inclusion of ideals is
surjective.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c
  have h : OMA.S_arxiv_2505_18108.adoIdeal (N := N)
      (OMA.S_arxiv_2505_18108.adoRelations u x y w c) d
        (fun m => Polynomial.X ^ (2 * m) - 1) ≤
      OMA.S_arxiv_2505_18108.adoIdeal (N := N)
        (OMA.S_arxiv_2505_18108.adoRelations u x y w c) d
        (fun m => Polynomial.cyclotomic (2 * m) ℤ) := by
    unfold OMA.S_arxiv_2505_18108.adoIdeal
    refine iInf_mono fun m => sup_le_sup_left ?_ _
    rw [Ideal.span_singleton_le_span_singleton]
    exact Polynomial.eval₂_dvd _ _ (Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * m.val) ℤ)
  exact ⟨h, Ideal.Quotient.factor_surjective h⟩
