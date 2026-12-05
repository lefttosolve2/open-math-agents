import OMAStatements.S_arxiv_2505_18108
import Mathlib

open OMA.S_arxiv_2505_18108 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c refined specialized
  have h : refined ≤ specialized := by
    show (⨅ m : Set.Icc 1 N, _) ≤ (⨅ m : Set.Icc 1 N, _)
    refine iInf_mono fun m => sup_le_sup_left ?_ _
    rw [Ideal.span_singleton_le_span_singleton]
    show Polynomial.eval₂ (Int.castRingHom R) (d : R) (Polynomial.cyclotomic (2 * m.val) ℤ) ∣
      Polynomial.eval₂ (Int.castRingHom R) (d : R) (Polynomial.X ^ (2 * m.val) - 1)
    obtain ⟨g, hg⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * m.val) ℤ
    rw [hg, Polynomial.eval₂_mul]
    exact Dvd.intro _ rfl
  exact ⟨h, Ideal.Quotient.factor_surjective h⟩
