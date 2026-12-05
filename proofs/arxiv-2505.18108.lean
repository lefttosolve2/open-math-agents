import OMAStatements.S_arxiv_2505_18108
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c
  dsimp
  let rel : ℕ → Ideal R := fun m => OMA.S_arxiv_2505_18108.adoRelations u x y w c m
  let A : Set.Icc 1 N → Ideal R := fun m => rel m.1 ⊔
    Ideal.span {Polynomial.eval₂ (Int.castRingHom R) (d : R) (Polynomial.X ^ (2 * m.1) - 1)}
  let B : Set.Icc 1 N → Ideal R := fun m => rel m.1 ⊔
    Ideal.span {Polynomial.eval₂ (Int.castRingHom R) (d : R) (Polynomial.cyclotomic (2 * m.1) ℤ)}
  have hle : (⨅ m, A m) ≤ ⨅ m, B m := by
    refine le_iInf fun m => le_trans (iInf_le A m) ?_
    apply sup_le_sup_left
    apply Ideal.span_le.2
    rintro z ⟨rfl⟩
    obtain ⟨q, hq⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * m.1) ℤ
    apply Ideal.mem_span_singleton.mpr
    refine ⟨Polynomial.eval₂ (Int.castRingHom R) (d : R) q, ?_⟩
    rw [hq]
    simp [map_mul]
  refine ⟨hle, ?_⟩
  exact Ideal.Quotient.factor_surjective hle
