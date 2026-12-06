import OMAStatements.S_mo_452110
import Mathlib

open scoped BigOperators

private noncomputable def minorPoly {K : Type*} [Field K] (m n k : ℕ)
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n) : MvPolynomial (Fin m × Fin n) K :=
  ((Matrix.of fun i j => MvPolynomial.X (i, j)).submatrix rows cols).det

private lemma minorPoly_ne_zero {K : Type*} [Field K] (m n k : ℕ)
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n) :
    minorPoly (K := K) m n k rows cols ≠ 0 := by
  classical
  let a : Fin m × Fin n → K := fun p =>
    if ∃ r : Fin k, rows r = p.1 ∧ cols r = p.2 then 1 else 0
  intro hzero
  have heval : MvPolynomial.eval a (minorPoly (K := K) m n k rows cols) = 0 := by
    rw [hzero, map_zero]
  have hdet : MvPolynomial.eval a (minorPoly (K := K) m n k rows cols) = 1 := by
    unfold minorPoly
    rw [RingHom.map_det]
    have hmat :
        ((MvPolynomial.eval a).mapMatrix
          ((Matrix.of fun i j => MvPolynomial.X (i, j)).submatrix rows cols)) =
        (1 : Matrix (Fin k) (Fin k) K) := by
      ext r₁ r₂
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.of_apply, MvPolynomial.eval_X, a, Matrix.one_apply]
      have hex : (∃ r : Fin k, rows r = rows r₁ ∧ cols r = cols r₂) ↔ r₁ = r₂ := by
        constructor
        · rintro ⟨r, hr1, hr2⟩
          have h1 : r = r₁ := rows.injective hr1
          have h2 : r = r₂ := cols.injective hr2
          exact h1.symm.trans h2
        · rintro rfl
          exact ⟨r₁, rfl, rfl⟩
      simp [hex]
    rw [hmat, Matrix.det_one]
  rw [hdet] at heval
  exact one_ne_zero heval

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  classical
  intro K _ _ m n
  let P : MvPolynomial (Fin m × Fin n) K :=
    ∏ k : Fin (m + 1), ∏ rows : Fin k.1 ↪ Fin m, ∏ cols : Fin k.1 ↪ Fin n,
      minorPoly (K := K) m n k.1 rows cols
  have hP : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun rows _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun cols _ => ?_
    exact minorPoly_ne_zero m n k.1 rows cols
  have hex : ∃ a : Fin m × Fin n → K, MvPolynomial.eval a P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext_iff.mpr fun a => by simpa using h a)
  rcases hex with ⟨a, ha⟩
  refine ⟨Matrix.of fun i j => a (i, j), ?_⟩
  intro k rows cols
  have hkm : k ≤ m := by
    simpa using Fintype.card_le_of_injective rows rows.injective
  let kf : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hkm⟩
  have hsub : MvPolynomial.eval a (minorPoly (K := K) m n kf.1 rows cols) =
      ((Matrix.of fun i j => a (i, j)).submatrix rows cols).det := by
    unfold minorPoly
    rw [RingHom.map_det]
    congr 1
    ext r₁ r₂
    simp
  rw [← hsub]
  intro hzero
  apply ha
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ kf) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ rows) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ cols) ?_
  exact hzero
