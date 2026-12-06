import OMAStatements.S_mo_278981
import Mathlib

/-!
# Proof of MO 278981: Determinant of the realification of a Hermitian matrix

Proves `H.det.im = 0` from `Hᴴ = H`, and conjugates `(Hreal H).map Complex.ofReal` by the blockwise
2x2 basis change `U = ![![1, 1], ![I, -I]]` to `Matrix.fromBlocks (H.map conj) 0 0 H`, whose
determinant is `star H.det * H.det = (H.det.re) ^ 2`.
-/

open Complex Matrix OMA.S_mo_278981

theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H hH
  have hstar : star H.det = H.det := by
    rw [← Matrix.det_conjTranspose, hH.eq]
  have him : H.det.im = 0 := by
    have h1 : (star H.det).im = H.det.im := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  refine ⟨him, ?_⟩
  let U : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 1], ![Complex.I, -Complex.I]]
  let V : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • ![![1, -Complex.I], ![1, Complex.I]]
  let P : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ := fun p q => if p.1 = q.1 then U p.2 q.2 else 0
  let Q : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ := fun p q => if p.1 = q.1 then V p.2 q.2 else 0
  let A : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ := (Hreal H).map Complex.ofReal
  have hQP : Q * P = 1 := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Q, P, Matrix.one_apply, Prod.ext_iff]
    rw [Finset.sum_eq_single p1]
    · by_cases hpq : p1 = q1
      · subst hpq
        simp only [↓reduceIte, Fin.sum_univ_two, U, V, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        fin_cases p2 <;> fin_cases q2 <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
      · simp only [hpq, ↓reduceIte, mul_zero, Finset.sum_const_zero, false_and]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have hdetQP : Q.det * P.det = 1 := by
    rw [← Matrix.det_mul, hQP, Matrix.det_one]
  have hQAP : Q * A * P =
      fun p q => if p.2 = q.2 then (if p.2 = 0 then star (H p.1 q.1) else H p.1 q.1) else 0 := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Q, A, P, Matrix.map_apply, Hreal]
    rw [Finset.sum_eq_single q1]
    · simp only [↓reduceIte]
      have hinner : ∀ x : Fin 2,
          (∑ k : Fin m, ∑ b : Fin 2,
            (if p1 = k then V p2 b else 0) *
              ((![![(H k q1).re, -(H k q1).im], ![(H k q1).im, (H k q1).re]] b x : ℝ) : ℂ)) =
          ∑ b : Fin 2, V p2 b *
            ((![![(H p1 q1).re, -(H p1 q1).im], ![(H p1 q1).im, (H p1 q1).re]] b x : ℝ) : ℂ) := by
        intro x
        rw [Finset.sum_eq_single p1]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hp; exact (hp (Finset.mem_univ _)).elim
      have hsimp : (∑ x : Fin 2,
          (∑ k : Fin m, ∑ b : Fin 2,
            (if p1 = k then V p2 b else 0) *
              ((![![(H k q1).re, -(H k q1).im], ![(H k q1).im, (H k q1).re]] b x : ℝ) : ℂ)) *
          U x q2) =
        ∑ x : Fin 2, (∑ b : Fin 2, V p2 b *
          ((![![(H p1 q1).re, -(H p1 q1).im], ![(H p1 q1).im, (H p1 q1).re]] b x : ℝ) : ℂ)) * U x q2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        exact hinner x
      rw [hsimp]
      simp only [Fin.sum_univ_two, U, V, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def]
      fin_cases p2 <;> fin_cases q2 <;> simp <;>
        apply Complex.ext <;> simp [Complex.I_re, Complex.I_im] <;> ring
    · intro k _ hk
      simp [hk]
    · intro hq; exact (hq (Finset.mem_univ _)).elim
  let e : Fin m ⊕ Fin m ≃ Fin m × Fin 2 :=
    { toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
      invFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      left_inv := fun s => by rcases s with i | i <;> simp
      right_inv := fun ⟨p1, p2⟩ => by fin_cases p2 <;> simp }
  have hblocks : (Q * A * P).submatrix e e =
      Matrix.fromBlocks (H.map (starRingEnd ℂ)) 0 0 H := by
    ext s t
    rw [Matrix.submatrix_apply, hQAP]
    rcases s with i | i <;> rcases t with j | j <;>
      simp [e, Matrix.fromBlocks]
  have hdetA : A.det = (Q * A * P).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm A.det P.det, ← mul_assoc, hdetQP, one_mul]
  have hdetReidx : (Q * A * P).det = ((Q * A * P).submatrix e e).det := by
    have h := Matrix.det_reindex_self e.symm (Q * A * P)
    rw [Matrix.reindex_apply, Equiv.symm_symm] at h
    exact h.symm
  have hdetBlocks : ((Q * A * P).submatrix e e).det = (H.map (starRingEnd ℂ)).det * H.det := by
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂]
  have hdetMap : (H.map (starRingEnd ℂ)).det = star H.det := by
    change ((starRingEnd ℂ).mapMatrix H).det = star H.det
    rw [← RingHom.map_det]
    rfl
  have hdetComplex : (A.det : ℂ) = ((H.det.re ^ 2 : ℝ) : ℂ) := by
    set r : ℝ := H.det.re
    have hHre : H.det = (r : ℂ) := Complex.ext rfl (by simp [him])
    have hHsq : H.det * H.det = ((r ^ 2 : ℝ) : ℂ) := by
      rw [hHre]
      push_cast
      ring
    rw [hdetA, hdetReidx, hdetBlocks, hdetMap, hstar, hHsq]
  have hAreal : A.det = ((Hreal H).det : ℂ) := by
    simpa [A] using (RingHom.map_det (algebraMap ℝ ℂ) (Hreal H)).symm
  rw [hAreal] at hdetComplex
  exact Complex.ofReal_injective hdetComplex
