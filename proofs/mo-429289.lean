import OMAStatements.S_mo_429289
import Mathlib

open Matrix in
theorem OMA.assoc_aux {S ι : Type*} [CommRing S] [IsDomain S] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ S) (p q : S) (hp : p ≠ 0) :
    Associated p q ↔
      (∀ i, (Algebra.leftMulMatrix b p).det ∣
        ((Algebra.leftMulMatrix b p).adjugate *ᵥ b.repr q) i) ∧
        (Algebra.leftMulMatrix b q).det.natAbs = (Algebra.leftMulMatrix b p).det.natAbs := by
  have hdet : (Algebra.leftMulMatrix b p).det ≠ 0 := by
    rw [← Algebra.norm_eq_matrix_det b p]
    exact (Algebra.norm_ne_zero_iff_of_basis b).2 hp
  constructor
  · rintro ⟨u, rfl⟩
    constructor
    · intro i
      rw [← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      exact Dvd.intro _ rfl
    · rw [map_mul, Matrix.det_mul, Int.natAbs_mul]
      have hu : IsUnit (Algebra.leftMulMatrix b (u : S)).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (u.isUnit.map (Algebra.leftMulMatrix b))
      rw [Int.isUnit_iff_natAbs_eq.1 hu, mul_one]
  · rintro ⟨h1, h2⟩
    choose c hc using h1
    have hPc : (Algebra.leftMulMatrix b p) *ᵥ c = ⇑(b.repr q) := by
      have h3 : (Algebra.leftMulMatrix b p).det • ((Algebra.leftMulMatrix b p) *ᵥ c) =
          (Algebra.leftMulMatrix b p).det • (⇑(b.repr q)) := by
        calc (Algebra.leftMulMatrix b p).det • ((Algebra.leftMulMatrix b p) *ᵥ c)
            = (Algebra.leftMulMatrix b p) *ᵥ ((Algebra.leftMulMatrix b p).det • c) :=
              (Matrix.mulVec_smul _ _ _).symm
          _ = (Algebra.leftMulMatrix b p) *ᵥ
                ((Algebra.leftMulMatrix b p).adjugate *ᵥ ⇑(b.repr q)) := by
              congr 1
              funext i
              exact (hc i).symm
          _ = ((Algebra.leftMulMatrix b p) * (Algebra.leftMulMatrix b p).adjugate) *ᵥ
                ⇑(b.repr q) := Matrix.mulVec_mulVec _ _ _
          _ = (Algebra.leftMulMatrix b p).det • (⇑(b.repr q)) := by
              rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact smul_right_injective (ι → ℤ) hdet h3
    have hrepr : ⇑(b.repr (b.equivFun.symm c)) = c := b.equivFun.apply_symm_apply c
    have hq : p * b.equivFun.symm c = q := by
      have h4 : ⇑(b.repr (p * b.equivFun.symm c)) = ⇑(b.repr q) := by
        rw [← Algebra.leftMulMatrix_mulVec_repr, hrepr, hPc]
      exact b.repr.injective (DFunLike.coe_injective h4)
    have hU : IsUnit (Algebra.leftMulMatrix b (b.equivFun.symm c)).det := by
      rw [← hq, map_mul, Matrix.det_mul, Int.natAbs_mul] at h2
      rw [Int.isUnit_iff_natAbs_eq]
      have hpos : 0 < (Algebra.leftMulMatrix b p).det.natAbs := Int.natAbs_pos.2 hdet
      exact Nat.eq_of_mul_eq_mul_left hpos (h2.trans (mul_one _).symm)
    obtain ⟨V, hV⟩ := ((Matrix.isUnit_iff_isUnit_det _).2 hU).exists_right_inv
    have hunit : IsUnit (b.equivFun.symm c) := by
      refine IsUnit.of_mul_eq_one (b.equivFun.symm (V *ᵥ ⇑(b.repr 1))) ?_
      have hw : ⇑(b.repr (b.equivFun.symm (V *ᵥ ⇑(b.repr 1)))) = V *ᵥ ⇑(b.repr 1) :=
        b.equivFun.apply_symm_apply _
      have h5 : ⇑(b.repr (b.equivFun.symm c * b.equivFun.symm (V *ᵥ ⇑(b.repr 1)))) =
          ⇑(b.repr 1) := by
        rw [← Algebra.leftMulMatrix_mulVec_repr, hw, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      exact b.repr.injective (DFunLike.coe_injective h5)
    obtain ⟨u', hu'⟩ := hunit
    exact ⟨u', by rw [hu', hq]⟩

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp b P Q
  have hdom : IsDomain (OMA.S_mo_429289.CycloInt n) :=
    AdjoinRoot.isDomain_of_prime (Polynomial.cyclotomic.irreducible hn).prime
  exact OMA.assoc_aux b p q hp
