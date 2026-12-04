import OMAStatements.S_mo_429289

namespace OMA.X_mo_429289

open scoped Matrix
open Polynomial

set_option maxHeartbeats 1000000 in
private theorem test {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [IsDomain A] (b : Module.Basis ι ℤ A) {p q : A} (hp : p ≠ 0) :
    Associated p q ↔
      (∀ i, (Algebra.leftMulMatrix b p).det ∣
        ((Algebra.leftMulMatrix b p).adjugate *ᵥ b.repr q) i) ∧
      (Algebra.leftMulMatrix b q).det.natAbs = (Algebra.leftMulMatrix b p).det.natAbs := by
  classical
  let f := Algebra.leftMulMatrix b
  change Associated p q ↔ (∀ i, (f p).det ∣ ((f p).adjugate *ᵥ b.repr q) i) ∧
    (f q).det.natAbs = (f p).det.natAbs
  have hdet : (f p).det ≠ 0 := by
    rw [show (f p).det = Algebra.norm ℤ p from (Algebra.norm_eq_matrix_det b p).symm]
    exact (Algebra.norm_ne_zero_iff_of_basis b).2 hp
  have hcoordinates (u : A) : f p *ᵥ b.repr u = b.repr (p * u) :=
    Algebra.leftMulMatrix_mulVec_repr b p u
  have hdiv : p ∣ q ↔ ∀ i, (f p).det ∣ ((f p).adjugate *ᵥ b.repr q) i := by
    constructor
    · rintro ⟨u, rfl⟩ i
      refine ⟨b.repr u i, ?_⟩
      have h : (f p).adjugate *ᵥ b.repr (p * u) =
          (f p).det • (b.repr u : ι → ℤ) := by
        rw [← hcoordinates u, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun h i
    · intro h
      choose v hv using h
      have hvec : (f p).adjugate *ᵥ b.repr q = (f p).det • v :=
        funext fun i => hv i
      have hmul : (f p).det • (b.repr q : ι → ℤ) = (f p).det • (f p *ᵥ v) := by
        calc
          _ = f p *ᵥ ((f p).adjugate *ᵥ b.repr q) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate,
              Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = _ := by rw [hvec, Matrix.mulVec_smul]
      have heq : (b.repr q : ι → ℤ) = f p *ᵥ v := by
        funext i
        exact mul_left_cancel₀ hdet (congrFun hmul i)
      refine ⟨b.equivFun.symm v, b.equivFun.injective ?_⟩
      change (b.repr q : ι → ℤ) = b.repr (p * b.equivFun.symm v)
      rw [← hcoordinates, heq]
      exact congrArg (fun x => f p *ᵥ x) (b.equivFun.apply_symm_apply v).symm
  constructor
  · rintro ⟨u, hu⟩
    have huv : IsUnit (f (u : A)) := u.isUnit.map f.toMonoidHom
    have hunat : (f (u : A)).det.natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp huv)
    refine ⟨hdiv.mp ⟨u, hu.symm⟩, ?_⟩
    rw [← hu, map_mul, Matrix.det_mul, Int.natAbs_mul, hunat, mul_one]
  · rintro ⟨hd, habs⟩
    obtain ⟨u, hu⟩ := hdiv.mpr hd
    have hpositive : 0 < (f p).det.natAbs := Int.natAbs_pos.mpr hdet
    have hunat : (f u).det.natAbs = 1 := by
      rw [hu, map_mul, Matrix.det_mul, Int.natAbs_mul] at habs
      exact Nat.eq_of_mul_eq_mul_left hpositive (habs.trans (mul_one _).symm)
    have hmatrix : IsUnit (f u) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Int.isUnit_iff_natAbs_eq.mpr hunat)
    obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hmatrix (b.equivFun 1)
    have hui : IsUnit u := by
      refine isUnit_iff_exists_inv.mpr ⟨b.equivFun.symm v, b.equivFun.injective ?_⟩
      change (b.repr (u * b.equivFun.symm v) : ι → ℤ) = b.equivFun 1
      rw [← Algebra.leftMulMatrix_mulVec_repr]
      change f u *ᵥ b.equivFun (b.equivFun.symm v) = b.equivFun 1
      rw [b.equivFun.apply_symm_apply]
      exact hv
    obtain ⟨unit, hunit⟩ := hui
    exact ⟨unit, by rw [hunit, hu]⟩

end OMA.X_mo_429289

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp
  letI : IsDomain (OMA.S_mo_429289.CycloInt n) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hn).prime
  exact OMA.X_mo_429289.test (AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ)) hp
