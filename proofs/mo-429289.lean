import OMAStatements.S_mo_429289

open scoped Matrix
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp
  dsimp only
  set b := AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ)
  set P := Algebra.leftMulMatrix b p
  set Q := Algebra.leftMulMatrix b q
  have hdom : IsDomain (OMA.S_mo_429289.CycloInt n) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hn).prime
  have hPdet : P.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let r : OMA.S_mo_429289.CycloInt n := b.equivFun.symm v
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hv_ne
      have h1 : b.equivFun r = 0 := by rw [hr0, map_zero]
      rw [← b.equivFun.apply_symm_apply v]
      exact h1
    have hbr : ⇑(b.repr r) = v :=
      (b.equivFun_apply r).symm.trans (b.equivFun.apply_symm_apply v)
    have hpr : p * r = 0 :=
      b.equivFun.injective (by
        rw [b.equivFun_apply, map_zero, ← Algebra.leftMulMatrix_mulVec_repr, hbr, hv_mul])
    exact (mul_ne_zero hp hr_ne) hpr
  constructor
  · rintro ⟨u, rfl⟩
    let U := Algebra.leftMulMatrix b (u : OMA.S_mo_429289.CycloInt n)
    let V := Algebra.leftMulMatrix b (↑u⁻¹ : OMA.S_mo_429289.CycloInt n)
    have hUV : U * V = 1 := by
      change Algebra.leftMulMatrix b (u : OMA.S_mo_429289.CycloInt n) *
          Algebra.leftMulMatrix b (↑u⁻¹ : OMA.S_mo_429289.CycloInt n) = 1
      rw [← map_mul, Units.mul_inv, map_one]
    have hUdet_abs : U.det.natAbs = 1 := by
      have h1 : U.det.natAbs * V.det.natAbs = 1 := by
        rw [← Int.natAbs_mul, ← Matrix.det_mul, hUV, Matrix.det_one]
        rfl
      exact Nat.eq_one_of_mul_eq_one_right h1
    have hQeq : Q = P * U := by
      change Algebra.leftMulMatrix b (p * (u : OMA.S_mo_429289.CycloInt n)) = P * U
      rw [map_mul]
    constructor
    · intro i
      refine ⟨b.repr (u : OMA.S_mo_429289.CycloInt n) i, ?_⟩
      have hvec : P.adjugate *ᵥ ⇑(b.repr (p * (u : OMA.S_mo_429289.CycloInt n))) =
          P.det • ⇑(b.repr (u : OMA.S_mo_429289.CycloInt n)) := by
        rw [← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      exact congr_fun hvec i
    · rw [hQeq, Matrix.det_mul, Int.natAbs_mul, hUdet_abs, mul_one]
  · rintro ⟨hdiv, hdet⟩
    choose c hc using hdiv
    have hPc : P *ᵥ c = ⇑(b.repr q) := by
      have hmul : P.det • (P *ᵥ c) = P.det • ⇑(b.repr q) := by
        calc P.det • (P *ᵥ c)
            = P *ᵥ (P.det • c) := (Matrix.mulVec_smul P P.det c).symm
          _ = P *ᵥ (P.adjugate *ᵥ ⇑(b.repr q)) := by
              congr 1
              ext i
              exact (hc i).symm
          _ = (P * P.adjugate) *ᵥ ⇑(b.repr q) := Matrix.mulVec_mulVec _ _ _
          _ = (P.det • (1 : Matrix _ _ ℤ)) *ᵥ ⇑(b.repr q) := by rw [Matrix.mul_adjugate]
          _ = P.det • ⇑(b.repr q) := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      exact mul_left_cancel₀ hPdet (congr_fun hmul i)
    let u : OMA.S_mo_429289.CycloInt n := b.equivFun.symm c
    have hbu : ⇑(b.repr u) = c :=
      (b.equivFun_apply u).symm.trans (b.equivFun.apply_symm_apply c)
    have hpu : p * u = q :=
      b.equivFun.injective (by
        rw [b.equivFun_apply, b.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr, hbu, hPc])
    let U := Algebra.leftMulMatrix b u
    have hQeq : Q = P * U := by
      change Algebra.leftMulMatrix b q = P * U
      rw [← hpu, map_mul]
    have hUdet_abs : U.det.natAbs = 1 := by
      have h1 : P.det.natAbs * U.det.natAbs = P.det.natAbs * 1 := by
        calc P.det.natAbs * U.det.natAbs
            = (P.det * U.det).natAbs := (Int.natAbs_mul _ _).symm
          _ = Q.det.natAbs := by rw [hQeq, Matrix.det_mul]
          _ = P.det.natAbs := hdet
          _ = P.det.natAbs * 1 := (mul_one _).symm
      exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hPdet) h1
    have hUdet_sq : U.det * U.det = 1 := by
      have hpm : U.det = 1 ∨ U.det = -1 := by omega
      rcases hpm with h1 | h1 <;> rw [h1] <;> norm_num
    let v : OMA.S_mo_429289.CycloInt n :=
      b.equivFun.symm ((U.det • U.adjugate) *ᵥ ⇑(b.repr 1))
    have hbv : ⇑(b.repr v) = (U.det • U.adjugate) *ᵥ ⇑(b.repr 1) :=
      (b.equivFun_apply v).symm.trans (b.equivFun.apply_symm_apply _)
    have huv : u * v = 1 :=
      b.equivFun.injective (by
        rw [b.equivFun_apply, b.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr, hbv,
          Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
          hUdet_sq, one_smul, Matrix.one_mulVec])
    have hunit : IsUnit u := ⟨⟨u, v, huv, mul_comm u v ▸ huv⟩, rfl⟩
    exact ⟨hunit.unit, by simpa using hpu⟩
