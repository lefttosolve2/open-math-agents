import OMAStatements.S_mo_429289

open Polynomial
open scoped Matrix

namespace OMA.Aux

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dvd_of_adj [IsDomain R] (b : Module.Basis ι R S) (r y : S)
    (hd : (Algebra.leftMulMatrix b r).det ≠ 0)
    (h : ∀ i, (Algebra.leftMulMatrix b r).det ∣
      ((Algebra.leftMulMatrix b r).adjugate *ᵥ b.repr y) i) : r ∣ y := by
  set P := Algebra.leftMulMatrix b r with hP
  set d := P.det
  set v : ι → R := fun i => Classical.choose (h i)
  have hv : d • v = P.adjugate *ᵥ b.repr y := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, v]
    exact (Classical.choose_spec (h i)).symm
  refine ⟨b.equivFun.symm v, ?_⟩
  have h1 : ⇑(b.repr (r * b.equivFun.symm v)) = P *ᵥ v := by
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    congr 1
    exact (b.equivFun_apply _).symm.trans (b.equivFun.apply_symm_apply v)
  have h2 : d • (P *ᵥ v) = d • ⇑(b.repr y) := by
    rw [← Matrix.mulVec_smul, hv, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h3 : P *ᵥ v = ⇑(b.repr y) := by
    funext i
    have := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hd this
  apply b.repr.injective
  ext i
  rw [h1, h3]

theorem adj_of_dvd (b : Module.Basis ι R S) (r y : S) (h : r ∣ y) :
    ∀ i, (Algebra.leftMulMatrix b r).det ∣
      ((Algebra.leftMulMatrix b r).adjugate *ᵥ b.repr y) i := by
  obtain ⟨z, rfl⟩ := h
  intro i
  rw [← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  exact ⟨_, rfl⟩

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp
  have : IsDomain (OMA.S_mo_429289.CycloInt n) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hn).prime
  intro b P Q
  have hdet : ∀ x : OMA.S_mo_429289.CycloInt n, (Algebra.leftMulMatrix b x).det = Algebra.norm ℤ x := fun x =>
    (Algebra.norm_eq_matrix_det b x).symm
  have hne : ∀ x : OMA.S_mo_429289.CycloInt n, x ≠ 0 → Algebra.norm ℤ x ≠ 0 := fun x hx h =>
    hx ((Algebra.norm_eq_zero_iff_of_basis b).mp h)
  show _ ↔ (∀ i, (Algebra.leftMulMatrix b p).det ∣ _) ∧
    (Algebra.leftMulMatrix b q).det.natAbs = (Algebra.leftMulMatrix b p).det.natAbs
  rw [hdet, hdet]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hdet]; exact adj_of_dvd b p _ ⟨u, rfl⟩
    · rw [map_mul, Int.natAbs_mul]
      have : IsUnit (Algebra.norm ℤ (u : OMA.S_mo_429289.CycloInt n)) := u.isUnit.map _
      rw [Int.isUnit_iff_natAbs_eq.mp this, mul_one]
  · rintro ⟨h1, h2⟩
    obtain ⟨z, rfl⟩ := dvd_of_adj b p q (by rw [hdet]; exact hne p hp) (by rw [hdet]; exact h1)
    rw [map_mul, Int.natAbs_mul] at h2
    have hz1 : (Algebra.norm ℤ z).natAbs = 1 := by
      have hp' : (Algebra.norm ℤ p).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hne p hp)
      have := h2
      nlinarith [Nat.pos_of_ne_zero hp']
    have hzu : IsUnit (Algebra.norm ℤ z) := Int.isUnit_iff_natAbs_eq.mpr hz1
    have hz : IsUnit z := by
      apply isUnit_of_dvd_one
      apply dvd_of_adj b z 1
      · rw [hdet]; exact hzu.ne_zero
      · intro i; rw [hdet]; exact hzu.dvd
    exact ⟨hz.unit, rfl⟩
