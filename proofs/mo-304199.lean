import OMAStatements.S_mo_304199
import Mathlib

open Ideal

theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ _ V p ℓ hp hc hℓ
  let S := R ⧸ V
  have hn : ℓ ≠ 0 := by
    intro h
    subst ℓ
    exact hp.ne_one (by simpa using hc)
  letI : NeZero ℓ := ⟨hn⟩
  have hzero : (ℓ : S) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk V)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hℓ
  letI : CharP S (ringChar S) := ringChar.charP S
  have hdvd : ringChar S ∣ ℓ := ringChar.dvd hzero
  letI : Algebra (ZMod ℓ) S := (ZMod.castHom hdvd S).toAlgebra
  letI : IsScalarTower ℤ (ZMod ℓ) S :=
    IsScalarTower.of_algebraMap_eq (by intro x; simp [RingHom.algebraMap_toAlgebra])
  haveI : Module.Finite ℤ S := inferInstance
  haveI : Module.Finite (ZMod ℓ) S := Module.Finite.of_restrictScalars_finite ℤ (ZMod ℓ) S
  haveI : Finite S := Module.finite_of_finite (ZMod ℓ)
  letI : Fintype S := Fintype.ofFinite S
  change Nat.card S ≠ 0 ∧ (Nat.card S).Coprime p
  constructor
  · exact Nat.card_ne_zero.2 ⟨inferInstance,inferInstance⟩
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨s, hs⟩ := exists_prime_addOrderOf_dvd_card p (by simpa [Nat.card_eq_fintype_card] using h)
    have hsm : ℓ • s = 0 := by rw [nsmul_eq_mul, hzero, zero_mul]
    have hsℓ := addOrderOf_dvd_of_nsmul_eq_zero hsm
    rw [hs] at hsℓ
    exact (hp.coprime_iff_not_dvd.1 hc) hsℓ
