import OMAStatements.S_mo_309526
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MO309526Proof

open scoped BigOperators
open OMA.S_mo_309526

/-! ## Section 1: The discrete dyadic circle `ℤ[1/2]/ℤ` and its odd multiplication automorphisms -/

private def DyadicSub : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ (k : ℕ) (m : ℤ), q = (m : ℚ) / (2 : ℚ) ^ k}
  zero_mem' := ⟨0, 0, by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨k₁, m₁, rfl⟩ ⟨k₂, m₂, rfl⟩
    refine ⟨k₁ + k₂, m₁ * 2 ^ k₂ + m₂ * 2 ^ k₁, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  neg_mem' := by
    rintro _ ⟨k, m, rfl⟩
    exact ⟨k, -m, by push_cast; ring⟩

private def IntInDyadic : AddSubgroup DyadicSub where
  carrier := {d : DyadicSub | ∃ z : ℤ, d.1 = (z : ℚ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, by change _ + _ = _; rw [hz₁, hz₂]; push_cast; rfl⟩
  neg_mem' := by
    rintro _ ⟨z, hz⟩
    exact ⟨-z, by change -_ = _; rw [hz]; push_cast; rfl⟩

private abbrev N0 : Type := DyadicSub ⧸ IntInDyadic

private def mkDyadic (k : ℕ) (m : ℤ) : N0 :=
  QuotientAddGroup.mk ⟨(m : ℚ) / (2 : ℚ) ^ k, ⟨k, m, rfl⟩⟩

private lemma mkDyadic_eq_iff (k₁ k₂ : ℕ) (m₁ m₂ : ℤ) :
    mkDyadic k₁ m₁ = mkDyadic k₂ m₂ ↔
      ∃ z : ℤ, (m₁ : ℚ) / (2 : ℚ) ^ k₁ - (m₂ : ℚ) / (2 : ℚ) ^ k₂ = (z : ℚ) := by
  rw [mkDyadic, mkDyadic, QuotientAddGroup.eq]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    have h : -((m₁ : ℚ) / (2 : ℚ) ^ k₁) + (m₂ : ℚ) / (2 : ℚ) ^ k₂ = (z : ℚ) := hz
    push_cast
    linarith
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    change -((m₁ : ℚ) / (2 : ℚ) ^ k₁) + (m₂ : ℚ) / (2 : ℚ) ^ k₂ = ((-z : ℤ) : ℚ)
    push_cast
    linarith

private lemma odd_isCoprime_two_pow {p : ℕ} (hp : p % 2 = 1) (k : ℕ) :
    IsCoprime (p : ℤ) ((2 : ℤ) ^ k) := by
  refine IsCoprime.pow_right ⟨1, -((p / 2 : ℕ) : ℤ), ?_⟩
  have hp2 : p = 2 * (p / 2) + 1 := by omega
  have hz : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hp2
  linarith

private lemma odd_nat_coprime_two_pow {p : ℕ} (hp : p % 2 = 1) (k : ℕ) :
    Nat.Coprime p (2 ^ k) := by
  refine Nat.Coprime.pow_right k ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  omega

private def scaleDyadicHom (p : ℕ) : DyadicSub →+ DyadicSub where
  toFun d := ⟨(p : ℚ) * d.1, by
    rcases d.2 with ⟨k, m, hm⟩
    exact ⟨k, (p : ℤ) * m, by rw [hm]; push_cast; ring⟩⟩
  map_zero' := by ext; simp
  map_add' a b := Subtype.ext (mul_add (p : ℚ) a.1 b.1)

private def scaleN0Hom (p : ℕ) : N0 →+ N0 :=
  QuotientAddGroup.map IntInDyadic IntInDyadic (scaleDyadicHom p) (by
    rintro d ⟨z, hz⟩
    exact ⟨(p : ℤ) * z, by change (p : ℚ) * d.1 = _; rw [hz]; push_cast; rfl⟩)

private lemma scaleN0Hom_mkDyadic (p k : ℕ) (m : ℤ) :
    scaleN0Hom p (mkDyadic k m) = mkDyadic k ((p : ℤ) * m) := by
  apply QuotientAddGroup.eq.mpr
  refine ⟨0, ?_⟩
  change -((p : ℚ) * ((m : ℚ) / (2 : ℚ) ^ k)) +
    (((p : ℤ) * m : ℤ) : ℚ) / (2 : ℚ) ^ k = ((0 : ℤ) : ℚ)
  push_cast
  ring

private noncomputable def scaleN0Aut (p : ℕ) (hp : p % 2 = 1) : AddAut N0 :=
  AddEquiv.ofBijective (scaleN0Hom p) ⟨by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨q, k, m, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    change scaleN0Hom p (mkDyadic k m) = 0 at hx
    rw [scaleN0Hom_mkDyadic] at hx
    have h0 : ∃ z : ℤ, (((p : ℤ) * m : ℤ) : ℚ) / (2 : ℚ) ^ k = (z : ℚ) := by
      have hm := (QuotientAddGroup.eq_zero_iff _).mp hx
      exact hm
    rcases h0 with ⟨z, hz⟩
    have h2 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    have hzq : (((p : ℤ) * m : ℤ) : ℚ) = ((z * (2 : ℤ) ^ k : ℤ) : ℚ) := by
      field_simp at hz
      push_cast at hz ⊢
      linarith
    have hzi : (p : ℤ) * m = z * (2 : ℤ) ^ k := Int.cast_injective hzq
    have hdvd : ((2 : ℤ) ^ k) ∣ (p : ℤ) * m := ⟨z, by linarith⟩
    have hm_dvd : ((2 : ℤ) ^ k) ∣ m :=
      (odd_isCoprime_two_pow hp k).symm.dvd_of_dvd_mul_left hdvd
    rcases hm_dvd with ⟨w, rfl⟩
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨w, ?_⟩
    change (((2 : ℤ) ^ k * w : ℤ) : ℚ) / (2 : ℚ) ^ k = (w : ℚ)
    push_cast
    field_simp,
  by
    intro y
    obtain ⟨⟨q, k, m, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    rcases odd_isCoprime_two_pow hp k with ⟨u, v, huv⟩
    refine ⟨mkDyadic k (u * m), ?_⟩
    change scaleN0Hom p (mkDyadic k (u * m)) = mkDyadic k m
    rw [scaleN0Hom_mkDyadic, mkDyadic_eq_iff]
    refine ⟨-v * m, ?_⟩
    have h2 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    have huvq : (u : ℚ) * (p : ℚ) + (v : ℚ) * (2 : ℚ) ^ k = 1 := by
      exact_mod_cast huv
    field_simp
    push_cast
    linear_combination (m : ℚ) * huvq⟩

private noncomputable def scaleUnit (p : ℕ) (hp : p % 2 = 1) : (AddMonoid.End N0)ˣ where
  val := (scaleN0Aut p hp).toAddMonoidHom
  inv := (scaleN0Aut p hp).symm.toAddMonoidHom
  val_inv := AddMonoidHom.ext (scaleN0Aut p hp).apply_symm_apply
  inv_val := AddMonoidHom.ext (scaleN0Aut p hp).symm_apply_apply

private lemma scaleUnit_apply (p : ℕ) (hp : p % 2 = 1) (x : N0) :
    (scaleUnit p hp : AddMonoid.End N0) x = scaleN0Hom p x := rfl

private lemma scaleUnit_inv_apply (p : ℕ) (hp : p % 2 = 1) (x : N0) :
    (((scaleUnit p hp)⁻¹ : (AddMonoid.End N0)ˣ) : AddMonoid.End N0) x =
      (scaleN0Aut p hp).symm x := rfl

private lemma scaleUnit_comm (p q : ℕ) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    Commute (scaleUnit p hp) (scaleUnit q hq) := by
  apply Units.ext; ext x
  obtain ⟨⟨_, k, m, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  change scaleN0Hom p (scaleN0Hom q (mkDyadic k m)) = scaleN0Hom q (scaleN0Hom p (mkDyadic k m))
  simp only [scaleN0Hom_mkDyadic]
  congr 1
  ring

private lemma comm3_zpow {M : Type*} [Group M] {u1 u2 u3 : M}
    (c12 : Commute u1 u2) (c13 : Commute u1 u3) (c23 : Commute u2 u3)
    (a1 a2 a3 b1 b2 b3 : ℤ) :
    u1 ^ (a1 + b1) * u2 ^ (a2 + b2) * u3 ^ (a3 + b3) =
      (u1 ^ a1 * u2 ^ a2 * u3 ^ a3) * (u1 ^ b1 * u2 ^ b2 * u3 ^ b3) := by
  have h21 : u2 ^ a2 * u1 ^ b1 = u1 ^ b1 * u2 ^ a2 := (c12.symm.zpow_left a2).zpow_right b1
  have h31 : u3 ^ a3 * u1 ^ b1 = u1 ^ b1 * u3 ^ a3 := (c13.symm.zpow_left a3).zpow_right b1
  have h32 : u3 ^ a3 * u2 ^ b2 = u2 ^ b2 * u3 ^ a3 := (c23.symm.zpow_left a3).zpow_right b2
  simp only [zpow_add, mul_assoc]
  congr 1
  calc
    u1 ^ b1 * (u2 ^ a2 * (u2 ^ b2 * (u3 ^ a3 * u3 ^ b3)))
      = (u1 ^ b1 * u2 ^ a2) * (u2 ^ b2 * (u3 ^ a3 * u3 ^ b3)) := by simp [mul_assoc]
    _ = u2 ^ a2 * (u1 ^ b1 * (u2 ^ b2 * u3 ^ a3) * u3 ^ b3) := by
        rw [← h21]; simp [mul_assoc]
    _ = u2 ^ a2 * (u1 ^ b1 * (u3 ^ a3 * u2 ^ b2) * u3 ^ b3) := by rw [← h32]
    _ = u2 ^ a2 * ((u1 ^ b1 * u3 ^ a3) * (u2 ^ b2 * u3 ^ b3)) := by simp [mul_assoc]
    _ = u2 ^ a2 * (u3 ^ a3 * (u1 ^ b1 * (u2 ^ b2 * u3 ^ b3))) := by
        rw [← h31]; simp [mul_assoc]

private lemma end_mul_apply (f g : AddMonoid.End N0) (x : N0) : (f * g) x = f (g x) := rfl

private lemma scaleUnit_natPow_mk (p : ℕ) (hp : p % 2 = 1) (n k : ℕ) (m : ℤ) :
    (((scaleUnit p hp ^ n : (AddMonoid.End N0)ˣ) : AddMonoid.End N0)) (mkDyadic k m) =
      mkDyadic k (((p ^ n : ℕ) : ℤ) * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Units.val_mul, end_mul_apply, ih, scaleUnit_apply,
      scaleN0Hom_mkDyadic, pow_succ']
    congr 1
    push_cast
    ring

private noncomputable def alphaUnit (a1 a2 a3 : ℤ) : (AddMonoid.End N0)ˣ :=
  scaleUnit 5 (by omega) ^ a1 * scaleUnit 17 (by omega) ^ a2 * scaleUnit 41 (by omega) ^ a3

private noncomputable def alphaN0 (a1 a2 a3 : ℤ) : N0 →+ N0 :=
  (alphaUnit a1 a2 a3 : AddMonoid.End N0)

private lemma alphaN0_zero_apply (r : N0) : alphaN0 0 0 0 r = r := by
  simp only [alphaN0, alphaUnit, zpow_zero, mul_one, Units.val_one]
  rfl

private lemma alphaN0_add_apply (a1 a2 a3 b1 b2 b3 : ℤ) (r : N0) :
    alphaN0 (a1 + b1) (a2 + b2) (a3 + b3) r = alphaN0 a1 a2 a3 (alphaN0 b1 b2 b3 r) := by
  have h : alphaUnit (a1 + b1) (a2 + b2) (a3 + b3) =
      alphaUnit a1 a2 a3 * alphaUnit b1 b2 b3 :=
    comm3_zpow (scaleUnit_comm 5 17 _ _) (scaleUnit_comm 5 41 _ _) (scaleUnit_comm 17 41 _ _)
      a1 a2 a3 b1 b2 b3
  simp only [alphaN0, h, Units.val_mul]; rfl

private lemma alphaN0_apply_comm (a1 a2 a3 : ℤ) (r : N0) :
    alphaN0 a1 a2 a3 r =
      ((scaleUnit 41 (by omega) ^ a3 : (AddMonoid.End N0)ˣ) : AddMonoid.End N0)
        (((scaleUnit 17 (by omega) ^ a2 : (AddMonoid.End N0)ˣ) : AddMonoid.End N0)
          (((scaleUnit 5 (by omega) ^ a1 : (AddMonoid.End N0)ˣ) : AddMonoid.End N0) r)) := by
  have h12 : scaleUnit 5 (by omega) ^ a1 * scaleUnit 17 (by omega) ^ a2 =
      scaleUnit 17 (by omega) ^ a2 * scaleUnit 5 (by omega) ^ a1 :=
    ((scaleUnit_comm 5 17 _ _).zpow_left a1).zpow_right a2
  have h13 : scaleUnit 5 (by omega) ^ a1 * scaleUnit 41 (by omega) ^ a3 =
      scaleUnit 41 (by omega) ^ a3 * scaleUnit 5 (by omega) ^ a1 :=
    ((scaleUnit_comm 5 41 _ _).zpow_left a1).zpow_right a3
  have h23 : scaleUnit 17 (by omega) ^ a2 * scaleUnit 41 (by omega) ^ a3 =
      scaleUnit 41 (by omega) ^ a3 * scaleUnit 17 (by omega) ^ a2 :=
    ((scaleUnit_comm 17 41 _ _).zpow_left a2).zpow_right a3
  have heq : alphaUnit a1 a2 a3 =
      scaleUnit 41 (by omega) ^ a3 *
        (scaleUnit 17 (by omega) ^ a2 * scaleUnit 5 (by omega) ^ a1) := by
    unfold alphaUnit
    rw [h12, mul_assoc, h13, ← mul_assoc, h23, mul_assoc]
  simp only [alphaN0, heq, Units.val_mul]; rfl

/-! ## Section 2: The projective limit `Ω = 1 + 4ℤ₂` and pairing with `N0` -/

private def Omega2 : Type :=
  { x : (k : ℕ) → ZMod (2 ^ k) //
    (∀ k : ℕ, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (x (k + 1)) = x k) ∧
    x 2 = 1 }

private lemma omega_proj_le (x : Omega2) {j k : ℕ} (hjk : j ≤ k) :
    ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (x.1 k) = x.1 j := by
  induction hjk with
  | refl => simp
  | @step m hjm ih =>
    rw [← ih, ← x.2.1 m, ← RingHom.comp_apply, ZMod.castHom_comp]

private lemma omega_val_mod (x : Omega2) {j k : ℕ} (hjk : j ≤ k) :
    (x.1 k).val % 2 ^ j = (x.1 j).val := by
  have h := omega_proj_le x hjk
  have hcast : ((x.1 k).val : ZMod (2 ^ j)) = x.1 j := by
    rw [← h, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast] at hval

private def oneOmega : Omega2 :=
  ⟨fun _ => 1, ⟨fun _ => map_one _, rfl⟩⟩

private def natToOmega (u : ℕ) (hu : u % 4 = 1) : Omega2 :=
  ⟨fun k => (u : ZMod (2 ^ k)), ⟨fun _ => map_natCast _ u, by
    change (u : ZMod 4) = (1 : ZMod 4)
    rw [← ZMod.natCast_mod u 4, hu]
    norm_num⟩⟩

private def uMod (p : ℕ) (hp : p % 2 = 1) (k : ℕ) : (ZMod (2 ^ k))ˣ :=
  ZMod.unitOfCoprime p (odd_nat_coprime_two_pow hp k)

private def mulOmega (p : ℕ) (hp : p % 4 = 1) : Equiv.Perm Omega2 where
  toFun x := ⟨fun k => (p : ZMod (2 ^ k)) * x.1 k, ⟨by
    intro k
    dsimp only
    rw [map_mul, map_natCast, x.2.1 k], by
    dsimp only
    rw [x.2.2, mul_one]
    change (p : ZMod 4) = (1 : ZMod 4)
    rw [← ZMod.natCast_mod p 4, hp]
    norm_num⟩⟩
  invFun x := ⟨fun k => (((uMod p (by omega) k)⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * x.1 k, ⟨by
    intro k
    dsimp only
    set u1 : (ZMod (2 ^ (k + 1)))ˣ := uMod p (by omega) (k + 1)
    set u0 : (ZMod (2 ^ k))ˣ := uMod p (by omega) k
    let φ := ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))
    have hu : φ (u1 : ZMod (2 ^ (k + 1))) = (u0 : ZMod (2 ^ k)) := by
      simp [u1, u0, uMod, φ]
    have hmul : (u0 : ZMod (2 ^ k)) *
        φ ((u1⁻¹ : (ZMod (2 ^ (k + 1)))ˣ) : ZMod (2 ^ (k + 1))) = 1 := by
      rw [← hu, ← map_mul, Units.mul_inv, map_one]
    have hinv : φ ((u1⁻¹ : (ZMod (2 ^ (k + 1)))ˣ) : ZMod (2 ^ (k + 1))) =
        ((u0⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) := by
      calc
        φ ((u1⁻¹ : (ZMod (2 ^ (k + 1)))ˣ) : ZMod (2 ^ (k + 1)))
          = ((u0⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) *
              ((u0 : ZMod (2 ^ k)) * φ ((u1⁻¹ : (ZMod (2 ^ (k + 1)))ˣ) : ZMod (2 ^ (k + 1)))) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u0⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) := by rw [hmul, mul_one]
    rw [map_mul, hinv, x.2.1 k], by
    dsimp only
    rw [x.2.2, mul_one]
    have hu4 : uMod p (by omega) 2 = 1 := by
      apply Units.ext
      change (p : ZMod 4) = 1
      rw [← ZMod.natCast_mod p 4, hp]
      norm_num
    rw [hu4, inv_one, Units.val_one]⟩⟩
  left_inv x := by
    apply Subtype.ext; funext k
    dsimp only
    rw [← mul_assoc]
    change (((uMod p (by omega) k)⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) *
      (uMod p (by omega) k : ZMod (2 ^ k)) * x.1 k = x.1 k
    rw [Units.inv_mul, one_mul]
  right_inv x := by
    apply Subtype.ext; funext k
    dsimp only
    rw [← mul_assoc]
    change (uMod p (by omega) k : ZMod (2 ^ k)) *
      (((uMod p (by omega) k)⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * x.1 k = x.1 k
    rw [Units.mul_inv, one_mul]

private lemma mulOmega_comm (p q : ℕ) (hp : p % 4 = 1) (hq : q % 4 = 1) :
    Commute (mulOmega p hp) (mulOmega q hq) := by
  ext x : 1
  apply Subtype.ext; funext k
  change (p : ZMod (2 ^ k)) * ((q : ZMod (2 ^ k)) * x.1 k) =
    (q : ZMod (2 ^ k)) * ((p : ZMod (2 ^ k)) * x.1 k)
  ring

private def betaOmega (a1 a2 a3 : ℤ) : Equiv.Perm Omega2 :=
  mulOmega 5 (by omega) ^ a1 * mulOmega 17 (by omega) ^ a2 * mulOmega 41 (by omega) ^ a3

private lemma betaOmega_zero : betaOmega 0 0 0 = 1 := by simp [betaOmega]

private lemma betaOmega_add (a1 a2 a3 b1 b2 b3 : ℤ) :
    betaOmega (a1 + b1) (a2 + b2) (a3 + b3) = betaOmega a1 a2 a3 * betaOmega b1 b2 b3 :=
  comm3_zpow (mulOmega_comm 5 17 _ _) (mulOmega_comm 5 41 _ _) (mulOmega_comm 17 41 _ _)
    a1 a2 a3 b1 b2 b3

private lemma betaOmega_apply_comm (a1 a2 a3 b1 b2 b3 : ℤ) (x : Omega2) :
    betaOmega b1 b2 b3 (betaOmega a1 a2 a3 x) = betaOmega (a1 + b1) (a2 + b2) (a3 + b3) x := by
  change (betaOmega b1 b2 b3 * betaOmega a1 a2 a3) x = _
  rw [← betaOmega_add, add_comm b1 a1, add_comm b2 a2, add_comm b3 a3]

private lemma mulOmega_zpow_coord (p : ℕ) (hp : p % 4 = 1) (a : ℤ) (x : Omega2) (k : ℕ) :
    ((mulOmega p hp ^ a) x).1 k =
      (((uMod p (by omega) k ^ a : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k))) * x.1 k := by
  induction a with
  | zero => simp
  | succ n ih =>
    have heq : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    rw [heq, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    change (uMod p (by omega) k : ZMod (2 ^ k)) * ((mulOmega p hp ^ (n : ℤ)) x).1 k = _
    rw [ih, zpow_add, zpow_one, Units.val_mul]
    ring
  | pred n ih =>
    have heq : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by ring
    rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    change (((uMod p (by omega) k)⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) *
      ((mulOmega p hp ^ (-(n : ℤ))) x).1 k = _
    rw [ih, zpow_add, zpow_neg_one, Units.val_mul]
    ring

private lemma betaOmega_congr_level (a1 a2 a3 : ℤ) {x y : Omega2} {k : ℕ}
    (hxy : x.1 k = y.1 k) : (betaOmega a1 a2 a3 x).1 k = (betaOmega a1 a2 a3 y).1 k := by
  simp only [betaOmega, Equiv.Perm.mul_apply, mulOmega_zpow_coord, hxy]

/-! ## Section 3: The exponential character `e : ℚ → ℂˣ` and pairing `N0 × Omega2 → ℂˣ` -/

private noncomputable def expQ (q : ℚ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * (q : ℝ) * Complex.I)) (Complex.exp_ne_zero _)

private lemma expQ_zero : expQ 0 = 1 := by
  apply Units.ext; simp [expQ]

private lemma expQ_add (q1 q2 : ℚ) : expQ (q1 + q2) = expQ q1 * expQ q2 := by
  apply Units.ext
  simp only [expQ, Units.val_mk0, Units.val_mul, Rat.cast_add, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma expQ_int (z : ℤ) : expQ (z : ℚ) = 1 := by
  apply Units.ext
  simp only [expQ, Units.val_mk0, Units.val_one, Rat.cast_intCast, Complex.ofReal_intCast]
  have h : 2 * (Real.pi : ℂ) * (z : ℂ) * Complex.I =
      (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma expQ_eq_one_iff (q : ℚ) : expQ q = 1 ↔ ∃ z : ℤ, q = (z : ℚ) := by
  constructor
  · intro h
    have hc : Complex.exp (2 * (Real.pi : ℂ) * (q : ℂ) * Complex.I) = 1 := by
      have hv := congrArg Units.val h
      simpa [expQ] using hv
    rw [Complex.exp_eq_one_iff] at hc
    rcases hc with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hqc : (q : ℂ) = (z : ℂ) := by
      apply mul_right_cancel₀ hne
      calc
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
          = 2 * (Real.pi : ℂ) * (q : ℂ) * Complex.I := by ring
        _ = (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hz
    have hqr : (q : ℝ) = (z : ℝ) := Complex.ofReal_injective (by simpa using hqc)
    exact_mod_cast hqr
  · rintro ⟨z, rfl⟩
    exact expQ_int z

private lemma expQ_eq_of_sub_int {q1 q2 : ℚ} (z : ℤ) (h : q1 - q2 = (z : ℚ)) :
    expQ q1 = expQ q2 := by
  have hq : q1 = q2 + (z : ℚ) := by linarith
  rw [hq, expQ_add, expQ_int, mul_one]

private lemma pair_raw_shift (x : Omega2) (k j : ℕ) (m : ℤ) :
    expQ (((m * ((x.1 k).val : ℤ) : ℤ) : ℚ) / (2 : ℚ) ^ k) =
      expQ ((((m * (2 : ℤ) ^ j) * ((x.1 (k + j)).val : ℤ) : ℤ) : ℚ) / (2 : ℚ) ^ (k + j)) := by
  have hmod : (x.1 (k + j)).val % 2 ^ k = (x.1 k).val := omega_val_mod x (Nat.le_add_right k j)
  set t : ℕ := (x.1 (k + j)).val / 2 ^ k
  have hdiv : (x.1 (k + j)).val = (x.1 k).val + 2 ^ k * t := by
    rw [← hmod]; exact (Nat.mod_add_div (x.1 (k + j)).val (2 ^ k)).symm
  apply expQ_eq_of_sub_int (-m * (t : ℤ))
  have h2k : ((2 : ℚ) ^ k) ≠ 0 := by positivity
  have h2j : ((2 : ℚ) ^ j) ≠ 0 := by positivity
  rw [hdiv, pow_add]
  push_cast
  field_simp
  ring

private lemma pair_raw_wd (x : Omega2) {k1 k2 : ℕ} {m1 m2 z : ℤ}
    (h : (m1 : ℚ) / (2 : ℚ) ^ k1 - (m2 : ℚ) / (2 : ℚ) ^ k2 = (z : ℚ)) :
    expQ (((m1 * ((x.1 k1).val : ℤ) : ℤ) : ℚ) / (2 : ℚ) ^ k1) =
      expQ (((m2 * ((x.1 k2).val : ℤ) : ℤ) : ℚ) / (2 : ℚ) ^ k2) := by
  rw [pair_raw_shift x k1 k2 m1, pair_raw_shift x k2 k1 m2]
  have hk : k2 + k1 = k1 + k2 := Nat.add_comm k2 k1
  have h21 : ((2 : ℚ) ^ k1) ≠ 0 := by positivity
  have h22 : ((2 : ℚ) ^ k2) ≠ 0 := by positivity
  have hrel : (m1 : ℚ) * (2 : ℚ) ^ k2 - (m2 : ℚ) * (2 : ℚ) ^ k1 =
      (z : ℚ) * (2 : ℚ) ^ (k1 + k2) := by
    rw [pow_add]
    field_simp at h
    linarith
  apply expQ_eq_of_sub_int (z * ((x.1 (k1 + k2)).val : ℤ))
  have h12 : ((2 : ℚ) ^ (k1 + k2)) ≠ 0 := by positivity
  rw [show (x.1 (k2 + k1)).val = (x.1 (k1 + k2)).val from by rw [hk]]
  rw [hk]
  push_cast
  field_simp
  linear_combination ((x.1 (k1 + k2)).val : ℚ) * hrel

private noncomputable def pairDyadic (x : Omega2) : DyadicSub →+ Additive ℂˣ where
  toFun d := Additive.ofMul
    (expQ (((d.2.choose_spec.choose * ((x.1 d.2.choose).val : ℤ) : ℤ) : ℚ) /
      (2 : ℚ) ^ d.2.choose))
  map_zero' := by
    change expQ _ = 1
    have hd := (0 : DyadicSub).2.choose_spec.choose_spec
    have h0 : expQ (((((0 : DyadicSub).2.choose_spec.choose) *
        ((x.1 (0 : DyadicSub).2.choose).val : ℤ) : ℤ) : ℚ) /
        (2 : ℚ) ^ (0 : DyadicSub).2.choose) =
        expQ (((0 * ((x.1 0).val : ℤ) : ℤ) : ℚ) / (2 : ℚ) ^ 0) :=
      pair_raw_wd (z := 0) x (by rw [← hd]; change (0 : ℚ) - _ = _; norm_num)
    rw [h0]
    simpa using expQ_zero
  map_add' d1 d2 := by
    change expQ _ = expQ _ * expQ _
    set k1 := d1.2.choose
    set m1 := d1.2.choose_spec.choose
    have h1 : d1.1 = (m1 : ℚ) / (2 : ℚ) ^ k1 := d1.2.choose_spec.choose_spec
    set k2 := d2.2.choose
    set m2 := d2.2.choose_spec.choose
    have h2 : d2.1 = (m2 : ℚ) / (2 : ℚ) ^ k2 := d2.2.choose_spec.choose_spec
    set k3 := (d1 + d2).2.choose
    set m3 := (d1 + d2).2.choose_spec.choose
    have h3 : (d1 + d2).1 = (m3 : ℚ) / (2 : ℚ) ^ k3 := (d1 + d2).2.choose_spec.choose_spec
    have hsum : (m3 : ℚ) / (2 : ℚ) ^ k3 -
        (((m1 * (2 : ℤ) ^ k2 + m2 * (2 : ℤ) ^ k1 : ℤ) : ℚ) / (2 : ℚ) ^ (k1 + k2)) =
        ((0 : ℤ) : ℚ) := by
      rw [← h3]
      change d1.1 + d2.1 - _ = _
      rw [h1, h2, pow_add]
      push_cast
      field_simp
      ring
    rw [pair_raw_wd (z := 0) x hsum, pair_raw_shift x k1 k2 m1, pair_raw_shift x k2 k1 m2]
    have hk : k2 + k1 = k1 + k2 := Nat.add_comm k2 k1
    rw [show (x.1 (k2 + k1)).val = (x.1 (k1 + k2)).val from by rw [hk], hk, ← expQ_add]
    congr 1
    push_cast
    ring

private noncomputable def pairN0 (x : Omega2) : N0 →+ Additive ℂˣ :=
  QuotientAddGroup.lift IntInDyadic (pairDyadic x) (by
    rintro d ⟨z, hz⟩
    change expQ _ = 1
    have hd := d.2.choose_spec.choose_spec
    have heq := pair_raw_wd (z := z) x (k2 := 0) (m2 := 0) (by
      rw [← hd, hz]; norm_num)
    rw [heq]
    simpa using expQ_zero)

private noncomputable def chi (r : N0) (x : Omega2) : ℂˣ :=
  Additive.toMul (pairN0 x r)

private lemma chi_zero (x : Omega2) : chi 0 x = 1 := map_zero (pairN0 x)

private lemma chi_add (r1 r2 : N0) (x : Omega2) : chi (r1 + r2) x = chi r1 x * chi r2 x :=
  map_add (pairN0 x) r1 r2

private lemma chi_mkDyadic (k : ℕ) (m : ℤ) (x : Omega2) :
    chi (mkDyadic k m) x = expQ (((m * ((x.1 k).val : ℤ) : ℤ) : ℚ) / (2 : ℚ) ^ k) := by
  let d : DyadicSub := ⟨(m : ℚ) / (2 : ℚ) ^ k, ⟨k, m, rfl⟩⟩
  change expQ (((d.2.choose_spec.choose * ((x.1 d.2.choose).val : ℤ) : ℤ) : ℚ) /
    (2 : ℚ) ^ d.2.choose) = _
  exact pair_raw_wd (z := 0) x (by rw [← d.2.choose_spec.choose_spec]; change d.1 - d.1 = _; simp)

private lemma chi_mkDyadic_one (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    chi (mkDyadic k m) oneOmega = expQ ((m : ℚ) / (2 : ℚ) ^ k) := by
  rw [chi_mkDyadic]
  have h1 : (oneOmega.1 k).val = 1 := by
    have hlt : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by omega)
    have : Fact (1 < 2 ^ k) := ⟨hlt⟩
    exact ZMod.val_one (2 ^ k)
  simp [h1]

private lemma chi_congr_level (r : N0) :
    ∃ k : ℕ, ∀ x y : Omega2, x.1 k = y.1 k → chi r x = chi r y := by
  obtain ⟨⟨_, k, m, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective r
  refine ⟨k, fun x y hxy => ?_⟩
  change chi (mkDyadic k m) x = chi (mkDyadic k m) y
  simp only [chi_mkDyadic, hxy]

private lemma chi_mulOmega (p : ℕ) (hp : p % 4 = 1) (r : N0) (x : Omega2) :
    chi r (mulOmega p hp x) = chi ((scaleUnit p (by omega) : AddMonoid.End N0) r) x := by
  obtain ⟨⟨_, k, m, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective r
  change chi (mkDyadic k m) (mulOmega p hp x) =
    chi (scaleN0Hom p (mkDyadic k m)) x
  rw [scaleN0Hom_mkDyadic, chi_mkDyadic, chi_mkDyadic]
  have hmod : ((mulOmega p hp x).1 k).val = (p * (x.1 k).val) % 2 ^ k := by
    change ((p : ZMod (2 ^ k)) * x.1 k).val = _
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  set q : ℕ := (p * (x.1 k).val) / 2 ^ k
  have hdiv : p * (x.1 k).val = ((mulOmega p hp x).1 k).val + 2 ^ k * q := by
    rw [hmod]; exact (Nat.mod_add_div (p * (x.1 k).val) (2 ^ k)).symm
  apply expQ_eq_of_sub_int (-m * (q : ℤ))
  have hdivq : (((mulOmega p hp x).1 k).val : ℚ) =
      (p : ℚ) * ((x.1 k).val : ℚ) - (2 : ℚ) ^ k * (q : ℚ) := by
    have : (((mulOmega p hp x).1 k).val : ℚ) + (2 : ℚ) ^ k * (q : ℚ) =
        (p : ℚ) * ((x.1 k).val : ℚ) := by exact_mod_cast hdiv.symm
    linarith
  have h2 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
  push_cast
  rw [hdivq]
  field_simp
  ring

private lemma chi_mulOmega_zpow (p : ℕ) (hp : p % 4 = 1) (a : ℤ) (r : N0) (x : Omega2) :
    chi r ((mulOmega p hp ^ a) x) =
      chi ((((scaleUnit p (by omega) ^ a : (AddMonoid.End N0)ˣ) : AddMonoid.End N0)) r) x := by
  have hinv : ∀ s y, chi s ((mulOmega p hp)⁻¹ y) =
      chi (((((scaleUnit p (by omega))⁻¹ : (AddMonoid.End N0)ˣ) : AddMonoid.End N0)) s) y := by
    intro s y
    have h := chi_mulOmega p hp
      (((((scaleUnit p (by omega))⁻¹ : (AddMonoid.End N0)ˣ) : AddMonoid.End N0)) s)
      ((mulOmega p hp)⁻¹ y)
    have hs : (scaleUnit p (by omega) : AddMonoid.End N0)
        (((((scaleUnit p (by omega))⁻¹ : (AddMonoid.End N0)ˣ) : AddMonoid.End N0)) s) = s := by
      change ((scaleUnit p (by omega) * (scaleUnit p (by omega))⁻¹ : (AddMonoid.End N0)ˣ) :
        AddMonoid.End N0) s = s
      simp
    have hmul_inv : mulOmega p hp ((mulOmega p hp)⁻¹ y) = y :=
      (mulOmega p hp).apply_symm_apply y
    rw [hmul_inv, hs] at h
    exact h.symm
  induction a generalizing r x with
  | zero => simp
  | succ n ih =>
    have heq : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    rw [heq, zpow_add, zpow_one, Equiv.Perm.mul_apply, chi_mulOmega, ih,
      ← end_mul_apply, ← Units.val_mul, ← zpow_add_one, add_comm]
  | pred n ih =>
    have heq : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by ring
    rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih,
      ← end_mul_apply, ← Units.val_mul, ← zpow_sub_one, sub_eq_add_neg, add_comm]

private lemma chi_betaOmega (a1 a2 a3 : ℤ) (r : N0) (x : Omega2) :
    chi r (betaOmega a1 a2 a3 x) = chi (alphaN0 a1 a2 a3 r) x := by
  rw [alphaN0_apply_comm]
  simp only [betaOmega, Equiv.Perm.mul_apply, chi_mulOmega_zpow]

/-! ## Section 4: The discrete TDLC group `G`, normal subgroup `N`, and stabilizer `Z_G(λ)` -/

private structure CounterGroup where
  r : N0
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  s : ZMod 2

private lemma CounterGroup.ext {g h : CounterGroup}
    (hr : g.r = h.r) (h1 : g.a1 = h.a1) (h2 : g.a2 = h.a2) (h3 : g.a3 = h.a3) (hs : g.s = h.s) :
    g = h := by
  cases g; cases h; simp_all

private noncomputable instance : Group CounterGroup where
  one := ⟨0, 0, 0, 0, 0⟩
  mul g h :=
    ⟨g.r + alphaN0 g.a1 g.a2 g.a3 h.r,
     g.a1 + h.a1,
     g.a2 + h.a2,
     g.a3 + h.a3,
     g.s + h.s + (g.a3 : ZMod 2) * (h.a2 : ZMod 2)⟩
  inv g :=
    ⟨-(alphaN0 (-g.a1) (-g.a2) (-g.a3) g.r),
     -g.a1,
     -g.a2,
     -g.a3,
     -g.s - (g.a3 : ZMod 2) * (g.a2 : ZMod 2)⟩
  mul_assoc g h k := by
    apply CounterGroup.ext
    · change g.r + alphaN0 g.a1 g.a2 g.a3 h.r +
          alphaN0 (g.a1 + h.a1) (g.a2 + h.a2) (g.a3 + h.a3) k.r =
          g.r + alphaN0 g.a1 g.a2 g.a3 (h.r + alphaN0 h.a1 h.a2 h.a3 k.r)
      rw [map_add, alphaN0_add_apply, add_assoc]
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change g.s + h.s + (g.a3 : ZMod 2) * (h.a2 : ZMod 2) + k.s +
          ((g.a3 + h.a3 : ℤ) : ZMod 2) * (k.a2 : ZMod 2) =
          g.s + (h.s + k.s + (h.a3 : ZMod 2) * (k.a2 : ZMod 2)) +
          (g.a3 : ZMod 2) * ((h.a2 + k.a2 : ℤ) : ZMod 2)
      push_cast
      ring
  one_mul g := by
    apply CounterGroup.ext
    · change 0 + alphaN0 0 0 0 g.r = g.r; rw [zero_add, alphaN0_zero_apply]
    · exact zero_add _
    · exact zero_add _
    · exact zero_add _
    · change 0 + g.s + ((0 : ℤ) : ZMod 2) * (g.a2 : ZMod 2) = g.s; simp
  mul_one g := by
    apply CounterGroup.ext
    · change g.r + alphaN0 g.a1 g.a2 g.a3 0 = g.r; simp
    · exact add_zero _
    · exact add_zero _
    · exact add_zero _
    · change g.s + 0 + (g.a3 : ZMod 2) * ((0 : ℤ) : ZMod 2) = g.s; simp
  inv_mul_cancel g := by
    apply CounterGroup.ext
    · change -(alphaN0 (-g.a1) (-g.a2) (-g.a3) g.r) +
          alphaN0 (-g.a1) (-g.a2) (-g.a3) g.r = 0
      exact neg_add_cancel _
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change -g.s - (g.a3 : ZMod 2) * (g.a2 : ZMod 2) + g.s +
          ((-g.a3 : ℤ) : ZMod 2) * (g.a2 : ZMod 2) = 0
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc
        -g.s - (g.a3 : ZMod 2) * (g.a2 : ZMod 2) + g.s +
            -(g.a3 : ZMod 2) * (g.a2 : ZMod 2)
          = -((2 : ZMod 2) * ((g.a3 : ZMod 2) * (g.a2 : ZMod 2))) := by ring
        _ = 0 := by rw [h2]; simp

private instance : TopologicalSpace CounterGroup := ⊥
private instance : DiscreteTopology CounterGroup := ⟨rfl⟩
private instance : IsTopologicalGroup CounterGroup := {}
private instance : WeaklyLocallyCompactSpace CounterGroup :=
  ⟨fun x => ⟨{x}, isCompact_singleton, (isOpen_discrete ({x} : Set CounterGroup)).mem_nhds rfl⟩⟩

private noncomputable def normalN : Subgroup CounterGroup where
  carrier := {g : CounterGroup | g.a1 = 0 ∧ g.a2 = 0 ∧ g.a3 = 0 ∧ g.s = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨g1, g2, g3, gs⟩ ⟨h1, h2, h3, hs⟩
    refine ⟨by change g.a1 + h.a1 = 0; omega,
            by change g.a2 + h.a2 = 0; omega,
            by change g.a3 + h.a3 = 0; omega,
            by change g.s + h.s + (g.a3 : ZMod 2) * (h.a2 : ZMod 2) = 0; simp [gs, hs, g3]⟩
  inv_mem' := by
    rintro g ⟨g1, g2, g3, gs⟩
    refine ⟨by change -g.a1 = 0; omega,
            by change -g.a2 = 0; omega,
            by change -g.a3 = 0; omega,
            by change -g.s - (g.a3 : ZMod 2) * (g.a2 : ZMod 2) = 0; simp [gs, g3]⟩

private def embN (r : N0) : normalN :=
  ⟨⟨r, 0, 0, 0, 0⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private instance normalN_normal : normalN.Normal where
  conj_mem := by
    rintro n ⟨n1, n2, n3, ns⟩ g
    refine ⟨by change g.a1 + n.a1 + -g.a1 = 0; omega,
            by change g.a2 + n.a2 + -g.a2 = 0; omega,
            by change g.a3 + n.a3 + -g.a3 = 0; omega, ?_⟩
    change g.s + n.s + (g.a3 : ZMod 2) * (n.a2 : ZMod 2) +
        (-g.s - (g.a3 : ZMod 2) * (g.a2 : ZMod 2)) +
        ((g.a3 + n.a3 : ℤ) : ZMod 2) * ((-g.a2 : ℤ) : ZMod 2) = 0
    simp only [ns, n2, n3, add_zero, Int.cast_zero, mul_zero, Int.cast_neg]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      g.s + (-g.s - (g.a3 : ZMod 2) * (g.a2 : ZMod 2)) +
          (g.a3 : ZMod 2) * -(g.a2 : ZMod 2)
        = -((2 : ZMod 2) * ((g.a3 : ZMod 2) * (g.a2 : ZMod 2))) := by ring
      _ = 0 := by rw [h2]; simp

private lemma conj_embN_r (g : CounterGroup) (r : N0) :
    (MulAut.conjNormal g (embN r)).1.r = alphaN0 g.a1 g.a2 g.a3 r := by
  change g.r + alphaN0 g.a1 g.a2 g.a3 r +
      alphaN0 (g.a1 + 0) (g.a2 + 0) (g.a3 + 0) (-(alphaN0 (-g.a1) (-g.a2) (-g.a3) g.r)) =
      alphaN0 g.a1 g.a2 g.a3 r
  simp only [add_zero, map_neg, ← alphaN0_add_apply, add_neg_cancel, alphaN0_zero_apply]
  abel

private noncomputable def lamChar : normalN →* ℂˣ where
  toFun n := chi n.1.r oneOmega
  map_one' := chi_zero oneOmega
  map_mul' n1 n2 := by
    rcases n1.2 with ⟨h1, h2, h3, _⟩
    change chi (n1.1.r + alphaN0 n1.1.a1 n1.1.a2 n1.1.a3 n2.1.r) oneOmega = _
    rw [h1, h2, h3, alphaN0_zero_apply, chi_add]

private lemma int_eq_zero_of_two_pow_dvd {d : ℤ} (h : ∀ k : ℕ, 1 ≤ k → ((2 : ℤ) ^ k) ∣ d) :
    d = 0 := by
  by_contra hd
  have habs : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hk := h (d.natAbs + 1) (by omega)
  have hnat : 2 ^ (d.natAbs + 1) ∣ d.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hk
    simpa using this
  have hle : 2 ^ (d.natAbs + 1) ≤ d.natAbs := Nat.le_of_dvd habs hnat
  have hlt : d.natAbs < 2 ^ (d.natAbs + 1) :=
    lt_trans (Nat.lt_succ_self d.natAbs) (Nat.lt_two_pow_self)
  omega

private lemma prime_not_dvd_other_pows {p q1 q2 : ℕ} (hp : p.Prime)
    (hq1 : ¬ p ∣ q1) (hq2 : ¬ p ∣ q2) (e1 e2 : ℕ) : ¬ p ∣ q1 ^ e1 * q2 ^ e2 := by
  intro h
  rcases hp.dvd_mul.mp h with h1 | h2
  · exact hq1 (hp.dvd_of_dvd_pow h1)
  · exact hq2 (hp.dvd_of_dvd_pow h2)

private lemma mem_charStabilizer_imp (g : CounterGroup)
    (hg : g ∈ charStabilizer normalN lamChar) :
    g.a1 = 0 ∧ g.a2 = 0 ∧ g.a3 = 0 := by
  set P : ℕ := 5 ^ g.a1.toNat * (17 ^ g.a2.toNat * 41 ^ g.a3.toNat)
  set Q : ℕ := 5 ^ (-g.a1).toNat * (17 ^ (-g.a2).toNat * 41 ^ (-g.a3).toNat)
  have halphaQ : ∀ k : ℕ, alphaN0 g.a1 g.a2 g.a3 (mkDyadic k (Q : ℤ)) = mkDyadic k (P : ℤ) := by
    intro k
    have hnat : ∀ (e1 e2 e3 : ℕ),
        alphaN0 (e1 : ℤ) (e2 : ℤ) (e3 : ℤ) (mkDyadic k 1) =
          mkDyadic k (((5 ^ e1 * (17 ^ e2 * 41 ^ e3) : ℕ) : ℤ)) := by
      intro e1 e2 e3
      change (((scaleUnit 5 (by omega) ^ e1 : (AddMonoid.End N0)ˣ) : AddMonoid.End N0))
        ((((scaleUnit 17 (by omega) ^ e2 : (AddMonoid.End N0)ˣ) : AddMonoid.End N0))
          ((((scaleUnit 41 (by omega) ^ e3 : (AddMonoid.End N0)ˣ) : AddMonoid.End N0))
            (mkDyadic k 1))) = _
      rw [scaleUnit_natPow_mk, scaleUnit_natPow_mk, scaleUnit_natPow_mk]
      congr 1
      push_cast
      ring
    rw [show mkDyadic k (Q : ℤ) =
        alphaN0 ((-g.a1).toNat : ℤ) ((-g.a2).toNat : ℤ) ((-g.a3).toNat : ℤ) (mkDyadic k 1) from
        (hnat _ _ _).symm,
      show mkDyadic k (P : ℤ) =
        alphaN0 (g.a1.toNat : ℤ) (g.a2.toNat : ℤ) (g.a3.toNat : ℤ) (mkDyadic k 1) from
        (hnat _ _ _).symm,
      ← alphaN0_add_apply]
    congr 2 <;> omega
  have hdvd : ∀ k : ℕ, 1 ≤ k → ((2 : ℤ) ^ k) ∣ ((P : ℤ) - (Q : ℤ)) := by
    intro k hk
    have hgk : lamChar (MulAut.conjNormal g (embN (mkDyadic k (Q : ℤ)))) =
        lamChar (embN (mkDyadic k (Q : ℤ))) := hg (embN (mkDyadic k (Q : ℤ)))
    simp only [lamChar, MonoidHom.coe_mk, OneHom.coe_mk, conj_embN_r] at hgk
    change chi (alphaN0 g.a1 g.a2 g.a3 (mkDyadic k (Q : ℤ))) oneOmega =
      chi (mkDyadic k (Q : ℤ)) oneOmega at hgk
    rw [halphaQ k, chi_mkDyadic_one k hk, chi_mkDyadic_one k hk] at hgk
    have h1 : expQ (((P : ℤ) - (Q : ℤ) : ℚ) / (2 : ℚ) ^ k) = 1 := by
      have hsub : (((P : ℤ) - (Q : ℤ) : ℚ) / (2 : ℚ) ^ k) =
          ((P : ℤ) : ℚ) / (2 : ℚ) ^ k + (-(((Q : ℤ) : ℚ) / (2 : ℚ) ^ k)) := by ring
      rw [hsub, expQ_add, hgk, ← expQ_add, add_neg_cancel, expQ_zero]
    rcases (expQ_eq_one_iff _).mp h1 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h2 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    have hq : (((P : ℤ) - (Q : ℤ) : ℤ) : ℚ) = (((2 : ℤ) ^ k * z : ℤ) : ℚ) := by
      field_simp at hz
      push_cast at hz ⊢
      linarith
    exact Int.cast_injective hq
  have hPQz : (P : ℤ) = (Q : ℤ) := sub_eq_zero.mp (int_eq_zero_of_two_pow_dvd hdvd)
  have hPQ : P = Q := Int.ofNat.inj hPQz
  have hp5 : Nat.Prime 5 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp41 : Nat.Prime 41 := by norm_num
  have ha1 : g.a1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h5Q : 5 ∣ Q := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
      rw [← hPQ] at h5Q
      have hz : g.a1.toNat = 0 := by omega
      simp only [P, hz, pow_zero, one_mul] at h5Q
      exact prime_not_dvd_other_pows hp5 (by omega) (by omega) _ _ h5Q
    · have h5P : 5 ∣ P := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
      rw [hPQ] at h5P
      have hz : (-g.a1).toNat = 0 := by omega
      simp only [Q, hz, pow_zero, one_mul] at h5P
      exact prime_not_dvd_other_pows hp5 (by omega) (by omega) _ _ h5P
  have ha2 : g.a2 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h17Q : 17 ∣ Q :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 17 (by omega)) _) _
      rw [← hPQ] at h17Q
      have hz : g.a2.toNat = 0 := by omega
      have h' : 17 ∣ 5 ^ g.a1.toNat * 41 ^ g.a3.toNat := by
        simpa [P, hz] using h17Q
      exact prime_not_dvd_other_pows hp17 (by omega) (by omega) _ _ h'
    · have h17P : 17 ∣ P :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 17 (by omega)) _) _
      rw [hPQ] at h17P
      have hz : (-g.a2).toNat = 0 := by omega
      have h' : 17 ∣ 5 ^ (-g.a1).toNat * 41 ^ (-g.a3).toNat := by
        simpa [Q, hz] using h17P
      exact prime_not_dvd_other_pows hp17 (by omega) (by omega) _ _ h'
  have ha3 : g.a3 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h41Q : 41 ∣ Q :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 41 (by omega)) _) _
      rw [← hPQ] at h41Q
      have hz : g.a3.toNat = 0 := by omega
      have h' : 41 ∣ 5 ^ g.a1.toNat * 17 ^ g.a2.toNat := by
        simpa [P, hz] using h41Q
      exact prime_not_dvd_other_pows hp41 (by omega) (by omega) _ _ h'
    · have h41P : 41 ∣ P :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 41 (by omega)) _) _
      rw [hPQ] at h41P
      have hz : (-g.a3).toNat = 0 := by omega
      have h' : 41 ∣ 5 ^ (-g.a1).toNat * 17 ^ (-g.a2).toNat := by
        simpa [Q, hz] using h41P
      exact prime_not_dvd_other_pows hp41 (by omega) (by omega) _ _ h'
  exact ⟨ha1, ha2, ha3⟩

/-! ## Section 5: The smooth representation `(V, π)` on locally constant functions `Ω → ℂ²` -/

private def signZ2 (s : ZMod 2) : ℂ :=
  if s = 0 then 1 else -1

private lemma signZ2_zero : signZ2 0 = 1 := rfl

private lemma zmod2_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma signZ2_add (s1 s2 : ZMod 2) : signZ2 (s1 + s2) = signZ2 s1 * signZ2 s2 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  rcases zmod2_cases s1 with rfl | rfl <;> rcases zmod2_cases s2 with rfl | rfl <;>
    simp [signZ2, h11, h10]

private def powA (a : ℤ) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (v.1, signZ2 (a : ZMod 2) * v.2)
  map_add' u v := Prod.ext rfl (mul_add _ u.2 v.2)
  map_smul' c v := Prod.ext rfl (by dsimp; ring)

private def powB (b : ℤ) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := if (b : ZMod 2) = 0 then v else (v.2, v.1)
  map_add' u v := by
    by_cases h : (b : ZMod 2) = 0 <;> simp [h]
  map_smul' c v := by
    by_cases h : (b : ZMod 2) = 0 <;> simp [h]

private lemma powA_zero : powA 0 = LinearMap.id :=
  LinearMap.ext fun v => Prod.ext rfl (by simp [powA, signZ2])

private lemma powB_zero : powB 0 = LinearMap.id :=
  LinearMap.ext fun v => by simp [powB]

private lemma powA_add (a1 a2 : ℤ) (v : ℂ × ℂ) :
    powA (a1 + a2) v = powA a1 (powA a2 v) := by
  ext
  · simp [powA]
  · simp only [powA, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_add, signZ2_add]
    ring

private lemma powB_add (b1 b2 : ℤ) (v : ℂ × ℂ) :
    powB (b1 + b2) v = powB b1 (powB b2 v) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  simp only [powB, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_add]
  rcases zmod2_cases (b1 : ZMod 2) with h1 | h1 <;>
    rcases zmod2_cases (b2 : ZMod 2) with h2 | h2 <;>
    simp [h1, h2, h11, h10]

private lemma powB_powA_comm (b a : ℤ) (v : ℂ × ℂ) :
    powB b (powA a v) = signZ2 ((b : ZMod 2) * (a : ZMod 2)) • powA a (powB b v) := by
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  simp only [powA, powB, LinearMap.coe_mk, AddHom.coe_mk]
  rcases zmod2_cases (b : ZMod 2) with hb | hb <;>
    rcases zmod2_cases (a : ZMod 2) with ha | ha <;>
    ext <;> simp [hb, ha, signZ2, h10]

private def RepSubmodule : Submodule ℂ (Omega2 → ℂ × ℂ) where
  carrier := {f | ∃ m : ℕ, 2 ≤ m ∧ ∀ x y : Omega2, x.1 m = y.1 m → f x = f y}
  zero_mem' := ⟨2, le_rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨m1, hm1, hf⟩ ⟨m2, hm2, hg⟩
    refine ⟨max m1 m2, le_trans hm1 (le_max_left _ _), fun x y hxy => ?_⟩
    have h1 : x.1 m1 = y.1 m1 := by
      rw [← omega_proj_le x (le_max_left m1 m2), ← omega_proj_le y (le_max_left m1 m2), hxy]
    have h2 : x.1 m2 = y.1 m2 := by
      rw [← omega_proj_le x (le_max_right m1 m2), ← omega_proj_le y (le_max_right m1 m2), hxy]
    exact congrArg₂ (· + ·) (hf x y h1) (hg x y h2)
  smul_mem' := by
    rintro c f ⟨m, hm, hf⟩
    exact ⟨m, hm, fun x y hxy => congrArg (c • ·) (hf x y hxy)⟩

private abbrev RepSpace : Type := RepSubmodule

private def constVec (v : ℂ × ℂ) : RepSpace :=
  ⟨fun _ => v, ⟨2, le_rfl, fun _ _ _ => rfl⟩⟩

private def indVec (m : ℕ) (hm : 2 ≤ m) (c : ZMod (2 ^ m)) (v : ℂ × ℂ) : RepSpace :=
  ⟨fun x => if x.1 m = c then v else 0, ⟨m, hm, fun x y hxy => by dsimp; rw [hxy]⟩⟩

private noncomputable def actFun (g : CounterGroup) (f : Omega2 → ℂ × ℂ) (x : Omega2) : ℂ × ℂ :=
  (signZ2 g.s * ((chi g.r x : ℂˣ) : ℂ)) •
    powA g.a2 (powB g.a3 (f (betaOmega g.a1 g.a2 g.a3 x)))

private lemma actFun_mem (g : CounterGroup) (f : RepSpace) : actFun g f.1 ∈ RepSubmodule := by
  rcases f.2 with ⟨mf, hmf, hf⟩
  rcases chi_congr_level g.r with ⟨mr, hr⟩
  refine ⟨max mf mr, le_trans hmf (le_max_left _ _), fun x y hxy => ?_⟩
  have h1 : x.1 mf = y.1 mf := by
    rw [← omega_proj_le x (le_max_left mf mr), ← omega_proj_le y (le_max_left mf mr), hxy]
  have h2 : x.1 mr = y.1 mr := by
    rw [← omega_proj_le x (le_max_right mf mr), ← omega_proj_le y (le_max_right mf mr), hxy]
  simp only [actFun, hr x y h2, hf _ _ (betaOmega_congr_level g.a1 g.a2 g.a3 h1)]

private noncomputable def counterRep : Representation ℂ CounterGroup RepSpace where
  toFun g := {
    toFun := fun f => ⟨actFun g f.1, actFun_mem g f⟩
    map_add' := fun f1 f2 => by
      apply Subtype.ext; funext x
      simp [actFun]
    map_smul' := fun c f => by
      apply Subtype.ext; funext x
      simp only [actFun, RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, map_smul,
        smul_comm _ c]
  }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    change actFun 1 f.1 x = f.1 x
    simp [actFun, show (1 : CounterGroup).s = 0 from rfl,
      show (1 : CounterGroup).r = 0 from rfl,
      show (1 : CounterGroup).a1 = 0 from rfl,
      show (1 : CounterGroup).a2 = 0 from rfl,
      show (1 : CounterGroup).a3 = 0 from rfl,
      signZ2_zero, chi_zero, betaOmega_zero, powA_zero, powB_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    change actFun (g * h) f.1 x = actFun g (actFun h f.1) x
    have hmul_r : (g * h).r = g.r + alphaN0 g.a1 g.a2 g.a3 h.r := rfl
    have hmul_1 : (g * h).a1 = g.a1 + h.a1 := rfl
    have hmul_2 : (g * h).a2 = g.a2 + h.a2 := rfl
    have hmul_3 : (g * h).a3 = g.a3 + h.a3 := rfl
    have hmul_s : (g * h).s = g.s + h.s + (g.a3 : ZMod 2) * (h.a2 : ZMod 2) := rfl
    simp only [actFun, hmul_r, hmul_1, hmul_2, hmul_3, hmul_s,
      signZ2_add, chi_add, Units.val_mul, ← chi_betaOmega,
      betaOmega_apply_comm g.a1 g.a2 g.a3 h.a1 h.a2 h.a3 x, map_smul,
      powB_powA_comm g.a3 h.a2, ← powA_add, ← powB_add, smul_smul]
    congr 1
    ring

/-! ## Section 6: 2-adic density of `⟨5⟩` and irreducibility of `counterRep` -/

private lemma five_pow_two_pow (r : ℕ) :
    ∃ q : ℕ, q % 2 = 1 ∧ 5 ^ (2 ^ r) = 1 + 2 ^ (r + 2) * q := by
  induction r with
  | zero => exact ⟨1, rfl, by norm_num⟩
  | succ r ih =>
    rcases ih with ⟨q, hq, hr⟩
    refine ⟨q + 2 ^ (r + 1) * q ^ 2, ?_, ?_⟩
    · have he : (2 ^ (r + 1) * q ^ 2) % 2 = 0 := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_mod_right 2 _
      omega
    · calc
        5 ^ (2 ^ (r + 1)) = (5 ^ (2 ^ r)) ^ 2 := by rw [← pow_mul, pow_succ]
        _ = (1 + 2 ^ (r + 2) * q) ^ 2 := by rw [hr]
        _ = 1 + 2 ^ (r + 3) * (q + 2 ^ (r + 1) * q ^ 2) := by
          have h1 : 2 ^ (r + 3) = 2 * 2 ^ (r + 2) := by ring
          have h2 : (2 ^ (r + 2)) ^ 2 = 2 ^ (r + 3) * 2 ^ (r + 1) := by ring
          ring

private lemma mod_two_mul_cases (a M : ℕ) (hM : 0 < M) :
    a % (2 * M) = a % M ∨ a % (2 * M) = a % M + M := by
  set x := a % (2 * M)
  have hlt : x < 2 * M := Nat.mod_lt a (by omega)
  have hrem : x % M = a % M := Nat.mod_mul_left_mod a 2 M
  have hdiv : x % M + M * (x / M) = x := Nat.mod_add_div x M
  rcases hq : x / M with _ | _ | r
  · left; rw [hq, mul_zero, add_zero] at hdiv; exact hdiv.symm.trans hrem
  · right; rw [hq, show 0 + 1 = 1 from rfl, mul_one, hrem] at hdiv; exact hdiv.symm
  · exfalso
    rw [hq, show r + 1 + 1 = r + 2 from rfl] at hdiv
    have h2m : 2 * M ≤ M * (r + 2) := by
      calc 2 * M = M * 2 := mul_comm 2 M
        _ ≤ M * (r + 2) := Nat.mul_le_mul_left M (by omega)
    omega

private lemma exists_five_pow_mod (m : ℕ) (hm : 2 ≤ m) (u : ℕ) (hu : u % 4 = 1) :
    ∃ k : ℕ, 5 ^ k % 2 ^ m = u % 2 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    refine ⟨0, ?_⟩
    change 1 % 4 = u % 4
    omega
  | succ d ih =>
    rcases ih (by omega) with ⟨k, hk⟩
    have hmod : 5 ^ k % 2 ^ (2 + d + 1) = u % 2 ^ (2 + d + 1) ∨
        (5 ^ k + 2 ^ (2 + d)) % 2 ^ (2 + d + 1) = u % 2 ^ (2 + d + 1) := by
      set M := 2 ^ (2 + d)
      have hMp : 0 < M := by positivity
      have hM : 2 ^ (2 + d + 1) = 2 * M := by ring
      rw [hM]
      have hlt_u : u % M < M := Nat.mod_lt u hMp
      rcases mod_two_mul_cases (5 ^ k) M hMp with ha | ha <;>
        rcases mod_two_mul_cases u M hMp with hb | hb
      · left; omega
      · right
        rw [Nat.add_mod (5 ^ k), ha, hk, hb, Nat.mod_eq_of_lt (show M < 2 * M by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      · right
        rw [Nat.add_mod (5 ^ k), ha, hk, hb, Nat.mod_eq_of_lt (show M < 2 * M by omega)]
        have hsum : u % M + M + M = u % M + 2 * M := by ring
        rw [hsum, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · left; omega
    rcases hmod with h1 | h2
    · exact ⟨k, h1⟩
    · refine ⟨k + 2 ^ d, ?_⟩
      rcases five_pow_two_pow d with ⟨q, hq, h5⟩
      have h5' : 5 ^ (2 ^ d) = 1 + 2 ^ (2 + d) * q := by
        simpa [Nat.add_comm d 2] using h5
      change 5 ^ (k + 2 ^ d) % 2 ^ (2 + d + 1) = u % 2 ^ (2 + d + 1)
      rw [pow_add, h5', ← h2]
      set M := 2 ^ (2 + d)
      have hM : 2 ^ (2 + d + 1) = 2 * M := by ring
      rw [hM]
      have h5odd : (5 ^ k * q) % 2 = 1 := by
        rw [Nat.mul_mod, hq, Nat.pow_mod]
        have : 5 % 2 = 1 := by norm_num
        simp [this]
      set t := (5 ^ k * q) / 2
      have ht : 5 ^ k * q = 1 + 2 * t := by
        have := Nat.mod_add_div (5 ^ k * q) 2
        omega
      have hexp : 5 ^ k * (1 + M * q) = (5 ^ k + M) + t * (2 * M) := by
        calc
          5 ^ k * (1 + M * q) = 5 ^ k + M * (5 ^ k * q) := by ring
          _ = 5 ^ k + M * (1 + 2 * t) := by rw [ht]
          _ = (5 ^ k + M) + t * (2 * M) := by ring
      rw [hexp, Nat.add_mul_mod_self_right]

private lemma five_unit_pow_eq (m : ℕ) (hm : 2 ≤ m) (u : ℕ) (hu : u % 4 = 1) :
    ∃ k : ℕ, ZMod.unitOfCoprime 5 (odd_nat_coprime_two_pow (by omega) m) ^ k =
      ZMod.unitOfCoprime u (odd_nat_coprime_two_pow (by omega) m) := by
  rcases exists_five_pow_mod m hm u hu with ⟨k, hk⟩
  refine ⟨k, Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow]
  rw [← ZMod.natCast_mod (5 ^ k) (2 ^ m), hk, ZMod.natCast_mod u (2 ^ m)]

private lemma repSpace_sum_apply {ι : Type*} (s : Finset ι) (g : ι → RepSpace) (x : Omega2) :
    (∑ i ∈ s, g i).1 x = ∑ i ∈ s, (g i).1 x := by
  have h := congrFun (map_sum RepSubmodule.subtype g s) x
  simp only [Submodule.coe_subtype, Finset.sum_apply] at h
  exact h

private lemma fourier_indicator_mem (U : Submodule ℂ RepSpace)
    (hU : ∀ g : CounterGroup, ∀ w ∈ U, counterRep g w ∈ U)
    {f : RepSpace} (hf : f ∈ U) (m : ℕ) (hm : 2 ≤ m) (c : ZMod (2 ^ m)) :
    (⟨fun x => if x.1 m = c then f.1 x else 0,
      let ⟨mf, _, hfc⟩ := f.2
      ⟨max m mf, le_trans hm (le_max_left _ _), fun x y hxy => by
        have h1 : x.1 m = y.1 m := by
          rw [← omega_proj_le x (le_max_left m mf), ← omega_proj_le y (le_max_left m mf), hxy]
        have h2 : x.1 mf = y.1 mf := by
          rw [← omega_proj_le x (le_max_right m mf), ← omega_proj_le y (le_max_right m mf), hxy]
        dsimp
        rw [h1, hfc x y h2]⟩⟩ : RepSpace) ∈ U := by
  let term : ℕ → RepSpace := fun j =>
    ((expQ ((-((j : ℤ) * (c.val : ℤ)) : ℤ) / (2 : ℚ) ^ m) : ℂˣ) : ℂ) •
      counterRep ⟨mkDyadic m (j : ℤ), 0, 0, 0, 0⟩ f
  let avg : RepSpace := (((2 : ℂ) ^ m)⁻¹) • ∑ j ∈ Finset.range (2 ^ m), term j
  have havg_mem : avg ∈ U :=
    U.smul_mem _ (Submodule.sum_mem U fun j _ => U.smul_mem _ (hU _ f hf))
  convert havg_mem using 1
  symm
  apply Subtype.ext; funext x
  have hval : avg.1 x = (((2 : ℂ) ^ m)⁻¹) •
      ∑ j ∈ Finset.range (2 ^ m), (term j).1 x := by
    change (((2 : ℂ) ^ m)⁻¹) • (∑ j ∈ Finset.range (2 ^ m), term j).1 x = _
    rw [repSpace_sum_apply]
  rw [hval]
  let d : ℤ := ((x.1 m).val : ℤ) - (c.val : ℤ)
  let ζ : ℂ := ((expQ ((d : ℚ) / (2 : ℚ) ^ m) : ℂˣ) : ℂ)
  have hterm : ∀ j : ℕ, (term j).1 x = (ζ ^ j) • f.1 x := by
    intro j
    simp only [term, SetLike.val_smul, Pi.smul_apply]
    change ((expQ _ : ℂˣ) : ℂ) • actFun ⟨mkDyadic m (j : ℤ), 0, 0, 0, 0⟩ f.1 x = _
    simp only [actFun, signZ2_zero, one_mul, betaOmega_zero, Equiv.Perm.one_apply,
      powB_zero, powA_zero, LinearMap.id_apply, smul_smul, chi_mkDyadic]
    congr 1
    rw [← Units.val_mul, ← expQ_add]
    have hpow : ζ ^ j = ((expQ (((j : ℤ) * d : ℚ) / (2 : ℚ) ^ m) : ℂˣ) : ℂ) := by
      induction j with
      | zero => simp [expQ_zero]
      | succ j ih =>
        rw [pow_succ, ih]
        simp only [ζ, ← Units.val_mul, ← expQ_add]
        congr 2
        push_cast
        ring
    rw [hpow]
    congr 2
    simp only [d]
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_smul, smul_smul]
  have h2ne : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  by_cases hxc : x.1 m = c
  · have hζ : ζ = 1 := by
      simp only [ζ, d, hxc, sub_self, Int.cast_zero, zero_div, expQ_zero, Units.val_one]
    simp [hxc, hζ, h2ne]
  · simp only [hxc, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hu : expQ ((d : ℚ) / (2 : ℚ) ^ m) = 1 := Units.ext h1
      rcases (expQ_eq_one_iff _).mp hu with ⟨z, hz⟩
      have h2q : ((2 : ℚ) ^ m) ≠ 0 := by positivity
      have hdz : d = z * (2 : ℤ) ^ m := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        field_simp at hz
        linarith
      have hxv := ZMod.val_lt (x.1 m)
      have hcv := ZMod.val_lt c
      have hne_val : (x.1 m).val ≠ c.val := fun hv => hxc (ZMod.val_injective (2 ^ m) hv)
      have hlt1 : -(((2 ^ m : ℕ) : ℤ)) < d := by simp only [d]; omega
      have hlt2 : d < ((2 ^ m : ℕ) : ℤ) := by simp only [d]; omega
      have hcast : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by push_cast; rfl
      rw [hcast] at hlt1 hlt2
      have hzne : z ≠ 0 := by
        rintro rfl; simp only [d, zero_mul] at hdz; omega
      rcases lt_or_gt_of_ne hzne with hzneg | hzpos
      · have : z * (2 : ℤ) ^ m ≤ (-1) * (2 : ℤ) ^ m :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by positivity)
        linarith
      · have : (1 : ℤ) * (2 : ℤ) ^ m ≤ z * (2 : ℤ) ^ m :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by positivity)
        linarith
    have hζ_pow : ζ ^ (2 ^ m) = 1 := by
      have hpow : ∀ n : ℕ, ζ ^ n = ((expQ (((n : ℤ) * d : ℚ) / (2 : ℚ) ^ m) : ℂˣ) : ℂ) := by
        intro n
        induction n with
        | zero => simp [expQ_zero]
        | succ n ih =>
          rw [pow_succ, ih]
          simp only [ζ, ← Units.val_mul, ← expQ_add]
          congr 2; push_cast; ring
      rw [hpow (2 ^ m)]
      have hq : ((((2 ^ m : ℕ) : ℤ) * d : ℚ) / (2 : ℚ) ^ m) = (d : ℚ) := by
        have h2q : ((2 : ℚ) ^ m) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [hq, expQ_int, Units.val_one]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero, zero_smul]

private lemma isValidCoset_mod4 {m : ℕ} (hm : 2 ≤ m) {c : ZMod (2 ^ m)}
    (hc : ∃ x : Omega2, x.1 m = c) : c.val % 4 = 1 := by
  rcases hc with ⟨x, rfl⟩
  have h := omega_val_mod x hm
  change (x.1 m).val % 2 ^ 2 = 1
  rw [h, x.2.2]
  rfl

private lemma counterRep_irreducible : IsIrreducibleRep counterRep := by
  refine ⟨⟨constVec (1, 0), constVec 0, fun h => ?_⟩, ?_⟩
  · have := congrArg (fun f : RepSpace => (f.1 oneOmega).1) h
    exact one_ne_zero this
  · intro U hU
    by_cases hbot : U = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨f, hfU, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hex : ∃ x0 : Omega2, f.1 x0 ≠ 0 := by
        by_contra hall
        exact hf0 (Subtype.ext (funext fun x => not_not.mp fun h => hall ⟨x, h⟩))
      rcases hex with ⟨x0, hx0⟩
      rcases f.2 with ⟨m, hm, hfm⟩
      set c0 : ZMod (2 ^ m) := x0.1 m
      set v0 : ℂ × ℂ := f.1 x0
      have hind_v0 : indVec m hm c0 v0 ∈ U := by
        convert fourier_indicator_mem U hU hfU m hm c0 using 1
        apply Subtype.ext; funext x
        dsimp [indVec]
        by_cases h : x.1 m = c0
        · simp [h, hfm x x0 h, v0]
        · simp [h]
      have hactA : ∀ v : ℂ × ℂ, indVec m hm c0 v ∈ U → indVec m hm c0 (v.1, -v.2) ∈ U := by
        intro v hv
        rcases five_unit_pow_eq m hm 17 (by omega) with ⟨k1, hk1⟩
        have hmem := hU ⟨0, -(k1 : ℤ), 1, 0, 0⟩ (indVec m hm c0 v) hv
        have heq : counterRep ⟨0, -(k1 : ℤ), 1, 0, 0⟩ (indVec m hm c0 v) =
            indVec m hm c0 (v.1, -v.2) := by
          apply Subtype.ext; funext x
          change actFun ⟨0, -(k1 : ℤ), 1, 0, 0⟩ (indVec m hm c0 v).1 x = _
          have hfix : (betaOmega (-(k1 : ℤ)) 1 0 x).1 m = x.1 m := by
            simp only [betaOmega, zpow_zero, mul_one, Equiv.Perm.mul_apply, mulOmega_zpow_coord]
            rw [zpow_one, ← mul_assoc]
            have hu : (((uMod 5 (by omega) m ^ (-(k1 : ℤ)) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))) *
                (uMod 17 (by omega) m : ZMod (2 ^ m)) = 1 := by
              rw [← Units.val_mul, zpow_neg, zpow_natCast,
                show uMod 5 (by omega) m ^ k1 = uMod 17 (by omega) m from hk1,
                inv_mul_cancel, Units.val_one]
            rw [hu, one_mul]
          dsimp [actFun, indVec]
          rw [hfix, signZ2_zero, chi_zero, Units.val_one, mul_one, one_smul, powB_zero,
            LinearMap.id_apply]
          by_cases h : x.1 m = c0
          · simp [h, powA, signZ2, show (1 : ZMod 2) ≠ 0 from one_ne_zero]
          · simp [h]
        rwa [heq] at hmem
      have hactB : ∀ v : ℂ × ℂ, indVec m hm c0 v ∈ U → indVec m hm c0 (v.2, v.1) ∈ U := by
        intro v hv
        rcases five_unit_pow_eq m hm 41 (by omega) with ⟨k2, hk2⟩
        have hmem := hU ⟨0, -(k2 : ℤ), 0, 1, 0⟩ (indVec m hm c0 v) hv
        have heq : counterRep ⟨0, -(k2 : ℤ), 0, 1, 0⟩ (indVec m hm c0 v) =
            indVec m hm c0 (v.2, v.1) := by
          apply Subtype.ext; funext x
          change actFun ⟨0, -(k2 : ℤ), 0, 1, 0⟩ (indVec m hm c0 v).1 x = _
          have hfix : (betaOmega (-(k2 : ℤ)) 0 1 x).1 m = x.1 m := by
            simp only [betaOmega, zpow_zero, mul_one, Equiv.Perm.mul_apply, mulOmega_zpow_coord]
            rw [zpow_one, ← mul_assoc]
            have hu : (((uMod 5 (by omega) m ^ (-(k2 : ℤ)) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))) *
                (uMod 41 (by omega) m : ZMod (2 ^ m)) = 1 := by
              rw [← Units.val_mul, zpow_neg, zpow_natCast,
                show uMod 5 (by omega) m ^ k2 = uMod 41 (by omega) m from hk2,
                inv_mul_cancel, Units.val_one]
            rw [hu, one_mul]
          dsimp [actFun, indVec]
          rw [hfix, signZ2_zero, chi_zero, Units.val_one, mul_one, one_smul, powA_zero,
            LinearMap.id_apply]
          by_cases h : x.1 m = c0
          · simp [h, powB, show (1 : ZMod 2) ≠ 0 from one_ne_zero]
          · simp [h]
        rwa [heq] at hmem
      have hbasis_c0 : indVec m hm c0 (1, 0) ∈ U ∧ indVec m hm c0 (0, 1) ∈ U := by
        have hAv0 := hactA v0 hind_v0
        by_cases hv1 : v0.1 ≠ 0
        · have he1 : indVec m hm c0 (1, 0) ∈ U := by
            have hsum := U.smul_mem ((2 * v0.1)⁻¹) (U.add_mem hind_v0 hAv0)
            have heq : ((2 * v0.1)⁻¹) • (indVec m hm c0 v0 + indVec m hm c0 (v0.1, -v0.2)) =
                indVec m hm c0 (1, 0) := by
              apply Subtype.ext; funext x
              by_cases h : x.1 m = c0
              · change ((2 * v0.1)⁻¹) • ((if x.1 m = c0 then v0 else 0) +
                    (if x.1 m = c0 then (v0.1, -v0.2) else 0)) =
                    if x.1 m = c0 then (1, 0) else 0
                simp only [h, ↓reduceIte]
                ext
                · dsimp; field_simp; ring
                · dsimp; simp
              · change ((2 * v0.1)⁻¹) • ((if x.1 m = c0 then v0 else 0) +
                  (if x.1 m = c0 then (v0.1, -v0.2) else 0)) =
                  if x.1 m = c0 then (1, 0) else 0
                simp [h]
            rwa [heq] at hsum
          exact ⟨he1, hactB (1, 0) he1⟩
        · have hv1' : v0.1 = 0 := not_not.mp hv1
          have hv2 : v0.2 ≠ 0 := fun hv2 => hx0 (Prod.ext hv1' hv2)
          have he2 : indVec m hm c0 (0, 1) ∈ U := by
            have hsub := U.smul_mem ((2 * v0.2)⁻¹) (U.sub_mem hind_v0 hAv0)
            have heq : ((2 * v0.2)⁻¹) • (indVec m hm c0 v0 - indVec m hm c0 (v0.1, -v0.2)) =
                indVec m hm c0 (0, 1) := by
              apply Subtype.ext; funext x
              by_cases h : x.1 m = c0
              · change ((2 * v0.2)⁻¹) • ((if x.1 m = c0 then v0 else 0) -
                    (if x.1 m = c0 then (v0.1, -v0.2) else 0)) =
                    if x.1 m = c0 then (0, 1) else 0
                simp only [h, ↓reduceIte]
                ext
                · dsimp; simp
                · dsimp; field_simp; ring
              · change ((2 * v0.2)⁻¹) • ((if x.1 m = c0 then v0 else 0) -
                  (if x.1 m = c0 then (v0.1, -v0.2) else 0)) =
                  if x.1 m = c0 then (0, 1) else 0
                simp [h]
            rwa [heq] at hsub
          exact ⟨hactB (0, 1) he2, he2⟩
      have hshift : ∀ (c : ZMod (2 ^ m)), c.val % 4 = 1 →
          ∀ b : ℂ × ℂ, indVec m hm c0 b ∈ U → indVec m hm c b ∈ U := by
        intro c hc b hb
        have hc0 : c0.val % 4 = 1 := isValidCoset_mod4 hm ⟨x0, rfl⟩
        rcases five_unit_pow_eq m hm c0.val hc0 with ⟨k0, hk0⟩
        rcases five_unit_pow_eq m hm c.val hc with ⟨kc, hkc⟩
        have hmem := hU ⟨0, (k0 : ℤ) - (kc : ℤ), 0, 0, 0⟩ (indVec m hm c0 b) hb
        have heq : counterRep ⟨0, (k0 : ℤ) - (kc : ℤ), 0, 0, 0⟩ (indVec m hm c0 b) =
            indVec m hm c b := by
          apply Subtype.ext; funext x
          change actFun ⟨0, (k0 : ℤ) - (kc : ℤ), 0, 0, 0⟩ (indVec m hm c0 b).1 x = _
          dsimp [actFun, indVec]
          rw [signZ2_zero, chi_zero, Units.val_one, mul_one, one_smul, powB_zero, powA_zero,
            LinearMap.id_apply, LinearMap.id_apply]
          have hiff : (betaOmega ((k0 : ℤ) - (kc : ℤ)) 0 0 x).1 m = c0 ↔ x.1 m = c := by
            simp only [betaOmega, zpow_zero, mul_one, mulOmega_zpow_coord]
            set u5 := uMod 5 (by omega) m
            set uc0 := uMod c0.val (by omega) m
            set uc := uMod c.val (by omega) m
            have hu : u5 ^ ((k0 : ℤ) - (kc : ℤ)) = uc0 * uc⁻¹ := by
              rw [zpow_sub, zpow_natCast, zpow_natCast,
                show u5 ^ k0 = uc0 from hk0, show u5 ^ kc = uc from hkc]
            have huc0 : (uc0 : ZMod (2 ^ m)) = c0 := by simp [uc0, uMod]
            have huc : (uc : ZMod (2 ^ m)) = c := by simp [uc, uMod]
            rw [hu]
            constructor
            · intro h
              have h1 := congrArg
                ((uc : ZMod (2 ^ m)) * ((uc0⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) * ·) h
              simp only [Units.val_mul, ← mul_assoc] at h1
              have hlhs : (uc : ZMod (2 ^ m)) * ((uc0⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) *
                  (uc0 : ZMod (2 ^ m)) * ((uc⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = 1 := by
                rw [mul_assoc (uc : ZMod (2 ^ m)), Units.inv_mul, mul_one, Units.mul_inv]
              have hrhs : (uc : ZMod (2 ^ m)) *
                  ((uc0⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) * c0 = c := by
                rw [← huc0, mul_assoc, Units.inv_mul, mul_one, huc]
              rwa [hlhs, one_mul, hrhs] at h1
            · intro h
              rw [h, ← huc, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, huc0]
          by_cases h : x.1 m = c
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (mt hiff.mp h), if_neg h]
        rwa [heq] at hmem
      have hconst : ∀ b : ℂ × ℂ, indVec m hm c0 b ∈ U → constVec b ∈ U := by
        intro b hb
        let S : Finset (ZMod (2 ^ m)) := Finset.univ.filter fun c => c.val % 4 = 1
        have hsum_mem : (∑ c ∈ S, indVec m hm c b) ∈ U :=
          Submodule.sum_mem U fun c hc => hshift c (Finset.mem_filter.mp hc).2 b hb
        have heq : (∑ c ∈ S, indVec m hm c b) = constVec b := by
          apply Subtype.ext; funext x
          rw [repSpace_sum_apply]
          change (∑ c ∈ S, (indVec m hm c b).1 x) = b
          have hxm : x.1 m ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidCoset_mod4 hm ⟨x, rfl⟩⟩
          rw [Finset.sum_eq_single (x.1 m)]
          · simp [indVec]
          · intro c _ hne; simp [indVec, Ne.symm hne]
          · intro hnot; exact absurd hxm hnot
        rwa [heq] at hsum_mem
      have hce1 : constVec (1, 0) ∈ U := hconst (1, 0) hbasis_c0.1
      have hce2 : constVec (0, 1) ∈ U := hconst (0, 1) hbasis_c0.2
      rw [eq_top_iff]
      intro g _
      rcases g.2 with ⟨L, hL, hgL⟩
      have hindL : ∀ (c : ZMod (2 ^ L)) (v : ℂ × ℂ), indVec L hL c v ∈ U := by
        intro c v
        have h1 := fourier_indicator_mem U hU hce1 L hL c
        have h2 := fourier_indicator_mem U hU hce2 L hL c
        convert U.add_mem (U.smul_mem v.1 h1) (U.smul_mem v.2 h2) using 1
        apply Subtype.ext; funext x
        by_cases h : x.1 L = c
        · change (if x.1 L = c then v else 0) =
            v.1 • (if x.1 L = c then ((1 : ℂ), (0 : ℂ)) else 0) +
              v.2 • (if x.1 L = c then ((0 : ℂ), (1 : ℂ)) else 0)
          simp only [h, ↓reduceIte]
          ext <;> simp
        · change (if x.1 L = c then v else 0) =
            v.1 • (if x.1 L = c then ((1 : ℂ), (0 : ℂ)) else 0) +
              v.2 • (if x.1 L = c then ((0 : ℂ), (1 : ℂ)) else 0)
          simp [h]
      let SL : Finset (ZMod (2 ^ L)) := Finset.univ.filter fun c => c.val % 4 = 1
      let valAt : ZMod (2 ^ L) → ℂ × ℂ := fun c =>
        if hc : c.val % 4 = 1 then g.1 (natToOmega c.val hc) else 0
      have hg_sum : (∑ c ∈ SL, indVec L hL c (valAt c)) ∈ U :=
        Submodule.sum_mem U fun c _ => hindL c (valAt c)
      have hg_eq : (∑ c ∈ SL, indVec L hL c (valAt c)) = g := by
        apply Subtype.ext; funext x
        rw [repSpace_sum_apply]
        have hxmod : (x.1 L).val % 4 = 1 := isValidCoset_mod4 hL ⟨x, rfl⟩
        have hxS : x.1 L ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxmod⟩
        rw [Finset.sum_eq_single (x.1 L)]
        · simp only [indVec, ↓reduceIte, valAt, hxmod, ↓reduceDIte]
          apply hgL
          change ((x.1 L).val : ZMod (2 ^ L)) = x.1 L
          exact ZMod.natCast_zmod_val (x.1 L)
        · intro c _ hne; simp [indVec, Ne.symm hne]
        · intro hnot; exact absurd hxS hnot
      rwa [hg_eq] at hg_sum

/-! ## Section 7: The twisted Jacquet module `V_λ` is nonzero and reducible over `Z_G(λ)` -/

private def evOne : RepSpace →ₗ[ℂ] (ℂ × ℂ) where
  toFun f := f.1 oneOmega
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma kernel_le_ker_evOne :
    twistedJacquetSubmodule counterRep normalN lamChar ≤ LinearMap.ker evOne := by
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun p => ?_)
  rcases p with ⟨n, f⟩
  rcases n.2 with ⟨h1, h2, h3, hs⟩
  change evOne (counterRep n.1 f - ((lamChar n : ℂˣ) : ℂ) • f) = 0
  rw [map_sub, map_smul]
  change actFun n.1 f.1 oneOmega - ((chi n.1.r oneOmega : ℂˣ) : ℂ) • f.1 oneOmega = 0
  simp [actFun, h1, h2, h3, hs, signZ2_zero, betaOmega_zero, powA_zero, powB_zero]

private noncomputable def descEvOne :
    TwistedJacquet counterRep normalN lamChar →ₗ[ℂ] (ℂ × ℂ) :=
  Submodule.liftQ (twistedJacquetSubmodule counterRep normalN lamChar) evOne kernel_le_ker_evOne

private noncomputable def fstProj : (ℂ × ℂ) →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ

private lemma not_main : ¬ (type_of% @OMA.S_mo_309526.main) := by
  intro hmain
  have hsmooth : IsSmoothRep counterRep := fun _ => isOpen_discrete _
  have hclosed : IsClosed (normalN : Set CounterGroup) := isClosed_discrete _
  have hlam : IsSmoothChar lamChar := isOpen_discrete _
  let q1 : TwistedJacquet counterRep normalN lamChar :=
    Submodule.Quotient.mk (constVec (1, 0))
  let q2 : TwistedJacquet counterRep normalN lamChar :=
    Submodule.Quotient.mk (constVec (0, 1))
  have hq1 : descEvOne q1 = (1, 0) := rfl
  have hq2 : descEvOne q2 = (0, 1) := rfl
  have hnt : Nontrivial (TwistedJacquet counterRep normalN lamChar) :=
    ⟨q1, 0, fun h => by
      have h0 := congrArg (fun q => (descEvOne q).1) h
      rw [map_zero, hq1] at h0
      exact one_ne_zero h0⟩
  have hirr := hmain CounterGroup RepSpace counterRep hsmooth counterRep_irreducible
    normalN hclosed lamChar hlam hnt
  let W : Submodule ℂ (TwistedJacquet counterRep normalN lamChar) :=
    LinearMap.ker (fstProj.comp descEvOne)
  have hWinv : ∀ z : charStabilizer normalN lamChar, ∀ w ∈ W,
      twistedJacquetRep counterRep normalN lamChar z w ∈ W := by
    intro z w hw
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rcases mem_charStabilizer_imp z.1 z.2 with ⟨hz1, hz2, hz3⟩
    have hwf : (f.1 oneOmega).1 = 0 := hw
    change (actFun z.1 f.1 oneOmega).1 = 0
    simp [actFun, hz1, hz2, hz3, betaOmega_zero, powA_zero, powB_zero, hwf]
  rcases hirr.2 W hWinv with hbot | htop
  · have hq2W : q2 ∈ W := by change (descEvOne q2).1 = 0; simp [hq2]
    rw [hbot, Submodule.mem_bot] at hq2W
    have := congrArg (fun q => (descEvOne q).2) hq2W
    simp [hq2] at this
  · have hq1W : q1 ∈ W := by rw [htop]; exact Submodule.mem_top
    have : (descEvOne q1).1 = 0 := hq1W
    simp [hq1] at this

end MO309526Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309526.main) :=
  MO309526Proof.not_main
