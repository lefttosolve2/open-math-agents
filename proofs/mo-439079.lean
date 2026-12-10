import OMAStatements.S_mo_439079
import Mathlib

/-!
# Disproof of MathOverflow 439079

We construct a counterexample at prime `p = 2` and height `h = 2` over the connected affine
scheme `S = Spec (𝔽₂⟦t⟧)`, where `R = 𝔽₂⟦t⟧` is a complete discrete valuation ring of
characteristic `2` (so `2 = 0` globally on `S`, hence `2` is nilpotent on `S`, while `S` is also
a complete regular Noetherian local scheme as in Tate's theorem).

Consider the formal group law `F(X₀, X₁) ∈ R⟦X₀, X₁⟧` of the smooth Deuring elliptic curve
`E : y² + t x y + y = x³` (with local parameter `Z = x / y` at infinity and `w = 1 / y` solving
`w = Z³ + t Z w + w²`). Its iterated `[2]`-series `dbl ν ∈ R⟦Z⟧` reduces modulo `(t)` to a
series of order `4 ^ ν = 2 ^ (2 ν)` (since the special fiber `y² + y = x³` over `𝔽₂` is
supersingular). By the Weierstrass preparation theorem over the complete local ring `R`,
`dbl ν = f_ν · u_ν` with `f_ν ∈ R[Z]` monic and `(t)`-distinguished of degree `4 ^ ν` and
`u_ν ∈ R⟦Z⟧ˣ`.

The finite free commutative `R`-Hopf algebras `A_ν = R[Z] / (f_ν)` yield a `2`-divisible group
`G = (Spec A_ν)_{ν : ℕ}` of height `2` over `S = Spec R` such that:
1. Every `A_ν` is a local ring (its nonunits are the elements with constant term in `(t)`), so
   `Spec A_ν` is connected for all `ν : ℕ`, i.e., `G` is connected in Tate's sense (and is
   represented by the `1`-dimensional formal Lie group of `E`).
2. `G[2] = Spec A_1 → Spec R` is NOT radicial (universally injective): the generic fiber of `E`
   over `𝔽₂((t))` is ordinary, and along `σ : R → 𝔽₂⟦u⟧ ↪ K = Frac(𝔽₂⟦u⟧)` sending `t ↦ u²`,
   both `Z = 0` and `Z = u ≠ 0` (with `w = u³`) are `K`-roots of `dbl 1` and hence of `f_1`,
   giving two distinct `Spec K`-points of `G[2]` over the same `Spec K`-point of `S`.
-/

namespace OMA.Mo439079Proof

open CategoryTheory AlgebraicGeometry OMA.S_mo_439079
open scoped Polynomial TensorProduct

universe u

/-! ### Section 1. Characteristic-`2` arithmetic and the complete DVR `R = 𝔽₂⟦t⟧` -/

private abbrev F2 : Type u := ULift.{u} (ZMod 2)

private instance : Field F2.{u} := ULift.field

private instance : CharP F2.{u} 2 := by
  constructor
  intro n
  rw [← ULift.up_natCast, show (0 : F2.{u}) = ULift.up 0 from rfl, ULift.up.injEq]
  exact CharP.cast_eq_zero_iff (ZMod 2) 2 n

private abbrev R : Type u := PowerSeries F2.{u}

private noncomputable abbrev tR : R.{u} := PowerSeries.X

private lemma char2_two (A : Type*) [AddGroupWithOne A] [CharP A 2] : (2 : A) = 0 := by
  simpa using (CharP.cast_eq_zero A 2)

private lemma char2_three (A : Type*) [AddGroupWithOne A] [CharP A 2] : (3 : A) = 1 := by
  rw [show (3 : A) = 2 + 1 by norm_num, char2_two, zero_add]

private lemma char2_add_self {A : Type*} [CommRing A] [CharP A 2] (a : A) : a + a = 0 := by
  rw [← two_mul, char2_two A, zero_mul]

private lemma char2_neg {A : Type*} [CommRing A] [CharP A 2] (a : A) : -a = a :=
  (eq_neg_iff_add_eq_zero.mpr (char2_add_self a)).symm

private lemma char2_sub {A : Type*} [CommRing A] [CharP A 2] (a b : A) : a - b = a + b := by
  rw [sub_eq_add_neg, char2_neg]

private lemma char2_eq_of_add_eq_zero {A : Type*} [CommRing A] [CharP A 2] {a b : A}
    (h : a + b = 0) : a = b := by
  rw [← add_zero a, ← h, ← add_assoc, char2_add_self, zero_add]

private lemma char2_add_sq {A : Type*} [CommRing A] [CharP A 2] (a b : A) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [add_sq, mul_assoc, char2_two A, zero_mul, add_zero]

private instance : CharP R.{u} 2 := by
  constructor; intro n
  rw [← CharP.cast_eq_zero_iff F2.{u} 2 n]
  constructor
  · intro h
    simpa using congr_arg (PowerSeries.constantCoeff (R := F2.{u})) h
  · intro h
    rw [← map_natCast (PowerSeries.C (R := F2.{u})), h, map_zero]

private instance instCharPMv (σ : Type*) : CharP (MvPowerSeries σ R.{u}) 2 := by
  constructor; intro n
  rw [← CharP.cast_eq_zero_iff R.{u} 2 n]
  constructor
  · intro h
    simpa using congr_arg (MvPowerSeries.constantCoeff (σ := σ) (R := R.{u})) h
  · intro h
    rw [← map_natCast (MvPowerSeries.C (σ := σ) (R := R.{u})), h, map_zero]

private instance instCharPPs : CharP (PowerSeries R.{u}) 2 := instCharPMv Unit

private instance instIsDomainMv (k : ℕ) : IsDomain (MvPowerSeries (Fin k) R.{u}) :=
  NoZeroDivisors.to_isDomain _

private lemma maxIdeal_R : IsLocalRing.maximalIdeal R.{u} = Ideal.span {tR.{u}} := by
  ext g
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

private lemma mem_maxIdeal_pow_iff (n : ℕ) (f : R.{u}) :
    f ∈ IsLocalRing.maximalIdeal R.{u} ^ n ↔ ∀ k < n, PowerSeries.coeff k f = 0 := by
  rw [maxIdeal_R, Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

private instance instIsAdicCompleteR : IsAdicComplete (IsLocalRing.maximalIdeal R.{u}) R.{u} where
  prec' f hf := by
    refine ⟨PowerSeries.mk (fun k => PowerSeries.coeff k (f (k + 1))), fun n => ?_⟩
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, mem_maxIdeal_pow_iff]
    intro k hk
    have hstep : f (k + 1) - f n ∈ IsLocalRing.maximalIdeal R.{u} ^ (k + 1) := by
      have h := hf (Nat.succ_le_of_lt hk)
      rwa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at h
    have hk0 := (mem_maxIdeal_pow_iff (k + 1) (f (k + 1) - f n)).mp hstep k (Nat.lt_succ_self k)
    rw [map_sub] at hk0
    rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero.mp hk0, sub_self]
  haus' f hf := by
    refine PowerSeries.ext fun k => ?_
    have hstep : f ∈ IsLocalRing.maximalIdeal R.{u} ^ (k + 1) := by
      have h := hf (k + 1)
      rwa [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [map_zero]
    exact (mem_maxIdeal_pow_iff (k + 1) f).mp hstep k (Nat.lt_succ_self k)

private lemma residue_tR : IsLocalRing.residue R.{u} tR.{u} = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, maxIdeal_R]
  exact Ideal.subset_span rfl

/-! ### Section 2. Formal group law of the Deuring curve `E : y² + t x y + y = x³` -/

/-- Recursive coefficients of `wSeries ∈ R⟦Z⟧` satisfying `w = Z³ + t Z w + w²`. -/
private noncomputable def wCoeff : ℕ → R.{u}
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | n + 4 =>
    tR.{u} * wCoeff (n + 3) +
      (Finset.Icc 1 (n + 3)).attach.sum fun i =>
        have _ : i.1 < n + 4 := Nat.lt_succ_of_le (Finset.mem_Icc.mp i.2).2
        have _ : n + 4 - i.1 < n + 4 := Nat.sub_lt (Nat.succ_pos _) (Finset.mem_Icc.mp i.2).1
        wCoeff i.1 * wCoeff (n + 4 - i.1)
termination_by k => k

private noncomputable def wSeries : PowerSeries R.{u} := PowerSeries.mk wCoeff.{u}

private lemma wSeries_const : PowerSeries.constantCoeff wSeries.{u} = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, wSeries, PowerSeries.coeff_mk]
  unfold wCoeff; rfl

private lemma wSeries_eq :
    wSeries.{u} = PowerSeries.X ^ 3 + PowerSeries.C tR.{u} * PowerSeries.X * wSeries.{u} +
      wSeries.{u} ^ 2 := by
  refine PowerSeries.ext fun k => ?_
  have hsq : PowerSeries.coeff k (wSeries.{u} ^ 2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, wCoeff.{u} p.1 * wCoeff.{u} p.2 := by
    simp [sq, PowerSeries.coeff_mul, wSeries]
  have hlin : ∀ m, PowerSeries.coeff (m + 1)
      (PowerSeries.C tR.{u} * PowerSeries.X * wSeries.{u}) = tR.{u} * wCoeff.{u} m := by
    intro m
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, wSeries,
      PowerSeries.coeff_mk]
  have hlin0 : PowerSeries.coeff 0
      (PowerSeries.C tR.{u} * PowerSeries.X * wSeries.{u}) = 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
  have hw0 : wCoeff.{u} 0 = 0 := by unfold wCoeff; rfl
  have hw1 : wCoeff.{u} 1 = 0 := by unfold wCoeff; rfl
  have hw2 : wCoeff.{u} 2 = 0 := by unfold wCoeff; rfl
  have hw3 : wCoeff.{u} 3 = 1 := by unfold wCoeff; rfl
  have hsq_lt : ∀ m < 4, PowerSeries.coeff m (wSeries.{u} ^ 2) = 0 := by
    intro m hm
    rw [sq, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpm : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hlt : p.1 < 3 ∨ p.2 < 3 := by omega
    have hwc : ∀ j < 3, PowerSeries.coeff j wSeries.{u} = 0 := by
      intro j hj; rw [wSeries, PowerSeries.coeff_mk]
      rcases j with _ | _ | _ | j
      · exact hw0
      · exact hw1
      · exact hw2
      · omega
    rcases hlt with h1 | h2
    · rw [hwc p.1 h1, zero_mul]
    · rw [hwc p.2 h2, mul_zero]
  match k with
  | 0 =>
    rw [map_add, map_add, hlin0, hsq_lt 0 (by omega), PowerSeries.coeff_X_pow, if_neg (by omega),
      wSeries, PowerSeries.coeff_mk, hw0, add_zero, add_zero]
  | 1 =>
    rw [map_add, map_add, hlin 0, hsq_lt 1 (by omega), PowerSeries.coeff_X_pow, if_neg (by omega),
      wSeries, PowerSeries.coeff_mk, hw0, hw1, mul_zero, add_zero, add_zero]
  | 2 =>
    rw [map_add, map_add, hlin 1, hsq_lt 2 (by omega), PowerSeries.coeff_X_pow, if_neg (by omega),
      wSeries, PowerSeries.coeff_mk, hw1, hw2, mul_zero, add_zero, add_zero]
  | 3 =>
    rw [map_add, map_add, hlin 2, hsq_lt 3 (by omega), PowerSeries.coeff_X_pow, if_pos rfl,
      wSeries, PowerSeries.coeff_mk, hw2, hw3, mul_zero, add_zero, add_zero]
  | n + 4 =>
    have hx : PowerSeries.coeff (n + 4) ((PowerSeries.X : PowerSeries R.{u}) ^ 3) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
    rw [map_add, map_add, hx, zero_add, hlin (n + 3), hsq, wSeries, PowerSeries.coeff_mk, wCoeff]
    congr 1
    rw [Finset.sum_attach (Finset.Icc 1 (n + 3)) (fun i => wCoeff.{u} i * wCoeff.{u} (n + 4 - i)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => wCoeff.{u} i * wCoeff.{u} j) (n + 4),
      Finset.sum_range_succ, Nat.sub_self, hw0, mul_zero, add_zero]
    have hsplit : Finset.range (n + 4) = insert 0 (Finset.Icc 1 (n + 3)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hw0, zero_mul, zero_add]

private lemma eq_of_weierstrass_fix {A : Type*} [CommRing A] [CharP A 2] {t z v₁ v₂ : A}
    (hu : IsUnit (1 + t * z + v₁ + v₂))
    (he₁ : v₁ = z ^ 3 + t * z * v₁ + v₁ ^ 2)
    (he₂ : v₂ = z ^ 3 + t * z * v₂ + v₂ ^ 2) :
    v₁ = v₂ := by
  apply char2_eq_of_add_eq_zero
  apply hu.mul_left_eq_zero.mp
  have h12 : v₁ + v₂ = t * z * (v₁ + v₂) + (v₁ + v₂) ^ 2 := by
    rw [char2_add_sq]
    calc v₁ + v₂ = (z ^ 3 + t * z * v₁ + v₁ ^ 2) + (z ^ 3 + t * z * v₂ + v₂ ^ 2) := by
            conv_lhs => rw [he₁]; arg 2; rw [he₂]
      _ = (z ^ 3 + z ^ 3) + t * z * (v₁ + v₂) + (v₁ ^ 2 + v₂ ^ 2) := by ring
      _ = t * z * (v₁ + v₂) + (v₁ ^ 2 + v₂ ^ 2) := by rw [char2_add_self, zero_add]
  calc (v₁ + v₂) * (1 + t * z + v₁ + v₂)
      = (v₁ + v₂) + (t * z * (v₁ + v₂) + (v₁ + v₂) ^ 2) := by ring
    _ = (v₁ + v₂) + (v₁ + v₂) := by conv_lhs => arg 2; rw [← h12]
    _ = 0 := char2_add_self _

private lemma isUnit_one_add_mv {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) : IsUnit (1 + a) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, ha, add_zero]
  exact isUnit_one

private lemma ps_subst_const_zero {σ : Type*} {z : MvPowerSeries σ R.{u}}
    (hz : MvPowerSeries.constantCoeff z = 0) {f : PowerSeries R.{u}}
    (hf : PowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (PowerSeries.subst z f) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (PowerSeries.HasSubst.of_constantCoeff_zero hz).const
    (fun _ => hz) hf

private lemma mv_subst_const_zero {σ τ : Type*} [Finite σ] {s : σ → MvPowerSeries τ R.{u}}
    (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0) {f : MvPowerSeries σ R.{u}}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (MvPowerSeries.subst s f) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero hs) hs hf

private noncomputable def wAt {σ : Type*} (z : MvPowerSeries σ R.{u}) : MvPowerSeries σ R.{u} :=
  PowerSeries.subst z wSeries.{u}

private lemma wAt_const {σ : Type*} {z : MvPowerSeries σ R.{u}}
    (hz : MvPowerSeries.constantCoeff z = 0) : MvPowerSeries.constantCoeff (wAt.{u} z) = 0 :=
  ps_subst_const_zero hz wSeries_const

private lemma wAt_eq {σ : Type*} {z : MvPowerSeries σ R.{u}}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    wAt.{u} z = z ^ 3 + MvPowerSeries.C tR.{u} * z * wAt.{u} z + (wAt.{u} z) ^ 2 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hz
  have h := congr_arg (PowerSeries.substAlgHom hs) wSeries_eq.{u}
  simp only [map_add, map_mul, map_pow, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at h
  have hc : PowerSeries.subst z (PowerSeries.C tR.{u}) = MvPowerSeries.C tR.{u} := by
    rw [← Polynomial.coe_C, PowerSeries.subst_coe hs, Polynomial.aeval_C]
    rfl
  rw [hc] at h
  exact h

private lemma wAt_zero (σ : Type*) : wAt.{u} (0 : MvPowerSeries σ R.{u}) = 0 := by
  have h0 : MvPowerSeries.constantCoeff (0 : MvPowerSeries σ R.{u}) = 0 := map_zero _
  refine eq_of_weierstrass_fix ?_ (wAt_eq h0) (by simp)
  have hc : MvPowerSeries.constantCoeff
      (MvPowerSeries.C tR.{u} * (0 : MvPowerSeries σ R.{u}) + wAt.{u} 0 + 0) = 0 := by
    simp [wAt_const h0]
  simpa [add_assoc] using isUnit_one_add_mv hc

private lemma wAt_div_z3 {σ : Type*} {z : MvPowerSeries σ R.{u}}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    ∃ q : MvPowerSeries σ R.{u}, MvPowerSeries.constantCoeff q = 1 ∧ wAt.{u} z = z ^ 3 * q := by
  let d := MvPowerSeries.C tR.{u} * z + wAt.{u} z
  have hd : MvPowerSeries.constantCoeff d = 0 := by simp [d, hz, wAt_const hz]
  have hu : IsUnit (1 + d) := isUnit_one_add_mv hd
  have hfac : wAt.{u} z * (1 + d) = z ^ 3 := by
    calc wAt.{u} z * (1 + d)
        = wAt.{u} z + (MvPowerSeries.C tR.{u} * z * wAt.{u} z + (wAt.{u} z) ^ 2) := by
          simp only [d]; ring
      _ = z ^ 3 + ((MvPowerSeries.C tR.{u} * z * wAt.{u} z + (wAt.{u} z) ^ 2) +
            (MvPowerSeries.C tR.{u} * z * wAt.{u} z + (wAt.{u} z) ^ 2)) := by
          conv_lhs => arg 1; rw [wAt_eq hz]
          ring
      _ = z ^ 3 := by rw [char2_add_self, add_zero]
  refine ⟨↑hu.unit⁻¹, ?_, ?_⟩
  · have hmul := congr_arg (MvPowerSeries.constantCoeff (σ := σ) (R := R.{u})) hu.mul_val_inv
    rw [map_mul, map_add, map_one, hd, add_zero, one_mul] at hmul
    exact hmul
  · rw [← hfac, mul_assoc, hu.mul_val_inv, mul_one]

private noncomputable def invOneAdd {σ : Type*} (a : MvPowerSeries σ R.{u}) :
    MvPowerSeries σ R.{u} := by
  classical
  exact if ha : MvPowerSeries.constantCoeff a = 0 then ↑(isUnit_one_add_mv ha).unit⁻¹ else 0

private lemma mul_invOneAdd {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) : (1 + a) * invOneAdd.{u} a = 1 := by
  classical
  unfold invOneAdd
  rw [dif_pos ha]
  exact (isUnit_one_add_mv ha).mul_val_inv

private lemma invOneAdd_const {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    MvPowerSeries.constantCoeff (invOneAdd.{u} a) = 1 := by
  have h := congr_arg (MvPowerSeries.constantCoeff (σ := σ) (R := R.{u})) (mul_invOneAdd ha)
  rwa [map_mul, map_add, map_one, ha, add_zero, one_mul] at h

private lemma subst_invOneAdd {σ τ : Type*} [Finite σ] {s : σ → MvPowerSeries τ R.{u}}
    (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0) {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    MvPowerSeries.subst s (invOneAdd.{u} a) = invOneAdd.{u} (MvPowerSeries.subst s a) := by
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  have hsa : MvPowerSeries.constantCoeff (MvPowerSeries.subst s a) = 0 := mv_subst_const_zero hs ha
  have h1 : (1 + MvPowerSeries.subst s a) * MvPowerSeries.subst s (invOneAdd.{u} a) = 1 := by
    have h := congr_arg (MvPowerSeries.substAlgHom hsub) (mul_invOneAdd ha)
    simpa only [map_mul, map_add, map_one, MvPowerSeries.coe_substAlgHom] using h
  exact (isUnit_one_add_mv hsa).mul_left_cancel (h1.trans (mul_invOneAdd hsa).symm)

private noncomputable def lamAt {σ : Type*} (a b : MvPowerSeries σ R.{u}) :
    MvPowerSeries σ R.{u} :=
  (a ^ 2 + a * b + b ^ 2 + MvPowerSeries.C tR.{u} * wAt.{u} b) *
    invOneAdd.{u} (MvPowerSeries.C tR.{u} * a + wAt.{u} a + wAt.{u} b)

private noncomputable def z3At {σ : Type*} (a b : MvPowerSeries σ R.{u}) :
    MvPowerSeries σ R.{u} :=
  a + b + MvPowerSeries.C tR.{u} * lamAt.{u} a b + (lamAt.{u} a b) ^ 2

private noncomputable def w3At {σ : Type*} (a b : MvPowerSeries σ R.{u}) :
    MvPowerSeries σ R.{u} :=
  lamAt.{u} a b * z3At.{u} a b + wAt.{u} a + lamAt.{u} a b * a

private noncomputable def fAdd {σ : Type*} (a b : MvPowerSeries σ R.{u}) :
    MvPowerSeries σ R.{u} :=
  z3At.{u} a b * invOneAdd.{u} (MvPowerSeries.C tR.{u} * z3At.{u} a b + w3At.{u} a b)

private noncomputable def fNeg {σ : Type*} (a : MvPowerSeries σ R.{u}) :
    MvPowerSeries σ R.{u} :=
  a * invOneAdd.{u} (MvPowerSeries.C tR.{u} * a + wAt.{u} a)

private noncomputable def FSeries : MvPowerSeries (Fin 2) R.{u} :=
  fAdd.{u} (MvPowerSeries.X 0) (MvPowerSeries.X 1)

private noncomputable def invSeries : MvPowerSeries (Fin 1) R.{u} :=
  fNeg.{u} (MvPowerSeries.X 0)

private lemma lamAt_const {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.constantCoeff (lamAt.{u} a b) = 0 := by
  simp [lamAt, ha, hb, wAt_const hb]

private lemma z3At_const {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.constantCoeff (z3At.{u} a b) = 0 := by
  simp [z3At, ha, hb, lamAt_const ha hb]

private lemma w3At_const {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.constantCoeff (w3At.{u} a b) = 0 := by
  simp [w3At, ha, wAt_const ha, lamAt_const ha hb]

private lemma fAdd_const {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.constantCoeff (fAdd.{u} a b) = 0 := by
  simp [fAdd, z3At_const ha hb]

private lemma fNeg_const {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    MvPowerSeries.constantCoeff (fNeg.{u} a) = 0 := by
  simp [fNeg, ha]

private lemma subst_wAt {σ τ : Type*} [Finite σ] {s : σ → MvPowerSeries τ R.{u}}
    (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0) {c : MvPowerSeries σ R.{u}}
    (hc : MvPowerSeries.constantCoeff c = 0) :
    MvPowerSeries.subst s (wAt.{u} c) = wAt.{u} (MvPowerSeries.subst s c) := by
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  have hpc := (PowerSeries.HasSubst.of_constantCoeff_zero hc).const
  exact MvPowerSeries.subst_comp_subst_apply hpc hsub wSeries.{u}

private lemma subst_C_self {σ τ : Type*} {s : σ → MvPowerSeries τ R.{u}}
    (hs : MvPowerSeries.HasSubst s) (r : R.{u}) :
    MvPowerSeries.subst s (MvPowerSeries.C r) = MvPowerSeries.C r := by
  rw [← MvPowerSeries.coe_substAlgHom hs]
  exact (MvPowerSeries.substAlgHom hs).commutes r

private lemma subst_fAdd {σ τ : Type*} [Finite σ] {s : σ → MvPowerSeries τ R.{u}}
    (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0) {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.subst s (fAdd.{u} a b) =
      fAdd.{u} (MvPowerSeries.subst s a) (MvPowerSeries.subst s b) := by
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  have hd1 : MvPowerSeries.constantCoeff (MvPowerSeries.C tR.{u} * a + wAt.{u} a + wAt.{u} b) = 0 :=
    by simp [ha, wAt_const ha, wAt_const hb]
  have hlam : MvPowerSeries.subst s (lamAt.{u} a b) =
      lamAt.{u} (MvPowerSeries.subst s a) (MvPowerSeries.subst s b) := by
    have hd1_s : MvPowerSeries.subst s (MvPowerSeries.C tR.{u} * a + wAt.{u} a + wAt.{u} b) =
        MvPowerSeries.C tR.{u} * MvPowerSeries.subst s a + wAt.{u} (MvPowerSeries.subst s a) +
          wAt.{u} (MvPowerSeries.subst s b) := by
      rw [← MvPowerSeries.coe_substAlgHom hsub]
      simp only [map_add, map_mul, MvPowerSeries.coe_substAlgHom, subst_C_self hsub,
        subst_wAt hs ha, subst_wAt hs hb]
    rw [← MvPowerSeries.coe_substAlgHom hsub]
    simp only [lamAt, map_mul, map_add, map_pow, MvPowerSeries.coe_substAlgHom,
      subst_invOneAdd hs hd1, hd1_s, subst_wAt hs hb, subst_C_self hsub]
  have hz3 : MvPowerSeries.subst s (z3At.{u} a b) =
      z3At.{u} (MvPowerSeries.subst s a) (MvPowerSeries.subst s b) := by
    rw [← MvPowerSeries.coe_substAlgHom hsub]
    simp only [z3At, map_add, map_mul, map_pow, MvPowerSeries.coe_substAlgHom, hlam,
      subst_C_self hsub]
  have hw3 : MvPowerSeries.subst s (w3At.{u} a b) =
      w3At.{u} (MvPowerSeries.subst s a) (MvPowerSeries.subst s b) := by
    rw [← MvPowerSeries.coe_substAlgHom hsub]
    simp only [w3At, map_add, map_mul, MvPowerSeries.coe_substAlgHom, hlam, hz3, subst_wAt hs ha]
  have hd2 : MvPowerSeries.constantCoeff
      (MvPowerSeries.C tR.{u} * z3At.{u} a b + w3At.{u} a b) = 0 := by
    simp [z3At_const ha hb, w3At_const ha hb]
  have hd2_s : MvPowerSeries.subst s (MvPowerSeries.C tR.{u} * z3At.{u} a b + w3At.{u} a b) =
      MvPowerSeries.C tR.{u} * z3At.{u} (MvPowerSeries.subst s a) (MvPowerSeries.subst s b) +
        w3At.{u} (MvPowerSeries.subst s a) (MvPowerSeries.subst s b) := by
    rw [← MvPowerSeries.coe_substAlgHom hsub]
    simp only [map_add, map_mul, MvPowerSeries.coe_substAlgHom, subst_C_self hsub, hz3, hw3]
  rw [← MvPowerSeries.coe_substAlgHom hsub]
  simp only [fAdd, map_mul, MvPowerSeries.coe_substAlgHom, subst_invOneAdd hs hd2, hd2_s, hz3]

private lemma subst_fNeg {σ τ : Type*} [Finite σ] {s : σ → MvPowerSeries τ R.{u}}
    (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0) {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    MvPowerSeries.subst s (fNeg.{u} a) = fNeg.{u} (MvPowerSeries.subst s a) := by
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  have hd : MvPowerSeries.constantCoeff (MvPowerSeries.C tR.{u} * a + wAt.{u} a) = 0 := by
    simp [ha, wAt_const ha]
  have hd_s : MvPowerSeries.subst s (MvPowerSeries.C tR.{u} * a + wAt.{u} a) =
      MvPowerSeries.C tR.{u} * MvPowerSeries.subst s a + wAt.{u} (MvPowerSeries.subst s a) := by
    rw [← MvPowerSeries.coe_substAlgHom hsub]
    simp only [map_add, map_mul, MvPowerSeries.coe_substAlgHom, subst_C_self hsub, subst_wAt hs ha]
  rw [← MvPowerSeries.coe_substAlgHom hsub]
  simp only [fNeg, map_mul, MvPowerSeries.coe_substAlgHom, subst_invOneAdd hs hd, hd_s]

private lemma subst_FSeries {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.subst ![a, b] FSeries.{u} = fAdd.{u} a b := by
  have hs : ∀ i : Fin 2, MvPowerSeries.constantCoeff (![a, b] i) = 0 := by
    intro i; fin_cases i <;> assumption
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  rw [FSeries, subst_fAdd hs (by simp) (by simp), MvPowerSeries.subst_X hsub,
    MvPowerSeries.subst_X hsub]
  rfl

private lemma lamAt_mul_denom {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    lamAt.{u} a b * (1 + (MvPowerSeries.C tR.{u} * a + wAt.{u} a + wAt.{u} b)) =
      a ^ 2 + a * b + b ^ 2 + MvPowerSeries.C tR.{u} * wAt.{u} b := by
  let d := MvPowerSeries.C tR.{u} * a + wAt.{u} a + wAt.{u} b
  have hd : MvPowerSeries.constantCoeff d = 0 := by simp [d, ha, wAt_const ha, wAt_const hb]
  calc lamAt.{u} a b * (1 + d)
      = (a ^ 2 + a * b + b ^ 2 + MvPowerSeries.C tR.{u} * wAt.{u} b) *
          ((1 + d) * invOneAdd.{u} d) := by simp only [lamAt, d]; ring
    _ = _ := by rw [mul_invOneAdd hd, mul_one]

private lemma char2_zero_of_two_dvd {A : Type*} [CommRing A] [CharP A 2] (a : A) :
    2 * a = 0 := by
  rw [char2_two, zero_mul]

private lemma lamAt_secant {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    (a + b) * lamAt.{u} a b = wAt.{u} a + wAt.{u} b := by
  let t : MvPowerSeries σ R.{u} := MvPowerSeries.C tR.{u}
  let d := t * a + wAt.{u} a + wAt.{u} b
  have hd : MvPowerSeries.constantCoeff d = 0 := by simp [d, t, ha, wAt_const ha, wAt_const hb]
  apply (isUnit_one_add_mv hd).mul_right_cancel
  have h1 : (a + b) * lamAt.{u} a b * (1 + d) =
      (a + b) * (a ^ 2 + a * b + b ^ 2 + t * wAt.{u} b) := by
    rw [mul_assoc, lamAt_mul_denom ha hb]
  have h2 : (wAt.{u} a + wAt.{u} b) * (1 + d) =
      (a + b) * (a ^ 2 + a * b + b ^ 2 + t * wAt.{u} b) := by
    have hwa : wAt.{u} a + t * a * wAt.{u} a + (wAt.{u} a) ^ 2 = a ^ 3 := by
      conv_lhs => arg 1; arg 1; rw [wAt_eq ha]
      calc (a ^ 3 + t * a * wAt.{u} a + (wAt.{u} a) ^ 2) + t * a * wAt.{u} a + (wAt.{u} a) ^ 2
          = a ^ 3 + 2 * (t * a * wAt.{u} a + (wAt.{u} a) ^ 2) := by ring
        _ = a ^ 3 := by rw [char2_zero_of_two_dvd, add_zero]
    have hwb : wAt.{u} b + (wAt.{u} b) ^ 2 = b ^ 3 + t * b * wAt.{u} b := by
      conv_lhs => arg 1; rw [wAt_eq hb]
      calc (b ^ 3 + t * b * wAt.{u} b + (wAt.{u} b) ^ 2) + (wAt.{u} b) ^ 2
          = b ^ 3 + t * b * wAt.{u} b + 2 * (wAt.{u} b) ^ 2 := by ring
        _ = _ := by rw [char2_zero_of_two_dvd, add_zero]
    calc (wAt.{u} a + wAt.{u} b) * (1 + d)
        = (wAt.{u} a + t * a * wAt.{u} a + (wAt.{u} a) ^ 2) + (wAt.{u} b + (wAt.{u} b) ^ 2) +
            t * a * wAt.{u} b + 2 * (wAt.{u} a * wAt.{u} b) := by simp only [d]; ring
      _ = a ^ 3 + b ^ 3 + t * (a + b) * wAt.{u} b := by
          rw [hwa, hwb, char2_zero_of_two_dvd, add_zero]; ring
      _ = (a + b) * (a ^ 2 + a * b + b ^ 2 + t * wAt.{u} b) := by
          have : a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 + a * b + b ^ 2) := by
            calc a ^ 3 + b ^ 3
                = (a + b) * (a ^ 2 + a * b + b ^ 2) - 2 * (a ^ 2 * b + a * b ^ 2) := by ring
              _ = _ := by rw [char2_zero_of_two_dvd, sub_zero]
          rw [this]; ring
  exact h1.trans h2.symm

private lemma w3At_curve {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    w3At.{u} a b = (z3At.{u} a b) ^ 3 + MvPowerSeries.C tR.{u} * z3At.{u} a b * w3At.{u} a b +
      (w3At.{u} a b) ^ 2 := by
  set L := lamAt.{u} a b
  set z3 := z3At.{u} a b
  set nu := wAt.{u} a + L * a
  set t := MvPowerSeries.C tR.{u}
  have hP : ∀ z : MvPowerSeries σ R.{u},
      z ^ 3 + t * z * (L * z + nu) + (L * z + nu) ^ 2 + (L * z + nu) =
        z ^ 3 + (t * L + L ^ 2) * z ^ 2 + (t * nu + L) * z + (nu ^ 2 + nu) := fun z => by
    calc z ^ 3 + t * z * (L * z + nu) + (L * z + nu) ^ 2 + (L * z + nu)
        = z ^ 3 + (t * L + L ^ 2) * z ^ 2 + (t * nu + L) * z + (nu ^ 2 + nu) +
            2 * (L * nu * z) := by ring
      _ = _ := by rw [char2_zero_of_two_dvd, add_zero]
  have hra : a ^ 3 + (t * L + L ^ 2) * a ^ 2 + (t * nu + L) * a + (nu ^ 2 + nu) = 0 := by
    rw [← hP a]
    have hLa : L * a + nu = wAt.{u} a := by
      calc L * a + (wAt.{u} a + L * a) = wAt.{u} a + 2 * (L * a) := by ring
        _ = wAt.{u} a := by rw [char2_zero_of_two_dvd, add_zero]
    rw [hLa]
    conv_lhs => arg 2; rw [wAt_eq ha]
    exact char2_add_self _
  have hsec : wAt.{u} b = wAt.{u} a + (a + b) * L := by
    apply char2_eq_of_add_eq_zero
    rw [← add_assoc, add_comm (wAt.{u} b), ← lamAt_secant ha hb, char2_add_self]
  have hcoeff : t * nu + L = a * b + (a + b) * (a + b + t * L + L ^ 2) := by
    have hL := lamAt_mul_denom ha hb
    change L * (1 + (t * a + wAt.{u} a + wAt.{u} b)) =
      a ^ 2 + a * b + b ^ 2 + t * wAt.{u} b at hL
    rw [hsec] at hL
    apply char2_eq_of_add_eq_zero
    calc (t * nu + L) + (a * b + (a + b) * (a + b + t * L + L ^ 2))
        = (L * (1 + (t * a + wAt.{u} a + (wAt.{u} a + (a + b) * L))) +
            (a ^ 2 + a * b + b ^ 2 + t * (wAt.{u} a + (a + b) * L))) +
            2 * (a * b - L * wAt.{u} a) := by simp only [nu]; ring
      _ = 0 := by rw [hL, char2_add_self, char2_zero_of_two_dvd, add_zero]
  have hz3_rel : t * L + L ^ 2 = a + b + z3 := by
    apply char2_eq_of_add_eq_zero
    calc (t * L + L ^ 2) + (a + b + (a + b + t * L + L ^ 2))
        = 2 * (a + b + t * L + L ^ 2) := by ring
      _ = 0 := char2_zero_of_two_dvd _
  have hrz3 : z3 ^ 3 + (t * L + L ^ 2) * z3 ^ 2 + (t * nu + L) * z3 + (nu ^ 2 + nu) = 0 := by
    have hsum : (z3 ^ 3 + (t * L + L ^ 2) * z3 ^ 2 + (t * nu + L) * z3 + (nu ^ 2 + nu)) +
        (a ^ 3 + (t * L + L ^ 2) * a ^ 2 + (t * nu + L) * a + (nu ^ 2 + nu)) = 0 := by
      have hcz : a + b + t * L + L ^ 2 = z3 := rfl
      rw [hcoeff, hcz, hz3_rel]
      calc (z3 ^ 3 + (a + b + z3) * z3 ^ 2 + (a * b + (a + b) * z3) * z3 + (nu ^ 2 + nu)) +
              (a ^ 3 + (a + b + z3) * a ^ 2 + (a * b + (a + b) * z3) * a + (nu ^ 2 + nu))
          = 2 * (z3 ^ 3 + (a + b) * z3 ^ 2 + a ^ 3 + a ^ 2 * b + a ^ 2 * z3 + a * b * z3 +
              nu ^ 2 + nu) := by ring
        _ = 0 := char2_zero_of_two_dvd _
    rwa [hra, add_zero] at hsum
  rw [← hP z3, show L * z3 + nu = w3At.{u} a b by simp only [w3At, L, z3, nu]; ring] at hrz3
  exact (char2_eq_of_add_eq_zero hrz3).symm

private lemma wAt_neg_formula {σ : Type*} {z w : MvPowerSeries σ R.{u}}
    (hz : MvPowerSeries.constantCoeff z = 0) (hw : MvPowerSeries.constantCoeff w = 0)
    (heq : w = z ^ 3 + MvPowerSeries.C tR.{u} * z * w + w ^ 2) :
    wAt.{u} (z * invOneAdd.{u} (MvPowerSeries.C tR.{u} * z + w)) =
      w * invOneAdd.{u} (MvPowerSeries.C tR.{u} * z + w) := by
  let t : MvPowerSeries σ R.{u} := MvPowerSeries.C tR.{u}
  let d := t * z + w
  have hd : MvPowerSeries.constantCoeff d = 0 := by simp [d, t, hz, hw]
  set v := invOneAdd.{u} d
  have huv : (1 + d) * v = 1 := mul_invOneAdd hd
  have hzv : MvPowerSeries.constantCoeff (z * v) = 0 := by simp [hz]
  have hwv : MvPowerSeries.constantCoeff (w * v) = 0 := by simp [hw]
  refine eq_of_weierstrass_fix ?_ (wAt_eq hzv) ?_
  · have hc : MvPowerSeries.constantCoeff (t * (z * v) + wAt.{u} (z * v) + w * v) = 0 := by
      simp [hzv, wAt_const hzv, hwv]
    simpa [add_assoc] using isUnit_one_add_mv hc
  · apply ((isUnit_one_add_mv hd).pow 3).mul_left_cancel
    have h1 : (1 + d) ^ 3 * (w * v) = w * (1 + d) ^ 2 := by
      calc (1 + d) ^ 3 * (w * v) = w * (1 + d) ^ 2 * ((1 + d) * v) := by ring
        _ = w * (1 + d) ^ 2 := by rw [huv, mul_one]
    have h2 : (1 + d) ^ 3 * ((z * v) ^ 3 + t * (z * v) * (w * v) + (w * v) ^ 2) =
        z ^ 3 + t * z * w * (1 + d) + w ^ 2 * (1 + d) := by
      calc (1 + d) ^ 3 * ((z * v) ^ 3 + t * (z * v) * (w * v) + (w * v) ^ 2)
          = z ^ 3 * ((1 + d) * v) ^ 3 + t * z * w * (1 + d) * ((1 + d) * v) ^ 2 +
              w ^ 2 * (1 + d) * ((1 + d) * v) ^ 2 := by ring
        _ = _ := by rw [huv]; ring
    rw [h1, h2]
    apply char2_eq_of_add_eq_zero
    calc w * (1 + d) ^ 2 + (z ^ 3 + t * z * w * (1 + d) + w ^ 2 * (1 + d))
        = (w + (z ^ 3 + t * z * w + w ^ 2)) +
            2 * (w * (t * z + w) + w * (t * z + w) ^ 2) := by
          simp only [d]; ring
      _ = 0 := by rw [← heq, char2_add_self, char2_zero_of_two_dvd, add_zero]

private lemma wAt_fAdd {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    wAt.{u} (fAdd.{u} a b) =
      w3At.{u} a b * invOneAdd.{u} (MvPowerSeries.C tR.{u} * z3At.{u} a b + w3At.{u} a b) :=
  wAt_neg_formula (z3At_const ha hb) (w3At_const ha hb) (w3At_curve ha hb)

private lemma wAt_fNeg {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    wAt.{u} (fNeg.{u} a) =
      wAt.{u} a * invOneAdd.{u} (MvPowerSeries.C tR.{u} * a + wAt.{u} a) :=
  wAt_neg_formula ha (wAt_const ha) (wAt_eq ha)

private lemma FSeries_comm :
    fAdd.{u} (MvPowerSeries.X (0 : Fin 2)) (MvPowerSeries.X 1) =
      fAdd.{u} (MvPowerSeries.X 1) (MvPowerSeries.X 0) := by
  set x0 : MvPowerSeries (Fin 2) R.{u} := MvPowerSeries.X 0
  set x1 : MvPowerSeries (Fin 2) R.{u} := MvPowerSeries.X 1
  have h0 : MvPowerSeries.constantCoeff x0 = 0 := by simp [x0]
  have h1 : MvPowerSeries.constantCoeff x1 = 0 := by simp [x1]
  have hne : x0 + x1 ≠ 0 := fun h => by
    have hc := congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h
    rw [map_add, MvPowerSeries.coeff_index_single_self_X, MvPowerSeries.coeff_index_single_X,
      if_neg Fin.zero_ne_one, add_zero, map_zero] at hc
    exact one_ne_zero hc
  have hlam : lamAt.{u} x0 x1 = lamAt.{u} x1 x0 := by
    apply mul_left_cancel₀ hne
    rw [lamAt_secant h0 h1, add_comm x0 x1, lamAt_secant h1 h0, add_comm]
  have hz3 : z3At.{u} x0 x1 = z3At.{u} x1 x0 := by simp only [z3At, hlam, add_comm x0 x1]
  have hw3 : w3At.{u} x0 x1 = w3At.{u} x1 x0 := by
    apply char2_eq_of_add_eq_zero
    simp only [w3At, hlam, hz3]
    calc (lamAt.{u} x1 x0 * z3At.{u} x1 x0 + wAt.{u} x0 + lamAt.{u} x1 x0 * x0) +
            (lamAt.{u} x1 x0 * z3At.{u} x1 x0 + wAt.{u} x1 + lamAt.{u} x1 x0 * x1)
        = (wAt.{u} x0 + wAt.{u} x1) + (x1 + x0) * lamAt.{u} x1 x0 +
            2 * (lamAt.{u} x1 x0 * z3At.{u} x1 x0) := by ring
      _ = 0 := by
          rw [char2_zero_of_two_dvd, add_zero, lamAt_secant h1 h0, add_comm (wAt.{u} x1),
            char2_add_self]
  simp only [fAdd, hz3, hw3]

private lemma fAdd_comm {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    fAdd.{u} a b = fAdd.{u} b a := by
  rw [← subst_FSeries ha hb, FSeries, FSeries_comm]
  have hs : ∀ i : Fin 2, MvPowerSeries.constantCoeff (![a, b] i) = 0 := by
    intro i; fin_cases i <;> assumption
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  rw [subst_fAdd hs (by simp) (by simp), MvPowerSeries.subst_X hsub, MvPowerSeries.subst_X hsub]
  rfl

private lemma fAdd_zero {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) : fAdd.{u} a 0 = a := by
  have h0 : MvPowerSeries.constantCoeff (0 : MvPowerSeries σ R.{u}) = 0 := map_zero _
  set t := MvPowerSeries.C tR.{u}
  set w := wAt.{u} a
  let d := t * a + w
  have hd : MvPowerSeries.constantCoeff d = 0 := by simp [d, t, w, ha, wAt_const ha]
  set v := invOneAdd.{u} d
  have huv : (1 + d) * v = 1 := mul_invOneAdd hd
  have hwa : w = a ^ 3 + t * a * w + w ^ 2 := wAt_eq ha
  have hlam : lamAt.{u} a 0 = a ^ 2 * v := by simp [lamAt, wAt_zero, d, t, w, v]
  have hz3 : z3At.{u} a 0 = a * v := by
    apply ((isUnit_one_add_mv hd).pow 2).mul_left_cancel
    have hlhs : (1 + d) ^ 2 * z3At.{u} a 0 = a * (1 + d) ^ 2 + t * a ^ 2 * (1 + d) + a ^ 4 := by
      simp only [z3At, hlam, add_zero]
      calc (1 + d) ^ 2 * (a + t * (a ^ 2 * v) + (a ^ 2 * v) ^ 2)
          = a * (1 + d) ^ 2 + t * a ^ 2 * (1 + d) * ((1 + d) * v) +
              a ^ 4 * ((1 + d) * v) ^ 2 := by ring
        _ = _ := by rw [huv]; ring
    have hrhs : (1 + d) ^ 2 * (a * v) = a * (1 + d) := by
      calc (1 + d) ^ 2 * (a * v) = a * (1 + d) * ((1 + d) * v) := by ring
        _ = a * (1 + d) := by rw [huv, mul_one]
    rw [hlhs, hrhs]
    apply char2_eq_of_add_eq_zero
    calc (a * (1 + d) ^ 2 + t * a ^ 2 * (1 + d) + a ^ 4) + a * (1 + d)
        = a * ((a ^ 3 + t * a * w + w ^ 2) + w) +
            2 * (a + 2 * t * a ^ 2 + a * w + t ^ 2 * a ^ 3 + t * a ^ 2 * w) := by
          simp only [d]; ring
      _ = 0 := by rw [← hwa, char2_add_self, mul_zero, char2_zero_of_two_dvd, add_zero]
  let d2 := t * z3At.{u} a 0 + w3At.{u} a 0
  have hd2 : MvPowerSeries.constantCoeff d2 = 0 := by
    simp [d2, t, z3At_const ha h0, w3At_const ha h0]
  have hprod : (1 + d2) * (1 + d) = 1 := by
    apply (isUnit_one_add_mv hd).mul_left_cancel
    have hlhs : (1 + d) * ((1 + d2) * (1 + d)) =
        (1 + d) ^ 2 + t * a * (1 + d) + a ^ 3 + w * (1 + d) ^ 2 + a ^ 3 * (1 + d) := by
      simp only [d2, w3At, hlam, hz3, w]
      calc (1 + d) * ((1 + (t * (a * v) + (a ^ 2 * v * (a * v) + w + a ^ 2 * v * a))) * (1 + d))
          = (1 + d) ^ 2 + t * a * (1 + d) * ((1 + d) * v) + a ^ 3 * ((1 + d) * v) ^ 2 +
              w * (1 + d) ^ 2 + a ^ 3 * (1 + d) * ((1 + d) * v) := by ring
        _ = _ := by rw [huv]; ring
    rw [hlhs, mul_one]
    apply char2_eq_of_add_eq_zero
    calc ((1 + d) ^ 2 + t * a * (1 + d) + a ^ 3 + w * (1 + d) ^ 2 + a ^ 3 * (1 + d)) + (1 + d)
        = d * ((a ^ 3 + t * a * w + w ^ 2) + w) +
            2 * ((1 + d) ^ 2 + a ^ 3) := by simp only [d]; ring
      _ = 0 := by rw [← hwa, char2_add_self, mul_zero, char2_zero_of_two_dvd, add_zero]
  calc fAdd.{u} a 0 = a * v * invOneAdd.{u} d2 := by simp only [fAdd, hz3, d2, t]
    _ = a * v * ((1 + d2) * (1 + d) * invOneAdd.{u} d2) := by rw [hprod, one_mul]
    _ = a * ((1 + d) * v) * ((1 + d2) * invOneAdd.{u} d2) := by ring
    _ = a := by rw [huv, mul_invOneAdd hd2, mul_one, mul_one]

private lemma zero_fAdd {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) : fAdd.{u} 0 a = a := by
  rw [fAdd_comm (map_zero _) ha, fAdd_zero ha]

private lemma coeff_single1_of_mul_cube {k : ℕ} (i : Fin k) (z q : MvPowerSeries (Fin k) R.{u})
    (hz : MvPowerSeries.constantCoeff z = 0) :
    MvPowerSeries.coeff (Finsupp.single i 1) (z ^ 3 * q) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hcase : p.1 = 0 ∨ p.1 = Finsupp.single i 1 := by
    by_cases h0 : p.1 i = 0
    · left; ext j
      have hj := Finsupp.ext_iff.mp hp j
      by_cases hji : j = i
      · subst hji; exact h0
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, Nat.add_eq_zero_iff] at hj
        exact hj.1
    · right; ext j
      have hj := Finsupp.ext_iff.mp hp j
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hj ⊢; omega
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, Nat.add_eq_zero_iff] at hj
        rw [hj.1, Finsupp.single_eq_of_ne hji]
  have hz3 : MvPowerSeries.coeff p.1 (z ^ 3) = 0 := by
    rw [show z ^ 3 = z * (z * z) by ring, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rcases hcase with hp0 | hp1
    · rw [hp0] at hr
      have hr1 : r.1 = 0 := by ext j; have := Finsupp.ext_iff.mp hr j; simp at this; exact this.1
      rw [hr1, MvPowerSeries.coeff_zero_eq_constantCoeff, hz, zero_mul]
    · rw [hp1] at hr
      by_cases hr10 : r.1 = 0
      · rw [hr10, MvPowerSeries.coeff_zero_eq_constantCoeff, hz, zero_mul]
      · have hr20 : r.2 = 0 := by
          ext j
          have hj := Finsupp.ext_iff.mp hr j
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hj
            have hne : r.1 j ≠ 0 := fun h => hr10 (by
              ext l; have hl := Finsupp.ext_iff.mp hr l
              by_cases hlj : l = j
              · subst hlj; exact h
              · simp [Finsupp.single_eq_of_ne hlj] at hl; exact hl.1)
            simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          · simp [Finsupp.single_eq_of_ne hji] at hj; exact hj.2
        rw [hr20, MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, hz, mul_zero, mul_zero]
  rw [hz3, zero_mul]

private lemma coeff_single1_wAt {k : ℕ} (i : Fin k) {z : MvPowerSeries (Fin k) R.{u}}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    MvPowerSeries.coeff (Finsupp.single i 1) (wAt.{u} z) = 0 := by
  obtain ⟨q, _, hq⟩ := wAt_div_z3 hz
  rw [hq]
  exact coeff_single1_of_mul_cube i z q hz

private lemma coeff_single_one_mul {k : ℕ} (i : Fin k) (a b : MvPowerSeries (Fin k) R.{u}) :
    MvPowerSeries.coeff (Finsupp.single i 1) (a * b) =
      MvPowerSeries.constantCoeff a * MvPowerSeries.coeff (Finsupp.single i 1) b +
        MvPowerSeries.coeff (Finsupp.single i 1) a * MvPowerSeries.constantCoeff b := by
  let e := Finsupp.single i (1 : ℕ)
  have hne : (0 : Fin k →₀ ℕ) ≠ e := fun h => by
    simpa [e] using Finsupp.ext_iff.mp h i
  have hanti : Finset.HasAntidiagonal.antidiagonal e = {(0, e), (e, 0)} := by
    ext ⟨p, q⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro hpq
      by_cases hp : p i = 0
      · left
        have hp0 : p = 0 := by
          ext j; have hj := Finsupp.ext_iff.mp hpq j
          by_cases hji : j = i
          · subst hji; exact hp
          · simp [e, Finsupp.single_eq_of_ne hji] at hj; exact hj.1
        exact ⟨hp0, by simpa [hp0] using hpq⟩
      · right
        have hq0 : q = 0 := by
          ext j; have hj := Finsupp.ext_iff.mp hpq j
          by_cases hji : j = i
          · subst hji
            simp only [e, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
              Pi.zero_apply] at hj ⊢
            omega
          · simp [e, Finsupp.single_eq_of_ne hji] at hj; exact hj.2
        exact ⟨by simpa [hq0] using hpq, hq0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [MvPowerSeries.coeff_mul, hanti, Finset.sum_pair (fun h => hne (Prod.mk.inj h).1)]
  simp [e, MvPowerSeries.coeff_zero_eq_constantCoeff]

private lemma fAdd_fNeg {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) : fAdd.{u} a (fNeg.{u} a) = 0 := by
  suffices h : fAdd.{u} (MvPowerSeries.X (0 : Fin 1))
      (fNeg.{u} (MvPowerSeries.X (0 : Fin 1))) = 0 by
    have hs : ∀ _ : Fin 1, MvPowerSeries.constantCoeff a = 0 := fun _ => ha
    have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
    have hc : MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 1) (R := R.{u})) = 0 := by simp
    have h1 := congr_arg (MvPowerSeries.subst (fun _ : Fin 1 => a)) h
    rw [subst_fAdd hs hc (fNeg_const hc), subst_fNeg hs hc, MvPowerSeries.subst_X hsub,
      ← MvPowerSeries.coe_substAlgHom hsub, map_zero] at h1
    exact h1
  set x : MvPowerSeries (Fin 1) R.{u} := MvPowerSeries.X 0
  have hx : MvPowerSeries.constantCoeff x = 0 := by simp [x]
  set t := MvPowerSeries.C tR.{u}
  set w := wAt.{u} x
  let d := t * x + w
  have hd : MvPowerSeries.constantCoeff d = 0 := by simp [d, t, w, hx, wAt_const hx]
  set v := invOneAdd.{u} d
  have huv : (1 + d) * v = 1 := mul_invOneAdd hd
  set x' := fNeg.{u} x
  have hx' : MvPowerSeries.constantCoeff x' = 0 := fNeg_const hx
  have hxsum : x + x' = x * d * v := by
    calc x + x' = x * ((1 + d) * v) + x * v := by rw [huv, mul_one]; rfl
      _ = x * d * v + 2 * (x * v) := by ring
      _ = x * d * v := by rw [char2_zero_of_two_dvd, add_zero]
  have hwsum : w + wAt.{u} x' = w * d * v := by
    rw [wAt_fNeg hx]
    calc w + w * v = w * ((1 + d) * v) + w * v := by rw [huv, mul_one]
      _ = w * d * v + 2 * (w * v) := by ring
      _ = w * d * v := by rw [char2_zero_of_two_dvd, add_zero]
  have hx_ne : x ≠ 0 := fun h => by
    simpa [x, MvPowerSeries.coeff_X] using
      congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)) h
  have hd_ne : d ≠ 0 := fun h => by
    have hc := congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)) h
    simp only [d, t, w, map_add, coeff_single1_wAt 0 hx, add_zero, MvPowerSeries.coeff_C_mul,
      x, MvPowerSeries.coeff_index_single_self_X, mul_one, map_zero] at hc
    simpa [tR] using congr_arg (PowerSeries.coeff 1) hc
  have hv_ne : v ≠ 0 := fun h => by simp [h] at huv
  have hsum_ne : x + x' ≠ 0 := by rw [hxsum]; exact mul_ne_zero (mul_ne_zero hx_ne hd_ne) hv_ne
  have hLmul : x * lamAt.{u} x x' = w := by
    apply mul_left_cancel₀ hsum_ne
    calc (x + x') * (x * lamAt.{u} x x') = x * ((x + x') * lamAt.{u} x x') := by ring
      _ = x * (w + wAt.{u} x') := by rw [lamAt_secant hx hx']
      _ = (x + x') * w := by rw [hxsum, hwsum]; ring
  have hz3 : z3At.{u} x x' = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hx_ne) (isUnit_one_add_mv hd).ne_zero)
    rw [mul_zero]
    calc x ^ 2 * (1 + d) * z3At.{u} x x'
        = x ^ 3 * (1 + d) + x ^ 3 * ((1 + d) * v) + t * x * (x * lamAt.{u} x x') * (1 + d) +
            (x * lamAt.{u} x x') ^ 2 * (1 + d) := by simp only [z3At, x', fNeg, d, t, w, v]; ring
      _ = (1 + d) * (x ^ 3 + t * x * w + w ^ 2) + x ^ 3 := by rw [huv, hLmul]; ring
      _ = (1 + d) * w + x ^ 3 := by
          have hw_eq : x ^ 3 + t * x * w + w ^ 2 = w := (wAt_eq hx).symm
          rw [hw_eq]
      _ = w + (x ^ 3 + t * x * w + w ^ 2) := by simp only [d]; ring
      _ = 0 := by
          have hw_eq : x ^ 3 + t * x * w + w ^ 2 = w := (wAt_eq hx).symm
          rw [hw_eq]; exact char2_add_self _
  simp [fAdd, hz3]

/-- Abstract characteristic-`2` elliptic curve addition on `y² + t x y + y = x³` in `(z, w)`
coordinates (`x = z / w`, `y = 1 / w`), keeping `FSeries_assoc` completely field-abstract. -/
private def deuringCurve {K : Type*} [Field K] (t : K) : WeierstrassCurve.Affine K :=
  { a₁ := t, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := 0 }

private lemma deuring_nonsingular {K : Type*} [Field K] [CharP K 2] {t z w : K}
    (ht : t ^ 3 ≠ 1) (hw : w ≠ 0) (hc : w = z ^ 3 + t * z * w + w ^ 2) :
    (deuringCurve t).Nonsingular (z / w) (1 / w) := by
  have heq : (deuringCurve t).Equation (z / w) (1 / w) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [deuringCurve, zero_mul, one_mul, add_zero]
    rw [div_pow, div_pow, one_pow, show t * (z / w) * (1 / w) = t * z / w ^ 2 by ring]
    apply mul_right_cancel₀ (pow_ne_zero 3 hw)
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    have hlhs : (1 / w ^ 2 + t * z / w ^ 2 + 1 / w) * w ^ 3 = w + t * z * w + w ^ 2 := by
      field_simp
    have hrhs : (z ^ 3 / w ^ 3) * w ^ 3 = z ^ 3 := div_mul_cancel₀ _ (pow_ne_zero 3 hw)
    rw [hlhs, hrhs]
    apply char2_eq_of_add_eq_zero
    conv_lhs => arg 1; arg 1; arg 1; rw [hc]
    calc ((z ^ 3 + t * z * w + w ^ 2) + t * z * w + w ^ 2) + z ^ 3
        = 2 * (z ^ 3 + t * z * w + w ^ 2) := by ring
      _ = 0 := char2_zero_of_two_dvd _
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, ?_⟩
  by_contra h
  rw [not_or, not_ne_iff, not_ne_iff] at h
  rcases h with ⟨hdx, hdy⟩
  set x := z / w
  set y := 1 / w
  dsimp only [deuringCurve] at hdx hdy
  have htx : t * x = 1 := by
    rw [char2_neg, char2_sub, char2_sub] at hdy
    apply char2_eq_of_add_eq_zero
    calc t * x + 1 = y + (y + t * x + 1) := by
            rw [← add_assoc, ← add_assoc, char2_add_self, zero_add]
      _ = 0 := by conv_lhs => arg 1; rw [hdy]
                  exact char2_add_self _
  have hty : t * y = x ^ 2 := by
    rw [char2_three K] at hdx
    simpa using hdx
  have heq' : y ^ 2 + t * x * y + y = x ^ 3 := by
    have := ((deuringCurve t).equation_iff x y).mp heq
    simpa [deuringCurve] using this
  have hstep : x ^ 4 = t ^ 2 * x ^ 3 := by
    calc x ^ 4 = (t * y) ^ 2 + 2 * (t * (t * y)) := by
            rw [char2_zero_of_two_dvd, add_zero, hty]; ring
      _ = (t * y) ^ 2 + (t * x) * (t * y) * t + t * (t * y) := by rw [htx]; ring
      _ = t ^ 2 * (y ^ 2 + t * x * y + y) := by ring
      _ = t ^ 2 * x ^ 3 := by rw [heq']
  apply ht
  calc t ^ 3 = t ^ 3 * (t * x) ^ 3 := by rw [htx, one_pow, mul_one]
    _ = t ^ 4 * (t ^ 2 * x ^ 3) := by ring
    _ = (t * x) ^ 4 := by rw [← hstep]; ring
    _ = 1 := by rw [htx, one_pow]

private lemma deuring_point_add {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
    {t a wa b wb L z3 w3 v : K} (ht : t ^ 3 ≠ 1)
    (hwa : wa ≠ 0) (hwb : wb ≠ 0) (hw3 : w3 ≠ 0) (hv : (1 + t * z3 + w3) * v = 1)
    (hca : wa = a ^ 3 + t * a * wa + wa ^ 2)
    (hcb : wb = b ^ 3 + t * b * wb + wb ^ 2)
    (hc3 : w3 = z3 ^ 3 + t * z3 * w3 + w3 ^ 2)
    (hsec : (a + b) * L = wa + wb)
    (hw3_def : w3 = L * z3 + wa + L * a)
    (hxne : a * wb ≠ b * wa)
    (hza : z3 ≠ a) (hzb : z3 ≠ b) :
    let hvne : v ≠ 0 := fun h => by simp [h] at hv
    (WeierstrassCurve.Affine.Point.some ((z3 * v) / (w3 * v)) (1 / (w3 * v))
      (deuring_nonsingular ht (mul_ne_zero hw3 hvne) (by
        have htu : 1 + t * z3 + w3 ≠ 0 := fun h => by simp [h] at hv
        apply mul_left_cancel₀ (pow_ne_zero 3 htu)
        calc (1 + t * z3 + w3) ^ 3 * (w3 * v)
            = w3 * (1 + t * z3 + w3) ^ 2 * ((1 + t * z3 + w3) * v) := by ring
          _ = w3 * (1 + t * z3 + w3) ^ 2 := by rw [hv, mul_one]
          _ = z3 ^ 3 + t * z3 * w3 * (1 + t * z3 + w3) + w3 ^ 2 * (1 + t * z3 + w3) := by
              apply char2_eq_of_add_eq_zero
              calc w3 * (1 + t * z3 + w3) ^ 2 +
                      (z3 ^ 3 + t * z3 * w3 * (1 + t * z3 + w3) + w3 ^ 2 * (1 + t * z3 + w3))
                  = (w3 + (z3 ^ 3 + t * z3 * w3 + w3 ^ 2)) +
                      2 * (w3 * (t * z3 + w3) + w3 * (t * z3 + w3) ^ 2) := by ring
                _ = 0 := by rw [← hc3, char2_add_self, char2_zero_of_two_dvd, add_zero]
          _ = z3 ^ 3 * ((1 + t * z3 + w3) * v) ^ 3 +
                t * z3 * w3 * (1 + t * z3 + w3) * ((1 + t * z3 + w3) * v) ^ 2 +
                w3 ^ 2 * (1 + t * z3 + w3) * ((1 + t * z3 + w3) * v) ^ 2 := by rw [hv]; ring
          _ = (1 + t * z3 + w3) ^ 3 * ((z3 * v) ^ 3 + t * (z3 * v) * (w3 * v) + (w3 * v) ^ 2) := by
              ring)) : (deuringCurve t).Point) =
      WeierstrassCurve.Affine.Point.some (a / wa) (1 / wa) (deuring_nonsingular ht hwa hca) +
        WeierstrassCurve.Affine.Point.some (b / wb) (1 / wb) (deuring_nonsingular ht hwb hcb) := by
  have hvne : v ≠ 0 := fun h => by simp [h] at hv
  have hxK : a / wa ≠ b / wb := fun h => hxne ((div_eq_div_iff hwa hwb).mp h)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxK, WeierstrassCurve.Affine.Point.some.injEq]
  set nu := wa + L * a
  have hwa_l : wa = L * a + nu := by
    apply char2_eq_of_add_eq_zero
    calc wa + (L * a + (wa + L * a)) = 2 * (wa + L * a) := by ring
      _ = 0 := char2_zero_of_two_dvd _
  have hwb_l : wb = L * b + nu := by
    apply char2_eq_of_add_eq_zero
    calc wb + (L * b + (wa + L * a)) = (wa + wb) + (a + b) * L := by ring
      _ = 0 := by rw [hsec, char2_add_self]
  have hw3_l : w3 = L * z3 + nu := by rw [hw3_def]; ring
  have hnu : nu ≠ 0 := fun h0 => hxne (by
    rw [hwa_l, hwb_l, h0, add_zero, add_zero]; ring)
  set m := L / nu
  have hslope : (deuringCurve t).slope (a / wa) (b / wb) (1 / wa) (1 / wb) = m := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxK]
    have hden : a * wb + b * wa ≠ 0 := fun h => hxne (char2_eq_of_add_eq_zero h)
    have h1 : (1 / wa - 1 / wb) / (a / wa - b / wb) = (wa + wb) / (a * wb + b * wa) := by
      simp only [char2_sub]
      rw [div_add_div _ _ hwa hwb, div_add_div _ _ hwa hwb,
        div_div_div_cancel_right₀ (mul_ne_zero hwa hwb)]
      ring
    rw [h1, show m = L / nu from rfl, div_eq_div_iff hden hnu, hwa_l, hwb_l]
    calc (L * a + nu + (L * b + nu)) * nu
        = L * (a * (L * b + nu) + b * (L * a + nu)) + 2 * (nu ^ 2 - L ^ 2 * a * b) := by ring
      _ = _ := by rw [char2_zero_of_two_dvd, add_zero]
  have hline : ∀ {z w : K}, w ≠ 0 → w = L * z + nu → 1 / w = m * (z / w) + 1 / nu := by
    intro z w hw hlw
    simp only [m]
    field_simp
    rw [hlw]
    calc nu = L * z + (L * z + nu) := by rw [← add_assoc, char2_add_self, zero_add]
      _ = _ := by ring
  have hcubic : ∀ {z w : K}, w ≠ 0 → w = z ^ 3 + t * z * w + w ^ 2 → w = L * z + nu →
      (z / w) ^ 3 + (m ^ 2 + t * m) * (z / w) ^ 2 + (t / nu + m) * (z / w) +
        (1 / nu ^ 2 + 1 / nu) = 0 := by
    intro z w hw hcw hlw
    have heq : (1 / w) ^ 2 + t * (z / w) * (1 / w) + 1 / w = (z / w) ^ 3 := by
      have := ((deuringCurve t).equation_iff (z / w) (1 / w)).mp
        (deuring_nonsingular ht hw hcw).1
      simpa [deuringCurve] using this
    rw [hline hw hlw] at heq
    set x := z / w
    calc x ^ 3 + (m ^ 2 + t * m) * x ^ 2 + (t / nu + m) * x + (1 / nu ^ 2 + 1 / nu)
        = x ^ 3 + ((m * x + 1 / nu) ^ 2 + t * x * (m * x + 1 / nu) + (m * x + 1 / nu)) -
            2 * (m * x * (1 / nu)) := by ring
      _ = 0 := by rw [heq, char2_add_self, char2_zero_of_two_dvd, sub_zero]
  set xa := a / wa
  set xb := b / wb
  set xz := z3 / w3
  have hxza : xz ≠ xa := fun h => by
    have hm := (div_eq_div_iff hw3 hwa).mp h
    rw [hwa_l, hw3_l] at hm
    have h0 : (z3 + a) * nu = 0 := by
      calc (z3 + a) * nu = z3 * (L * a + nu) + a * (L * z3 + nu) - 2 * (L * a * z3) := by ring
        _ = 0 := by rw [hm, char2_add_self, char2_zero_of_two_dvd, sub_zero]
    exact hza (char2_eq_of_add_eq_zero ((mul_eq_zero.mp h0).resolve_right hnu))
  have hxzb : xz ≠ xb := fun h => by
    have hm := (div_eq_div_iff hw3 hwb).mp h
    rw [hwb_l, hw3_l] at hm
    have h0 : (z3 + b) * nu = 0 := by
      calc (z3 + b) * nu = z3 * (L * b + nu) + b * (L * z3 + nu) - 2 * (L * b * z3) := by ring
        _ = 0 := by rw [hm, char2_add_self, char2_zero_of_two_dvd, sub_zero]
    exact hzb (char2_eq_of_add_eq_zero ((mul_eq_zero.mp h0).resolve_right hnu))
  have haddX : xz = m ^ 2 + t * m + xa + xb := by
    set c2 := m ^ 2 + t * m
    set c1 := t / nu + m
    have hra := hcubic hwa hca hwa_l
    have hrb := hcubic hwb hcb hwb_l
    have hrz := hcubic hw3 hc3 hw3_l
    have hab_ne : xa + xb ≠ 0 := fun h => hxK (char2_eq_of_add_eq_zero h)
    have hza_ne : xz + xa ≠ 0 := fun h => hxza (char2_eq_of_add_eq_zero h)
    have hzb_ne : xz + xb ≠ 0 := fun h => hxzb (char2_eq_of_add_eq_zero h)
    have h1 : xa ^ 2 + xa * xb + xb ^ 2 + c2 * (xa + xb) + c1 = 0 := by
      apply mul_left_cancel₀ hab_ne
      rw [mul_zero]
      calc (xa + xb) * (xa ^ 2 + xa * xb + xb ^ 2 + c2 * (xa + xb) + c1)
          = (xa ^ 3 + c2 * xa ^ 2 + c1 * xa + (1 / nu ^ 2 + 1 / nu)) +
              (xb ^ 3 + c2 * xb ^ 2 + c1 * xb + (1 / nu ^ 2 + 1 / nu)) +
              2 * (xa ^ 2 * xb + xa * xb ^ 2 + c2 * xa * xb - (1 / nu ^ 2 + 1 / nu)) := by ring
        _ = 0 := by rw [hra, hrb, char2_zero_of_two_dvd, add_zero, add_zero]
    have h2 : xz ^ 2 + xz * xa + xa ^ 2 + c2 * (xz + xa) + c1 = 0 := by
      apply mul_left_cancel₀ hza_ne
      rw [mul_zero]
      calc (xz + xa) * (xz ^ 2 + xz * xa + xa ^ 2 + c2 * (xz + xa) + c1)
          = (xz ^ 3 + c2 * xz ^ 2 + c1 * xz + (1 / nu ^ 2 + 1 / nu)) +
              (xa ^ 3 + c2 * xa ^ 2 + c1 * xa + (1 / nu ^ 2 + 1 / nu)) +
              2 * (xz ^ 2 * xa + xz * xa ^ 2 + c2 * xz * xa - (1 / nu ^ 2 + 1 / nu)) := by ring
        _ = 0 := by rw [hrz, hra, char2_zero_of_two_dvd, add_zero, add_zero]
    apply char2_eq_of_add_eq_zero
    apply mul_left_cancel₀ hzb_ne
    rw [mul_zero]
    calc (xz + xb) * (xz + (c2 + xa + xb))
        = (xz ^ 2 + xz * xa + xa ^ 2 + c2 * (xz + xa) + c1) +
            (xa ^ 2 + xa * xb + xb ^ 2 + c2 * (xa + xb) + c1) +
            2 * (xz * xb - xa ^ 2 - c2 * xa - c1) := by ring
      _ = 0 := by rw [h2, h1, char2_zero_of_two_dvd, add_zero, add_zero]
  have hx_goal : z3 * v / (w3 * v) = (deuringCurve t).addX xa xb m := by
    rw [mul_div_mul_right _ _ hvne]
    simpa [deuringCurve, WeierstrassCurve.Affine.addX, char2_sub, add_assoc] using haddX
  rw [hslope]
  refine ⟨hx_goal, ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    show (deuringCurve t).addX xa xb m = xz by
      simpa [deuringCurve, WeierstrassCurve.Affine.addX, char2_sub, add_assoc] using haddX.symm,
    WeierstrassCurve.Affine.negY]
  have hly : m * (xz - xa) + 1 / wa = 1 / w3 := by
    rw [hline hwa hwa_l, hline hw3 hw3_l, char2_sub]
    calc m * (xz + xa) + (m * xa + 1 / nu) = m * xz + 1 / nu + 2 * (m * xa) := by ring
      _ = m * xz + 1 / nu := by rw [char2_zero_of_two_dvd, add_zero]
  rw [hly]
  simp only [deuringCurve, char2_neg, char2_sub, xz]
  apply mul_right_cancel₀ (mul_ne_zero hw3 hvne)
  rw [div_mul_cancel₀ _ (mul_ne_zero hw3 hvne)]
  have hrhs : (1 / w3 + t * (z3 / w3) + 1) * (w3 * v) = (1 + t * z3 + w3) * v := by
    field_simp
  rw [hrhs, hv]

private lemma coeff_single1_z3At {k : ℕ} (i : Fin k) {a b : MvPowerSeries (Fin k) R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.coeff (Finsupp.single i 1) (z3At.{u} a b) =
      MvPowerSeries.coeff (Finsupp.single i 1) a + MvPowerSeries.coeff (Finsupp.single i 1) b := by
  have hlam1 : MvPowerSeries.coeff (Finsupp.single i 1) (lamAt.{u} a b) = 0 := by
    rw [lamAt, coeff_single_one_mul]
    have hnum0 : MvPowerSeries.constantCoeff
        (a ^ 2 + a * b + b ^ 2 + MvPowerSeries.C tR.{u} * wAt.{u} b) = 0 := by
      simp [ha, hb, wAt_const hb]
    have hnum1 : MvPowerSeries.coeff (Finsupp.single i 1)
        (a ^ 2 + a * b + b ^ 2 + MvPowerSeries.C tR.{u} * wAt.{u} b) = 0 := by
      simp [sq, coeff_single_one_mul, ha, hb, MvPowerSeries.coeff_C_mul, coeff_single1_wAt i hb]
    rw [hnum0, hnum1, zero_mul, zero_mul, add_zero]
  simp only [z3At, map_add, MvPowerSeries.coeff_C_mul, hlam1, mul_zero, add_zero, sq,
    coeff_single_one_mul, lamAt_const ha hb]

private lemma coeff_single1_fAdd {k : ℕ} (i : Fin k) {a b : MvPowerSeries (Fin k) R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.coeff (Finsupp.single i 1) (fAdd.{u} a b) =
      MvPowerSeries.coeff (Finsupp.single i 1) a + MvPowerSeries.coeff (Finsupp.single i 1) b := by
  have hd : MvPowerSeries.constantCoeff
      (MvPowerSeries.C tR.{u} * z3At.{u} a b + w3At.{u} a b) = 0 := by
    simp [z3At_const ha hb, w3At_const ha hb]
  rw [fAdd, coeff_single_one_mul, z3At_const ha hb, zero_mul, zero_add, invOneAdd_const hd,
    mul_one, coeff_single1_z3At i ha hb]

/-- Associativity of the Deuring formal group law `F`. -/
private lemma FSeries_assoc :
    fAdd.{u} (fAdd.{u} (MvPowerSeries.X (0 : Fin 3)) (MvPowerSeries.X 1)) (MvPowerSeries.X 2) =
      fAdd.{u} (MvPowerSeries.X 0) (fAdd.{u} (MvPowerSeries.X 1) (MvPowerSeries.X 2)) := by
  classical
  let D := MvPowerSeries (Fin 3) R.{u}
  let K := FractionRing D
  let ι : D →+* K := algebraMap D K
  have hι : Function.Injective ι := IsFractionRing.injective D K
  have _ : CharP K 2 := charP_of_injective_algebraMap hι 2
  have ht : ι (MvPowerSeries.C tR.{u}) ^ 3 ≠ 1 := fun h => by
    have hD : (MvPowerSeries.C tR.{u} : D) ^ 3 = 1 := hι (by simpa using h)
    have hR : tR.{u} ^ 3 = 1 := by
      have hc := congr_arg (MvPowerSeries.constantCoeff (σ := Fin 3) (R := R.{u})) hD
      rwa [map_pow, MvPowerSeries.constantCoeff_C, map_one] at hc
    have h0 := congr_arg (PowerSeries.coeff 0) hR
    simp [tR] at h0
  have hwne : ∀ {z : D}, MvPowerSeries.constantCoeff z = 0 → z ≠ 0 → ι (wAt.{u} z) ≠ 0 := by
    intro z hz hzne h0
    obtain ⟨q, hqc, hwq⟩ := wAt_div_z3 hz
    have hqne : q ≠ 0 := fun h => by simp [h] at hqc
    exact mul_ne_zero (pow_ne_zero 3 hzne) hqne (by rw [← hwq]; exact hι (by simpa using h0))
  have hcw : ∀ {z : D}, MvPowerSeries.constantCoeff z = 0 →
      ι (wAt.{u} z) = ι z ^ 3 + ι (MvPowerSeries.C tR.{u}) * ι z * ι (wAt.{u} z) +
        ι (wAt.{u} z) ^ 2 := fun hz => by
    simpa [map_add, map_mul, map_pow] using congr_arg ι (wAt_eq hz)
  let pt (z : D) (hz : MvPowerSeries.constantCoeff z = 0) (hzne : z ≠ 0) :
      (deuringCurve (ι (MvPowerSeries.C tR.{u}))).Point :=
    WeierstrassCurve.Affine.Point.some (ι z / ι (wAt.{u} z)) (1 / ι (wAt.{u} z))
      (deuring_nonsingular ht (hwne hz hzne) (hcw hz))
  have hpt_add : ∀ {a b : D} (ha : MvPowerSeries.constantCoeff a = 0)
      (hb : MvPowerSeries.constantCoeff b = 0) (hane : a ≠ 0) (hbne : b ≠ 0)
      (hab : fAdd.{u} a b ≠ 0) (hxne : a * wAt.{u} b ≠ b * wAt.{u} a)
      (hza : z3At.{u} a b ≠ a) (hzb : z3At.{u} a b ≠ b),
      pt (fAdd.{u} a b) (fAdd_const ha hb) hab = pt a ha hane + pt b hb hbne := by
    intro a b ha hb hane hbne hab hxne hza hzb
    let d2 := MvPowerSeries.C tR.{u} * z3At.{u} a b + w3At.{u} a b
    have hd2 : MvPowerSeries.constantCoeff d2 = 0 := by
      simp [d2, z3At_const ha hb, w3At_const ha hb]
    have hv : (1 + ι (MvPowerSeries.C tR.{u}) * ι (z3At.{u} a b) + ι (w3At.{u} a b)) *
        ι (invOneAdd.{u} d2) = 1 := by
      simpa [d2, map_mul, map_add, map_one, add_assoc] using congr_arg ι (mul_invOneAdd hd2)
    have hw3ne : ι (w3At.{u} a b) ≠ 0 := fun h =>
      hwne (fAdd_const ha hb) hab (by rw [wAt_fAdd ha hb, map_mul, h, zero_mul])
    have heq := deuring_point_add ht (hwne ha hane) (hwne hb hbne) hw3ne hv
      (hcw ha) (hcw hb)
      (by simpa [map_add, map_mul, map_pow] using congr_arg ι (w3At_curve ha hb))
      (by simpa [map_add, map_mul] using congr_arg ι (lamAt_secant ha hb))
      (by simp [w3At, map_add, map_mul])
      (fun h => hxne (hι (by simpa [map_mul] using h)))
      (fun h => hza (hι h)) (fun h => hzb (hι h))
    refine Eq.trans ?_ heq
    dsimp only [pt]
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    have h1 : ι (fAdd.{u} a b) = ι (z3At.{u} a b) * ι (invOneAdd.{u} d2) := map_mul _ _ _
    have h2 : ι (wAt.{u} (fAdd.{u} a b)) = ι (w3At.{u} a b) * ι (invOneAdd.{u} d2) := by
      rw [wAt_fAdd ha hb]; exact map_mul _ _ _
    exact ⟨by rw [h1, h2], by rw [h2]⟩
  have hne1 : ∀ {z : D} (i : Fin 3), MvPowerSeries.coeff (Finsupp.single i 1) z = 1 → z ≠ 0 :=
    fun i h h0 => one_ne_zero (by rw [h0, map_zero] at h; exact h.symm)
  have hdiff1 : ∀ {z₁ z₂ : D} (i : Fin 3),
      MvPowerSeries.coeff (Finsupp.single i 1) z₁ ≠
        MvPowerSeries.coeff (Finsupp.single i 1) z₂ → z₁ ≠ z₂ :=
    fun i h heq => h (congr_arg _ heq)
  have hxne_lin : ∀ {a b : D}, MvPowerSeries.constantCoeff a = 0 →
      MvPowerSeries.constantCoeff b = 0 → ∀ i j : Fin 3,
      MvPowerSeries.coeff (Finsupp.single i 1) a = 1 →
      MvPowerSeries.coeff (Finsupp.single i 1) b = 0 →
      MvPowerSeries.coeff (Finsupp.single j 1) a = 0 →
      MvPowerSeries.coeff (Finsupp.single j 1) b = 1 →
      a * wAt.{u} b ≠ b * wAt.{u} a := by
    intro a b ha hb i j hai hbi haj hbj heq
    obtain ⟨qa, hqa, hwa⟩ := wAt_div_z3 ha
    obtain ⟨qb, hqb, hwb⟩ := wAt_div_z3 hb
    let e := Finsupp.single i 1 + Finsupp.single j 3
    have hcoeff : ∀ (u v q : D), MvPowerSeries.constantCoeff u = 0 →
        MvPowerSeries.constantCoeff v = 0 →
        MvPowerSeries.coeff (Finsupp.single i 1) v = 0 →
        MvPowerSeries.coeff e (u * (v ^ 3 * q)) =
          MvPowerSeries.coeff (Finsupp.single i 1) u *
            (MvPowerSeries.coeff (Finsupp.single j 1) v) ^ 3 *
            MvPowerSeries.constantCoeff q := by
      intro u v q hu hv hmv
      have hij : i ≠ j := fun h => by subst h; rw [hai] at haj; exact one_ne_zero haj
      let m := Finsupp.single i 1
      let sj := Finsupp.single j 1
      have hsub : ∀ {p : Fin 3 →₀ ℕ}, p ≤ e → p i ≤ 1 ∧ p j ≤ 3 ∧ ∀ l, l ≠ i → l ≠ j → p l = 0 := by
        intro p hp
        refine ⟨?_, ?_, fun l hli hlj => ?_⟩
        · have := hp i
          simpa [e, Finsupp.single_eq_of_ne hij] using this
        · have := hp j
          simpa [e, Finsupp.single_eq_of_ne hij.symm] using this
        · simpa [e, Finsupp.single_eq_of_ne hli, Finsupp.single_eq_of_ne hlj] using hp l
      have hdeg : ∀ {p : Fin 3 →₀ ℕ}, p ≤ e → p i + p j = 0 → p = 0 := by
        intro p hp h0
        obtain ⟨_, _, hl⟩ := hsub hp
        ext l
        by_cases hli : l = i
        · subst hli; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        · by_cases hlj : l = j
          · subst hlj; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          · simpa using hl l hli hlj
      have hv3_zero : ∀ {p : Fin 3 →₀ ℕ}, p ≤ e → p i + p j < 3 →
          MvPowerSeries.coeff p (v ^ 3) = 0 := by
        intro p hp hlt
        rw [show v ^ 3 = v * (v * v) by ring, MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
        have hr1 : r.1 ≤ e := le_trans le_self_add (hr ▸ hp)
        have hr2 : r.2 ≤ e := le_trans le_add_self (hr ▸ hp)
        have hsum : (r.1 i + r.1 j) + (r.2 i + r.2 j) < 3 := by
          have hi := Finsupp.ext_iff.mp hr i
          have hj := Finsupp.ext_iff.mp hr j
          simp only [Finsupp.add_apply] at hi hj; omega
        by_cases h1 : r.1 i + r.1 j = 0
        · rw [hdeg hr1 h1, MvPowerSeries.coeff_zero_eq_constantCoeff, hv, zero_mul]
        · have h2 : r.2 i + r.2 j < 2 := by omega
          have hv2 : MvPowerSeries.coeff r.2 (v * v) = 0 := by
            rw [MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun s hs => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
            have hs1 : s.1 ≤ e := le_trans le_self_add (hs ▸ hr2)
            have hs2 : s.2 ≤ e := le_trans le_add_self (hs ▸ hr2)
            have hss : (s.1 i + s.1 j) + (s.2 i + s.2 j) < 2 := by
              have hi := Finsupp.ext_iff.mp hs i
              have hj := Finsupp.ext_iff.mp hs j
              simp only [Finsupp.add_apply] at hi hj; omega
            by_cases hs10 : s.1 i + s.1 j = 0
            · rw [hdeg hs1 hs10, MvPowerSeries.coeff_zero_eq_constantCoeff, hv, zero_mul]
            · rw [hdeg hs2 (by omega), MvPowerSeries.coeff_zero_eq_constantCoeff, hv, mul_zero]
          rw [hv2, mul_zero]
      have hv3q : ∀ {p : Fin 3 →₀ ℕ}, p ≤ e → p i + p j < 3 →
          MvPowerSeries.coeff p (v ^ 3 * q) = 0 := by
        intro p hp hlt
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
        have hr1 : r.1 ≤ e := le_trans le_self_add (hr ▸ hp)
        have hi := Finsupp.ext_iff.mp hr i
        have hj := Finsupp.ext_iff.mp hr j
        simp only [Finsupp.add_apply] at hi hj
        rw [hv3_zero hr1 (by omega), zero_mul]
      have hsingle_eq : ∀ {p : Fin 3 →₀ ℕ}, p ≤ e → p i = 0 → p j = 1 → p = sj := by
        intro p hp hpi hpj
        obtain ⟨_, _, hl⟩ := hsub hp
        ext l
        by_cases hli : l = i
        · subst hli; simp [sj, hpi, Finsupp.single_eq_of_ne hij]
        · by_cases hlj : l = j
          · subst hlj; simp [sj, hpj]
          · simp [sj, hl l hli hlj, Finsupp.single_eq_of_ne hlj]
      have hv3_j3 : MvPowerSeries.coeff (Finsupp.single j 3) (v ^ 3) =
          (MvPowerSeries.coeff sj v) ^ 3 := by
        have hj3_le : Finsupp.single j 3 ≤ e := le_add_self
        rw [show v ^ 3 = v * (v * v) by ring, MvPowerSeries.coeff_mul,
          Finset.sum_eq_single (sj, Finsupp.single j 2)]
        · rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (sj, sj)]
          · ring
          · intro s hs hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
            have hj2_le : Finsupp.single j 2 ≤ e := fun l => by
              by_cases hlj : l = j
              · subst hlj; simp [e]
              · simp [Finsupp.single_eq_of_ne hlj]
            have hss : s.1 + s.2 = Finsupp.single j 2 := hs
            have hs1 : s.1 ≤ e := le_trans le_self_add (hss.symm ▸ hj2_le)
            have hs2 : s.2 ≤ e := le_trans le_add_self (hss.symm ▸ hj2_le)
            have hi := Finsupp.ext_iff.mp hs i
            have hj := Finsupp.ext_iff.mp hs j
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_same]
              at hi hj
            by_cases h1 : s.1 j = 0
            · rw [hdeg hs1 (by omega), MvPowerSeries.coeff_zero_eq_constantCoeff, hv, zero_mul]
            · by_cases h2 : s.2 j = 0
              · rw [hdeg hs2 (by omega), MvPowerSeries.coeff_zero_eq_constantCoeff, hv, mul_zero]
              · exact False.elim (hne (Prod.ext (hsingle_eq hs1 (by omega) (by omega))
                  (hsingle_eq hs2 (by omega) (by omega))))
          · intro h; exfalso; apply h
            rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp [sj, ← Finsupp.single_add]
        · intro r hr hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
          have hr1 : r.1 ≤ e := le_trans le_self_add (hr ▸ hj3_le)
          have hr2 : r.2 ≤ e := le_trans le_add_self (hr ▸ hj3_le)
          have hi := Finsupp.ext_iff.mp hr i
          have hj := Finsupp.ext_iff.mp hr j
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_same]
            at hi hj
          by_cases h1 : r.1 j = 0
          · rw [hdeg hr1 (by omega), MvPowerSeries.coeff_zero_eq_constantCoeff, hv, zero_mul]
          · by_cases h11 : r.1 j = 1
            · exfalso; apply hne
              have hr1eq := hsingle_eq hr1 (by omega) h11
              refine Prod.ext hr1eq ?_
              ext l; have hl := Finsupp.ext_iff.mp hr l
              rw [hr1eq] at hl
              by_cases hlj : l = j
              · subst hlj; simp [sj] at hl ⊢; omega
              · simp [sj, Finsupp.single_eq_of_ne hlj] at hl ⊢; exact hl
            · have hv2 : MvPowerSeries.coeff r.2 (v * v) = 0 := by
                rw [MvPowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun s hs => ?_
                rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
                have hs1 : s.1 ≤ e := le_trans le_self_add (hs ▸ hr2)
                have hs2 : s.2 ≤ e := le_trans le_add_self (hs ▸ hr2)
                have hsi := Finsupp.ext_iff.mp hs i
                have hsj := Finsupp.ext_iff.mp hs j
                simp only [Finsupp.add_apply] at hsi hsj
                by_cases hs10 : s.1 j = 0
                · rw [hdeg hs1 (by omega), MvPowerSeries.coeff_zero_eq_constantCoeff, hv, zero_mul]
                · rw [hdeg hs2 (by omega), MvPowerSeries.coeff_zero_eq_constantCoeff, hv, mul_zero]
              rw [hv2, mul_zero]
        · intro h; exfalso; apply h
          rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp [sj, ← Finsupp.single_add]
      rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (m, Finsupp.single j 3)]
      · rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single j 3, 0)]
        · rw [hv3_j3, MvPowerSeries.coeff_zero_eq_constantCoeff, mul_assoc]
        · intro r hr hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
          have hrr : r.1 + r.2 = Finsupp.single j 3 := hr
          have hr1 : r.1 ≤ e := le_trans le_self_add (by rw [hrr]; exact (le_add_self : _ ≤ e))
          have hi := Finsupp.ext_iff.mp hr i
          have hj := Finsupp.ext_iff.mp hr j
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_same]
            at hi hj
          by_cases h3 : r.1 j = 3
          · exfalso; apply hne
            have hr2 : r.2 ≤ e :=
              le_trans le_add_self (by rw [hrr]; exact (le_add_self : _ ≤ e))
            have hr20 := hdeg hr2 (by omega)
            exact Prod.ext (by simpa [hr20] using hr) hr20
          · rw [hv3_zero hr1 (by omega), zero_mul]
        · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _))
      · intro r hr hne
        exact (by
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
          have hr1 : r.1 ≤ e := by rw [← hr]; exact le_self_add
          have hr2 : r.2 ≤ e := by rw [← hr]; exact le_add_self
          have hi := Finsupp.ext_iff.mp hr i
          have hj := Finsupp.ext_iff.mp hr j
          simp only [e, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
            Finsupp.single_eq_of_ne hij.symm, add_zero, zero_add] at hi hj
          by_cases h0 : r.1 i + r.1 j = 0
          · rw [hdeg hr1 h0, MvPowerSeries.coeff_zero_eq_constantCoeff, hu, zero_mul]
          · by_cases h2 : r.2 i + r.2 j < 3
            · rw [hv3q hr2 h2, mul_zero]
            · -- Then `r.1 i + r.1 j = 1` and `r.2 i + r.2 j = 3`:
              by_cases hri : r.1 i = 1
              · exfalso; apply hne
                have hr1eq : r.1 = m := by
                  obtain ⟨_, _, hl⟩ := hsub hr1
                  ext l
                  by_cases hli : l = i
                  · subst hli; simp [m, hri]
                  · by_cases hlj : l = j
                    · subst hlj; simp [m, Finsupp.single_eq_of_ne hij.symm]; omega
                    · simp [m, hl l hli hlj, Finsupp.single_eq_of_ne hli]
                refine Prod.ext hr1eq ?_
                ext l; have hl := Finsupp.ext_iff.mp hr l
                rw [hr1eq] at hl
                by_cases hli : l = i
                · subst hli; simp [e, m] at hl ⊢; exact hl
                · simp [e, m, Finsupp.single_eq_of_ne hli] at hl ⊢; exact hl
              ·
                have hv3_r2 : ∀ {p : Fin 3 →₀ ℕ}, p ≤ r.2 → MvPowerSeries.coeff p (v ^ 3) = 0 := by
                  intro p hp
                  have hpe := le_trans hp hr2
                  by_cases hlt : p i + p j < 3
                  · exact hv3_zero hpe hlt
                  · have hpr : p = r.2 := by
                      obtain ⟨_, _, hl⟩ := hsub hpe
                      have hpi := hp i; have hpj := hp j
                      ext l
                      by_cases hli : l = i
                      · subst hli; omega
                      · by_cases hlj : l = j
                        · subst hlj; omega
                        · exact (hl l hli hlj).trans ((hsub hr2).2.2 l hli hlj).symm
                    rw [hpr, show v ^ 3 = v * (v * v) by ring, MvPowerSeries.coeff_mul]
                    refine Finset.sum_eq_zero fun s hs => ?_
                    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
                    have hs1 : s.1 ≤ e := le_trans le_self_add (hs ▸ hr2)
                    have hs2 : s.2 ≤ e := le_trans le_add_self (hs ▸ hr2)
                    have hsi := Finsupp.ext_iff.mp hs i
                    have hsj := Finsupp.ext_iff.mp hs j
                    simp only [Finsupp.add_apply] at hsi hsj
                    have hm_eq : ∀ {w : Fin 3 →₀ ℕ}, w ≤ e → w i = 1 → w j = 0 → w = m := by
                      intro w hw hwi hwj
                      obtain ⟨_, _, hl⟩ := hsub hw
                      ext l
                      by_cases hli : l = i
                      · subst hli; simp [m, hwi]
                      · by_cases hlj : l = j
                        · subst hlj; simp [m, hwj, Finsupp.single_eq_of_ne hij.symm]
                        · simp [m, hl l hli hlj, Finsupp.single_eq_of_ne hli]
                    by_cases hs10 : s.1 i + s.1 j = 0
                    · rw [hdeg hs1 hs10, MvPowerSeries.coeff_zero_eq_constantCoeff, hv, zero_mul]
                    · by_cases hs1m : s.1 i = 1 ∧ s.1 j = 0
                      · rw [hm_eq hs1 hs1m.1 hs1m.2, hmv, zero_mul]
                      · have hv2 : MvPowerSeries.coeff s.2 (v * v) = 0 := by
                          rw [MvPowerSeries.coeff_mul]
                          refine Finset.sum_eq_zero fun w hw => ?_
                          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hw
                          have hw1 : w.1 ≤ e := le_trans le_self_add (hw ▸ hs2)
                          have hw2 : w.2 ≤ e := le_trans le_add_self (hw ▸ hs2)
                          have hwi := Finsupp.ext_iff.mp hw i
                          have hwj := Finsupp.ext_iff.mp hw j
                          simp only [Finsupp.add_apply] at hwi hwj
                          by_cases hw10 : w.1 i + w.1 j = 0
                          · rw [hdeg hw1 hw10, MvPowerSeries.coeff_zero_eq_constantCoeff, hv,
                              zero_mul]
                          · by_cases hw20 : w.2 i + w.2 j = 0
                            · rw [hdeg hw2 hw20, MvPowerSeries.coeff_zero_eq_constantCoeff, hv,
                                mul_zero]
                            · by_cases hw1i : w.1 i = 1
                              · rw [hm_eq hw1 hw1i (by omega), hmv, zero_mul]
                              · rw [hm_eq hw2 (by omega) (by omega), hmv, mul_zero]
                        rw [hv2, mul_zero]
                have hq0 : MvPowerSeries.coeff r.2 (v ^ 3 * q) = 0 := by
                  rw [MvPowerSeries.coeff_mul]
                  refine Finset.sum_eq_zero fun s hs => ?_
                  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
                  rw [hv3_r2 (hs ▸ le_self_add), zero_mul]
                rw [hq0, mul_zero])
      · intro h; exact False.elim (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
    have hc := congr_arg (MvPowerSeries.coeff e) heq
    rw [hwb, hwa] at hc
    have hlhs : MvPowerSeries.coeff e (a * (b ^ 3 * qb)) = 1 := by
      have hij : i ≠ j := fun h => by subst h; rw [hai] at haj; exact one_ne_zero haj
      rw [hcoeff a b qb ha hb hbi, hai, hbj, hqb, one_pow, mul_one, mul_one]
    have hrhs : MvPowerSeries.coeff e (b * (a ^ 3 * qa)) = 0 := by
      have hij : i ≠ j := fun h => by subst h; rw [hai] at haj; exact one_ne_zero haj
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
      have hri := Finsupp.ext_iff.mp hr i
      have hrj := Finsupp.ext_iff.mp hr j
      have hrl : ∀ l, l ≠ i → l ≠ j → r.1 l = 0 ∧ r.2 l = 0 := fun l hli hlj => by
        simpa [e, Finsupp.single_eq_of_ne hli, Finsupp.single_eq_of_ne hlj] using
          Finsupp.ext_iff.mp hr l
      simp only [e, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
        Finsupp.single_eq_of_ne hij.symm, add_zero, zero_add] at hri hrj
      have hzero_of : ∀ {w : Fin 3 →₀ ℕ}, w ≤ e → w i + w j = 0 → w = 0 := by
        intro w hw h0; ext l
        by_cases hli : l = i
        · subst hli; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        · by_cases hlj : l = j
          · subst hlj; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          · simpa [e, Finsupp.single_eq_of_ne hli, Finsupp.single_eq_of_ne hlj] using hw l
      by_cases h0 : r.1 i + r.1 j = 0
      · rw [hzero_of (hr ▸ le_self_add) h0, MvPowerSeries.coeff_zero_eq_constantCoeff, hb, zero_mul]
      · by_cases h1 : r.1 i = 1 ∧ r.1 j = 0
        · have hr1eq : r.1 = Finsupp.single i 1 := by
            ext l
            by_cases hli : l = i
            · subst hli; simp [h1.1]
            · by_cases hlj : l = j
              · subst hlj; simp [h1.2, Finsupp.single_eq_of_ne hij.symm]
              · simp [(hrl l hli hlj).1, Finsupp.single_eq_of_ne hli]
          rw [hr1eq, hbi, zero_mul]
        · -- `r.1 j ≥ 1`, so `r.2 i + r.2 j ≤ 3`; if `< 3` then `coeff r.2 (a^3*qa) = 0`,
          -- if `= 3` then `r.2 = single j 3` (as `r.1 i = 0, r.1 j = 1`), where `haj = 0`!
          have ha3q : MvPowerSeries.coeff r.2 (a ^ 3 * qa) = 0 := by
            rw [MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun s hs => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
            have hs1 : s.1 ≤ e := le_trans le_self_add (hs ▸ (hr ▸ le_add_self))
            have hsi := Finsupp.ext_iff.mp hs i
            have hsj := Finsupp.ext_iff.mp hs j
            simp only [Finsupp.add_apply] at hsi hsj
            have hlt : s.1 i + s.1 j ≤ 3 ∧ s.1 j ≤ 2 := ⟨by omega, by omega⟩
            rw [show a ^ 3 = a * (a * a) by ring, MvPowerSeries.coeff_mul]
            refine (mul_eq_zero.mpr <| Or.inl <| Finset.sum_eq_zero fun u hu => ?_)
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
            have hu1 : u.1 ≤ e := le_trans le_self_add (hu ▸ hs1)
            have hu2 : u.2 ≤ e := le_trans le_add_self (hu ▸ hs1)
            have hui := Finsupp.ext_iff.mp hu i
            have huj := Finsupp.ext_iff.mp hu j
            simp only [Finsupp.add_apply] at hui huj
            have hsj_eq : ∀ {w : Fin 3 →₀ ℕ}, w ≤ e → w i = 0 → w j = 1 →
                w = Finsupp.single j 1 := by
              intro w hw hwi hwj; ext l
              by_cases hli : l = i
              · subst hli; simp [hwi, Finsupp.single_eq_of_ne hij]
              · by_cases hlj : l = j
                · subst hlj; simp [hwj]
                · have : w l = 0 := by
                    simpa [e, Finsupp.single_eq_of_ne hli, Finsupp.single_eq_of_ne hlj] using hw l
                  simp [this, Finsupp.single_eq_of_ne hlj]
            by_cases hu10 : u.1 i + u.1 j = 0
            · rw [hzero_of hu1 hu10, MvPowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
            · by_cases hu1j : u.1 i = 0 ∧ u.1 j = 1
              · rw [hsj_eq hu1 hu1j.1 hu1j.2, haj, zero_mul]
              · have ha2 : MvPowerSeries.coeff u.2 (a * a) = 0 := by
                  rw [MvPowerSeries.coeff_mul]
                  refine Finset.sum_eq_zero fun w hw => ?_
                  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hw
                  have hw1 : w.1 ≤ e := le_trans le_self_add (hw ▸ hu2)
                  have hw2 : w.2 ≤ e := le_trans le_add_self (hw ▸ hu2)
                  have hwi := Finsupp.ext_iff.mp hw i
                  have hwj := Finsupp.ext_iff.mp hw j
                  simp only [Finsupp.add_apply] at hwi hwj
                  by_cases hw10 : w.1 i + w.1 j = 0
                  · rw [hzero_of hw1 hw10, MvPowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
                  · by_cases hw20 : w.2 i + w.2 j = 0
                    · rw [hzero_of hw2 hw20, MvPowerSeries.coeff_zero_eq_constantCoeff, ha,
                        mul_zero]
                    · rw [hsj_eq hw1 (by omega) (by omega), haj, zero_mul]
                rw [ha2, mul_zero]
          rw [ha3q, mul_zero]
    rw [hlhs, hrhs] at hc
    exact one_ne_zero hc
  set y0 : D := MvPowerSeries.X 0
  set y1 : D := MvPowerSeries.X 1
  set y2 : D := MvPowerSeries.X 2
  have hc0 : MvPowerSeries.constantCoeff y0 = 0 := by simp [y0]
  have hc1 : MvPowerSeries.constantCoeff y1 = 0 := by simp [y1]
  have hc2 : MvPowerSeries.constantCoeff y2 = 0 := by simp [y2]
  have hc01 := fAdd_const hc0 hc1
  have hc12 := fAdd_const hc1 hc2
  have hy0 : y0 ≠ 0 := hne1 0 (by simp [y0])
  have hy1 : y1 ≠ 0 := hne1 1 (by simp [y1])
  have hy2 : y2 ≠ 0 := hne1 2 (by simp [y2])
  have hy01 : fAdd.{u} y0 y1 ≠ 0 :=
    hne1 0 (by simp [coeff_single1_fAdd 0 hc0 hc1, y0, y1, MvPowerSeries.coeff_index_single_X])
  have hy12 : fAdd.{u} y1 y2 ≠ 0 :=
    hne1 1 (by simp [coeff_single1_fAdd 1 hc1 hc2, y1, y2, MvPowerSeries.coeff_index_single_X])
  have hLne : fAdd.{u} (fAdd.{u} y0 y1) y2 ≠ 0 :=
    hne1 0 (by simp [coeff_single1_fAdd 0 hc01 hc2, coeff_single1_fAdd 0 hc0 hc1,
      y0, y1, y2, MvPowerSeries.coeff_index_single_X])
  have hRne : fAdd.{u} y0 (fAdd.{u} y1 y2) ≠ 0 :=
    hne1 0 (by simp [coeff_single1_fAdd 0 hc0 hc12, coeff_single1_fAdd 0 hc1 hc2,
      y0, y1, y2, MvPowerSeries.coeff_index_single_X])
  have hptEq : pt (fAdd.{u} (fAdd.{u} y0 y1) y2) (fAdd_const hc01 hc2) hLne =
      pt (fAdd.{u} y0 (fAdd.{u} y1 y2)) (fAdd_const hc0 hc12) hRne := by
    rw [hpt_add hc01 hc2 hy01 hy2 hLne
        (hxne_lin hc01 hc2 0 2
          (by simp [coeff_single1_fAdd 0 hc0 hc1, y0, y1, MvPowerSeries.coeff_index_single_X])
          (by simp [y2, MvPowerSeries.coeff_index_single_X])
          (by simp [coeff_single1_fAdd 2 hc0 hc1, y0, y1, MvPowerSeries.coeff_index_single_X])
          (by simp [y2]))
        (hdiff1 2 (by simp [coeff_single1_z3At 2 hc01 hc2, coeff_single1_fAdd 2 hc0 hc1,
          y0, y1, y2, MvPowerSeries.coeff_index_single_X]))
        (hdiff1 0 (by simp [coeff_single1_z3At 0 hc01 hc2, coeff_single1_fAdd 0 hc0 hc1,
          y0, y1, y2, MvPowerSeries.coeff_index_single_X])),
      hpt_add hc0 hc1 hy0 hy1 hy01
        (hxne_lin hc0 hc1 0 1 (by simp [y0])
          (by simp [y1, MvPowerSeries.coeff_index_single_X])
          (by simp [y0, MvPowerSeries.coeff_index_single_X])
          (by simp [y1]))
        (hdiff1 1 (by
          simp [coeff_single1_z3At 1 hc0 hc1, y0, y1, MvPowerSeries.coeff_index_single_X]))
        (hdiff1 0 (by
          simp [coeff_single1_z3At 0 hc0 hc1, y0, y1, MvPowerSeries.coeff_index_single_X])),
      hpt_add hc0 hc12 hy0 hy12 hRne
        (hxne_lin hc0 hc12 0 1 (by simp [y0])
          (by simp [coeff_single1_fAdd 0 hc1 hc2, y1, y2, MvPowerSeries.coeff_index_single_X])
          (by simp [y0, MvPowerSeries.coeff_index_single_X])
          (by simp [coeff_single1_fAdd 1 hc1 hc2, y1, y2, MvPowerSeries.coeff_index_single_X]))
        (hdiff1 1 (by simp [coeff_single1_z3At 1 hc0 hc12, coeff_single1_fAdd 1 hc1 hc2,
          y0, y1, y2, MvPowerSeries.coeff_index_single_X]))
        (hdiff1 0 (by simp [coeff_single1_z3At 0 hc0 hc12, coeff_single1_fAdd 0 hc1 hc2,
          y0, y1, y2, MvPowerSeries.coeff_index_single_X])),
      hpt_add hc1 hc2 hy1 hy2 hy12
        (hxne_lin hc1 hc2 1 2 (by simp [y1])
          (by simp [y2, MvPowerSeries.coeff_index_single_X])
          (by simp [y1, MvPowerSeries.coeff_index_single_X])
          (by simp [y2]))
        (hdiff1 2 (by
          simp [coeff_single1_z3At 2 hc1 hc2, y1, y2, MvPowerSeries.coeff_index_single_X]))
        (hdiff1 1 (by
          simp [coeff_single1_z3At 1 hc1 hc2, y1, y2, MvPowerSeries.coeff_index_single_X])),
      add_assoc]
  dsimp only [pt] at hptEq
  rw [WeierstrassCurve.Affine.Point.some.injEq] at hptEq
  rcases hptEq with ⟨hxEq, hyEq⟩
  rw [one_div, one_div, inv_inj] at hyEq
  rw [hyEq, div_left_inj' (hwne (fAdd_const hc0 hc12) hRne)] at hxEq
  exact hι hxEq

private lemma fAdd_assoc {σ : Type*} {a b c : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0)
    (hc : MvPowerSeries.constantCoeff c = 0) :
    fAdd.{u} (fAdd.{u} a b) c = fAdd.{u} a (fAdd.{u} b c) := by
  have hs : ∀ i : Fin 3, MvPowerSeries.constantCoeff (![a, b, c] i) = 0 := by
    intro i; fin_cases i <;> assumption
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  have h0 : MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 3) (R := R.{u})) = 0 := by simp
  have h1 : MvPowerSeries.constantCoeff (MvPowerSeries.X (1 : Fin 3) (R := R.{u})) = 0 := by simp
  have h2 : MvPowerSeries.constantCoeff (MvPowerSeries.X (2 : Fin 3) (R := R.{u})) = 0 := by simp
  have h := congr_arg (MvPowerSeries.subst ![a, b, c]) FSeries_assoc.{u}
  rw [subst_fAdd hs (fAdd_const h0 h1) h2, subst_fAdd hs h0 h1,
    subst_fAdd hs h0 (fAdd_const h1 h2), subst_fAdd hs h1 h2,
    MvPowerSeries.subst_X hsub, MvPowerSeries.subst_X hsub, MvPowerSeries.subst_X hsub] at h
  exact h

/-! ### Section 3. Iterated `[2]`-series `dbl ν` and Weierstrass preparation -/

private noncomputable def dbl1 : PowerSeries R.{u} :=
  fAdd.{u} (PowerSeries.X : PowerSeries R.{u}) (PowerSeries.X : PowerSeries R.{u})

private noncomputable def dbl : ℕ → PowerSeries R.{u}
  | 0 => PowerSeries.X
  | ν + 1 => PowerSeries.subst (dbl ν) dbl1.{u}

private lemma dbl1_const : PowerSeries.constantCoeff dbl1.{u} = 0 :=
  fAdd_const PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X

private lemma dbl_const (ν : ℕ) : PowerSeries.constantCoeff (dbl.{u} ν) = 0 := by
  induction ν with
  | zero => exact PowerSeries.constantCoeff_X
  | succ ν ih => exact ps_subst_const_zero ih dbl1_const

private lemma ps_subst_dbl1 {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    PowerSeries.subst a dbl1.{u} = fAdd.{u} a a := by
  have hs : ∀ _ : Unit, MvPowerSeries.constantCoeff a = 0 := fun _ => ha
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  change MvPowerSeries.subst (fun _ : Unit => a) (fAdd.{u} PowerSeries.X PowerSeries.X) = _
  rw [subst_fAdd hs PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X]
  have hx : MvPowerSeries.subst (fun _ : Unit => a) (PowerSeries.X : PowerSeries R.{u}) = a :=
    MvPowerSeries.subst_X hsub ()
  rw [hx]

private lemma dbl_fAdd (ν : ℕ) {σ : Type*} {a b : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    PowerSeries.subst (fAdd.{u} a b) (dbl.{u} ν) =
      fAdd.{u} (PowerSeries.subst a (dbl.{u} ν)) (PowerSeries.subst b (dbl.{u} ν)) := by
  induction ν with
  | zero =>
    rw [dbl, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (fAdd_const ha hb)),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero ha),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hb)]
  | succ ν ih =>
    have hca := ps_subst_const_zero ha (dbl_const ν)
    have hcb := ps_subst_const_zero hb (dbl_const ν)
    rw [dbl, PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const ν))
        (PowerSeries.HasSubst.of_constantCoeff_zero (fAdd_const ha hb)),
      PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const ν))
        (PowerSeries.HasSubst.of_constantCoeff_zero ha),
      PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const ν))
        (PowerSeries.HasSubst.of_constantCoeff_zero hb),
      ih, ps_subst_dbl1 (fAdd_const hca hcb), ps_subst_dbl1 hca, ps_subst_dbl1 hcb]
    rw [fAdd_assoc hca hcb (fAdd_const hca hcb), ← fAdd_assoc hcb hca hcb, fAdd_comm hcb hca,
      fAdd_assoc hca hcb hcb, ← fAdd_assoc hca hca (fAdd_const hcb hcb)]

private lemma dbl_zero (ν : ℕ) (σ : Type*) :
    PowerSeries.subst (0 : MvPowerSeries σ R.{u}) (dbl.{u} ν) = 0 := by
  have h0 : MvPowerSeries.constantCoeff (0 : MvPowerSeries σ R.{u}) = 0 := map_zero _
  have h := dbl_fAdd ν h0 h0
  rw [fAdd_zero h0] at h
  have hc := ps_subst_const_zero h0 (dbl_const ν)
  calc PowerSeries.subst (0 : MvPowerSeries σ R.{u}) (dbl.{u} ν)
      = fAdd.{u} (PowerSeries.subst 0 (dbl.{u} ν))
          (fAdd.{u} (PowerSeries.subst 0 (dbl.{u} ν))
            (fNeg.{u} (PowerSeries.subst 0 (dbl.{u} ν)))) :=
        by rw [fAdd_fNeg hc, fAdd_zero hc]
    _ = fAdd.{u} (PowerSeries.subst 0 (dbl.{u} ν))
          (fNeg.{u} (PowerSeries.subst 0 (dbl.{u} ν))) := by
        rw [← fAdd_assoc hc hc (fNeg_const hc), ← h]
    _ = 0 := fAdd_fNeg hc

private lemma dbl_fNeg (ν : ℕ) {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    PowerSeries.subst (fNeg.{u} a) (dbl.{u} ν) =
      fNeg.{u} (PowerSeries.subst a (dbl.{u} ν)) := by
  have h := dbl_fAdd ν ha (fNeg_const ha)
  rw [fAdd_fNeg ha, dbl_zero] at h
  have hca := ps_subst_const_zero ha (dbl_const ν)
  have hcn := ps_subst_const_zero (fNeg_const ha) (dbl_const ν)
  calc PowerSeries.subst (fNeg.{u} a) (dbl.{u} ν)
      = fAdd.{u} (fNeg.{u} (PowerSeries.subst a (dbl.{u} ν)))
          (fAdd.{u} (PowerSeries.subst a (dbl.{u} ν))
            (PowerSeries.subst (fNeg.{u} a) (dbl.{u} ν))) := by
        rw [← fAdd_assoc (fNeg_const hca) hca hcn, fAdd_comm (fNeg_const hca) hca,
          fAdd_fNeg hca, zero_fAdd hcn]
    _ = fNeg.{u} (PowerSeries.subst a (dbl.{u} ν)) := by
        rw [← h, fAdd_zero (fNeg_const hca)]

private lemma dbl_comm_subst (ν μ : ℕ) :
    PowerSeries.subst (dbl.{u} μ) (dbl.{u} ν) = PowerSeries.subst (dbl.{u} ν) (dbl.{u} μ) := by
  have step : ∀ a b : ℕ, PowerSeries.subst (dbl.{u} b) (dbl.{u} a) = dbl.{u} (a + b) := by
    intro a b
    induction a with
    | zero =>
      rw [dbl, Nat.zero_add,
        PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const b))]
    | succ a ih =>
      rw [dbl, PowerSeries.subst_comp_subst_apply
          (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const a))
          (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const b)),
        ih, Nat.succ_add, dbl]
  rw [step ν μ, step μ ν, Nat.add_comm]

/-- Modulo `(t)`, `dbl1` has the form `X ^ 4 * v` with `constantCoeff v = 1`. -/
private lemma dbl1_map_residue :
    ∃ v : PowerSeries (IsLocalRing.ResidueField R.{u}), PowerSeries.constantCoeff v = 1 ∧
      (PowerSeries.map (IsLocalRing.residue R.{u})) dbl1.{u} = PowerSeries.X ^ 4 * v := by
  let res := IsLocalRing.residue R.{u}
  set x : PowerSeries R.{u} := PowerSeries.X
  have hx : MvPowerSeries.constantCoeff x = 0 := PowerSeries.constantCoeff_X
  have hmap_inv : ∀ {d : PowerSeries R.{u}}, MvPowerSeries.constantCoeff d = 0 →
      PowerSeries.constantCoeff (PowerSeries.map res (invOneAdd.{u} d)) = 1 := by
    intro d hd
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff,
      show PowerSeries.constantCoeff (invOneAdd.{u} d) = 1 from invOneAdd_const hd, map_one]
  have hmap_t : PowerSeries.map res (MvPowerSeries.C tR.{u} : PowerSeries R.{u}) = 0 := by
    change PowerSeries.map res (PowerSeries.C tR.{u}) = 0
    rw [PowerSeries.map_C, residue_tR, map_zero]
  have hlam : PowerSeries.map res (lamAt.{u} x x) = PowerSeries.X ^ 2 := by
    have hd1 : MvPowerSeries.constantCoeff (MvPowerSeries.C tR.{u} * x + wAt.{u} x + wAt.{u} x) =
        0 := by simp [hx, wAt_const hx]
    have hd1_map : PowerSeries.map res (1 + (MvPowerSeries.C tR.{u} * x + wAt.{u} x + wAt.{u} x)) =
        1 := by
      rw [add_assoc (MvPowerSeries.C tR.{u} * x), char2_add_self, add_zero, map_add, map_one,
        map_mul, hmap_t, zero_mul, add_zero]
    have hinv1 : PowerSeries.map res
        (invOneAdd.{u} (MvPowerSeries.C tR.{u} * x + wAt.{u} x + wAt.{u} x)) = 1 := by
      have hm := congr_arg (PowerSeries.map res) (mul_invOneAdd hd1)
      rwa [map_mul, hd1_map, one_mul, map_one] at hm
    have hxx : x ^ 2 + x * x + x ^ 2 = x ^ 2 := by
      rw [← sq, char2_add_self, zero_add]
    rw [lamAt, hxx, map_mul, hinv1, mul_one, map_add, map_mul, hmap_t, zero_mul, add_zero,
      map_pow, PowerSeries.map_X]
  have hz3 : PowerSeries.map res (z3At.{u} x x) = PowerSeries.X ^ 4 := by
    rw [z3At, char2_add_self, zero_add, map_add, map_mul, hmap_t, zero_mul, zero_add,
      map_pow, hlam, ← pow_mul]
  have hd2 : MvPowerSeries.constantCoeff
      (MvPowerSeries.C tR.{u} * z3At.{u} x x + w3At.{u} x x) = 0 := by
    simp [z3At_const hx hx, w3At_const hx hx]
  refine ⟨PowerSeries.map res
    (invOneAdd.{u} (MvPowerSeries.C tR.{u} * z3At.{u} x x + w3At.{u} x x)), hmap_inv hd2, ?_⟩
  rw [dbl1, fAdd, map_mul, hz3]

private lemma dbl_map_residue (ν : ℕ) :
    ∃ v : PowerSeries (IsLocalRing.ResidueField R.{u}), PowerSeries.constantCoeff v = 1 ∧
      (PowerSeries.map (IsLocalRing.residue R.{u})) (dbl.{u} ν) =
        PowerSeries.X ^ (4 ^ ν) * v := by
  induction ν with
  | zero =>
    refine ⟨1, map_one _, ?_⟩
    rw [dbl, pow_zero, pow_one, mul_one, PowerSeries.map_X]
  | succ ν ih =>
    obtain ⟨u, huc, hu⟩ := ih
    obtain ⟨v, hvc, hv⟩ := dbl1_map_residue.{u}
    let g := PowerSeries.map (IsLocalRing.residue R.{u}) (dbl.{u} ν)
    have hgc : PowerSeries.constantCoeff g = 0 := by
      dsimp only [g]
      rw [hu, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by positivity), zero_mul]
    have hgs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hgc
    refine ⟨u ^ 4 * PowerSeries.subst g v, ?_, ?_⟩
    · rw [map_mul, map_pow, huc, one_pow, one_mul]
      have hsub : PowerSeries.subst g (v - 1) = PowerSeries.subst g v - 1 := by
        rw [← PowerSeries.coe_substAlgHom hgs, map_sub, map_one]
      have h0 : PowerSeries.constantCoeff (PowerSeries.subst g (v - 1)) = 0 :=
        MvPowerSeries.constantCoeff_subst_eq_zero hgs.const (fun _ => hgc)
          (by rw [show MvPowerSeries.constantCoeff (v - 1) = PowerSeries.constantCoeff (v - 1)
            from rfl, map_sub, hvc, map_one, sub_self])
      have h0' : PowerSeries.constantCoeff (PowerSeries.subst g v - 1) = 0 := hsub ▸ h0
      rw [map_sub, map_one] at h0'
      have h0 := h0'
      exact sub_eq_zero.mp h0
    · have hmap : PowerSeries.map (IsLocalRing.residue R.{u}) (dbl.{u} (ν + 1)) =
          PowerSeries.subst g (PowerSeries.map (IsLocalRing.residue R.{u}) dbl1.{u}) :=
        PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const ν)) dbl1.{u}
      rw [hmap, hv, ← PowerSeries.coe_substAlgHom hgs, map_mul, map_pow,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hgs]
      change g ^ 4 * PowerSeries.subst g v = _
      dsimp only [g]
      rw [hu, mul_pow, ← pow_mul, Nat.pow_succ, mul_assoc]

private lemma dbl_map_residue_order (ν : ℕ) :
    (PowerSeries.map (IsLocalRing.residue R.{u}) (dbl.{u} ν)).order = (4 ^ ν : ℕ) := by
  obtain ⟨v, hvc, hv⟩ := dbl_map_residue.{u} ν
  rw [hv, PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · have hc := PowerSeries.coeff_X_pow_mul v (4 ^ ν) 0
    rw [zero_add, PowerSeries.coeff_zero_eq_constantCoeff, hvc] at hc
    rw [hc]; exact one_ne_zero
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpi : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]

private lemma dbl_map_residue_ne_zero (ν : ℕ) :
    PowerSeries.map (IsLocalRing.residue R.{u}) (dbl.{u} ν) ≠ 0 := by
  intro h
  have ho := dbl_map_residue_order.{u} ν
  rw [h, PowerSeries.order_zero] at ho
  exact ENat.top_ne_natCast (4 ^ ν) ho

private noncomputable def fPoly (ν : ℕ) : R.{u}[X] :=
  (dbl.{u} ν).weierstrassDistinguished (dbl_map_residue_ne_zero ν)

private noncomputable def uSer (ν : ℕ) : PowerSeries R.{u} :=
  (dbl.{u} ν).weierstrassUnit (dbl_map_residue_ne_zero ν)

private lemma fPoly_dist (ν : ℕ) :
    (fPoly.{u} ν).IsDistinguishedAt (IsLocalRing.maximalIdeal R.{u}) :=
  PowerSeries.isDistinguishedAt_weierstrassDistinguished _

private lemma fPoly_monic (ν : ℕ) : (fPoly.{u} ν).Monic := (fPoly_dist ν).2

private lemma uSer_isUnit (ν : ℕ) : IsUnit (uSer.{u} ν) :=
  PowerSeries.isUnit_weierstrassUnit _

private lemma dbl_eq_fPoly_mul_uSer (ν : ℕ) :
    dbl.{u} ν = (fPoly.{u} ν : PowerSeries R.{u}) * uSer.{u} ν :=
  PowerSeries.eq_weierstrassDistinguished_mul_weierstrassUnit _

private lemma fPoly_natDegree (ν : ℕ) : (fPoly.{u} ν).natDegree = 2 ^ (ν * 2) := by
  have h := (PowerSeries.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit
    (dbl_map_residue_ne_zero.{u} ν)).natDegree_eq_toNat_order_map
  change (fPoly.{u} ν).natDegree = _ at h
  rw [h, dbl_map_residue_order, ENat.toNat_natCast, mul_comm, pow_mul]
  norm_num

private lemma fPoly_natDegree_pos (ν : ℕ) : 0 < (fPoly.{u} ν).natDegree := by
  rw [fPoly_natDegree]; positivity

private lemma fPoly_coeff_zero (ν : ℕ) : (fPoly.{u} ν).coeff 0 = 0 := by
  have h := congr_arg PowerSeries.constantCoeff (dbl_eq_fPoly_mul_uSer.{u} ν)
  rw [dbl_const, map_mul, Polynomial.constantCoeff_coe] at h
  have hu : IsUnit (PowerSeries.constantCoeff (uSer.{u} ν)) :=
    (PowerSeries.isUnit_iff_constantCoeff.mp (uSer_isUnit ν))
  exact (hu.mul_left_eq_zero.mp h.symm)

private lemma fPoly_coeff_dvd_tR (ν : ℕ) {i : ℕ} (hi : i < (fPoly.{u} ν).natDegree) :
    ∃ r : R.{u}, (fPoly.{u} ν).coeff i = tR.{u} * r := by
  have hmem : (fPoly.{u} ν).coeff i ∈ IsLocalRing.maximalIdeal R.{u} := (fPoly_dist ν).1.mem hi
  rwa [maxIdeal_R, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right] at hmem

private lemma fPoly_aeval_zero (ν : ℕ) {B : Type*} [CommRing B] [Algebra R.{u} B] :
    Polynomial.aeval (0 : B) (fPoly.{u} ν) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, fPoly_coeff_zero, map_zero]

private lemma pow_deg_eq_tR_smul_of_aeval_zero (ν : ℕ) {B : Type*} [CommRing B] [Algebra R.{u} B]
    {x : B} (hx : Polynomial.aeval x (fPoly.{u} ν) = 0) :
    ∃ y : B, x ^ (fPoly.{u} ν).natDegree = tR.{u} • y := by
  let d := (fPoly.{u} ν).natDegree
  have hsum := Polynomial.aeval_eq_sum_range (R := R.{u}) (p := fPoly.{u} ν) x
  rw [hx, Finset.sum_range_succ, show (fPoly.{u} ν).coeff d = 1 from (fPoly_monic ν).leadingCoeff,
    one_smul] at hsum
  have hchoose : ∀ i ∈ Finset.range d, ∃ r : R.{u}, (fPoly.{u} ν).coeff i = tR.{u} * r :=
    fun i hi => fPoly_coeff_dvd_tR ν (Finset.mem_range.mp hi)
  choose rf hrf using fun (i : Finset.range d) => hchoose i.1 i.2
  refine ⟨-(Finset.range d).attach.sum (fun i => rf i • x ^ i.1), ?_⟩
  rw [smul_neg, eq_neg_iff_add_eq_zero, add_comm, Finset.smul_sum]
  have hsum' : (Finset.range d).attach.sum (fun i => tR.{u} • rf i • x ^ i.1) =
      ∑ i ∈ Finset.range d, (fPoly.{u} ν).coeff i • x ^ i := by
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← hrf i]
  rw [hsum', hsum]

/-! ### Section 4. `(t)`-adic multivariate power series evaluation in finite free `R`-algebras -/

/-- A tuple `x : Fin k → B` is `(t)`-power-bounded of exponent `d > 0` if each `(x i) ^ d` lies in
`tR • B`. -/
private def IsTPowBounded {B : Type u} [CommRing B] [Algebra R.{u} B] {k : ℕ}
    (d : ℕ) (x : Fin k → B) : Prop :=
  0 < d ∧ ∀ i : Fin k, ∃ y : B, x i ^ d = tR.{u} • y

private def mvDeg {k : ℕ} (e : Fin k →₀ ℕ) : ℕ := ∑ i : Fin k, e i

private lemma mvDeg_add {k : ℕ} (e₁ e₂ : Fin k →₀ ℕ) :
    mvDeg (e₁ + e₂) = mvDeg e₁ + mvDeg e₂ := by
  simp [mvDeg, Finset.sum_add_distrib]

private def mvMon {B : Type u} [CommRing B] {k : ℕ} (x : Fin k → B) (e : Fin k →₀ ℕ) : B :=
  ∏ i : Fin k, x i ^ e i

private lemma mvMon_add {B : Type u} [CommRing B] {k : ℕ} (x : Fin k → B) (e₁ e₂ : Fin k →₀ ℕ) :
    mvMon x (e₁ + e₂) = mvMon x e₁ * mvMon x e₂ := by
  simp [mvMon, pow_add, Finset.prod_mul_distrib]

private noncomputable def degLtFinset (k M : ℕ) : Finset (Fin k →₀ ℕ) :=
  if M = 0 then ∅
  else
    ((Finset.univ : Finset (Fin k → Fin M)).image
      (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i).1))).filter
      (fun e => mvDeg e < M)

private lemma mem_degLtFinset {k M : ℕ} {e : Fin k →₀ ℕ} :
    e ∈ degLtFinset k M ↔ mvDeg e < M := by
  unfold degLtFinset
  split_ifs with hM
  · subst hM; simp
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro hlt
    have hi : ∀ i : Fin k, e i < M := fun i =>
      lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hlt
    refine ⟨fun i => ⟨e i, hi i⟩, ?_⟩
    ext i; simp

private lemma mvMon_tR_pow {B : Type u} [CommRing B] [Algebra R.{u} B] {k d : ℕ} {x : Fin k → B}
    (hx : IsTPowBounded d x) {m : ℕ} {e : Fin k →₀ ℕ} (he : k * (d * m) + 1 ≤ mvDeg e) :
    ∃ z : B, mvMon x e = (tR.{u} ^ m) • z := by
  rcases m with _ | m
  · exact ⟨mvMon x e, by simp⟩
  have hex : ∃ i : Fin k, d * (m + 1) ≤ e i := by
    by_contra hall
    have hle : ∀ i : Fin k, e i ≤ d * (m + 1) := fun i => le_of_not_ge fun h => hall ⟨i, h⟩
    have hsum : mvDeg e ≤ k * (d * (m + 1)) := by
      simpa [mvDeg] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        (fun i _ => hle i)
    omega
  rcases hex with ⟨i₀, hi₀⟩
  obtain ⟨y, hy⟩ := hx.2 i₀
  have hpow : x i₀ ^ e i₀ = (tR.{u} ^ (m + 1)) • (y ^ (m + 1) * x i₀ ^ (e i₀ - d * (m + 1))) := by
    conv_lhs => rw [← Nat.add_sub_of_le hi₀, pow_add, pow_mul, hy, Algebra.smul_def, mul_pow,
      ← map_pow]
    rw [Algebra.smul_def, mul_assoc]
  classical
  refine ⟨y ^ (m + 1) * x i₀ ^ (e i₀ - d * (m + 1)) *
    ∏ i ∈ Finset.univ.erase i₀, x i ^ e i, ?_⟩
  rw [mvMon, ← Finset.mul_prod_erase Finset.univ (fun i => x i ^ e i) (Finset.mem_univ i₀),
    hpow, smul_mul_assoc]

private def memTIdealPow {B : Type u} [CommRing B] [Algebra R.{u} B] (N : ℕ) (z : B) : Prop :=
  ∃ w : B, z = (tR.{u} ^ N) • w

private lemma memTIdealPow_zero {B : Type u} [CommRing B] [Algebra R.{u} B] (N : ℕ) :
    memTIdealPow N (0 : B) := ⟨0, by simp⟩

private lemma memTIdealPow_add {B : Type u} [CommRing B] [Algebra R.{u} B] {N : ℕ} {a b : B}
    (ha : memTIdealPow N a) (hb : memTIdealPow N b) : memTIdealPow N (a + b) := by
  rcases ha with ⟨wa, rfl⟩; rcases hb with ⟨wb, rfl⟩
  exact ⟨wa + wb, (smul_add _ _ _).symm⟩

private lemma memTIdealPow_neg {B : Type u} [CommRing B] [Algebra R.{u} B] {N : ℕ} {a : B}
    (ha : memTIdealPow N a) : memTIdealPow N (-a) := by
  rcases ha with ⟨wa, rfl⟩; exact ⟨-wa, (smul_neg _ _).symm⟩

private lemma memTIdealPow_sub {B : Type u} [CommRing B] [Algebra R.{u} B] {N : ℕ} {a b : B}
    (ha : memTIdealPow N a) (hb : memTIdealPow N b) : memTIdealPow N (a - b) := by
  rw [sub_eq_add_neg]; exact memTIdealPow_add ha (memTIdealPow_neg hb)

private lemma memTIdealPow_mul_left {B : Type u} [CommRing B] [Algebra R.{u} B] {N : ℕ} (c : B)
    {a : B} (ha : memTIdealPow N a) : memTIdealPow N (c * a) := by
  rcases ha with ⟨w, rfl⟩; exact ⟨c * w, mul_smul_comm (tR.{u} ^ N) c w⟩

private lemma memTIdealPow_mul_right {B : Type u} [CommRing B] [Algebra R.{u} B] {N : ℕ} {a : B}
    (ha : memTIdealPow N a) (c : B) : memTIdealPow N (a * c) := by
  rw [mul_comm]; exact memTIdealPow_mul_left c ha

private lemma memTIdealPow_smul {B : Type u} [CommRing B] [Algebra R.{u} B] {N : ℕ} (r : R.{u})
    {a : B} (ha : memTIdealPow N a) : memTIdealPow N (r • a) := by
  rcases ha with ⟨w, rfl⟩; exact ⟨r • w, smul_comm _ _ _⟩

private lemma memTIdealPow_sum {B : Type u} [CommRing B] [Algebra R.{u} B] {α : Type*}
    (s : Finset α) (f : α → B) {N : ℕ} (hf : ∀ i ∈ s, memTIdealPow N (f i)) :
    memTIdealPow N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact @memTIdealPow_zero B _ _ N
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact memTIdealPow_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma eq_of_forall_memTIdealPow {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {u₁ u₂ : B} (h : ∀ N : ℕ, memTIdealPow N (u₁ - u₂)) :
    u₁ = u₂ := by
  apply sub_eq_zero.mp
  apply b.repr.injective
  rw [map_zero]
  refine Finsupp.ext fun j => PowerSeries.ext (R := F2.{u}) fun n => ?_
  obtain ⟨w, hw⟩ := h (n + 1)
  have hj := congr_arg (fun z => b.repr z j) hw
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hj
  have hdvd : tR.{u} ^ (n + 1) ∣ b.repr (u₁ - u₂) j := ⟨b.repr w j, hj⟩
  rw [PowerSeries.X_pow_dvd_iff] at hdvd
  rw [Finsupp.zero_apply, map_zero]
  exact hdvd n (Nat.lt_succ_self n)

private lemma memTIdealPow_of_basis {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {N : ℕ} {z : B}
    (h : ∀ j : ι, ∀ n < N, PowerSeries.coeff n (b.repr z j) = 0) :
    memTIdealPow N z := by
  have hdvd : ∀ j : ι, ∃ r : R.{u}, b.repr z j = tR.{u} ^ N * r := fun j =>
    (PowerSeries.X_pow_dvd_iff.mpr (h j))
  choose r hr using hdvd
  refine ⟨∑ j : ι, r j • b j, ?_⟩
  conv_lhs => rw [← b.sum_repr z]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr j, mul_smul]

private noncomputable def evalMvRaw {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k : ℕ} (x : Fin k → B) (f : MvPowerSeries (Fin k) R.{u}) : B :=
  ∑ j : ι,
    PowerSeries.mk (fun n =>
      ∑ᶠ e : Fin k →₀ ℕ, PowerSeries.coeff n (MvPowerSeries.coeff e f * b.repr (mvMon x e) j)) •
      b j

private lemma coeff_term_zero_of_deg {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k d : ℕ} {x : Fin k → B} (hx : IsTPowBounded d x)
    (f : MvPowerSeries (Fin k) R.{u}) (j : ι) {n : ℕ} {e : Fin k →₀ ℕ}
    (he : k * (d * (n + 1)) + 1 ≤ mvDeg e) :
    PowerSeries.coeff n (MvPowerSeries.coeff e f * b.repr (mvMon x e) j) = 0 := by
  obtain ⟨z, hz⟩ := mvMon_tR_pow hx he
  have hdvd : tR.{u} ^ (n + 1) ∣ MvPowerSeries.coeff e f * b.repr (mvMon x e) j := by
    rw [hz, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨MvPowerSeries.coeff e f * b.repr z j, by ring⟩
  exact PowerSeries.X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)

private lemma evalMvRaw_approx {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k d : ℕ} {x : Fin k → B} (hx : IsTPowBounded d x)
    (f : MvPowerSeries (Fin k) R.{u}) (N : ℕ) (S : Finset (Fin k →₀ ℕ))
    (hS : degLtFinset k (k * (d * N) + 1) ⊆ S) :
    memTIdealPow N (evalMvRaw b x f - ∑ e ∈ S, MvPowerSeries.coeff e f • mvMon x e) := by
  classical
  refine memTIdealPow_of_basis b fun j n hn => ?_
  have hrep1 : b.repr (evalMvRaw b x f) j =
      PowerSeries.mk (fun m =>
        ∑ᶠ e : Fin k →₀ ℕ,
          PowerSeries.coeff m (MvPowerSeries.coeff e f * b.repr (mvMon x e) j)) := by
    simp [evalMvRaw, b.repr_self, Finsupp.single_apply]
  have hfin : (Function.support fun e : Fin k →₀ ℕ =>
      PowerSeries.coeff n (MvPowerSeries.coeff e f * b.repr (mvMon x e) j)) ⊆ ↑S := by
    intro e he
    rw [Function.mem_support] at he
    apply hS
    rw [mem_degLtFinset]
    by_contra hge
    have hle : k * (d * (n + 1)) + 1 ≤ mvDeg e := by
      have : d * (n + 1) ≤ d * N := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hn)
      have : k * (d * (n + 1)) ≤ k * (d * N) := Nat.mul_le_mul_left k this
      omega
    exact he (coeff_term_zero_of_deg b hx f j hle)
  rw [map_sub, Finsupp.sub_apply, map_sub, hrep1, PowerSeries.coeff_mk,
    finsum_eq_sum_of_support_subset _ hfin, map_sum, Finsupp.finsetSum_apply, map_sum]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, sub_self]

private noncomputable def evalMv {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k d : ℕ} {x : Fin k → B} (hx : IsTPowBounded d x) :
    MvPowerSeries (Fin k) R.{u} →ₐ[R.{u}] B where
  toFun := evalMvRaw b x
  map_one' := by
    refine eq_of_forall_memTIdealPow b fun N => ?_
    let S := degLtFinset k (k * (d * N) + 1)
    have h0 : (0 : Fin k →₀ ℕ) ∈ S := mem_degLtFinset.mpr (by simp [mvDeg])
    have hsum : ∑ e ∈ S, MvPowerSeries.coeff e (1 : MvPowerSeries (Fin k) R.{u}) • mvMon x e = 1 :=
      by
      rw [Finset.sum_eq_single 0]
      · simp [mvMon]
      · intro e _ he; rw [MvPowerSeries.coeff_one, if_neg he, zero_smul]
      · intro h; exact False.elim (h h0)
    rw [← hsum]
    exact evalMvRaw_approx b hx 1 N S Finset.Subset.rfl
  map_mul' f g := by
    classical
    refine eq_of_forall_memTIdealPow b fun N => ?_
    let M := k * (d * N) + 1
    let S := degLtFinset k M
    let S2 := degLtFinset k (2 * M)
    have hsub : S ⊆ S2 := fun e he =>
      mem_degLtFinset.mpr (lt_of_lt_of_le (mem_degLtFinset.mp he) (by omega))
    let sf := ∑ e ∈ S, MvPowerSeries.coeff e f • mvMon x e
    let sg := ∑ e ∈ S, MvPowerSeries.coeff e g • mvMon x e
    let sfg := ∑ e ∈ S2, MvPowerSeries.coeff e (f * g) • mvMon x e
    have h1 : memTIdealPow N (evalMvRaw b x (f * g) - sfg) :=
      evalMvRaw_approx b hx (f * g) N S2 hsub
    have hf : memTIdealPow N (evalMvRaw b x f - sf) := evalMvRaw_approx b hx f N S Finset.Subset.rfl
    have hg : memTIdealPow N (evalMvRaw b x g - sg) := evalMvRaw_approx b hx g N S Finset.Subset.rfl
    have h3 : memTIdealPow N (evalMvRaw b x f * evalMvRaw b x g - sf * sg) := by
      rw [show evalMvRaw b x f * evalMvRaw b x g - sf * sg =
        (evalMvRaw b x f - sf) * evalMvRaw b x g + sf * (evalMvRaw b x g - sg) by ring]
      exact memTIdealPow_add (memTIdealPow_mul_right hf _) (memTIdealPow_mul_left _ hg)
    have h2 : memTIdealPow N (sfg - sf * sg) := by
      have hprod : sf * sg = ∑ p ∈ S ×ˢ S,
          (MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g) • mvMon x (p.1 + p.2) := by
        simp only [sf, sg, Finset.sum_mul_sum, ← Finset.sum_product', smul_mul_smul_comm, mvMon_add]
      have hsfg : sfg = ∑ p ∈ S2.biUnion (fun e => Finset.HasAntidiagonal.antidiagonal e),
          (MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g) • mvMon x (p.1 + p.2) := by
        simp only [sfg, MvPowerSeries.coeff_mul, Finset.sum_smul]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
        · intro e₁ _ e₂ _ hne s hs₁ hs₂ p hp
          exact False.elim (hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp (hs₁ hp)).symm.trans
            (Finset.HasAntidiagonal.mem_antidiagonal.mp (hs₂ hp))))
      let U := S2.biUnion (fun e => Finset.HasAntidiagonal.antidiagonal e)
      have hPS : S ×ˢ S ⊆ U := by
        intro ⟨p₁, p₂⟩ hp
        rw [Finset.mem_product] at hp
        rw [Finset.mem_biUnion]
        refine ⟨p₁ + p₂, mem_degLtFinset.mpr ?_, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        rw [mvDeg_add]
        have h1' : mvDeg p₁ < M := mem_degLtFinset.mp hp.1
        have h2' : mvDeg p₂ < M := mem_degLtFinset.mp hp.2
        omega
      rw [hsfg, hprod, ← Finset.sum_sdiff hPS, add_sub_cancel_right]
      refine memTIdealPow_sum _ _ fun p hp => ?_
      rw [Finset.mem_sdiff, Finset.mem_product] at hp
      have hge : M ≤ mvDeg (p.1 + p.2) := by
        by_contra hlt
        rw [mvDeg_add] at hlt
        have hlt' : mvDeg p.1 + mvDeg p.2 < M := not_le.mp hlt
        exact hp.2 ⟨mem_degLtFinset.mpr (by omega), mem_degLtFinset.mpr (by omega)⟩
      exact memTIdealPow_smul _ (mvMon_tR_pow hx hge)
    have h12 := memTIdealPow_add h1 h2
    rw [sub_add_sub_cancel] at h12
    have htot := memTIdealPow_sub h12 h3
    rwa [sub_sub_sub_cancel_right] at htot
  map_zero' := by
    refine eq_of_forall_memTIdealPow b fun N => ?_
    simpa using evalMvRaw_approx b hx 0 N (degLtFinset k (k * (d * N) + 1)) Finset.Subset.rfl
  map_add' f g := by
    refine eq_of_forall_memTIdealPow b fun N => ?_
    let S := degLtFinset k (k * (d * N) + 1)
    have hfg := evalMvRaw_approx b hx (f + g) N S Finset.Subset.rfl
    have hf := evalMvRaw_approx b hx f N S Finset.Subset.rfl
    have hg := evalMvRaw_approx b hx g N S Finset.Subset.rfl
    have h := memTIdealPow_sub hfg (memTIdealPow_add hf hg)
    have hsum : ∑ e ∈ S, MvPowerSeries.coeff e (f + g) • mvMon x e =
        (∑ e ∈ S, MvPowerSeries.coeff e f • mvMon x e) +
          (∑ e ∈ S, MvPowerSeries.coeff e g • mvMon x e) := by
      simp [add_smul, Finset.sum_add_distrib]
    rw [hsum] at h
    convert h using 1; ring
  commutes' r := by
    refine eq_of_forall_memTIdealPow b fun N => ?_
    let S := degLtFinset k (k * (d * N) + 1)
    have h0 : (0 : Fin k →₀ ℕ) ∈ S := mem_degLtFinset.mpr (by simp [mvDeg])
    have hsum : ∑ e ∈ S,
        MvPowerSeries.coeff e (algebraMap R.{u} (MvPowerSeries (Fin k) R.{u}) r) • mvMon x e =
        algebraMap R.{u} B r := by
      rw [Finset.sum_eq_single 0]
      · simp [mvMon, Algebra.algebraMap_eq_smul_one]
      · intro e _ he
        change MvPowerSeries.coeff e (MvPowerSeries.C r) • mvMon x e = 0
        rw [MvPowerSeries.coeff_C, if_neg he, zero_smul]
      · intro h; exact False.elim (h h0)
    rw [← hsum]
    exact evalMvRaw_approx b hx _ N S Finset.Subset.rfl

private lemma evalMv_X {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k d : ℕ} {x : Fin k → B} (hx : IsTPowBounded d x) (i : Fin k) :
    evalMv b hx (MvPowerSeries.X i) = x i := by
  refine eq_of_forall_memTIdealPow b fun N => ?_
  let S := insert (Finsupp.single i 1) (degLtFinset k (k * (d * N) + 1))
  have hsum : ∑ e ∈ S, MvPowerSeries.coeff e (MvPowerSeries.X i : MvPowerSeries (Fin k) R.{u}) •
      mvMon x e = x i := by
    rw [Finset.sum_eq_single (Finsupp.single i 1)]
    · rw [MvPowerSeries.coeff_index_single_self_X, one_smul, mvMon, Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    · intro e _ he; rw [MvPowerSeries.coeff_X, if_neg he, zero_smul]
    · intro h; exact False.elim (h (Finset.mem_insert_self _ _))
  rw [← hsum]
  exact evalMvRaw_approx b hx _ N S (Finset.subset_insert _ _)

private lemma evalMv_algHom_comp {ι ι' : Type*} {B B' : Type u} [Fintype ι] [Fintype ι']
    [CommRing B] [Algebra R.{u} B] [CommRing B'] [Algebra R.{u} B']
    (b : Module.Basis ι R.{u} B) (b' : Module.Basis ι' R.{u} B')
    (α : B →ₐ[R.{u}] B') {k d : ℕ} {x : Fin k → B} (hx : IsTPowBounded d x)
    (f : MvPowerSeries (Fin k) R.{u}) :
    have hx' : IsTPowBounded d (fun i => α (x i)) :=
      ⟨hx.1, fun i => let ⟨y, hy⟩ := hx.2 i; ⟨α y, by rw [← map_pow, hy, map_smul]⟩⟩
    α (evalMv b hx f) = evalMv b' hx' f := by
  intro hx'
  refine eq_of_forall_memTIdealPow b' fun N => ?_
  let S := degLtFinset k (k * (d * N) + 1)
  obtain ⟨w, hw⟩ := evalMvRaw_approx b hx f N S Finset.Subset.rfl
  have h1 : memTIdealPow N (α (evalMv b hx f) -
      ∑ e ∈ S, MvPowerSeries.coeff e f • mvMon (fun i => α (x i)) e) := by
    refine ⟨α w, ?_⟩
    have := congr_arg α hw
    simpa [evalMv, map_sub, map_sum, map_smul, mvMon, map_prod, map_pow] using this
  have h2 := evalMvRaw_approx b' hx' f N S Finset.Subset.rfl
  have h := memTIdealPow_sub h1 h2
  change memTIdealPow N (α (evalMvRaw b x f) - evalMvRaw b' (fun i => α (x i)) f)
  have h1' : memTIdealPow N (α (evalMvRaw b x f) -
      ∑ e ∈ S, MvPowerSeries.coeff e f • mvMon (fun i => α (x i)) e) := h1
  have h' := memTIdealPow_sub h1' h2
  rwa [sub_sub_sub_cancel_right] at h'

private lemma isTPowBounded_evalMv {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k d l : ℕ} {x : Fin k → B} (hx : IsTPowBounded d x)
    {s : Fin l → MvPowerSeries (Fin k) R.{u}} (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0) :
    IsTPowBounded (k * d + 1) (fun i => evalMv b hx (s i)) := by
  refine ⟨Nat.succ_pos _, fun i => ?_⟩
  let D := k * d + 1
  let S := degLtFinset k D
  have happ : memTIdealPow 1 (evalMv b hx (s i) -
      ∑ e ∈ S, MvPowerSeries.coeff e (s i) • mvMon x e) := by
    refine evalMvRaw_approx b hx (s i) 1 S fun e he => ?_
    rw [mem_degLtFinset, mul_one] at he
    exact mem_degLtFinset.mpr he
  obtain ⟨w, hw⟩ := happ
  have hu : evalMv b hx (s i) = (∑ e ∈ S.erase 0, MvPowerSeries.coeff e (s i) • mvMon x e) +
      tR.{u} • w := by
    have hsum : ∑ e ∈ S, MvPowerSeries.coeff e (s i) • mvMon x e =
        ∑ e ∈ S.erase 0, MvPowerSeries.coeff e (s i) • mvMon x e := by
      by_cases h0 : (0 : Fin k →₀ ℕ) ∈ S
      · rw [← Finset.add_sum_erase S _ h0, MvPowerSeries.coeff_zero_eq_constantCoeff, hs i,
          zero_smul, zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [pow_one] at hw
    rw [eq_add_of_sub_eq' hw, hsum, add_comm]
  have hpos_pow : memTIdealPow 1
      ((∑ e ∈ S.erase 0, MvPowerSeries.coeff e (s i) • mvMon x e) ^ D) := by
    rw [Finset.sum_pow']
    refine memTIdealPow_sum _ _ fun f hf => ?_
    have hmem : ∀ a : Fin D, 1 ≤ mvDeg (f a) := fun a => by
      have ha : f a ≠ 0 := (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hf a)).1
      by_contra h0
      apply ha; ext j
      have hj : f a j ≤ mvDeg (f a) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    have hprod : (∏ a : Fin D, MvPowerSeries.coeff (f a) (s i) • mvMon x (f a)) =
        (∏ a : Fin D, MvPowerSeries.coeff (f a) (s i)) • mvMon x (∑ a : Fin D, f a) := by
      have hgen : ∀ (T : Finset (Fin D)),
          (∏ a ∈ T, MvPowerSeries.coeff (f a) (s i) • mvMon x (f a)) =
            (∏ a ∈ T, MvPowerSeries.coeff (f a) (s i)) • mvMon x (∑ a ∈ T, f a) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [mvMon]
        | insert a T hat ih =>
          rw [Finset.prod_insert hat, ih, smul_mul_smul_comm, Finset.prod_insert hat,
            Finset.sum_insert hat, mvMon_add]
      exact hgen Finset.univ
    rw [hprod]
    have hdeg : k * (d * 1) + 1 ≤ mvDeg (∑ a : Fin D, f a) := by
      have hsd : mvDeg (∑ a : Fin D, f a) = ∑ a : Fin D, mvDeg (f a) := by
        simp [mvDeg, Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
      rw [hsd, mul_one]
      simpa [D] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D)))
        (fun a _ => hmem a)
    exact memTIdealPow_smul _ (mvMon_tR_pow hx hdeg)
  have htot : memTIdealPow 1 (evalMv b hx (s i) ^ D) := by
    rw [hu, add_pow]
    refine memTIdealPow_sum _ _ fun m hm => ?_
    by_cases hmD : m = D
    · subst hmD; simpa using hpos_pow
    · have hlt : 1 ≤ D - m := by have := Finset.mem_range.mp hm; omega
      have htw : memTIdealPow 1 ((tR.{u} • w) ^ (D - m)) := by
        rw [← Nat.add_sub_of_le hlt, pow_add, pow_one]
        exact ⟨w * (tR.{u} • w) ^ (D - m - 1), by rw [pow_one, smul_mul_assoc]⟩
      exact memTIdealPow_mul_right
        (memTIdealPow_mul_left _ htw) _
  rcases htot with ⟨y, hy⟩
  exact ⟨y, by simpa using hy⟩

private lemma coeff_prod_zero_of_lt_deg {k l : ℕ} {s : Fin l → MvPowerSeries (Fin k) R.{u}}
    (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0) {d : Fin l →₀ ℕ} {e : Fin k →₀ ℕ}
    (hlt : mvDeg e < mvDeg d) :
    MvPowerSeries.coeff e (d.prod fun i n => s i ^ n) = 0 := by
  have hpow : ∀ (i : Fin l) (n : ℕ) (e' : Fin k →₀ ℕ), mvDeg e' < n →
      MvPowerSeries.coeff e' (s i ^ n) = 0 := by
    intro i n
    induction n with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      intro e' he'
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hd : mvDeg p.1 + mvDeg p.2 = mvDeg e' := by rw [← mvDeg_add, hp]
      by_cases hp2 : mvDeg p.2 = 0
      · have hp20 : p.2 = 0 := by
          ext j
          have := Finset.single_le_sum (f := fun j => p.2 j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
          change p.2 j ≤ mvDeg p.2 at this
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        rw [hp20, MvPowerSeries.coeff_zero_eq_constantCoeff, hs i, mul_zero]
      · rw [ih p.1 (by omega), zero_mul]
  rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  have hgen : ∀ (T : Finset (Fin l)) (e' : Fin k →₀ ℕ), mvDeg e' < ∑ i ∈ T, d i →
      MvPowerSeries.coeff e' (∏ i ∈ T, s i ^ d i) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | insert a T hat ih =>
      intro e' he'
      rw [Finset.sum_insert hat] at he'
      rw [Finset.prod_insert hat, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hd : mvDeg p.1 + mvDeg p.2 = mvDeg e' := by rw [← mvDeg_add, hp]
      by_cases h1 : mvDeg p.1 < d a
      · rw [hpow a (d a) p.1 h1, zero_mul]
      · rw [ih p.2 (by omega), mul_zero]
  exact hgen Finset.univ e hlt

private lemma evalMv_subst {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k d l : ℕ} {x : Fin k → B} (hx : IsTPowBounded d x)
    {s : Fin l → MvPowerSeries (Fin k) R.{u}} (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0)
    (g : MvPowerSeries (Fin l) R.{u}) :
    evalMv b hx (MvPowerSeries.subst s g) =
      evalMv b (isTPowBounded_evalMv b hx hs) g := by
  let hy := isTPowBounded_evalMv b hx hs
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  refine eq_of_forall_memTIdealPow b fun N => ?_
  let M1 := l * ((k * d + 1) * N) + 1
  let M := max M1 (k * (d * N) + 1)
  let S1 := degLtFinset l M
  have hS1_sub : degLtFinset l M1 ⊆ S1 := fun e he =>
    mem_degLtFinset.mpr (lt_of_lt_of_le (mem_degLtFinset.mp he) (le_max_left _ _))
  have h2 : memTIdealPow N (evalMv b hy g -
      ∑ e ∈ S1, MvPowerSeries.coeff e g • mvMon (fun i => evalMv b hx (s i)) e) :=
    evalMvRaw_approx b hy g N S1 hS1_sub
  let gtrunc : MvPowerSeries (Fin k) R.{u} :=
    ∑ e ∈ S1, MvPowerSeries.coeff e g • (e.prod fun i n => s i ^ n)
  have htrunc_eval : evalMv b hx gtrunc =
      ∑ e ∈ S1, MvPowerSeries.coeff e g • mvMon (fun i => evalMv b hx (s i)) e := by
    simp only [gtrunc, map_sum, map_smul, mvMon]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      map_prod]
    simp [map_pow]
  let Sk := degLtFinset k M
  have hSk_sub : degLtFinset k (k * (d * N) + 1) ⊆ Sk := fun e he =>
    mem_degLtFinset.mpr (lt_of_lt_of_le (mem_degLtFinset.mp he) (le_max_right _ _))
  have hvan : ∀ e ∈ Sk, MvPowerSeries.coeff e (MvPowerSeries.subst s g - gtrunc) = 0 := by
    intro e he
    have heM : mvDeg e < M := mem_degLtFinset.mp he
    rw [map_sub, MvPowerSeries.coeff_subst hsub]
    have hsup : (Function.support fun d' : Fin l →₀ ℕ =>
        MvPowerSeries.coeff d' g • MvPowerSeries.coeff e (d'.prod fun i n => s i ^ n)) ⊆ ↑S1 := by
      intro d' hd'
      rw [Function.mem_support] at hd'
      rw [Finset.mem_coe, mem_degLtFinset]
      by_contra hge
      exact hd' (by rw [coeff_prod_zero_of_lt_deg hs (lt_of_lt_of_le heM (not_lt.mp hge)),
        smul_zero])
    rw [finsum_eq_sum_of_support_subset _ hsup]
    simp [gtrunc, sub_self]
  have h1 : memTIdealPow N (evalMv b hx (MvPowerSeries.subst s g) - evalMv b hx gtrunc) := by
    rw [← map_sub]
    have ha := evalMvRaw_approx b hx (MvPowerSeries.subst s g - gtrunc) N Sk hSk_sub
    have hsum0 : ∑ e ∈ Sk, MvPowerSeries.coeff e (MvPowerSeries.subst s g - gtrunc) •
        mvMon x e = 0 := Finset.sum_eq_zero fun e he => by rw [hvan e he, zero_smul]
    rw [hsum0, sub_zero] at ha
    exact ha
  rw [htrunc_eval] at h1
  have h := memTIdealPow_sub h1 h2
  rwa [sub_sub_sub_cancel_right] at h

/-- Univariate power series as `Fin 1`-multivariate power series. -/
private noncomputable def psToMv : PowerSeries R.{u} →+* MvPowerSeries (Fin 1) R.{u} :=
  @AlgHom.toRingHom R.{u} (MvPowerSeries Unit R.{u}) (MvPowerSeries (Fin 1) R.{u}) _ _ _
    MvPowerSeries.instAlgebra MvPowerSeries.instAlgebra
    (MvPowerSeries.substAlgHom (R := R.{u}) (PowerSeries.HasSubst.X (0 : Fin 1)).const)

private lemma psToMv_apply (f : PowerSeries R.{u}) :
    psToMv.{u} f = PowerSeries.subst (MvPowerSeries.X (0 : Fin 1)) f :=
  congr_fun (MvPowerSeries.coe_substAlgHom (R := R.{u})
    (PowerSeries.HasSubst.X (0 : Fin 1)).const) f

private lemma psToMv_X : psToMv.{u} PowerSeries.X = MvPowerSeries.X 0 := by
  rw [psToMv_apply]
  exact PowerSeries.subst_X (PowerSeries.HasSubst.X (0 : Fin 1))

private lemma psToMv_const_zero {f : PowerSeries R.{u}} (hf : PowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (psToMv.{u} f) = 0 := by
  rw [psToMv_apply]
  exact ps_subst_const_zero (MvPowerSeries.constantCoeff_X 0) hf

private lemma subst_psToMv {σ : Type*} {a : MvPowerSeries σ R.{u}}
    (ha : MvPowerSeries.constantCoeff a = 0) (f : PowerSeries R.{u}) :
    MvPowerSeries.subst (fun _ : Fin 1 => a) (psToMv.{u} f) = PowerSeries.subst a f := by
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ : Fin 1 => ha)
  rw [psToMv_apply]
  change MvPowerSeries.subst (fun _ : Fin 1 => a)
    (MvPowerSeries.subst (fun _ : Unit => MvPowerSeries.X (0 : Fin 1)) f) = _
  rw [MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (0 : Fin 1)).const hs,
    MvPowerSeries.subst_X hs]
  rfl

private noncomputable def evalPs {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {d : ℕ} {x : B} (hx : IsTPowBounded d (fun _ : Fin 1 => x)) :
    PowerSeries R.{u} →+* B :=
  (evalMv b hx).toRingHom.comp psToMv.{u}

private lemma evalPs_X {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {d : ℕ} {x : B} (hx : IsTPowBounded d (fun _ : Fin 1 => x)) :
    evalPs b hx PowerSeries.X = x := by
  change evalMv b hx (psToMv.{u} PowerSeries.X) = x
  rw [psToMv_X, evalMv_X]

private lemma evalPs_coe {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {d : ℕ} {x : B} (hx : IsTPowBounded d (fun _ : Fin 1 => x))
    (p : R.{u}[X]) : evalPs b hx (p : PowerSeries R.{u}) = Polynomial.aeval x p := by
  change evalMv b hx (psToMv.{u} ↑p) = _
  rw [psToMv_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X (0 : Fin 1)),
      map_add, PowerSeries.coe_substAlgHom, map_add, hp, hq, map_add]
  | monomial n r =>
    have hC : PowerSeries.subst (MvPowerSeries.X (0 : Fin 1)) (PowerSeries.C r) =
        algebraMap R.{u} (MvPowerSeries (Fin 1) R.{u}) r := by
      rw [← Polynomial.coe_C, PowerSeries.subst_coe (PowerSeries.HasSubst.X (0 : Fin 1)),
        Polynomial.aeval_C]
    rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow,
      ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X (0 : Fin 1)), map_mul, map_pow,
      PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom, hC, map_mul, map_pow,
      AlgHom.commutes, evalMv_X, Polynomial.aeval_monomial]

private lemma evalPs_zero {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {f : PowerSeries R.{u}} (hf : PowerSeries.constantCoeff f = 0) :
    evalPs b (d := 1) ⟨Nat.one_pos, fun _ => ⟨0, by rw [pow_one, smul_zero]⟩⟩ f = 0 := by
  let h0 : IsTPowBounded 1 (fun _ : Fin 1 => (0 : B)) :=
    ⟨Nat.one_pos, fun _ => ⟨0, by rw [pow_one, smul_zero]⟩⟩
  change evalMv b h0 (psToMv.{u} f) = 0
  refine eq_of_forall_memTIdealPow b fun N => ?_
  let S := degLtFinset 1 (1 * (1 * N) + 1)
  have hsum : ∑ e ∈ S, MvPowerSeries.coeff e (psToMv.{u} f) •
      mvMon (fun _ : Fin 1 => (0 : B)) e = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : e = 0
    · rw [he, MvPowerSeries.coeff_zero_eq_constantCoeff, psToMv_const_zero hf, zero_smul]
    · have he0 : e 0 ≠ 0 := fun h => he (Finsupp.ext fun i => by fin_cases i; exact h)
      rw [mvMon, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 1)) (zero_pow he0), smul_zero]
  have ha := evalMvRaw_approx b h0 (psToMv.{u} f) N S Finset.Subset.rfl
  rw [hsum] at ha
  exact ha

private lemma evalPs_irrel {ι ι' : Type*} {B B' : Type u} [Fintype ι] [Fintype ι']
    [CommRing B] [Algebra R.{u} B] [CommRing B'] [Algebra R.{u} B']
    (b : Module.Basis ι R.{u} B) (b' : Module.Basis ι' R.{u} B')
    (α : B →ₐ[R.{u}] B') {d₁ d₂ : ℕ} {x : B} {x' : B'}
    (hx : IsTPowBounded d₁ (fun _ : Fin 1 => x))
    (hx' : IsTPowBounded d₂ (fun _ : Fin 1 => x')) (hxx : α x = x')
    (f : PowerSeries R.{u}) :
    α (evalPs b hx f) = evalPs b' hx' f := by
  have h1 := evalMv_algHom_comp b b' α hx (psToMv.{u} f)
  change α (evalMv b hx (psToMv.{u} f)) = evalMv b' hx' (psToMv.{u} f)
  rw [h1]
  refine eq_of_forall_memTIdealPow b' fun N => ?_
  let M := max (1 * (d₁ * N) + 1) (1 * (d₂ * N) + 1)
  let S := degLtFinset 1 M
  have ha1 := evalMvRaw_approx b'
    (⟨hx.1, fun i => let ⟨y, hy⟩ := hx.2 i; ⟨α y, by rw [← map_pow, hy, map_smul]⟩⟩ :
      IsTPowBounded d₁ (fun _ : Fin 1 => α x))
    (psToMv.{u} f) N S (fun e he =>
      mem_degLtFinset.mpr (lt_of_lt_of_le (mem_degLtFinset.mp he) (le_max_left _ _)))
  have ha2 := evalMvRaw_approx b' hx' (psToMv.{u} f) N S (fun e he =>
    mem_degLtFinset.mpr (lt_of_lt_of_le (mem_degLtFinset.mp he) (le_max_right _ _)))
  have ha1' : memTIdealPow N (evalMvRaw b' (fun _ : Fin 1 => α x) (psToMv.{u} f) -
      ∑ e ∈ S, MvPowerSeries.coeff e (psToMv.{u} f) • mvMon (fun _ : Fin 1 => x') e) := by
    simpa only [hxx] using ha1
  have h := memTIdealPow_sub ha1' ha2
  rwa [sub_sub_sub_cancel_right] at h

private lemma evalMv_irrel {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k d₁ d₂ : ℕ} {x₁ x₂ : Fin k → B}
    (hx₁ : IsTPowBounded d₁ x₁) (hx₂ : IsTPowBounded d₂ x₂) (hxx : x₁ = x₂)
    (f : MvPowerSeries (Fin k) R.{u}) :
    evalMv b hx₁ f = evalMv b hx₂ f := by
  subst hxx
  refine eq_of_forall_memTIdealPow b fun N => ?_
  let M := max (k * (d₁ * N) + 1) (k * (d₂ * N) + 1)
  let S := degLtFinset k M
  have h1 := evalMvRaw_approx b hx₁ f N S (fun e he =>
    mem_degLtFinset.mpr (lt_of_lt_of_le (mem_degLtFinset.mp he) (le_max_left _ _)))
  have h2 := evalMvRaw_approx b hx₂ f N S (fun e he =>
    mem_degLtFinset.mpr (lt_of_lt_of_le (mem_degLtFinset.mp he) (le_max_right _ _)))
  have h := memTIdealPow_sub h1 h2
  rwa [sub_sub_sub_cancel_right] at h

private lemma evalMv_ps_subst {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) {k d : ℕ} {x : Fin k → B} (hx : IsTPowBounded d x)
    {s : MvPowerSeries (Fin k) R.{u}} (hs : MvPowerSeries.constantCoeff s = 0)
    (g : PowerSeries R.{u}) :
    evalMv b hx (PowerSeries.subst s g) =
      evalPs b (isTPowBounded_evalMv b hx (fun _ : Fin 1 => hs)) g := by
  rw [← subst_psToMv hs, evalMv_subst b hx (fun _ : Fin 1 => hs)]
  rfl

private lemma aeval_fPoly_eq_zero_iff_evalPs_dbl (ν : ℕ) {ι : Type*} {B : Type u} [Fintype ι]
    [CommRing B] [Algebra R.{u} B] (b : Module.Basis ι R.{u} B) {d : ℕ} {x : B}
    (hx : IsTPowBounded d (fun _ : Fin 1 => x)) :
    Polynomial.aeval x (fPoly.{u} ν) = 0 ↔ evalPs b hx (dbl.{u} ν) = 0 := by
  rw [dbl_eq_fPoly_mul_uSer, map_mul, evalPs_coe]
  exact ((uSer_isUnit.{u} ν).map (evalPs b hx)).mul_left_eq_zero.symm

/-! ### Section 5. Finite free local `R`-Hopf algebras `A_ν = AdjoinRoot (fPoly ν)` -/

private abbrev A (ν : ℕ) : Type u := AdjoinRoot (fPoly.{u} ν)

private noncomputable def genA (ν : ℕ) : A.{u} ν := AdjoinRoot.root (fPoly.{u} ν)

private lemma aeval_genA (ν : ℕ) : Polynomial.aeval (genA.{u} ν) (fPoly.{u} ν) = 0 :=
  by simp [genA]

private noncomputable def basisA (ν : ℕ) : Module.Basis (Fin (2 ^ (ν * 2))) R.{u} (A.{u} ν) :=
  (AdjoinRoot.powerBasis' (fPoly_monic.{u} ν)).basis.reindex
    (finCongr (fPoly_natDegree.{u} ν))

private lemma genA_bdd (ν : ℕ) :
    IsTPowBounded (fPoly.{u} ν).natDegree (fun _ : Fin 1 => genA.{u} ν) :=
  ⟨fPoly_natDegree_pos ν, fun _ => pow_deg_eq_tR_smul_of_aeval_zero ν (aeval_genA ν)⟩

private lemma evalPs_genA_dbl (ν : ℕ) :
    evalPs (basisA.{u} ν) (genA_bdd ν) (dbl.{u} ν) = 0 :=
  (aeval_fPoly_eq_zero_iff_evalPs_dbl ν (basisA.{u} ν) (genA_bdd ν)).mp (aeval_genA ν)

private noncomputable def basisAA (ν : ℕ) :
    Module.Basis (Fin (2 ^ (ν * 2)) × Fin (2 ^ (ν * 2))) R.{u} (A.{u} ν ⊗[R.{u}] A.{u} ν) :=
  Module.Basis.tensorProduct (R := R.{u}) (S := R.{u}) (basisA.{u} ν) (basisA.{u} ν)

private noncomputable def basisAAA (ν : ℕ) :
    Module.Basis (Fin (2 ^ (ν * 2)) × (Fin (2 ^ (ν * 2)) × Fin (2 ^ (ν * 2)))) R.{u}
      (A.{u} ν ⊗[R.{u}] (A.{u} ν ⊗[R.{u}] A.{u} ν)) :=
  Module.Basis.tensorProduct (R := R.{u}) (S := R.{u}) (basisA.{u} ν) (basisAA.{u} ν)

private noncomputable def inL (ν : ℕ) : A.{u} ν →ₐ[R.{u}] A.{u} ν ⊗[R.{u}] A.{u} ν :=
  Algebra.TensorProduct.includeLeft

private noncomputable def inR (ν : ℕ) : A.{u} ν →ₐ[R.{u}] A.{u} ν ⊗[R.{u}] A.{u} ν :=
  Algebra.TensorProduct.includeRight

private noncomputable def pairGen (ν : ℕ) : Fin 2 → A.{u} ν ⊗[R.{u}] A.{u} ν :=
  ![inL.{u} ν (genA.{u} ν), inR.{u} ν (genA.{u} ν)]

private lemma pairGen_bdd (ν : ℕ) : IsTPowBounded (fPoly.{u} ν).natDegree (pairGen.{u} ν) := by
  refine ⟨fPoly_natDegree_pos ν, fun i => ?_⟩
  obtain ⟨y, hy⟩ := (genA_bdd.{u} ν).2 0
  fin_cases i
  · refine ⟨inL.{u} ν y, ?_⟩
    change (inL.{u} ν (genA.{u} ν)) ^ (fPoly.{u} ν).natDegree = tR.{u} • inL.{u} ν y
    rw [← map_pow, hy, map_smul]
  · refine ⟨inR.{u} ν y, ?_⟩
    change (inR.{u} ν (genA.{u} ν)) ^ (fPoly.{u} ν).natDegree = tR.{u} • inR.{u} ν y
    rw [← map_pow, hy, map_smul]

private noncomputable def comulElt (ν : ℕ) : A.{u} ν ⊗[R.{u}] A.{u} ν :=
  evalMv (basisAA.{u} ν) (pairGen_bdd ν) FSeries.{u}

private noncomputable def antipodeElt (ν : ℕ) : A.{u} ν :=
  evalMv (basisA.{u} ν) (genA_bdd ν) invSeries.{u}

private noncomputable def dblElt (ν μ : ℕ) : A.{u} ν :=
  evalPs (basisA.{u} ν) (genA_bdd ν) (dbl.{u} μ)

private lemma FSeries_const : MvPowerSeries.constantCoeff FSeries.{u} = 0 :=
  fAdd_const (by simp) (by simp)

private lemma invSeries_const : MvPowerSeries.constantCoeff invSeries.{u} = 0 :=
  fNeg_const (by simp)

private lemma aeval_comulElt (ν : ℕ) :
    Polynomial.aeval (comulElt.{u} ν) (fPoly.{u} ν) = 0 := by
  have hbdd := isTPowBounded_evalMv (basisAA.{u} ν) (pairGen_bdd ν) (fun _ : Fin 1 => FSeries_const)
  unfold comulElt
  rw [aeval_fPoly_eq_zero_iff_evalPs_dbl ν (basisAA.{u} ν) hbdd,
    ← evalMv_ps_subst (basisAA.{u} ν) (pairGen_bdd ν) FSeries_const,
    FSeries, dbl_fAdd ν (by simp) (by simp)]
  let s0 : Fin 2 → MvPowerSeries (Fin 2) R.{u} :=
    ![PowerSeries.subst (MvPowerSeries.X 0) (dbl.{u} ν),
      PowerSeries.subst (MvPowerSeries.X 1) (dbl.{u} ν)]
  have hs0 : ∀ i, MvPowerSeries.constantCoeff (s0 i) = 0 := by
    intro i; fin_cases i <;> exact ps_subst_const_zero (by simp) (dbl_const ν)
  have hf0 : fAdd.{u} (PowerSeries.subst (MvPowerSeries.X 0) (dbl.{u} ν))
      (PowerSeries.subst (MvPowerSeries.X 1) (dbl.{u} ν)) = MvPowerSeries.subst s0 FSeries.{u} := by
    have : s0 = ![s0 0, s0 1] := by ext j; fin_cases j <;> rfl
    rw [this, subst_FSeries (hs0 0) (hs0 1)]; rfl
  rw [hf0, evalMv_subst (basisAA.{u} ν) (pairGen_bdd ν) hs0]
  have h0 : evalMv (basisAA.{u} ν) (pairGen_bdd ν) (s0 0) = 0 := by
    change evalMv (basisAA.{u} ν) (pairGen_bdd ν)
      (PowerSeries.subst (MvPowerSeries.X 0) (dbl.{u} ν)) = 0
    rw [evalMv_ps_subst (basisAA.{u} ν) (pairGen_bdd ν) (by simp)]
    have hcomp := evalPs_irrel (basisA.{u} ν) (basisAA.{u} ν) (inL.{u} ν) (genA_bdd ν)
      (isTPowBounded_evalMv (basisAA.{u} ν) (pairGen_bdd ν)
        (fun _ : Fin 1 => MvPowerSeries.constantCoeff_X 0))
      (by rw [evalMv_X]; rfl) (dbl.{u} ν)
    rw [← hcomp, evalPs_genA_dbl, map_zero]
  have h1 : evalMv (basisAA.{u} ν) (pairGen_bdd ν) (s0 1) = 0 := by
    change evalMv (basisAA.{u} ν) (pairGen_bdd ν)
      (PowerSeries.subst (MvPowerSeries.X 1) (dbl.{u} ν)) = 0
    rw [evalMv_ps_subst (basisAA.{u} ν) (pairGen_bdd ν) (by simp)]
    have hcomp := evalPs_irrel (basisA.{u} ν) (basisAA.{u} ν) (inR.{u} ν) (genA_bdd ν)
      (isTPowBounded_evalMv (basisAA.{u} ν) (pairGen_bdd ν)
        (fun _ : Fin 1 => MvPowerSeries.constantCoeff_X 1))
      (by rw [evalMv_X]; rfl) (dbl.{u} ν)
    rw [← hcomp, evalPs_genA_dbl, map_zero]
  have hzz : (fun i : Fin 2 => evalMv (basisAA.{u} ν) (pairGen_bdd ν) (s0 i)) = fun _ => 0 := by
    ext i; fin_cases i; exact h0; exact h1
  have hz_bdd : IsTPowBounded 1 (fun _ : Fin 2 => (0 : A.{u} ν ⊗[R.{u}] A.{u} ν)) :=
    ⟨Nat.one_pos, fun _ => ⟨0, by simp⟩⟩
  rw [evalMv_irrel (basisAA.{u} ν) _ hz_bdd hzz]
  refine eq_of_forall_memTIdealPow (basisAA.{u} ν) fun N => ?_
  let S := degLtFinset 2 (2 * (1 * N) + 1)
  have hsum : ∑ e ∈ S, MvPowerSeries.coeff e FSeries.{u} •
      mvMon (fun _ : Fin 2 => (0 : A.{u} ν ⊗[R.{u}] A.{u} ν)) e = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : e = 0
    · rw [he, MvPowerSeries.coeff_zero_eq_constantCoeff, FSeries_const, zero_smul]
    · have hex : ∃ i : Fin 2, e i ≠ 0 := by
        by_contra hall; apply he; ext i; exact not_ne_iff.mp fun h => hall ⟨i, h⟩
      rcases hex with ⟨i, hi⟩
      rw [mvMon, Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), smul_zero]
  simpa [evalMv, hsum] using evalMvRaw_approx (basisAA.{u} ν) hz_bdd FSeries.{u} N S
    Finset.Subset.rfl

private lemma aeval_antipodeElt (ν : ℕ) :
    Polynomial.aeval (antipodeElt.{u} ν) (fPoly.{u} ν) = 0 := by
  have hbdd := isTPowBounded_evalMv (basisA.{u} ν) (genA_bdd ν) (fun _ : Fin 1 => invSeries_const)
  unfold antipodeElt
  rw [aeval_fPoly_eq_zero_iff_evalPs_dbl ν (basisA.{u} ν) hbdd,
    ← evalMv_ps_subst (basisA.{u} ν) (genA_bdd ν) invSeries_const,
    invSeries, dbl_fNeg ν (by simp)]
  let s0 : Fin 1 → MvPowerSeries (Fin 1) R.{u} :=
    fun _ => PowerSeries.subst (MvPowerSeries.X 0) (dbl.{u} ν)
  have hs0 : ∀ i, MvPowerSeries.constantCoeff (s0 i) = 0 :=
    fun _ => ps_subst_const_zero (by simp) (dbl_const ν)
  have hrew : fNeg.{u} (s0 0) = MvPowerSeries.subst s0 invSeries.{u} := by
    rw [invSeries, subst_fNeg hs0 (by simp),
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hs0)]
  change evalMv (basisA.{u} ν) (genA_bdd ν) (fNeg.{u} (s0 0)) = 0
  rw [hrew, evalMv_subst (basisA.{u} ν) (genA_bdd ν) hs0]
  have h0 : evalMv (basisA.{u} ν) (genA_bdd ν) (s0 0) = 0 := by
    dsimp only [s0]
    rw [← psToMv_apply]
    exact evalPs_genA_dbl ν
  have hzz : (fun i : Fin 1 => evalMv (basisA.{u} ν) (genA_bdd ν) (s0 i)) = fun _ => 0 := by
    ext i; fin_cases i; exact h0
  have hz_bdd : IsTPowBounded 1 (fun _ : Fin 1 => (0 : A.{u} ν)) :=
    ⟨Nat.one_pos, fun _ => ⟨0, by rw [pow_one, smul_zero]⟩⟩
  rw [evalMv_irrel (basisA.{u} ν) _ hz_bdd hzz]
  have hinv_ps : invSeries.{u} = psToMv.{u} (fNeg.{u} (PowerSeries.X : PowerSeries R.{u})) := by
    rw [psToMv_apply]
    change _ = MvPowerSeries.subst (fun _ : Unit => MvPowerSeries.X (0 : Fin 1))
      (fNeg.{u} PowerSeries.X)
    have h1 := subst_fNeg
      (fun _ : Unit => MvPowerSeries.constantCoeff_X (R := R.{u}) (0 : Fin 1))
      (PowerSeries.constantCoeff_X (R := R.{u}))
    have h2 : MvPowerSeries.subst (fun _ : Unit => MvPowerSeries.X (0 : Fin 1))
        (PowerSeries.X : PowerSeries R.{u}) = MvPowerSeries.X (0 : Fin 1) :=
      PowerSeries.subst_X (PowerSeries.HasSubst.X (S := R.{u}) (0 : Fin 1))
    rw [h1, h2]
    rfl
  rw [hinv_ps]
  exact @evalPs_zero _ (A.{u} ν) _ _ _ (basisA.{u} ν)
    (fNeg.{u} (PowerSeries.X : PowerSeries R.{u})) (fNeg_const PowerSeries.constantCoeff_X)

private lemma aeval_dblElt (ν μ : ℕ) :
    Polynomial.aeval (dblElt.{u} ν μ) (fPoly.{u} ν) = 0 := by
  have hc : MvPowerSeries.constantCoeff (psToMv.{u} (dbl.{u} μ)) = 0 :=
    psToMv_const_zero (dbl_const μ)
  have hbdd := isTPowBounded_evalMv (basisA.{u} ν) (genA_bdd ν) (fun _ : Fin 1 => hc)
  change Polynomial.aeval (evalMv (basisA.{u} ν) (genA_bdd ν) (psToMv.{u} (dbl.{u} μ)))
    (fPoly.{u} ν) = 0
  rw [aeval_fPoly_eq_zero_iff_evalPs_dbl ν (basisA.{u} ν) hbdd]
  rw [← evalMv_ps_subst (basisA.{u} ν) (genA_bdd ν) hc]
  have hps : PowerSeries.subst (psToMv.{u} (dbl.{u} μ)) (dbl.{u} ν) =
      psToMv.{u} (PowerSeries.subst (dbl.{u} μ) (dbl.{u} ν)) := by
    rw [psToMv_apply, psToMv_apply, ← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const μ)) (PowerSeries.HasSubst.X 0)]
  have hps' : psToMv.{u} (PowerSeries.subst (dbl.{u} ν) (dbl.{u} μ)) =
      PowerSeries.subst (psToMv.{u} (dbl.{u} ν)) (dbl.{u} μ) := by
    rw [psToMv_apply, psToMv_apply, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const ν)) (PowerSeries.HasSubst.X 0)]
  rw [hps, dbl_comm_subst, hps', evalMv_ps_subst (basisA.{u} ν) (genA_bdd ν)
    (psToMv_const_zero (dbl_const ν))]
  have h0 : evalMv (basisA.{u} ν) (genA_bdd ν) (psToMv.{u} (dbl.{u} ν)) = 0 := evalPs_genA_dbl ν
  rw [← evalPs_irrel (basisA.{u} ν) (basisA.{u} ν) (AlgHom.id R.{u} _)
    (⟨Nat.one_pos, fun _ => ⟨0, by simp⟩⟩ : IsTPowBounded 1 (fun _ : Fin 1 => (0 : A.{u} ν)))
    _ (by simp [h0]) (dbl.{u} μ), AlgHom.id_apply, evalPs_zero _ (dbl_const μ)]

private lemma aeval_genA_succ (ν : ℕ) :
    Polynomial.aeval (genA.{u} ν) (fPoly.{u} (ν + 1)) = 0 := by
  rw [aeval_fPoly_eq_zero_iff_evalPs_dbl (ν + 1) (basisA.{u} ν) (genA_bdd ν), dbl]
  have hps : psToMv.{u} (PowerSeries.subst (dbl.{u} ν) dbl1.{u}) =
      PowerSeries.subst (psToMv.{u} (dbl.{u} ν)) dbl1.{u} := by
    rw [psToMv_apply, psToMv_apply, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const ν)) (PowerSeries.HasSubst.X 0)]
  change evalMv (basisA.{u} ν) (genA_bdd ν) (psToMv.{u} _) = 0
  rw [hps, evalMv_ps_subst (basisA.{u} ν) (genA_bdd ν) (psToMv_const_zero (dbl_const ν))]
  have h0 : evalMv (basisA.{u} ν) (genA_bdd ν) (psToMv.{u} (dbl.{u} ν)) = 0 := evalPs_genA_dbl ν
  rw [← evalPs_irrel (basisA.{u} ν) (basisA.{u} ν) (AlgHom.id R.{u} _)
    (⟨Nat.one_pos, fun _ => ⟨0, by simp⟩⟩ : IsTPowBounded 1 (fun _ : Fin 1 => (0 : A.{u} ν)))
    _ (by simp [h0]) dbl1.{u}, AlgHom.id_apply, evalPs_zero _ dbl1_const]

/-- Lift an element `c : C` with `aeval c (fPoly ν) = 0` to `A ν →ₐ[R] C`. -/
private noncomputable def mkHom (ν : ℕ) {C : Type u} [CommRing C] [Algebra R.{u} C]
    (c : C) (hc : Polynomial.aeval c (fPoly.{u} ν) = 0) : A.{u} ν →ₐ[R.{u}] C :=
  AdjoinRoot.liftAlgHom (fPoly.{u} ν) (Algebra.ofId R.{u} C) c hc

private lemma mkHom_gen (ν : ℕ) {C : Type u} [CommRing C] [Algebra R.{u} C]
    (c : C) (hc : Polynomial.aeval c (fPoly.{u} ν) = 0) :
    mkHom ν c hc (genA.{u} ν) = c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma hom_ext_gen {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    {φ ψ : A.{u} ν →ₐ[R.{u}] C} (h : φ (genA.{u} ν) = ψ (genA.{u} ν)) : φ = ψ :=
  AdjoinRoot.algHom_ext h

private lemma aeval_hom_gen (ν : ℕ) {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ : A.{u} ν →ₐ[R.{u}] C) : Polynomial.aeval (φ (genA.{u} ν)) (fPoly.{u} ν) = 0 := by
  rw [Polynomial.aeval_algHom_apply, aeval_genA, map_zero]

private noncomputable def comulHom (ν : ℕ) : A.{u} ν →ₐ[R.{u}] A.{u} ν ⊗[R.{u}] A.{u} ν :=
  mkHom ν (comulElt.{u} ν) (aeval_comulElt ν)

private noncomputable def counitHom (ν : ℕ) : A.{u} ν →ₐ[R.{u}] R.{u} :=
  mkHom ν 0 (fPoly_aeval_zero ν)

private noncomputable def antipodeHom (ν : ℕ) : A.{u} ν →ₐ[R.{u}] A.{u} ν :=
  mkHom ν (antipodeElt.{u} ν) (aeval_antipodeElt ν)

private noncomputable def quotHom (ν : ℕ) : A.{u} (ν + 1) →ₐ[R.{u}] A.{u} ν :=
  mkHom (ν + 1) (genA.{u} ν) (aeval_genA_succ ν)

private noncomputable def dblEndHom (ν μ : ℕ) : A.{u} ν →ₐ[R.{u}] A.{u} ν :=
  mkHom ν (dblElt.{u} ν μ) (aeval_dblElt ν μ)

private lemma quotHom_surjective (ν : ℕ) : Function.Surjective (quotHom.{u} ν) := by
  intro a
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  refine ⟨Polynomial.aeval (genA.{u} (ν + 1)) p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply, quotHom, mkHom_gen]
  change Polynomial.aeval (AdjoinRoot.root (fPoly.{u} ν)) p = AdjoinRoot.mk (fPoly.{u} ν) p
  simp

private noncomputable def tlift {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ ψ : A.{u} ν →ₐ[R.{u}] C) : A.{u} ν ⊗[R.{u}] A.{u} ν →ₐ[R.{u}] C :=
  Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _)

private noncomputable def hopfAdd {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ ψ : A.{u} ν →ₐ[R.{u}] C) : A.{u} ν →ₐ[R.{u}] C :=
  (tlift φ ψ).comp (comulHom.{u} ν)

private noncomputable def hopfZero (ν : ℕ) (C : Type u) [CommRing C] [Algebra R.{u} C] :
    A.{u} ν →ₐ[R.{u}] C :=
  (Algebra.ofId R.{u} C).comp (counitHom.{u} ν)

private noncomputable def hopfNeg {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ : A.{u} ν →ₐ[R.{u}] C) : A.{u} ν →ₐ[R.{u}] C :=
  φ.comp (antipodeHom.{u} ν)

private lemma tlift_evalMv_FSeries {ν : ℕ} {ι : Type*} {B : Type u} [Fintype ι] [CommRing B]
    [Algebra R.{u} B]
    (b : Module.Basis ι R.{u} B) (φ ψ : A.{u} ν →ₐ[R.{u}] B) {d : ℕ}
    (hbdd : IsTPowBounded d ![φ (genA.{u} ν), ψ (genA.{u} ν)]) :
    hopfAdd φ ψ (genA.{u} ν) = evalMv b hbdd FSeries.{u} := by
  simp only [hopfAdd, AlgHom.comp_apply, comulHom, mkHom_gen, comulElt]
  rw [evalMv_algHom_comp (basisAA.{u} ν) b (tlift φ ψ) (pairGen_bdd ν)]
  refine evalMv_irrel b _ hbdd ?_ FSeries.{u}
  ext i; fin_cases i <;> simp [pairGen, inL, inR, tlift]

private lemma hopfAdd_assoc {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ₁ φ₂ φ₃ : A.{u} ν →ₐ[R.{u}] C) :
    hopfAdd (hopfAdd φ₁ φ₂) φ₃ = hopfAdd φ₁ (hopfAdd φ₂ φ₃) := by
  let B3 := A.{u} ν ⊗[R.{u}] (A.{u} ν ⊗[R.{u}] A.{u} ν)
  let i₁ : A.{u} ν →ₐ[R.{u}] B3 := Algebra.TensorProduct.includeLeft
  let i₂ : A.{u} ν →ₐ[R.{u}] B3 :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
  let i₃ : A.{u} ν →ₐ[R.{u}] B3 :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
  let Φ : B3 →ₐ[R.{u}] C :=
    Algebra.TensorProduct.lift φ₁ (tlift φ₂ φ₃) (fun _ _ => Commute.all _ _)
  have hnat : ∀ (α β : A.{u} ν →ₐ[R.{u}] B3),
      Φ.comp (hopfAdd α β) = hopfAdd (Φ.comp α) (Φ.comp β) := by
    intro α β; apply hom_ext_gen
    have : Φ.comp (tlift α β) = tlift (Φ.comp α) (Φ.comp β) :=
      Algebra.TensorProduct.ext (hom_ext_gen (by simp [tlift])) (hom_ext_gen (by simp [tlift]))
    exact AlgHom.congr_fun this (comulHom.{u} ν (genA.{u} ν))
  have h1 : Φ.comp i₁ = φ₁ := hom_ext_gen (by
    change Φ (genA.{u} ν ⊗ₜ[R.{u}] 1) = φ₁ (genA.{u} ν)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one])
  have h2 : Φ.comp i₂ = φ₂ := hom_ext_gen (by
    change Φ (1 ⊗ₜ[R.{u}] (genA.{u} ν ⊗ₜ[R.{u}] 1)) = φ₂ (genA.{u} ν)
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, tlift,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one])
  have h3 : Φ.comp i₃ = φ₃ := hom_ext_gen (by
    change Φ (1 ⊗ₜ[R.{u}] (1 ⊗ₜ[R.{u}] genA.{u} ν)) = φ₃ (genA.{u} ν)
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, tlift,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul])
  suffices huniv : hopfAdd (hopfAdd i₁ i₂) i₃ = hopfAdd i₁ (hopfAdd i₂ i₃) by
    have hc := congr_arg (Φ.comp ·) huniv
    simpa only [hnat, h1, h2, h3] using hc
  apply hom_ext_gen
  let x3 : Fin 3 → B3 := ![i₁ (genA.{u} ν), i₂ (genA.{u} ν), i₃ (genA.{u} ν)]
  have hx3 : IsTPowBounded (fPoly.{u} ν).natDegree x3 := by
    refine ⟨fPoly_natDegree_pos ν, fun j => ?_⟩
    obtain ⟨y, hy⟩ := (genA_bdd.{u} ν).2 0
    fin_cases j
    · exact ⟨i₁ y, by change i₁ (genA.{u} ν) ^ _ = _; rw [← map_pow, hy, map_smul]⟩
    · exact ⟨i₂ y, by change i₂ (genA.{u} ν) ^ _ = _; rw [← map_pow, hy, map_smul]⟩
    · exact ⟨i₃ y, by change i₃ (genA.{u} ν) ^ _ = _; rw [← map_pow, hy, map_smul]⟩
  have h0 : MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 3) (R := R.{u})) = 0 := by simp
  have h1c : MvPowerSeries.constantCoeff (MvPowerSeries.X (1 : Fin 3) (R := R.{u})) = 0 := by simp
  have h2c : MvPowerSeries.constantCoeff (MvPowerSeries.X (2 : Fin 3) (R := R.{u})) = 0 := by simp
  let s12 : Fin 2 → MvPowerSeries (Fin 3) R.{u} := ![MvPowerSeries.X 0, MvPowerSeries.X 1]
  have hs12 : ∀ j, MvPowerSeries.constantCoeff (s12 j) = 0 := by
    intro j; fin_cases j <;> simp [s12]
  have hi12 : hopfAdd i₁ i₂ (genA.{u} ν) =
      evalMv (basisAAA.{u} ν) hx3 (fAdd.{u} (MvPowerSeries.X 0) (MvPowerSeries.X 1)) := by
    rw [← subst_FSeries h0 h1c, evalMv_subst (basisAAA.{u} ν) hx3 hs12]
    have hbdd12 : IsTPowBounded (fPoly.{u} ν).natDegree ![i₁ (genA.{u} ν), i₂ (genA.{u} ν)] := by
      refine ⟨fPoly_natDegree_pos ν, fun j => ?_⟩
      fin_cases j
      · exact hx3.2 0
      · exact hx3.2 1
    rw [tlift_evalMv_FSeries (basisAAA.{u} ν) i₁ i₂ hbdd12]
    refine evalMv_irrel (basisAAA.{u} ν) hbdd12 _ ?_ FSeries.{u}
    ext j; fin_cases j <;> simp [s12, evalMv_X, x3]
  let sL : Fin 2 → MvPowerSeries (Fin 3) R.{u} :=
    ![fAdd.{u} (MvPowerSeries.X 0) (MvPowerSeries.X 1), MvPowerSeries.X 2]
  have hsL : ∀ j, MvPowerSeries.constantCoeff (sL j) = 0 := by
    intro j; fin_cases j; exact fAdd_const h0 h1c; exact h2c
  have hLHS : hopfAdd (hopfAdd i₁ i₂) i₃ (genA.{u} ν) =
      evalMv (basisAAA.{u} ν) hx3
        (fAdd.{u} (fAdd.{u} (MvPowerSeries.X 0) (MvPowerSeries.X 1)) (MvPowerSeries.X 2)) := by
    have hsLf : fAdd.{u} (fAdd.{u} (MvPowerSeries.X 0) (MvPowerSeries.X 1))
        (MvPowerSeries.X 2) = MvPowerSeries.subst sL FSeries.{u} := by
      have : sL = ![sL 0, sL 1] := by ext j; fin_cases j <;> rfl
      rw [this, subst_FSeries (hsL 0) (hsL 1)]; rfl
    rw [hsLf, evalMv_subst (basisAAA.{u} ν) hx3 hsL]
    have hbddL : IsTPowBounded (3 * (fPoly.{u} ν).natDegree + 1)
        ![hopfAdd i₁ i₂ (genA.{u} ν), i₃ (genA.{u} ν)] := by
      convert isTPowBounded_evalMv (basisAAA.{u} ν) hx3 hsL using 1
      ext j; fin_cases j
      · exact hi12
      · change i₃ (genA.{u} ν) = evalMv (basisAAA.{u} ν) hx3 (MvPowerSeries.X 2)
        rw [evalMv_X]; rfl
    rw [tlift_evalMv_FSeries (basisAAA.{u} ν) (hopfAdd i₁ i₂) i₃ hbddL]
    refine evalMv_irrel (basisAAA.{u} ν) _ _ ?_ FSeries.{u}
    ext j; fin_cases j
    · exact hi12
    · change i₃ (genA.{u} ν) = evalMv (basisAAA.{u} ν) hx3 (MvPowerSeries.X 2)
      rw [evalMv_X]; rfl
  let s23 : Fin 2 → MvPowerSeries (Fin 3) R.{u} := ![MvPowerSeries.X 1, MvPowerSeries.X 2]
  have hs23 : ∀ j, MvPowerSeries.constantCoeff (s23 j) = 0 := by
    intro j; fin_cases j <;> simp [s23]
  have hi23 : hopfAdd i₂ i₃ (genA.{u} ν) =
      evalMv (basisAAA.{u} ν) hx3 (fAdd.{u} (MvPowerSeries.X 1) (MvPowerSeries.X 2)) := by
    rw [← subst_FSeries h1c h2c, evalMv_subst (basisAAA.{u} ν) hx3 hs23]
    have hbdd23 : IsTPowBounded (3 * (fPoly.{u} ν).natDegree + 1)
        ![i₂ (genA.{u} ν), i₃ (genA.{u} ν)] := by
      convert isTPowBounded_evalMv (basisAAA.{u} ν) hx3 hs23 using 1
      ext j; fin_cases j <;> simp [s23, evalMv_X, x3]
    rw [tlift_evalMv_FSeries (basisAAA.{u} ν) i₂ i₃ hbdd23]
    refine evalMv_irrel (basisAAA.{u} ν) _ _ ?_ FSeries.{u}
    ext j; fin_cases j <;> simp [s23, evalMv_X, x3]
  let sR : Fin 2 → MvPowerSeries (Fin 3) R.{u} :=
    ![MvPowerSeries.X 0, fAdd.{u} (MvPowerSeries.X 1) (MvPowerSeries.X 2)]
  have hsR : ∀ j, MvPowerSeries.constantCoeff (sR j) = 0 := by
    intro j; fin_cases j; exact h0; exact fAdd_const h1c h2c
  have hRHS : hopfAdd i₁ (hopfAdd i₂ i₃) (genA.{u} ν) =
      evalMv (basisAAA.{u} ν) hx3
        (fAdd.{u} (MvPowerSeries.X 0) (fAdd.{u} (MvPowerSeries.X 1) (MvPowerSeries.X 2))) := by
    have hsRf : fAdd.{u} (MvPowerSeries.X 0)
        (fAdd.{u} (MvPowerSeries.X 1) (MvPowerSeries.X 2)) =
        MvPowerSeries.subst sR FSeries.{u} := by
      have : sR = ![sR 0, sR 1] := by ext j; fin_cases j <;> rfl
      rw [this, subst_FSeries (hsR 0) (hsR 1)]; rfl
    rw [hsRf, evalMv_subst (basisAAA.{u} ν) hx3 hsR]
    have hbddR : IsTPowBounded (3 * (fPoly.{u} ν).natDegree + 1)
        ![i₁ (genA.{u} ν), hopfAdd i₂ i₃ (genA.{u} ν)] := by
      convert isTPowBounded_evalMv (basisAAA.{u} ν) hx3 hsR using 1
      ext j; fin_cases j
      · change i₁ (genA.{u} ν) = evalMv (basisAAA.{u} ν) hx3 (MvPowerSeries.X 0)
        rw [evalMv_X]; rfl
      · exact hi23
    rw [tlift_evalMv_FSeries (basisAAA.{u} ν) i₁ (hopfAdd i₂ i₃) hbddR]
    refine evalMv_irrel (basisAAA.{u} ν) _ _ ?_ FSeries.{u}
    ext j; fin_cases j
    · change i₁ (genA.{u} ν) = evalMv (basisAAA.{u} ν) hx3 (MvPowerSeries.X 0)
      rw [evalMv_X]; rfl
    · exact hi23
  rw [hLHS, hRHS, FSeries_assoc]

private lemma hopfAdd_nat {ν : ℕ} {C C' : Type u} [CommRing C] [Algebra R.{u} C]
    [CommRing C'] [Algebra R.{u} C'] (α : C →ₐ[R.{u}] C') (φ ψ : A.{u} ν →ₐ[R.{u}] C) :
    α.comp (hopfAdd φ ψ) = hopfAdd (α.comp φ) (α.comp ψ) := by
  have : α.comp (tlift φ ψ) = tlift (α.comp φ) (α.comp ψ) :=
    Algebra.TensorProduct.ext (hom_ext_gen (by simp [tlift])) (hom_ext_gen (by simp [tlift]))
  exact AlgHom.ext fun a => AlgHom.congr_fun this (comulHom.{u} ν a)

private lemma hopfAdd_comm {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ ψ : A.{u} ν →ₐ[R.{u}] C) : hopfAdd φ ψ = hopfAdd ψ φ := by
  let i₁ : A.{u} ν →ₐ[R.{u}] A.{u} ν ⊗[R.{u}] A.{u} ν := inL.{u} ν
  let i₂ : A.{u} ν →ₐ[R.{u}] A.{u} ν ⊗[R.{u}] A.{u} ν := inR.{u} ν
  suffices h : hopfAdd i₁ i₂ = hopfAdd i₂ i₁ by
    have hc := congr_arg ((tlift φ ψ).comp ·) h
    have h1 : (tlift φ ψ).comp i₁ = φ := hom_ext_gen (by simp [tlift, i₁, inL])
    have h2 : (tlift φ ψ).comp i₂ = ψ := hom_ext_gen (by simp [tlift, i₂, inR])
    simpa only [hopfAdd_nat, h1, h2] using hc
  apply hom_ext_gen
  let sw : Fin 2 → MvPowerSeries (Fin 2) R.{u} := ![MvPowerSeries.X 1, MvPowerSeries.X 0]
  have hsw : ∀ j, MvPowerSeries.constantCoeff (sw j) = 0 := by intro j; fin_cases j <;> simp [sw]
  have hpg1 : IsTPowBounded (fPoly.{u} ν).natDegree ![i₁ (genA.{u} ν), i₂ (genA.{u} ν)] :=
    pairGen_bdd ν
  rw [tlift_evalMv_FSeries (basisAA.{u} ν) i₁ i₂ hpg1]
  have hcomm : FSeries.{u} = MvPowerSeries.subst sw FSeries.{u} := by
    rw [subst_FSeries (by simp) (by simp), FSeries, FSeries_comm]
  rw [hcomm, evalMv_subst (basisAA.{u} ν) hpg1 hsw]
  have hbdd2 : IsTPowBounded (fPoly.{u} ν).natDegree ![i₂ (genA.{u} ν), i₁ (genA.{u} ν)] := by
    refine ⟨fPoly_natDegree_pos ν, fun j => ?_⟩
    fin_cases j
    · exact (pairGen_bdd.{u} ν).2 1
    · exact (pairGen_bdd.{u} ν).2 0
  rw [tlift_evalMv_FSeries (basisAA.{u} ν) i₂ i₁ hbdd2]
  refine evalMv_irrel (basisAA.{u} ν) _ _ ?_ FSeries.{u}
  ext j; fin_cases j <;> simp [sw, evalMv_X, i₁, i₂, inL, inR]

private lemma hopfAdd_zero {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ : A.{u} ν →ₐ[R.{u}] C) : hopfAdd φ (hopfZero ν C) = φ := by
  suffices h : hopfAdd (AlgHom.id R.{u} (A.{u} ν)) (hopfZero ν (A.{u} ν)) = AlgHom.id R.{u} _ by
    have hc := congr_arg (φ.comp ·) h
    have hz : φ.comp (hopfZero ν (A.{u} ν)) = hopfZero ν C := by
      apply hom_ext_gen; simp [hopfZero, counitHom, mkHom_gen]
    simpa only [hopfAdd_nat, hz, AlgHom.comp_id] using hc
  apply hom_ext_gen
  let s : Fin 2 → MvPowerSeries (Fin 1) R.{u} := ![MvPowerSeries.X 0, 0]
  have hs : ∀ j, MvPowerSeries.constantCoeff (s j) = 0 := by intro j; fin_cases j <;> simp [s]
  have hbdd : IsTPowBounded (fPoly.{u} ν).natDegree ![genA.{u} ν, (0 : A.{u} ν)] := by
    refine ⟨fPoly_natDegree_pos ν, fun j => ?_⟩
    fin_cases j
    · exact (genA_bdd.{u} ν).2 0
    · refine ⟨0, ?_⟩
      change (0 : A.{u} ν) ^ (fPoly.{u} ν).natDegree = tR.{u} • 0
      rw [zero_pow (fPoly_natDegree_pos ν).ne', smul_zero]
  have hz0 : hopfZero ν (A.{u} ν) (genA.{u} ν) = 0 := by simp [hopfZero, counitHom, mkHom_gen]
  have hbdd' : IsTPowBounded (fPoly.{u} ν).natDegree
      ![AlgHom.id R.{u} _ (genA.{u} ν), hopfZero ν (A.{u} ν) (genA.{u} ν)] := by
    simpa only [AlgHom.id_apply, hz0] using hbdd
  rw [tlift_evalMv_FSeries (basisA.{u} ν) _ _ hbdd']
  have heq : evalMv (basisA.{u} ν) (genA_bdd ν) (MvPowerSeries.subst s FSeries.{u}) =
      evalMv (basisA.{u} ν) hbdd' FSeries.{u} := by
    rw [evalMv_subst (basisA.{u} ν) (genA_bdd ν) hs]
    refine evalMv_irrel (basisA.{u} ν) _ _ ?_ FSeries.{u}
    ext j; fin_cases j <;> simp [s, evalMv_X, hz0]
  have hsf : MvPowerSeries.subst s FSeries.{u} = MvPowerSeries.X 0 := by
    have : s = ![s 0, s 1] := by ext j; fin_cases j <;> rfl
    rw [this, subst_FSeries (hs 0) (hs 1)]
    exact fAdd_zero (MvPowerSeries.constantCoeff_X 0)
  rw [← heq, hsf, evalMv_X]
  rfl

private lemma hopfZero_add {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ : A.{u} ν →ₐ[R.{u}] C) : hopfAdd (hopfZero ν C) φ = φ := by
  rw [hopfAdd_comm, hopfAdd_zero]

private lemma hopfNeg_add {ν : ℕ} {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ : A.{u} ν →ₐ[R.{u}] C) : hopfAdd (hopfNeg φ) φ = hopfZero ν C := by
  rw [hopfAdd_comm]
  suffices h : hopfAdd (AlgHom.id R.{u} (A.{u} ν)) (antipodeHom.{u} ν) = hopfZero ν (A.{u} ν) by
    have hc := congr_arg (φ.comp ·) h
    have hz : φ.comp (hopfZero ν (A.{u} ν)) = hopfZero ν C := by
      apply hom_ext_gen; simp [hopfZero, counitHom, mkHom_gen]
    simpa only [hopfAdd_nat, hz, AlgHom.comp_id, hopfNeg] using hc
  apply hom_ext_gen
  let s : Fin 2 → MvPowerSeries (Fin 1) R.{u} := ![MvPowerSeries.X 0, invSeries.{u}]
  have hs : ∀ j, MvPowerSeries.constantCoeff (s j) = 0 := by
    intro j; fin_cases j; simp [s]; exact invSeries_const
  have hbdd := isTPowBounded_evalMv (basisA.{u} ν) (genA_bdd ν) hs
  have heq_vec : (fun j => evalMv (basisA.{u} ν) (genA_bdd ν) (s j)) =
      ![AlgHom.id R.{u} _ (genA.{u} ν), antipodeHom.{u} ν (genA.{u} ν)] := by
    ext j; fin_cases j
    · simp [s, evalMv_X]
    · simp [s, antipodeHom, mkHom_gen, antipodeElt]
  have hbdd' : IsTPowBounded _
      ![AlgHom.id R.{u} _ (genA.{u} ν), antipodeHom.{u} ν (genA.{u} ν)] := heq_vec ▸ hbdd
  rw [tlift_evalMv_FSeries (basisA.{u} ν) _ _ hbdd']
  have heq : evalMv (basisA.{u} ν) (genA_bdd ν) (MvPowerSeries.subst s FSeries.{u}) =
      evalMv (basisA.{u} ν) hbdd' FSeries.{u} := by
    rw [evalMv_subst (basisA.{u} ν) (genA_bdd ν) hs]
    exact evalMv_irrel (basisA.{u} ν) _ _ heq_vec FSeries.{u}
  have hsf : MvPowerSeries.subst s FSeries.{u} = 0 := by
    have : s = ![s 0, s 1] := by ext j; fin_cases j <;> rfl
    rw [this, subst_FSeries (hs 0) (hs 1)]
    exact fAdd_fNeg (MvPowerSeries.constantCoeff_X 0)
  rw [← heq, hsf, map_zero]
  simp [hopfZero, counitHom, mkHom_gen]

private lemma quotHom_hopfAdd (ν : ℕ) {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ ψ : A.{u} ν →ₐ[R.{u}] C) :
    (hopfAdd φ ψ).comp (quotHom.{u} ν) =
      hopfAdd (φ.comp (quotHom.{u} ν)) (ψ.comp (quotHom.{u} ν)) := by
  let i₁ : A.{u} ν →ₐ[R.{u}] A.{u} ν ⊗[R.{u}] A.{u} ν := inL.{u} ν
  let i₂ : A.{u} ν →ₐ[R.{u}] A.{u} ν ⊗[R.{u}] A.{u} ν := inR.{u} ν
  suffices h : (hopfAdd i₁ i₂).comp (quotHom.{u} ν) =
      hopfAdd (i₁.comp (quotHom.{u} ν)) (i₂.comp (quotHom.{u} ν)) by
    have hc := congr_arg ((tlift φ ψ).comp ·) h
    have h1 : (tlift φ ψ).comp i₁ = φ := hom_ext_gen (by simp [tlift, i₁, inL])
    have h2 : (tlift φ ψ).comp i₂ = ψ := hom_ext_gen (by simp [tlift, i₂, inR])
    change (tlift φ ψ).comp ((hopfAdd i₁ i₂).comp (quotHom.{u} ν)) = _ at hc
    rw [← AlgHom.comp_assoc, hopfAdd_nat, hopfAdd_nat, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
      h1, h2] at hc
    exact hc
  apply hom_ext_gen
  have hL : (hopfAdd i₁ i₂).comp (quotHom.{u} ν) (genA.{u} (ν + 1)) =
      evalMv (basisAA.{u} ν) (pairGen_bdd ν) FSeries.{u} := by
    have hpg : IsTPowBounded (fPoly.{u} ν).natDegree ![i₁ (genA.{u} ν), i₂ (genA.{u} ν)] :=
      pairGen_bdd ν
    have hqg : quotHom.{u} ν (genA.{u} (ν + 1)) = genA.{u} ν := mkHom_gen _ _ _
    rw [AlgHom.comp_apply, hqg]
    exact tlift_evalMv_FSeries (basisAA.{u} ν) i₁ i₂ hpg
  have hqgen : quotHom.{u} ν (genA.{u} (ν + 1)) = genA.{u} ν := mkHom_gen _ _ _
  have hvecR : ![(i₁.comp (quotHom.{u} ν)) (genA.{u} (ν + 1)),
      (i₂.comp (quotHom.{u} ν)) (genA.{u} (ν + 1))] = pairGen.{u} ν := by
    ext j; fin_cases j
    · change i₁ (quotHom.{u} ν (genA.{u} (ν + 1))) = i₁ (genA.{u} ν); rw [hqgen]
    · change i₂ (quotHom.{u} ν (genA.{u} (ν + 1))) = i₂ (genA.{u} ν); rw [hqgen]
  have hbddR : IsTPowBounded (fPoly.{u} ν).natDegree
      ![(i₁.comp (quotHom.{u} ν)) (genA.{u} (ν + 1)),
        (i₂.comp (quotHom.{u} ν)) (genA.{u} (ν + 1))] := hvecR.symm ▸ pairGen_bdd.{u} ν
  rw [hL, tlift_evalMv_FSeries (basisAA.{u} ν) _ _ hbddR]
  refine evalMv_irrel (basisAA.{u} ν) _ _ ?_ FSeries.{u}
  ext j; fin_cases j
  · change i₁ (genA.{u} ν) = i₁ (quotHom.{u} ν (genA.{u} (ν + 1))); rw [hqgen]
  · change i₂ (genA.{u} ν) = i₂ (quotHom.{u} ν (genA.{u} (ν + 1))); rw [hqgen]

private lemma dblEndHom_succ (ν μ : ℕ) :
    hopfAdd (dblEndHom.{u} ν μ) (dblEndHom.{u} ν μ) = dblEndHom.{u} ν (μ + 1) := by
  apply hom_ext_gen
  let s : Fin 2 → MvPowerSeries (Fin 1) R.{u} := ![psToMv.{u} (dbl.{u} μ), psToMv.{u} (dbl.{u} μ)]
  have hs : ∀ j, MvPowerSeries.constantCoeff (s j) = 0 := by
    intro j; fin_cases j <;> exact psToMv_const_zero (dbl_const μ)
  have hbdd := isTPowBounded_evalMv (basisA.{u} ν) (genA_bdd ν) hs
  have hvec : (fun j => evalMv (basisA.{u} ν) (genA_bdd ν) (s j)) =
      ![dblEndHom.{u} ν μ (genA.{u} ν), dblEndHom.{u} ν μ (genA.{u} ν)] := by
    ext j; fin_cases j <;> simp [s, dblEndHom, mkHom_gen, dblElt, evalPs]
  have hbdd' : IsTPowBounded _
      ![dblEndHom.{u} ν μ (genA.{u} ν), dblEndHom.{u} ν μ (genA.{u} ν)] := hvec ▸ hbdd
  rw [tlift_evalMv_FSeries (basisA.{u} ν) _ _ hbdd']
  have hrhs_gen : dblEndHom.{u} ν (μ + 1) (genA.{u} ν) =
      evalPs (basisA.{u} ν) (genA_bdd ν) (PowerSeries.subst (dbl.{u} μ) dbl1.{u}) :=
    mkHom_gen _ _ _
  rw [hrhs_gen]
  have heq : evalMv (basisA.{u} ν) (genA_bdd ν) (MvPowerSeries.subst s FSeries.{u}) =
      evalMv (basisA.{u} ν) hbdd' FSeries.{u} := by
    rw [evalMv_subst (basisA.{u} ν) (genA_bdd ν) hs]
    exact evalMv_irrel (basisA.{u} ν) _ _ hvec FSeries.{u}
  have hs_eq : s = ![s 0, s 1] := by ext j; fin_cases j <;> rfl
  rw [← heq, hs_eq, subst_FSeries (hs 0) (hs 1)]
  change evalMv (basisA.{u} ν) (genA_bdd ν)
      (fAdd.{u} (psToMv.{u} (dbl.{u} μ)) (psToMv.{u} (dbl.{u} μ))) =
    evalMv (basisA.{u} ν) (genA_bdd ν) (psToMv.{u} (PowerSeries.subst (dbl.{u} μ) dbl1.{u}))
  congr 1
  rw [← ps_subst_dbl1 (psToMv_const_zero (dbl_const μ))]
  rw [psToMv_apply, psToMv_apply, PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero (dbl_const μ)) (PowerSeries.HasSubst.X 0)]

private noncomputable abbrev hopfAddCommGroup (ν : ℕ) (C : Type u) [CommRing C]
    [Algebra R.{u} C] : AddCommGroup (A.{u} ν →ₐ[R.{u}] C) :=
  letI : Zero (A.{u} ν →ₐ[R.{u}] C) := ⟨hopfZero ν C⟩
  letI : Add (A.{u} ν →ₐ[R.{u}] C) := ⟨hopfAdd⟩
  letI : Neg (A.{u} ν →ₐ[R.{u}] C) := ⟨hopfNeg⟩
  { add := hopfAdd
    add_assoc := hopfAdd_assoc
    zero := hopfZero ν C
    zero_add := hopfZero_add
    add_zero := hopfAdd_zero
    neg := hopfNeg
    neg_add_cancel := hopfNeg_add
    add_comm := hopfAdd_comm
    nsmul := @nsmulRec _ ⟨hopfZero ν C⟩ ⟨hopfAdd⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := @zsmulRec _ ⟨hopfZero ν C⟩ ⟨hopfAdd⟩ ⟨hopfNeg⟩ (@nsmulRec _ ⟨hopfZero ν C⟩ ⟨hopfAdd⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

private lemma hopf_pow2_nsmul (ν μ : ℕ) {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ : A.{u} ν →ₐ[R.{u}] C) :
    letI := hopfAddCommGroup ν C
    (2 ^ μ) • φ = φ.comp (dblEndHom.{u} ν μ) := by
  let _ := hopfAddCommGroup ν C
  induction μ with
  | zero =>
    rw [pow_zero, one_nsmul]
    apply hom_ext_gen
    simp [dblEndHom, mkHom_gen, dblElt, dbl, evalPs_X]
  | succ μ ih =>
    rw [Nat.pow_succ, mul_two, add_nsmul, ih]
    change hopfAdd (φ.comp (dblEndHom.{u} ν μ)) (φ.comp (dblEndHom.{u} ν μ)) = _
    rw [← hopfAdd_nat, dblEndHom_succ]

private lemma hopf_exact_kernel (ν : ℕ) {C : Type u} [CommRing C] [Algebra R.{u} C]
    (φ : A.{u} (ν + 1) →ₐ[R.{u}] C) :
    letI := hopfAddCommGroup (ν + 1) C
    (2 ^ ν) • φ = 0 ↔ ∃ ψ : A.{u} ν →ₐ[R.{u}] C, ψ.comp (quotHom.{u} ν) = φ := by
  let _ := hopfAddCommGroup (ν + 1) C
  rw [hopf_pow2_nsmul]
  have hzero : φ.comp (dblEndHom.{u} (ν + 1) ν) = hopfZero (ν + 1) C ↔
      φ (dblElt.{u} (ν + 1) ν) = 0 := by
    constructor
    · intro h
      have hc := AlgHom.congr_fun h (genA.{u} (ν + 1))
      simpa [dblEndHom, hopfZero, counitHom, mkHom_gen] using hc
    · intro h
      apply hom_ext_gen
      simpa [dblEndHom, hopfZero, counitHom, mkHom_gen] using h
  change φ.comp (dblEndHom.{u} (ν + 1) ν) = hopfZero (ν + 1) C ↔ _
  rw [hzero]
  have hfac : dblElt.{u} (ν + 1) ν =
      Polynomial.aeval (genA.{u} (ν + 1)) (fPoly.{u} ν) *
        evalPs (basisA.{u} (ν + 1)) (genA_bdd (ν + 1)) (uSer.{u} ν) := by
    rw [dblElt, dbl_eq_fPoly_mul_uSer, map_mul, evalPs_coe]
  have hu : IsUnit (φ (evalPs (basisA.{u} (ν + 1)) (genA_bdd (ν + 1)) (uSer.{u} ν))) :=
    ((uSer_isUnit.{u} ν).map (evalPs _ _)).map φ.toMonoidHom
  rw [hfac, map_mul, hu.mul_left_eq_zero, ← Polynomial.aeval_algHom_apply]
  constructor
  · intro haev
    refine ⟨mkHom ν (φ (genA.{u} (ν + 1))) haev, ?_⟩
    apply hom_ext_gen
    simp [quotHom, mkHom_gen]
  · rintro ⟨ψ, rfl⟩
    rw [AlgHom.comp_apply, quotHom, mkHom_gen, aeval_hom_gen]

/-! ### Section 6. Connectedness of every `Spec (A_ν)` (each `A_ν` is a local ring) -/

/-- The unique residue homomorphism `A_ν →+* F2` sending `t ↦ 0` and `genA ν ↦ 0`. -/
private noncomputable def resA (ν : ℕ) : A.{u} ν →+* IsLocalRing.ResidueField R.{u} :=
  AdjoinRoot.lift (IsLocalRing.residue R.{u}) 0
    (by rw [Polynomial.eval₂_at_zero, fPoly_coeff_zero, map_zero])

private lemma resA_eq_zero_iff_nonunit (ν : ℕ) (a : A.{u} ν) :
    ¬ IsUnit a ↔ resA.{u} ν a = 0 := by
  constructor
  · intro hnu
    by_contra hne
    let d := (fPoly.{u} ν).natDegree
    let pb := AdjoinRoot.powerBasis' (fPoly_monic.{u} ν)
    have hrep := pb.basis.sum_repr a
    have hbasis : ∀ i : Fin pb.dim, pb.basis i = genA.{u} ν ^ (i : ℕ) := pb.basis_eq_pow
    have hdim_pos : 0 < pb.dim := fPoly_natDegree_pos ν
    let i0 : Fin pb.dim := ⟨0, hdim_pos⟩
    have hres_a : resA.{u} ν a = IsLocalRing.residue R.{u} (pb.basis.repr a i0) := by
      conv_lhs => rw [← hrep]
      rw [map_sum, Finset.sum_eq_single i0]
      · simp [hbasis i0, i0, Algebra.smul_def, resA, AdjoinRoot.algebraMap_eq]
      · intro i _ hi
        have hipos : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [hbasis i, Algebra.smul_def, resA, genA, zero_pow hipos]
      · intro h; exact False.elim (h (Finset.mem_univ i0))
    rw [hres_a, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not] at hne
    rcases hne with ⟨r0, hr0⟩
    let z : A.{u} ν := (↑r0⁻¹ : R.{u}) • a - 1
    have hz_eq : z = ∑ i ∈ (Finset.univ : Finset (Fin pb.dim)).erase i0,
        (↑r0⁻¹ * pb.basis.repr a i) • genA.{u} ν ^ (i : ℕ) := by
      have ha' : (↑r0⁻¹ : R.{u}) • a = 1 +
          ∑ i ∈ (Finset.univ : Finset (Fin pb.dim)).erase i0,
            (↑r0⁻¹ * pb.basis.repr a i) • genA.{u} ν ^ (i : ℕ) := by
        conv_lhs => rw [← hrep]
        rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have ht0 : (↑r0⁻¹ : R.{u}) • (pb.basis.repr a i0 • pb.basis i0) = 1 := by
          rw [smul_smul, ← hr0, Units.inv_mul, one_smul, hbasis i0, pow_zero]
        have hts : ∑ i ∈ (Finset.univ : Finset (Fin pb.dim)).erase i0,
            (↑r0⁻¹ : R.{u}) • (pb.basis.repr a i • pb.basis i) =
            ∑ i ∈ (Finset.univ : Finset (Fin pb.dim)).erase i0,
              (↑r0⁻¹ * pb.basis.repr a i) • genA.{u} ν ^ (i : ℕ) :=
          Finset.sum_congr rfl fun i _ => by rw [smul_smul, hbasis i]
        rw [ht0, hts]
      dsimp only [z]; rw [ha', add_sub_cancel_left]
    have hz_eq_gen : ∃ q : A.{u} ν, z = genA.{u} ν * q := by
      refine ⟨∑ i ∈ (Finset.univ : Finset (Fin pb.dim)).erase i0,
        (↑r0⁻¹ * pb.basis.repr a i) • genA.{u} ν ^ ((i : ℕ) - 1), ?_⟩
      rw [hz_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hipos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h =>
        (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hipos]
    rcases hz_eq_gen with ⟨q, hzq⟩
    have hz_bdd : IsTPowBounded d (fun _ : Fin 1 => z) := by
      refine ⟨fPoly_natDegree_pos ν, fun _ => ?_⟩
      obtain ⟨y, hy⟩ := (genA_bdd.{u} ν).2 0
      exact ⟨y * q ^ d, by rw [hzq, mul_pow, hy, smul_mul_assoc]⟩
    have hu1 : IsUnit (1 + z) := by
      have hps : IsUnit (1 + PowerSeries.X : PowerSeries R.{u}) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]; simp
      have hm := hps.map (evalPs (basisA.{u} ν) hz_bdd)
      rwa [map_add, map_one, evalPs_X] at hm
    have hua : IsUnit a := by
      have : a = (r0 : R.{u}) • (1 + z) := by
        rw [show (1 : A.{u} ν) + z = (↑r0⁻¹ : R.{u}) • a from add_sub_cancel _ _,
          smul_smul, r0.mul_inv, one_smul]
      rw [this, Algebra.smul_def]
      exact (r0.isUnit.map (algebraMap R.{u} (A.{u} ν))).mul hu1
    exact hnu hua
  · intro h0 hu
    exact not_isUnit_zero (h0 ▸ hu.map (resA.{u} ν))

private instance instIsLocalRingA (ν : ℕ) : IsLocalRing (A.{u} ν) := by
  have _ : Nontrivial (A.{u} ν) := (resA.{u} ν).domain_nontrivial
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, resA_eq_zero_iff_nonunit] at ha hb ⊢
  rw [map_add, ha, hb, add_zero]

private lemma connectedSpace_spec_of_local (B : Type u) [CommRing B] [IsLocalRing B] :
    ConnectedSpace (Spec (CommRingCat.of B)) := by
  change ConnectedSpace (PrimeSpectrum B)
  let m : PrimeSpectrum B := IsLocalRing.closedPoint B
  have hmem : ∀ (U : Set (PrimeSpectrum B)), IsOpen U → m ∈ U →
      U = Set.univ := by
    intro U hU hm
    refine Set.eq_univ_of_forall fun P => ?_
    by_contra hP
    rw [PrimeSpectrum.isOpen_iff] at hU
    rcases hU with ⟨I, hI⟩
    have hPm : I ⊆ (P.asIdeal : Set B) := by
      rw [← PrimeSpectrum.mem_zeroLocus, ← hI]; exact hP
    have hmm : m ∈ Uᶜ := by
      rw [hI, PrimeSpectrum.mem_zeroLocus]
      exact Set.Subset.trans hPm (IsLocalRing.le_maximalIdeal P.isPrime.ne_top)
    exact hmm hm
  refine { toPreconnectedSpace := ⟨fun U V hU hV huv hU' hV' => ?_⟩, toNonempty := ⟨m⟩ }
  rcases huv (Set.mem_univ m) with hmU | hmV
  · rw [hmem U hU hmU, Set.univ_inter]; exact hV'
  · rw [hmem V hV hmV, Set.inter_univ]; exact hU'

private lemma connectedSpace_specA (ν : ℕ) : ConnectedSpace (Spec (CommRingCat.of (A.{u} ν))) :=
  connectedSpace_spec_of_local (A.{u} ν)

/-! ### Section 7. Assembling the `2`-divisible group `G` over `S = Spec R` and disproving `main` -/

private noncomputable abbrev baseS : Scheme.{u} := Spec (CommRingCat.of R.{u})

private instance : ConnectedSpace baseS.{u} := connectedSpace_spec_of_local R.{u}

private lemma two_locally_nilpotent_baseS : IsPrimeLocallyNilpotent 2 baseS.{u} := by
  refine ⟨Nat.prime_two, fun s => ⟨⊤, 1, trivial, ?_⟩⟩
  rw [pow_one]
  have h0 : ((2 : ℕ) : CommRingCat.of R.{u}) = 0 := char2_two R.{u}
  have hmap := map_natCast (Scheme.ΓSpecIso (CommRingCat.of R.{u})).inv.hom 2
  rw [h0, map_zero] at hmap
  exact hmap.symm

private noncomputable abbrev carrierG (ν : ℕ) : Scheme.{u} := Spec (CommRingCat.of (A.{u} ν))

private noncomputable abbrev strG (ν : ℕ) : carrierG.{u} ν ⟶ baseS.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)))

private noncomputable abbrev inclHomG (ν : ℕ) : carrierG.{u} ν ⟶ carrierG.{u} (ν + 1) :=
  Spec.map (CommRingCat.ofHom (quotHom.{u} ν).toRingHom)

/-- Canonical functorial equivalence `(T ⟶ Spec B) ≃ (B ⟶ Γ(T, ⊤))`. -/
private noncomputable def toSpecEquiv (T : Scheme.{u}) (B : CommRingCat.{u}) :
    (T ⟶ Spec B) ≃ (B ⟶ Γ(T, ⊤)) :=
  (ΓSpec.adjunction.homEquiv T (Opposite.op B)).symm.trans Quiver.Hom.opEquiv.symm

private lemma toSpecEquiv_symm_apply (T : Scheme.{u}) (B : CommRingCat.{u}) (φ : B ⟶ Γ(T, ⊤)) :
    (toSpecEquiv T B).symm φ = T.toSpecΓ ≫ Spec.map φ := by
  rfl

private lemma toSpecEquiv_postcomp (T : Scheme.{u}) {B B' : CommRingCat.{u}}
    (f : T ⟶ Spec B) (ψ : B' ⟶ B) :
    toSpecEquiv T B' (f ≫ Spec.map ψ) = ψ ≫ toSpecEquiv T B f := by
  apply (toSpecEquiv T B').symm.injective
  rw [Equiv.symm_apply_apply, toSpecEquiv_symm_apply, Spec.map_comp, ← Category.assoc,
    ← toSpecEquiv_symm_apply, Equiv.symm_apply_apply]

private lemma toSpecEquiv_precomp {T' T : Scheme.{u}} (h : T' ⟶ T) (B : CommRingCat.{u})
    (f : T ⟶ Spec B) :
    toSpecEquiv T' B (h ≫ f) = toSpecEquiv T B f ≫ h.appTop := by
  apply (toSpecEquiv T' B).symm.injective
  rw [Equiv.symm_apply_apply, toSpecEquiv_symm_apply, Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality h, Category.assoc, ← toSpecEquiv_symm_apply,
    Equiv.symm_apply_apply]

/-- Equivalence `SchemePoints (strG ν) g ≃ (A ν →ₐ[R] Γ(T, ⊤))` (with `R`-algebra structure
induced by `g`). -/
private noncomputable def pointsEquiv (ν : ℕ) {T : Scheme.{u}} (g : T ⟶ baseS.{u}) :
    letI : Algebra R.{u} ↑Γ(T, ⊤) := (toSpecEquiv T (CommRingCat.of R.{u}) g).hom.toAlgebra
    SchemePoints (strG.{u} ν) g ≃ (A.{u} ν →ₐ[R.{u}] ↑Γ(T, ⊤)) :=
  letI : Algebra R.{u} ↑Γ(T, ⊤) := (toSpecEquiv T (CommRingCat.of R.{u}) g).hom.toAlgebra
  { toFun := fun x =>
      { toRingHom := (toSpecEquiv T (CommRingCat.of (A.{u} ν)) x.1).hom
        commutes' := fun r => by
          have hc := toSpecEquiv_postcomp T x.1 (CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)))
          have hc' : toSpecEquiv T (CommRingCat.of R.{u}) g =
              CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)) ≫
                toSpecEquiv T (CommRingCat.of (A.{u} ν)) x.1 := by
            exact (congr_arg (toSpecEquiv T (CommRingCat.of R.{u})) x.2.symm).trans hc
          exact (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hc') r).symm }

    invFun := fun φ =>
      ⟨(toSpecEquiv T (CommRingCat.of (A.{u} ν))).symm (CommRingCat.ofHom φ.toRingHom), by
        apply (toSpecEquiv T (CommRingCat.of R.{u})).injective
        have hc := toSpecEquiv_postcomp T
          ((toSpecEquiv T (CommRingCat.of (A.{u} ν))).symm (CommRingCat.ofHom φ.toRingHom))
          (CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)))
        rw [Equiv.apply_symm_apply] at hc
        refine hc.trans ?_
        ext r
        exact φ.commutes r⟩
    left_inv := fun x => Subtype.ext (by
      change (toSpecEquiv T (CommRingCat.of (A.{u} ν))).symm
        (toSpecEquiv T (CommRingCat.of (A.{u} ν)) x.1) = x.1
      exact Equiv.symm_apply_apply _ _)
    right_inv := fun φ => AlgHom.ext fun a => by
      change ((toSpecEquiv T (CommRingCat.of (A.{u} ν)))
        ((toSpecEquiv T (CommRingCat.of (A.{u} ν))).symm
          (CommRingCat.ofHom φ.toRingHom))).hom a = φ a
      rw [Equiv.apply_symm_apply]
      rfl }

private noncomputable def levelG (ν : ℕ) : CommGroupScheme.{u} baseS.{u} where
  carrier := carrierG.{u} ν
  str := strG.{u} ν
  grp := fun {T} g =>
    letI : Algebra R.{u} ↑Γ(T, ⊤) := (toSpecEquiv T (CommRingCat.of R.{u}) g).hom.toAlgebra
    letI : AddCommGroup (A.{u} ν →ₐ[R.{u}] ↑Γ(T, ⊤)) := hopfAddCommGroup ν ↑Γ(T, ⊤)
    (pointsEquiv ν g).addCommGroup
  precomp_add := by
    intro T' T h g x y
    let algT : Algebra R.{u} ↑Γ(T, ⊤) := (toSpecEquiv T (CommRingCat.of R.{u}) g).hom.toAlgebra
    let algT' : Algebra R.{u} ↑Γ(T', ⊤) :=
      (toSpecEquiv T' (CommRingCat.of R.{u}) (h ≫ g)).hom.toAlgebra
    let α : @AlgHom R.{u} ↑Γ(T, ⊤) ↑Γ(T', ⊤) _ _ _ algT algT' :=
      { toRingHom := h.appTop.hom
        commutes' := fun r => by
          have hc := toSpecEquiv_precomp h (CommRingCat.of R.{u}) g
          exact (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hc) r).symm }
    have hpre : ∀ z : SchemePoints (strG.{u} ν) g,
        pointsEquiv ν (h ≫ g) (SchemePoints.precomp h z) = α.comp (pointsEquiv ν g z) := by
      intro z; refine AlgHom.ext fun a => ?_
      have hc := toSpecEquiv_precomp h (CommRingCat.of (A.{u} ν)) z.1
      exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hc) a
    apply (pointsEquiv ν (h ≫ g)).injective
    have hxy : pointsEquiv ν g
        ((pointsEquiv ν g).symm (hopfAdd (pointsEquiv ν g x) (pointsEquiv ν g y))) =
        hopfAdd (pointsEquiv ν g x) (pointsEquiv ν g y) := Equiv.apply_symm_apply _ _
    have hrhs : pointsEquiv ν (h ≫ g)
        ((pointsEquiv ν (h ≫ g)).symm
          (hopfAdd (pointsEquiv ν (h ≫ g) (SchemePoints.precomp h x))
            (pointsEquiv ν (h ≫ g) (SchemePoints.precomp h y)))) =
        hopfAdd (pointsEquiv ν (h ≫ g) (SchemePoints.precomp h x))
          (pointsEquiv ν (h ≫ g) (SchemePoints.precomp h y)) := Equiv.apply_symm_apply _ _
    rw [hpre]
    exact (congr_arg α.comp hxy).trans
      ((hopfAdd_nat α _ _).trans (by rw [← hpre x, ← hpre y]; exact hrhs.symm))

private lemma finiteLocallyFree_levelG (ν : ℕ) :
    IsFiniteLocallyFreeOfRank (2 ^ (ν * 2)) (levelG.{u} ν).str := by
  intro s
  have haffS : IsAffineOpen (⊤ : baseS.{u}.Opens) := by
    unfold baseS; exact isAffineOpen_top (Spec (CommRingCat.of R.{u}))
  have haffG : IsAffineOpen (((levelG.{u} ν).str) ⁻¹ᵁ (⊤ : baseS.{u}.Opens)) := by
    change IsAffineOpen (⊤ : (Spec (CommRingCat.of (A.{u} ν))).Opens)
    exact isAffineOpen_top (Spec (CommRingCat.of (A.{u} ν)))
  refine ⟨⊤, trivial, haffS, haffG, ?_⟩
  let f := (levelG.{u} ν).str
  let _ : Algebra ↑Γ(baseS.{u}, ⊤) ↑Γ((levelG.{u} ν).carrier, f ⁻¹ᵁ ⊤) := (f.app ⊤).hom.toAlgebra
  let iR := Scheme.ΓSpecIso (CommRingCat.of R.{u})
  let iA := Scheme.ΓSpecIso (CommRingCat.of (A.{u} ν))
  let eR : R.{u} ≃+* ↑Γ(baseS.{u}, ⊤) := iR.symm.commRingCatIsoToRingEquiv
  let eA : A.{u} ν ≃+* ↑Γ((levelG.{u} ν).carrier, f ⁻¹ᵁ ⊤) := iA.symm.commRingCatIsoToRingEquiv
  have hcomp : ∀ (r : R.{u}) (a : A.{u} ν), eA (r • a) = eR r • eA a := by
    intro r a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)))
    have h1 : iR.inv ≫ f.app ⊤ ≫ iA.hom = CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)) := by
      change iR.inv ≫ ((Spec.map (CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)))).appTop ≫
        iA.hom) = _
      rw [hnat, ← Category.assoc, iR.inv_hom_id, Category.id_comp]
    have hinv : CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)) ≫ iA.inv = iR.inv ≫ f.app ⊤ := by
      let g0 : Γ(Spec (CommRingCat.of R.{u}), ⊤) ⟶ Γ(Spec (CommRingCat.of (A.{u} ν)), ⊤) :=
        (Spec.map (CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)))).appTop
      change CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)) ≫ iA.inv = iR.inv ≫ g0
      have h1' : iR.inv ≫ g0 ≫ iA.hom = CommRingCat.ofHom (algebraMap R.{u} (A.{u} ν)) := h1
      rw [← h1', Category.assoc, Category.assoc, iA.hom_inv_id, Category.comp_id]
    exact congr_arg (fun k : CommRingCat.of R.{u} ⟶ Γ((levelG.{u} ν).carrier, f ⁻¹ᵁ ⊤) => k.hom r)
      hinv
  let b := basisA.{u} ν
  refine ⟨Module.Basis.mk (v := fun i => eA (b i)) ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : eA (∑ i, eR.symm (g i) • b i) = 0 := by
      rw [map_sum]
      convert hg using 2 with i
      rw [hcomp, eR.apply_symm_apply]
    have h0 : ∑ i, eR.symm (g i) • b i = 0 := eA.injective (hsum.trans (map_zero eA).symm)
    intro i
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i
    exact eR.symm.injective (hi.trans (map_zero eR.symm).symm)
  · rintro y -
    have h1 := congr_arg eA (b.sum_repr (eA.symm y))
    rw [map_sum, eA.apply_symm_apply] at h1
    rw [← h1]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hcomp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma inclG_w (ν : ℕ) : inclHomG.{u} ν ≫ (levelG.{u} (ν + 1)).str = (levelG.{u} ν).str := by
  dsimp only [inclHomG, levelG, strG]
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact (quotHom.{u} ν).commutes r

private lemma pointsEquiv_postcomp_incl (ν : ℕ) {T : Scheme.{u}} (g : T ⟶ baseS.{u})
    (x : SchemePoints (strG.{u} ν) g) :
    letI : Algebra R.{u} ↑Γ(T, ⊤) := (toSpecEquiv T (CommRingCat.of R.{u}) g).hom.toAlgebra
    pointsEquiv (ν + 1) g (SchemePoints.postcomp (inclHomG.{u} ν) (inclG_w ν) x) =
      (pointsEquiv ν g x).comp (quotHom.{u} ν) := by
  let _ : Algebra R.{u} ↑Γ(T, ⊤) := (toSpecEquiv T (CommRingCat.of R.{u}) g).hom.toAlgebra
  refine AlgHom.ext fun a => ?_
  have hc := toSpecEquiv_postcomp T x.1 (CommRingCat.ofHom (quotHom.{u} ν).toRingHom)
  exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hc) a

private noncomputable def deuringPDiv : PDivisibleGroup.{u} 2 2 baseS.{u} where
  level := levelG.{u}
  finiteLocallyFree := finiteLocallyFree_levelG.{u}
  incl := fun ν =>
    { hom := inclHomG.{u} ν
      w := inclG_w.{u} ν
      postcomp_add := fun {T} g x y => by
        let _ : Algebra R.{u} ↑Γ(T, ⊤) := (toSpecEquiv T (CommRingCat.of R.{u}) g).hom.toAlgebra
        apply (pointsEquiv (ν + 1) g).injective
        have hxy : pointsEquiv ν g
            ((pointsEquiv ν g).symm (hopfAdd (pointsEquiv ν g x) (pointsEquiv ν g y))) =
            hopfAdd (pointsEquiv ν g x) (pointsEquiv ν g y) := Equiv.apply_symm_apply _ _
        have hrhs : pointsEquiv (ν + 1) g
            ((pointsEquiv (ν + 1) g).symm
              (hopfAdd
                (pointsEquiv (ν + 1) g (SchemePoints.postcomp (inclHomG.{u} ν) (inclG_w ν) x))
                (pointsEquiv (ν + 1) g (SchemePoints.postcomp (inclHomG.{u} ν) (inclG_w ν) y)))) =
            hopfAdd
              (pointsEquiv (ν + 1) g (SchemePoints.postcomp (inclHomG.{u} ν) (inclG_w ν) x))
              (pointsEquiv (ν + 1) g (SchemePoints.postcomp (inclHomG.{u} ν) (inclG_w ν) y)) :=
          Equiv.apply_symm_apply _ _
        refine (pointsEquiv_postcomp_incl ν g _).trans ?_
        refine (congr_arg (·.comp (quotHom.{u} ν)) hxy).trans ?_
        rw [quotHom_hopfAdd, ← pointsEquiv_postcomp_incl ν g x,
          ← pointsEquiv_postcomp_incl ν g y]
        exact hrhs.symm }
  isClosedImmersion_incl := fun ν =>
    IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (quotHom.{u} ν).toRingHom) (quotHom_surjective.{u} ν)
  exact_kernel := by
    intro ν T g y
    let _ : AddCommGroup (SchemePoints (levelG.{u} (ν + 1)).str g) := (levelG.{u} (ν + 1)).grp g
    let _ : Algebra R.{u} ↑Γ(T, ⊤) := (toSpecEquiv T (CommRingCat.of R.{u}) g).hom.toAlgebra
    let _ : AddCommGroup (A.{u} (ν + 1) →ₐ[R.{u}] ↑Γ(T, ⊤)) :=
      hopfAddCommGroup (ν + 1) ↑Γ(T, ⊤)
    have hsmul : ∀ n : ℕ, pointsEquiv (ν + 1) g (n • y) = n • pointsEquiv (ν + 1) g y := by
      intro n
      induction n with
      | zero => exact Equiv.apply_symm_apply _ _
      | succ n ih =>
        rw [succ_nsmul, succ_nsmul, ← ih]
        exact Equiv.apply_symm_apply _ _
    have h0 : pointsEquiv (ν + 1) g (0 : SchemePoints (levelG.{u} (ν + 1)).str g) = 0 :=
      Equiv.apply_symm_apply _ _
    have hiff : (2 ^ ν) • y = 0 ↔ (2 ^ ν) • pointsEquiv (ν + 1) g y = 0 :=
      ⟨fun h => (hsmul (2 ^ ν)).symm.trans ((congr_arg (pointsEquiv (ν + 1) g) h).trans h0),
       fun h => (pointsEquiv (ν + 1) g).injective ((hsmul (2 ^ ν)).trans (h.trans h0.symm))⟩
    rw [hiff, hopf_exact_kernel ν (pointsEquiv (ν + 1) g y)]
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨(pointsEquiv ν g).symm ψ, (pointsEquiv (ν + 1) g).injective ?_⟩
      refine (pointsEquiv_postcomp_incl ν g ((pointsEquiv ν g).symm ψ)).trans ?_
      rw [Equiv.apply_symm_apply, hψ]
    · rintro ⟨x, rfl⟩
      exact ⟨pointsEquiv ν g x, (pointsEquiv_postcomp_incl ν g x).symm⟩

private lemma deuringPDiv_isConnected : deuringPDiv.{u}.IsConnected :=
  fun ν => connectedSpace_specA.{u} ν

/-- Non-radiciality of `G[2] → Spec R`: along `σ : R → R` (`t ↦ u²`), both `Z = 0` and `Z = u ≠ 0`
are roots of `fPoly 1` in `K = FractionRing R`, giving two distinct `Spec K`-points over `S`. -/
private lemma deuringPDiv_not_universallyInjective :
    ¬ UniversallyInjective deuringPDiv.{u}.pTorsion.str := by
  intro hrad
  have hinj : ∀ (K : Type u) [Field K],
      Function.Injective
        (fun g : Spec (CommRingCat.of K) ⟶ deuringPDiv.{u}.pTorsion.carrier =>
          g ≫ deuringPDiv.{u}.pTorsion.str) :=
    ((AlgebraicGeometry.tfae_universallyInjective deuringPDiv.{u}.pTorsion.str).out 0 1).mp hrad
  -- `σ : R →+* R` sends `tR ↦ u ^ 2`, where `u = tR ∈ R = F2⟦u⟧`.
  let u : R.{u} := PowerSeries.X
  have hu2 : PowerSeries.HasSubst (u ^ 2 : R.{u}) := PowerSeries.HasSubst.X_pow two_ne_zero
  let σ : R.{u} →+* R.{u} := (PowerSeries.substAlgHom hu2).toRingHom
  have hσt : σ tR.{u} = u ^ 2 := PowerSeries.substAlgHom_X hu2
  -- `ev : PowerSeries R →+* R` maps coefficients via `σ` and sends `Z ↦ u`.
  let bR : Module.Basis Unit R.{u} R.{u} := Module.Basis.singleton Unit R.{u}
  have hub : IsTPowBounded 1 (fun _ : Fin 1 => u) :=
    ⟨Nat.one_pos, fun _ => ⟨1, by rw [pow_one, smul_eq_mul, mul_one]⟩⟩
  let ev : PowerSeries R.{u} →+* R.{u} := (evalPs bR hub).comp (PowerSeries.map σ)
  have hev_C : ∀ r : R.{u}, ev (PowerSeries.C r) = σ r := fun r => by
    rw [RingHom.comp_apply, PowerSeries.map_C, ← Polynomial.coe_C, evalPs_coe, Polynomial.aeval_C]
    rfl
  have hev_X : ev PowerSeries.X = u := by
    rw [RingHom.comp_apply, PowerSeries.map_X, evalPs_X]
  have hev_t : ev (MvPowerSeries.C tR.{u} : PowerSeries R.{u}) = u ^ 2 := by
    rw [show (MvPowerSeries.C tR.{u} : PowerSeries R.{u}) = PowerSeries.C tR.{u} from rfl,
      hev_C, hσt]
  -- `ev wSeries = u ^ 3` by fixed-point uniqueness: `u³ + u² · u · u³ + (u³)² = u³` in char `2`!
  have hev_w : ev wSeries.{u} = u ^ 3 := by
    have hw_fix : ev wSeries.{u} = u ^ 3 + u ^ 2 * u * ev wSeries.{u} + (ev wSeries.{u}) ^ 2 := by
      have h := congr_arg ev wSeries_eq.{u}
      simpa only [map_add, map_mul, map_pow, hev_X, hev_C, hσt] using h
    have hu3_fix : u ^ 3 = u ^ 3 + u ^ 2 * u * u ^ 3 + (u ^ 3) ^ 2 := by
      rw [show u ^ 2 * u * u ^ 3 = u ^ 6 by ring, show (u ^ 3) ^ 2 = u ^ 6 by ring,
        add_assoc, char2_add_self, add_zero]
    have hwc : PowerSeries.constantCoeff (ev wSeries.{u}) = 0 := by
      obtain ⟨q, _, hwq⟩ := wAt_div_z3 (PowerSeries.constantCoeff_X (R := R.{u}))
      have hwx0 : wAt.{u} (PowerSeries.X : PowerSeries R.{u}) = wSeries.{u} :=
        congr_fun MvPowerSeries.subst_self wSeries.{u}
      rw [hwx0] at hwq
      rw [hwq, map_mul, map_pow, hev_X, map_mul, map_pow]
      have hu0 : PowerSeries.constantCoeff u = 0 := PowerSeries.constantCoeff_X
      rw [hu0, zero_pow (Nat.succ_ne_zero 2), zero_mul]
    refine eq_of_weierstrass_fix ?_ hw_fix hu3_fix
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [u, hwc]
  -- `ev (lamAt X X) = u ^ 2`, hence `ev (z3At X X) = u⁴ + u⁴ = 0`, hence `ev dbl1 = 0`!
  set x : PowerSeries R.{u} := PowerSeries.X
  have hx : MvPowerSeries.constantCoeff x = 0 := PowerSeries.constantCoeff_X
  have hev_wx : ev (wAt.{u} x) = u ^ 3 := by
    have hwx : wAt.{u} x = wSeries.{u} := congr_fun MvPowerSeries.subst_self wSeries.{u}
    rw [hwx, hev_w]
  have hev_lam : ev (lamAt.{u} x x) = u ^ 2 := by
    have hm := congr_arg ev (lamAt_mul_denom.{u} hx hx)
    rw [map_mul, map_add, map_one, map_add, map_add, map_mul, hev_t, hev_X, hev_wx,
      add_assoc (u ^ 2 * u), char2_add_self, add_zero,
      show u ^ 2 * u = u ^ 3 by ring] at hm
    have hrhs : ev (x ^ 2 + x * x + x ^ 2 + MvPowerSeries.C tR.{u} * wAt.{u} x) =
        u ^ 2 * (1 + u ^ 3) := by
      rw [← sq, char2_add_self, zero_add, map_add, map_pow, map_mul, hev_X, hev_t, hev_wx]
      ring
    rw [hrhs] at hm
    have hu13 : IsUnit (1 + u ^ 3) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [u]
    exact hu13.mul_right_cancel hm
  have hev_dbl1 : ev dbl1.{u} = 0 := by
    have hz3 : ev (z3At.{u} x x) = 0 := by
      rw [z3At, char2_add_self, zero_add, map_add, map_mul, map_pow, hev_t, hev_lam,
        ← sq, char2_add_self]
    rw [dbl1, fAdd, map_mul, hz3, zero_mul]
  -- Cancel the unit `ev (uSer 1)` to conclude `(fPoly 1).eval₂ σ u = 0`!
  have heval_u : (fPoly.{u} 1).eval₂ σ u = 0 := by
    have hf := congr_arg ev (dbl_eq_fPoly_mul_uSer.{u} 1)
    have hdbl1 : dbl.{u} 1 = dbl1.{u} := congr_fun MvPowerSeries.subst_self dbl1.{u}
    rw [hdbl1, hev_dbl1, map_mul] at hf
    have hcoe : ev (fPoly.{u} 1 : PowerSeries R.{u}) = (fPoly.{u} 1).eval₂ σ u := by
      induction (fPoly.{u} 1) using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, Polynomial.eval₂_add]
      | monomial n r =>
        rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow,
          hev_C, hev_X, Polynomial.eval₂_monomial]
    rw [hcoe] at hf
    exact ((uSer_isUnit.{u} 1).map ev).mul_left_eq_zero.mp hf.symm
  let K : Type u := FractionRing R.{u}
  let ι : R.{u} →+* K := algebraMap R.{u} K
  have hι : Function.Injective ι := IsFractionRing.injective R.{u} K
  let τ : R.{u} →+* K := ι.comp σ
  have hr0 : (fPoly.{u} 1).eval₂ τ 0 = 0 := by
    rw [Polynomial.eval₂_at_zero, fPoly_coeff_zero, map_zero]
  have hru : (fPoly.{u} 1).eval₂ τ (ι u) = 0 := by
    rw [show τ = ι.comp σ from rfl, ← Polynomial.hom_eval₂, heval_u, map_zero]
  let φ₀ : A.{u} 1 →+* K := AdjoinRoot.lift τ 0 hr0
  let φ₁ : A.{u} 1 →+* K := AdjoinRoot.lift τ (ι u) hru
  let g₀ : Spec (CommRingCat.of K) ⟶ carrierG.{u} 1 := Spec.map (CommRingCat.ofHom φ₀)
  let g₁ : Spec (CommRingCat.of K) ⟶ carrierG.{u} 1 := Spec.map (CommRingCat.ofHom φ₁)
  have hcomp : g₀ ≫ strG.{u} 1 = g₁ ≫ strG.{u} 1 := by
    dsimp [g₀, g₁, strG]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext r
    simp [φ₀, φ₁]
  have hgeq : g₀ = g₁ := hinj K hcomp
  have hφeq : CommRingCat.ofHom φ₀ = CommRingCat.ofHom φ₁ :=
    Quiver.Hom.op_inj (Scheme.Spec.map_injective hgeq)
  have hroot : φ₀ (AdjoinRoot.root (fPoly.{u} 1)) = φ₁ (AdjoinRoot.root (fPoly.{u} 1)) :=
    congr_arg (fun k : CommRingCat.of (A.{u} 1) ⟶ CommRingCat.of K =>
      k.hom (AdjoinRoot.root (fPoly.{u} 1))) hφeq
  rw [show φ₀ (AdjoinRoot.root (fPoly.{u} 1)) = 0 from AdjoinRoot.lift_root hr0,
    show φ₁ (AdjoinRoot.root (fPoly.{u} 1)) = ι u from AdjoinRoot.lift_root hru] at hroot
  have hu0 : u = 0 := hι (hroot.symm.trans (map_zero ι).symm)
  simpa [u] using congr_arg (PowerSeries.coeff 1) hu0

end OMA.Mo439079Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439079.main) := by
  intro h
  exact OMA.Mo439079Proof.deuringPDiv_not_universallyInjective
    ((h 2 2 OMA.Mo439079Proof.baseS OMA.Mo439079Proof.two_locally_nilpotent_baseS
      OMA.Mo439079Proof.deuringPDiv).mp OMA.Mo439079Proof.deuringPDiv_isConnected)
