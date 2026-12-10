import OMAStatements.S_mo_244082
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open OMA.S_mo_244082

namespace OMA.P_mo_244082

noncomputable instance fld (K : Char7Field) : Field K.E := by
  classical
  letI : Add K.E := ⟨K.add⟩
  letI : Mul K.E := ⟨K.mul⟩
  letI : Neg K.E := ⟨K.neg⟩
  letI : Zero K.E := ⟨K.zero⟩
  letI : One K.E := ⟨K.one⟩
  letI : Inv K.E := ⟨fun a => if a = K.zero then K.zero else K.inv a⟩
  exact Field.ofMinimalAxioms K.E K.add_assoc K.zero_add K.add_left_neg
    K.mul_assoc K.mul_comm K.one_mul
    (fun a ha => by
      have ha' : a ≠ K.zero := ha
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      rw [if_neg ha']
      exact K.mul_inv_cancel a ha')
    (by change (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero; simp)
    K.mul_add ⟨K.one, K.zero, K.one_ne_zero⟩

variable (K : Char7Field)

@[simp] lemma z : K.zero = (0 : K.E) := rfl
@[simp] lemma o : K.one = (1 : K.E) := rfl
@[simp] lemma ad (a b : K.E) : K.add a b = a + b := rfl
@[simp] lemma mu (a b : K.E) : K.mul a b = a * b := rfl
@[simp] lemma ne (a : K.E) : K.neg a = -a := rfl
lemma iv (a : K.E) (ha : a ≠ 0) : K.inv a = a⁻¹ := by
  classical
  have ha' : a ≠ K.zero := ha
  change K.inv a = (if a = K.zero then K.zero else K.inv a)
  rw [if_neg ha']

@[simp] lemma pn (a : K.E) (n : Nat) : powK K a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powK, ih, pow_succ]
@[simp] lemma nn (n : Nat) : ofNatK K n = (n : K.E) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNatK, ih, Nat.cast_succ]

open Polynomial

noncomputable def lp (p : List K.E) : Polynomial K.E :=
  match p with
  | [] => 0
  | a :: p => C a + X * lp p

lemma lp_coeff (p : List K.E) (n : Nat) : (lp K p).coeff n = polyCoeff K p n := by
  induction p generalizing n with
  | nil => simp [lp, polyCoeff]
  | cons a p ih =>
    cases n with
    | zero => simp [lp, polyCoeff, coeff_X_mul_zero]
    | succ n => simp [lp, polyCoeff, coeff_X_mul, ih]

lemma lp_add (p q : List K.E) : lp K (polyAdd K p q) = lp K p + lp K q := by
  induction p generalizing q with
  | nil => simp [polyAdd, lp]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, lp]
    | cons b q => simp [polyAdd, lp, ih, mul_add]; ring

lemma lp_scale (a : K.E) (p : List K.E) :
    lp K (polyScale K a p) = C a * lp K p := by
  induction p with
  | nil => simp [polyScale, lp]
  | cons b p ih => simp [polyScale, lp, ih, mul_add]; ring

lemma lp_mul (p q : List K.E) : lp K (polyMul K p q) = lp K p * lp K q := by
  induction p with
  | nil => simp [polyMul, lp]
  | cons a p ih => simp [polyMul, lp_add, lp_scale, lp, ih, add_mul]; ring

lemma lp_pow (p : List K.E) (n : Nat) : lp K (polyPow K p n) = lp K p ^ n := by
  induction n with
  | zero => simp [lp, polyPow]
  | succ n ih => simp [polyPow, lp_mul, ih, pow_succ]

lemma td_pow (p : Polynomial K.E) (hp : p ≠ 0) (n : Nat) :
    (p ^ n).natTrailingDegree = n * p.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, natTrailingDegree_mul (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

lemma polynomialClaim (r q : List K.E) (hq : ∃ i, polyCoeff K q i ≠ K.zero) :
    polyMul K (polyPow K r 7) (polyPow K (x7SubXPoly K) 3) ≠ polyPow K q 7 := by
  intro h
  have e := congrArg (lp K) h
  simp only [lp_mul, lp_pow] at e
  have hq' : lp K q ≠ 0 := by
    rcases hq with ⟨i, hi⟩
    intro hz
    apply hi
    rw [← lp_coeff, hz]
    rfl
  have hr : lp K r ≠ 0 := by
    intro hz
    simp [hz] at e
    exact (pow_ne_zero _ hq') e.symm
  let f := lp K (x7SubXPoly K)
  have h1 : f.coeff 1 = -(1 : K.E) := by rw [lp_coeff]; rfl
  have h0 : f.coeff 0 = 0 := by rw [lp_coeff]; rfl
  have hf : f ≠ 0 := by
    intro hf
    rw [hf, coeff_zero] at h1
    exact neg_ne_zero.mpr one_ne_zero h1.symm
  have ht : f.natTrailingDegree = 1 := by
    refine le_antisymm (natTrailingDegree_le_of_ne_zero (h1 ▸ neg_ne_zero.mpr one_ne_zero)) ?_
    apply le_natTrailingDegree hf
    intro m hm
    have : m = 0 := by omega
    simpa [this] using h0
  change lp K r ^ 7 * f ^ 3 = lp K q ^ 7 at e
  have d := congrArg natTrailingDegree e
  rw [natTrailingDegree_mul (pow_ne_zero _ hr) (pow_ne_zero _ hf), td_pow K _ hr,
    td_pow K _ hf, td_pow K _ hq', ht] at d
  omega

lemma glue (x y : K.E) (h : K.mul y y = K.add (powK K x 7) (K.neg x))
    (hx : x ≠ K.zero) (hy : y ≠ K.zero) :
    let s := K.mul (powK K x 3) (K.inv y)
    let t := K.inv x
    inftyCurveEq K s t = K.zero ∧
    K.add y (K.neg (f1Infty K s t)) = powK K (K.mul y (K.inv (powK K x 3))) 7 := by
  simp only [z, mu, ad, ne, pn] at h hx hy
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
  simp only [inftyCurveEq, f1Infty, z, o, mu, ad, ne, pn, nn, Nat.cast_ofNat,
    iv K _ hx, iv K _ hy, iv K _ hx3]
  have h' : y ^ 2 = x ^ 7 - x := by rw [pow_two, h]; ring
  have hh : 1 - (x⁻¹)^6 = y^2 * (x⁻¹)^7 := by
    rw [h']
    field_simp
    <;> ring
  constructor
  · change x⁻¹ + -((x^3 * y⁻¹)^2 * (1 + -((x⁻¹)^6))) = 0
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, hh]
    field_simp
    <;> ring
  · have ht : x^3 * y⁻¹ * (x⁻¹)^2 * (1 - (x⁻¹)^6) = y * (x⁻¹)^6 := by
      rw [hh]
      field_simp
      <;> ring
    have hp : (y * (x^3)⁻¹)^7 = y * (1 - (x⁻¹)^6)^3 := by
      rw [hh]
      ring_nf
    rw [hp]
    simp only [← sub_eq_add_neg]
    rw [← mul_assoc, ht]
    ring

lemma sumOnes (n : Nat) (m : Fin n → Nat) (h : ∀ i, m i = 1) : sumNat n m = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat, ih _ (fun i => h i.castSucc), h]

end OMA.P_mo_244082

open OMA.P_mo_244082

theorem OMA.solution : type_of% @OMA.S_mo_244082.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro g n m hm hs
    constructor
    · intro hg
      by_contra! hn
      have : n = 0 := by omega
      subst n
      simp [sumNat] at hs
      omega
    · intro h
      rw [sumOnes n m h] at hs
      exact hs
  · intro K
    refine ⟨?_, glue K, polynomialClaim K, ?_⟩
    · simp [dg_dt]
    · intro P
      cases P with
      | affine x y heq => simp [IsSingularOnY, IsRank2]
      | infty => simp [IsSingularOnY, IsRank2, dg_dt, dg_ds, df1_ds, df1_dt]
  · haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact ⟨{
      E := ZMod 7, zero := 0, one := 1, add := (· + ·), neg := Neg.neg
      mul := (· * ·), inv := Inv.inv, add_assoc := add_assoc, add_comm := add_comm
      zero_add := zero_add, add_left_neg := neg_add_cancel, mul_assoc := mul_assoc
      mul_comm := mul_comm, one_mul := one_mul, mul_add := mul_add
      mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha
      one_ne_zero := one_ne_zero
      char_seven := by rfl }⟩
