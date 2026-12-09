import OMAStatements.S_mo_234091
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proof of MO 234091: Rank-1 DAHA polynomial representation at `t = -q^(-n/2)`

Establishes the main theorem resolving both questions on MathOverflow 234091:
1. Over `ℂ`, `k = -n/2 + (π * I) / log q` satisfies `exp(k * log q) = -q^(-n/2)`.
2. On `K[X, X⁻¹]`, the operators `T`, `s`, `π`, `Y = π ∘ T` satisfy the Demazure-Lusztig
   identity and all four rank-1 DAHA defining relations.
3. At `t = -(q^(1/2))^(-n)` (`n ≥ 1`, `2 ≠ 0`, `q` not a root of unity):
   - All `Y`-eigenvalues are pairwise distinct, yielding unique monic non-symmetric Macdonald
     polynomials `e_m` for every `m : ℤ` (zero poles even when `n` is even).
   - `B_n = t^(1/2)(T - t^(1/2))` maps `e_n` to `e_{-n}`, and
     `B_{-n} = t^(1/2)(T + t^(-1/2))` kills `e_{-n}`.
   - `e_{-n}` has explicit product form `X^(-n) * ∏_{j < n} (1 + (q^(1/2))^(n - 2 - 2j) X^2)`,
     satisfies `T(e_{-n}) = -t^(-1/2) e_{-n}`, `π(e_{-n}) = e_{-n}`, and
     `T₀(e_{-n}) = -t^(-1/2) e_{-n}`, and refutes both `T(e_{-n}) = t^(1/2) e_{-n}` and
     `s(e_{-n}) = e_{-n}`.
   - The ideal `(e_{-n})` is invariant under `T` and `π` (hence DAHA-invariant) and
     `K[X, X⁻¹] / (e_{-n})` has `K`-dimension `2 * n`.
4. Contrasts with `t = +(q^(1/2))^(-n)` (Sec. 2.8.1): for odd `n`, `e_{-n}^+` is unique and
   satisfies `T(e_{-n}^+) = -t^(-1/2) e_{-n}^+` and `π(e_{-n}^+) = -e_{-n}^+` (opposite sign);
   for even `n = 2*r` (`r ≥ 1`), the eigenvalue collision `λ_r = λ_{-r}` and denominator vanishing
   `t * q^r - 1 = 0` occur.
-/

namespace OMA.P_mo_234091

open OMA.S_mo_234091

/-! ### Part 1: Complex logarithmic parameter `k = -n/2 + log_q(-1)` -/

private lemma part1_log_param (q : ℂ) (n : ℕ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (_hn : 0 < n) :
    let k : ℂ := -(n : ℂ) / 2 + (Real.pi * Complex.I) / Complex.log q
    Complex.exp (Complex.log q * ((Real.pi * Complex.I) / Complex.log q)) = -1 ∧
    Complex.exp (k * Complex.log q) =
      -(Complex.exp ((1 / 2 : ℂ) * Complex.log q)) ^ (-(n : ℤ)) := by
  intro k
  have hlog : Complex.log q ≠ 0 := by
    intro h
    apply hq1
    have := congrArg Complex.exp h
    rw [Complex.exp_log hq0, Complex.exp_zero] at this
    exact this
  constructor
  · rw [mul_div_cancel₀ _ hlog]
    exact Complex.exp_pi_mul_I
  · have hk : k * Complex.log q =
        (-(n : ℤ) : ℂ) * ((1 / 2 : ℂ) * Complex.log q) + Real.pi * Complex.I := by
      dsimp only [k]
      push_cast
      field_simp [hlog]
    rw [hk, Complex.exp_add, Complex.exp_pi_mul_I, ← Int.cast_neg, Complex.exp_int_mul]
    ring

/-! ### Basic Laurent polynomial, `mon`, and `lpolyLin` lemmas -/

private lemma lpoly_ext {K : Type*} [Field K] {f g : LPoly K}
    (h : ∀ m : ℤ, f.coeff m = g.coeff m) : f = g := by
  cases f
  cases g
  congr 1
  ext m
  exact h m

private lemma mon_zero {K : Type*} [Field K] : (mon (0 : ℤ) : LPoly K) = 1 :=
  LaurentPolynomial.T_zero

private lemma mon_add {K : Type*} [Field K] (a b : ℤ) :
    (mon (a + b) : LPoly K) = mon a * mon b :=
  LaurentPolynomial.T_add a b

private lemma mon_mul {K : Type*} [Field K] (a b : ℤ) :
    (mon a : LPoly K) * mon b = mon (a + b) :=
  (LaurentPolynomial.T_add a b).symm

private lemma mon_mul_neg {K : Type*} [Field K] (a : ℤ) :
    (mon a : LPoly K) * mon (-a) = 1 := by
  rw [mon_mul, add_neg_cancel, mon_zero]

private lemma mon_neg_mul {K : Type*} [Field K] (a : ℤ) :
    (mon (-a) : LPoly K) * mon a = 1 := by
  rw [mon_mul, neg_add_cancel, mon_zero]

private lemma mon_coeff {K : Type*} [Field K] (a b : ℤ) :
    (mon a : LPoly K).coeff b = if a = b then 1 else 0 := by
  change (AddMonoidAlgebra.single a (1 : K)).coeff b = _
  rw [AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply]

private lemma mon_ne_zero {K : Type*} [Field K] (a : ℤ) : (mon a : LPoly K) ≠ 0 := by
  intro h
  have := congrArg (fun f : LPoly K => f.coeff a) h
  simp [mon_coeff] at this

private lemma lpoly_coeff_zero {K : Type*} [Field K] (m : ℤ) :
    (0 : LPoly K).coeff m = 0 := rfl

private lemma lpoly_coeff_one {K : Type*} [Field K] (m : ℤ) :
    (1 : LPoly K).coeff m = if (0 : ℤ) = m then 1 else 0 := by
  rw [← mon_zero, mon_coeff]

private lemma lpoly_coeff_add {K : Type*} [Field K] (f g : LPoly K) (m : ℤ) :
    (f + g).coeff m = f.coeff m + g.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma lpoly_coeff_sub {K : Type*} [Field K] (f g : LPoly K) (m : ℤ) :
    (f - g).coeff m = f.coeff m - g.coeff m := by
  rw [sub_eq_add_neg, lpoly_coeff_add, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    sub_eq_add_neg]

private lemma lpoly_coeff_smul {K : Type*} [Field K] (c : K) (f : LPoly K) (m : ℤ) :
    (c • f).coeff m = c * f.coeff m := by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma lpoly_coeff_sum {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (g : ι → LPoly K) (m : ℤ) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons]

private lemma lpoly_eq_sum {K : Type*} [Field K] (f : LPoly K) :
    f = ∑ m ∈ f.coeff.support, f.coeff m • mon m := by
  apply lpoly_ext
  intro j
  rw [lpoly_coeff_sum]
  simp only [lpoly_coeff_smul, mon_coeff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases hj : j ∈ f.coeff.support
  · simp [hj]
  · simp [hj, Finsupp.notMem_support_iff.mp hj]

private lemma lpolyLin_mon {K : Type*} [Field K] (g : ℤ → LPoly K) (m : ℤ) :
    lpolyLin g (mon m) = g m := by
  change (Finsupp.lsum K (fun k : ℤ => (LinearMap.id : K →ₗ[K] K).smulRight (g k)))
    (AddMonoidAlgebra.single m (1 : K)).coeff = g m
  rw [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single]
  simp

private lemma lpoly_lin_ext {K : Type*} [Field K] {φ ψ : LPoly K →ₗ[K] LPoly K}
    (h : ∀ m : ℤ, φ (mon m) = ψ (mon m)) (f : LPoly K) : φ f = ψ f := by
  rw [lpoly_eq_sum f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul, h m]

private lemma lpoly_coeff_mul {K : Type*} [Field K] (f g : LPoly K) (m : ℤ) :
    (f * g).coeff m = ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (m - a) := by
  conv_lhs => rw [lpoly_eq_sum f, Finset.sum_mul]
  rw [lpoly_coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_mul_assoc, lpoly_coeff_smul]
  congr 1
  change (AddMonoidAlgebra.single a (1 : K) * g).coeff m = g.coeff (m - a)
  conv_lhs => rw [lpoly_eq_sum g, Finset.mul_sum]
  rw [lpoly_coeff_sum]
  simp only [mul_smul_comm, lpoly_coeff_smul]
  have hterm : ∀ b : ℤ, (AddMonoidAlgebra.single a (1 : K) * mon b).coeff m =
      if a + b = m then 1 else 0 := by
    intro b
    change (mon a * mon b).coeff m = _
    rw [mon_mul, mon_coeff]
  simp only [hterm, mul_ite, mul_one, mul_zero]
  have : ∀ b : ℤ, (a + b = m) ↔ (b = m - a) := fun b => by omega
  simp only [this]
  rw [Finset.sum_ite_eq']
  by_cases hb : m - a ∈ g.coeff.support
  · simp [hb]
  · simp [hb, Finsupp.notMem_support_iff.mp hb]

private lemma mon_mul_coeff {K : Type*} [Field K] (a : ℤ) (f : LPoly K) (m : ℤ) :
    (mon a * f).coeff m = f.coeff (m - a) := by
  rw [lpoly_coeff_mul]
  have hsupp : (mon a : LPoly K).coeff.support = {a} := by
    ext x
    simp [Finsupp.mem_support_iff, mon_coeff, eq_comm]
  rw [hsupp, Finset.sum_singleton, mon_coeff]
  simp

private lemma reflS_mon {K : Type*} [Field K] (m : ℤ) :
    reflS (mon m : LPoly K) = mon (-m) :=
  lpolyLin_mon _ m

private lemma reflS_one {K : Type*} [Field K] : reflS (1 : LPoly K) = 1 := by
  rw [← mon_zero, reflS_mon, neg_zero, mon_zero]

private lemma reflS_mul {K : Type*} [Field K] (f g : LPoly K) :
    reflS (f * g) = reflS f * reflS g := by
  have hmul_mon : ∀ (a : ℤ) (h : LPoly K), reflS (mon a * h) = reflS (mon a) * reflS h := by
    intro a h
    change ((reflS : LPoly K →ₗ[K] LPoly K).comp (LinearMap.mulLeft K (mon a))) h =
      ((LinearMap.mulLeft K (reflS (mon a))).comp reflS) h
    refine lpoly_lin_ext (fun b => ?_) h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mon_mul, reflS_mon, neg_add]
  change ((reflS : LPoly K →ₗ[K] LPoly K).comp (LinearMap.mulRight K g)) f =
    ((LinearMap.mulRight K (reflS g)).comp reflS) f
  exact lpoly_lin_ext (fun a => hmul_mon a g) f

private lemma reflS_invol {K : Type*} [Field K] (f : LPoly K) :
    reflS (reflS f) = f := by
  change ((reflS : LPoly K →ₗ[K] LPoly K).comp reflS) f = (LinearMap.id : LPoly K →ₗ[K] LPoly K) f
  refine lpoly_lin_ext (fun m => ?_) f
  simp [reflS_mon]

private lemma reflS_prod {K : Type*} [Field K] {ι : Type*} (s : Finset ι) (g : ι → LPoly K) :
    reflS (∏ i ∈ s, g i) = ∏ i ∈ s, reflS (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [reflS_one]
  | cons a s ha ih => simp [Finset.prod_cons, reflS_mul, ih]

private lemma piOp_mon {K : Type*} [Field K] (qh : K) (m : ℤ) :
    piOp qh (mon m) = qh ^ m • mon (-m) :=
  lpolyLin_mon _ m

private lemma piOp_one {K : Type*} [Field K] (qh : K) : piOp qh (1 : LPoly K) = 1 := by
  rw [← mon_zero, piOp_mon, zpow_zero, one_smul, neg_zero, mon_zero]

private lemma piOp_mul {K : Type*} [Field K] {qh : K} (hq : qh ≠ 0) (f g : LPoly K) :
    piOp qh (f * g) = piOp qh f * piOp qh g := by
  have hmul_mon : ∀ (a : ℤ) (h : LPoly K),
      piOp qh (mon a * h) = piOp qh (mon a) * piOp qh h := by
    intro a h
    change ((piOp qh : LPoly K →ₗ[K] LPoly K).comp (LinearMap.mulLeft K (mon a))) h =
      ((LinearMap.mulLeft K (piOp qh (mon a))).comp (piOp qh)) h
    refine lpoly_lin_ext (fun b => ?_) h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mon_mul, piOp_mon,
      smul_mul_smul_comm, neg_add, zpow_add₀ hq]
  change ((piOp qh : LPoly K →ₗ[K] LPoly K).comp (LinearMap.mulRight K g)) f =
    ((LinearMap.mulRight K (piOp qh g)).comp (piOp qh)) f
  exact lpoly_lin_ext (fun a => hmul_mon a g) f

private lemma piOp_invol {K : Type*} [Field K] {qh : K} (hq : qh ≠ 0) (f : LPoly K) :
    piOp qh (piOp qh f) = f := by
  change ((piOp qh : LPoly K →ₗ[K] LPoly K).comp (piOp qh)) f =
    (LinearMap.id : LPoly K →ₗ[K] LPoly K) f
  refine lpoly_lin_ext (fun m => ?_) f
  simp only [LinearMap.comp_apply, LinearMap.id_apply, piOp_mon, map_smul, smul_smul, neg_neg]
  rw [← zpow_add₀ hq, add_neg_cancel, zpow_zero, one_smul]

private lemma piOp_prod {K : Type*} [Field K] {qh : K} (hq : qh ≠ 0) {ι : Type*} (s : Finset ι)
    (g : ι → LPoly K) : piOp qh (∏ i ∈ s, g i) = ∏ i ∈ s, piOp qh (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [piOp_one]
  | cons a s ha ih => simp [Finset.prod_cons, piOp_mul hq, ih]

private lemma mon2_sub_one_ne_zero {K : Type*} [Field K] :
    (mon (2 : ℤ) - 1 : LPoly K) ≠ 0 := by
  intro h
  have := congrArg (fun f : LPoly K => f.coeff 2) h
  simp [mon_coeff, lpoly_coeff_one] at this

private lemma one_sub_smul_mon2_ne_zero {K : Type*} [Field K] (c : K) :
    (1 - c • mon (2 : ℤ) : LPoly K) ≠ 0 := by
  intro h
  have := congrArg (fun f : LPoly K => f.coeff 0) h
  simp [mon_coeff] at this

private lemma smul_mon2_sub_ne_zero {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) :
    (a • mon (2 : ℤ) - b • (1 : LPoly K)) ≠ 0 := by
  intro h
  have := congrArg (fun f : LPoly K => f.coeff 2) h
  simp [mon_coeff, lpoly_coeff_one, ha] at this

private lemma lpoly_mul_cancel_left {K : Type*} [Field K] {a b c : LPoly K}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  mul_left_cancel₀ ha h

/-! ### Part 2: Divided difference, Demazure-Lusztig formula, and rank-1 DAHA relations -/

private noncomputable def divDiffBasis {K : Type*} [Field K] : ℤ → LPoly K
  | Int.ofNat 0 => 0
  | Int.ofNat (k + 1) =>
      -(∑ j ∈ Finset.range (k + 1), mon (2 * (j : ℤ) - (k + 1 : ℤ)))
  | Int.negSucc k =>
      ∑ j ∈ Finset.range (k + 1), mon (2 * (j : ℤ) - (k + 1 : ℤ))

private noncomputable def divDiff {K : Type*} [Field K] : LPoly K →ₗ[K] LPoly K :=
  lpolyLin divDiffBasis

private lemma telescope_mon {K : Type*} [Field K] (k : ℕ) :
    (mon (2 : ℤ) - 1) * (∑ j ∈ Finset.range k, (mon (2 * (j : ℤ) - (k : ℤ)) : LPoly K)) =
      mon (k : ℤ) - mon (-(k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift :
        ∑ j ∈ Finset.range k, (mon (2 * (j : ℤ) - ((k + 1 : ℕ) : ℤ)) : LPoly K) =
          mon (-1) * ∑ j ∈ Finset.range k, mon (2 * (j : ℤ) - (k : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mon_mul]
      congr 1
      omega
    rw [Finset.sum_range_succ, mul_add, hshift, ← mul_assoc, mul_comm (mon 2 - 1) (mon (-1)),
      mul_assoc, ih]
    rw [sub_mul, mul_sub, one_mul, mon_mul, mon_mul, mon_mul]
    have h1 : (-1 : ℤ) + (k : ℤ) = (k : ℤ) - 1 := by omega
    have h2 : (-1 : ℤ) + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
    have h3 : (2 : ℤ) + (2 * (k : ℤ) - ((k + 1 : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ) := by omega
    have h4 : (2 * (k : ℤ) - ((k + 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by omega
    rw [h1, h2, h3, h4]
    ring

private lemma divDiff_spec {K : Type*} [Field K] (f : LPoly K) :
    (mon (2 : ℤ) - 1) * divDiff f = reflS f - f := by
  change ((LinearMap.mulLeft K (mon (2 : ℤ) - 1)).comp divDiff) f =
    (reflS - LinearMap.id : LPoly K →ₗ[K] LPoly K) f
  refine lpoly_lin_ext (fun m => ?_) f
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
    LinearMap.id_apply, divDiff, lpolyLin_mon, reflS_mon]
  cases m with
  | ofNat k =>
    cases k with
    | zero => simp [divDiffBasis, mon_zero]
    | succ k =>
      simp only [divDiffBasis, mul_neg, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
      have ht := telescope_mon (K := K) (k + 1)
      push_cast at ht
      rw [ht]
      ring
  | negSucc k =>
    simp only [divDiffBasis]
    have ht := telescope_mon (K := K) (k + 1)
    push_cast at ht
    have hneg : Int.negSucc k = -((k : ℤ) + 1) := by omega
    rw [hneg, neg_neg]
    exact ht

private lemma demazureT_eq_reflS_add_divDiff {K : Type*} [Field K] (th : K) (f : LPoly K) :
    demazureT th f = th • reflS f + (th - th⁻¹) • divDiff f := by
  change demazureT th f = (th • reflS + (th - th⁻¹) • divDiff : LPoly K →ₗ[K] LPoly K) f
  refine lpoly_lin_ext (fun m => ?_) f
  simp only [LinearMap.add_apply, LinearMap.smul_apply, demazureT, divDiff, lpolyLin_mon, reflS_mon]
  cases m with
  | ofNat k =>
    cases k with
    | zero => simp [demazureTBasis, divDiffBasis, mon_zero]
    | succ k =>
      simp only [demazureTBasis, divDiffBasis, smul_neg, sub_eq_add_neg, Int.ofNat_eq_natCast,
        Nat.cast_add, Nat.cast_one]
  | negSucc k =>
    simp only [demazureTBasis, divDiffBasis]
    have hneg2 : -(Int.negSucc k) = (k : ℤ) + 1 := by omega
    rw [hneg2]

private lemma dl_formula {K : Type*} [Field K] (th : K) (f : LPoly K) :
    (mon (2 : ℤ) - 1) * demazureT th f =
      th • ((mon (2 : ℤ) - 1) * reflS f) + (th - th⁻¹) • (reflS f - f) := by
  rw [demazureT_eq_reflS_add_divDiff, mul_add, mul_smul_comm, mul_smul_comm, divDiff_spec]

private lemma dl_mul {K : Type*} [Field K] (th : K) (f : LPoly K) :
    (mon (2 : ℤ) - 1) * demazureT th f =
      (th • mon (2 : ℤ) - th⁻¹ • (1 : LPoly K)) * reflS f - (th - th⁻¹) • f := by
  rw [dl_formula]
  simp only [Algebra.smul_def, map_sub]
  ring

private lemma dl_reflS_T {K : Type*} [Field K] (th : K) (f : LPoly K) :
    (mon (2 : ℤ) - 1) * reflS (demazureT th f) =
      (th⁻¹ • mon (2 : ℤ) - th • (1 : LPoly K)) * f +
        (th - th⁻¹) • (mon (2 : ℤ) * reflS f) := by
  have h := congrArg reflS (dl_mul th f)
  simp only [reflS_mul, map_sub, map_smul, reflS_mon, reflS_one, reflS_invol] at h
  have hm := congrArg (fun x => -mon (2 : ℤ) * x) h
  have hL : -mon (2 : ℤ) * ((mon (-2 : ℤ) - 1) * reflS (demazureT th f)) =
      (mon (2 : ℤ) - 1) * reflS (demazureT th f) := by
    calc -mon (2 : ℤ) * ((mon (-2 : ℤ) - 1) * reflS (demazureT th f))
        = (-(mon 2 * mon (-2)) + mon 2) * reflS (demazureT th f) := by ring
      _ = (mon 2 - 1) * reflS (demazureT th f) := by rw [mon_mul_neg]; ring
  have hR : -mon (2 : ℤ) * ((th • mon (-2 : ℤ) - th⁻¹ • (1 : LPoly K)) * f -
      (th - th⁻¹) • reflS f) =
      (th⁻¹ • mon (2 : ℤ) - th • (1 : LPoly K)) * f +
        (th - th⁻¹) • (mon (2 : ℤ) * reflS f) := by
    have h1 : -mon (2 : ℤ) * (th • mon (-2 : ℤ) - th⁻¹ • (1 : LPoly K)) =
        th⁻¹ • mon (2 : ℤ) - th • (1 : LPoly K) := by
      simp only [Algebra.smul_def]
      linear_combination -algebraMap K (LPoly K) th * mon_mul_neg (K := K) (2 : ℤ)
    calc -mon (2 : ℤ) * ((th • mon (-2 : ℤ) - th⁻¹ • (1 : LPoly K)) * f -
            (th - th⁻¹) • reflS f)
        = (-mon 2 * (th • mon (-2) - th⁻¹ • 1)) * f +
            (th - th⁻¹) • (mon 2 * reflS f) := by
          simp only [Algebra.smul_def]
          ring
      _ = (th⁻¹ • mon 2 - th • 1) * f + (th - th⁻¹) • (mon 2 * reflS f) := by rw [h1]
  rw [hL, hR] at hm
  exact hm

private lemma demazureT_sq {K : Type*} [Field K] {th : K} (ht : th ≠ 0) (f : LPoly K) :
    demazureT th (demazureT th f) = (th - th⁻¹) • demazureT th f + f := by
  set d : LPoly K := mon (2 : ℤ) - 1
  have hd : d ≠ 0 := mon2_sub_one_ne_zero
  have hd2 : d * d ≠ 0 := mul_ne_zero hd hd
  apply lpoly_mul_cancel_left hd2
  set x : LPoly K := mon (2 : ℤ)
  set A : LPoly K := th • x - th⁻¹ • (1 : LPoly K)
  set B : LPoly K := th⁻¹ • x - th • (1 : LPoly K)
  set c : K := th - th⁻¹
  have h1 : d * demazureT th f = A * reflS f - c • f := dl_mul th f
  have h2 : d * reflS (demazureT th f) = B * f + c • (x * reflS f) := dl_reflS_T th f
  have h3 : d * demazureT th (demazureT th f) =
      A * reflS (demazureT th f) - c • demazureT th f := dl_mul th (demazureT th f)
  calc d * d * demazureT th (demazureT th f)
      = d * (d * demazureT th (demazureT th f)) := by ring
    _ = d * (A * reflS (demazureT th f) - c • demazureT th f) := by rw [h3]
    _ = A * (d * reflS (demazureT th f)) - c • (d * demazureT th f) := by
        rw [mul_sub, mul_smul_comm]; ring_nf
    _ = A * (B * f + c • (x * reflS f)) - c • (A * reflS f - c • f) := by rw [h2, h1]
    _ = c • (d * (A * reflS f - c • f)) + d * d * f := by
        simp only [Algebra.smul_def, map_sub, d, x, A, B, c]
        have hth : algebraMap K (LPoly K) th * algebraMap K (LPoly K) th⁻¹ - 1 = 0 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one, sub_self]
        linear_combination (mon (2 : ℤ) - 1) ^ 2 * f * hth
    _ = d * d * ((th - th⁻¹) • demazureT th f + f) := by
        rw [← h1]; simp only [Algebra.smul_def, c]; ring

private lemma demazureT_quad {K : Type*} [Field K] {th : K} (ht : th ≠ 0) (f : LPoly K) :
    demazureT th (demazureT th f + th⁻¹ • f) - th • (demazureT th f + th⁻¹ • f) = 0 := by
  rw [map_add, map_smul, demazureT_sq ht, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul,
    sub_smul]
  abel

private lemma demazureT_TInv {K : Type*} [Field K] {th : K} (ht : th ≠ 0) (f : LPoly K) :
    demazureT th (demazureTInv th f) = f := by
  simp only [demazureTInv, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, demazureT_sq ht]
  abel

private lemma demazureTInv_T {K : Type*} [Field K] {th : K} (ht : th ≠ 0) (f : LPoly K) :
    demazureTInv th (demazureT th f) = f := by
  simp only [demazureTInv, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    demazureT_sq ht]
  abel

private lemma demazureT_X_T {K : Type*} [Field K] {th : K} (ht : th ≠ 0) (f : LPoly K) :
    demazureT th (mon (1 : ℤ) * demazureT th f) = mon (-1 : ℤ) * f := by
  set d : LPoly K := mon (2 : ℤ) - 1
  have hd : d ≠ 0 := mon2_sub_one_ne_zero
  have hd2 : d * d ≠ 0 := mul_ne_zero hd hd
  apply lpoly_mul_cancel_left hd2
  set x : LPoly K := mon (2 : ℤ)
  set A : LPoly K := th • x - th⁻¹ • (1 : LPoly K)
  set B : LPoly K := th⁻¹ • x - th • (1 : LPoly K)
  set c : K := th - th⁻¹
  have h1 : d * demazureT th f = A * reflS f - c • f := dl_mul th f
  have h2 : d * reflS (demazureT th f) = B * f + c • (x * reflS f) := dl_reflS_T th f
  have h3 : d * demazureT th (mon 1 * demazureT th f) =
      A * (mon (-1) * reflS (demazureT th f)) - c • (mon 1 * demazureT th f) := by
    rw [dl_mul, reflS_mul, reflS_mon]
  calc d * d * demazureT th (mon 1 * demazureT th f)
      = d * (d * demazureT th (mon 1 * demazureT th f)) := by ring
    _ = A * mon (-1) * (d * reflS (demazureT th f)) - c • (mon 1 * (d * demazureT th f)) := by
        rw [h3, mul_sub, mul_smul_comm]; ring_nf
    _ = A * mon (-1) * (B * f + c • (x * reflS f)) - c • (mon 1 * (A * reflS f - c • f)) := by
        rw [h2, h1]
    _ = d * d * (mon (-1) * f) := by
        simp only [Algebra.smul_def, map_sub, d, x, A, B, c]
        have hrel : (mon (1 : ℤ) : LPoly K) = mon (-1 : ℤ) * mon (2 : ℤ) := by rw [mon_mul]; rfl
        have hth0 : algebraMap K (LPoly K) th * algebraMap K (LPoly K) th⁻¹ - 1 = 0 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one, sub_self]
        rw [hrel]
        linear_combination mon (-1 : ℤ) * (mon (2 : ℤ) - 1) ^ 2 * f * hth0

private lemma cherednikY_YInv {K : Type*} [Field K] {qh th : K} (hq : qh ≠ 0) (ht : th ≠ 0)
    (f : LPoly K) : cherednikY qh th (cherednikYInv qh th f) = f := by
  simp only [cherednikY, cherednikYInv, LinearMap.comp_apply, demazureT_TInv ht, piOp_invol hq]

private lemma cherednikYInv_Y {K : Type*} [Field K] {qh th : K} (hq : qh ≠ 0) (ht : th ≠ 0)
    (f : LPoly K) : cherednikYInv qh th (cherednikY qh th f) = f := by
  simp only [cherednikY, cherednikYInv, LinearMap.comp_apply, piOp_invol hq, demazureTInv_T ht]

private lemma part2_daha {K : Type*} [Field K] (qh th : K) (hq : qh ≠ 0) (ht : th ≠ 0) :
    SatisfiesRank1DAHA qh th := by
  refine ⟨dl_formula th, demazureT_quad ht, demazureT_X_T ht, ?_, ?_⟩
  · intro f
    simp only [cherednikY, cherednikYInv, LinearMap.comp_apply, demazureT_TInv ht]
  · intro f
    have hstep : cherednikY qh th (mon 1 * demazureT th (demazureT th (qh • f))) =
        mon 1 * cherednikY qh th f := by
      simp only [cherednikY, LinearMap.comp_apply, demazureT_X_T ht, piOp_mul hq, piOp_mon,
        map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, neg_neg, zpow_neg_one]
      rw [mul_inv_cancel₀ hq, one_smul]
    rw [hstep, ← mul_assoc, mon_neg_mul, one_mul, cherednikYInv_Y hq ht]

/-! ### Part 3: Cherednik ordering, triangularity of `Y`, and unique existence of `e_m` -/

private def cherednikInv : ℕ → ℤ
  | 0 => 0
  | r + 1 => if r % 2 = 0 then ((r / 2 + 1 : ℕ) : ℤ) else -((r / 2 + 1 : ℕ) : ℤ)

private lemma cherednikRank_inv (r : ℕ) : cherednikRank (cherednikInv r) = r := by
  cases r with
  | zero => rfl
  | succ r =>
    simp only [cherednikInv]
    split_ifs with h
    · simp only [cherednikRank]; omega
    · have : -((r / 2 + 1 : ℕ) : ℤ) = Int.negSucc (r / 2) := by omega
      rw [this, cherednikRank]; omega

private lemma cherednikInv_rank (m : ℤ) : cherednikInv (cherednikRank m) = m := by
  cases m with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [cherednikRank, cherednikInv]
      have hmod : (2 * k) % 2 = 0 := by omega
      simp [hmod]
  | negSucc k =>
    simp only [cherednikRank, cherednikInv]
    simp; omega

private lemma cherednikRank_injective {a b : ℤ} (h : cherednikRank a = cherednikRank b) :
    a = b := by
  have := congrArg cherednikInv h
  rwa [cherednikInv_rank, cherednikInv_rank] at this

private lemma cherednikRank_le_of_natAbs_lt {a b : ℤ} (h : a.natAbs < b.natAbs) :
    cherednikRank a < cherednikRank b := by
  cases a with
  | ofNat i =>
    cases i <;> cases b with
    | ofNat j => cases j <;> simp [cherednikRank] at h ⊢ <;> omega
    | negSucc j => simp [cherednikRank] at h ⊢ <;> omega
  | negSucc i =>
    cases b with
    | ofNat j =>
      cases j with
      | zero => simp at h ⊢
      | succ j => simp [cherednikRank] at h ⊢; omega
    | negSucc j => simp [cherednikRank] at h ⊢; omega

private lemma cherednikRank_pos_lt_neg (k : ℕ) (hk : 0 < k) :
    cherednikRank (k : ℤ) < cherednikRank (-(k : ℤ)) := by
  cases k with
  | zero => omega
  | succ k =>
    have h1 : -(((k + 1 : ℕ) : ℤ)) = Int.negSucc k := by omega
    rw [h1]
    simp [cherednikRank]

private lemma cherednikRank_le_neg_of_abs_le {j : ℤ} {n : ℕ} (h : -(n : ℤ) ≤ j) (h2 : j ≤ n) :
    cherednikRank j ≤ cherednikRank (-(n : ℤ)) := by
  by_cases heq : j = -(n : ℤ)
  · rw [heq]
  · by_cases hpos : j = (n : ℤ)
    · cases n with
      | zero => omega
      | succ n => rw [hpos]; exact le_of_lt (cherednikRank_pos_lt_neg (n + 1) (by omega))
    · have habs : j.natAbs < (-(n : ℤ)).natAbs := by omega
      exact le_of_lt (cherednikRank_le_of_natAbs_lt habs)

private lemma demazureT_mon_pos {K : Type*} [Field K] (th : K) (k : ℕ) :
    demazureT th (mon ((k + 1 : ℕ) : ℤ)) =
      th⁻¹ • mon (-((k + 1 : ℕ) : ℤ)) -
        (th - th⁻¹) • ∑ j ∈ Finset.range k, mon (2 * (j : ℤ) + 2 - (k + 1 : ℤ)) := by
  rw [demazureT, lpolyLin_mon]
  change th • mon (-(k + 1 : ℤ)) -
    (th - th⁻¹) • ∑ j ∈ Finset.range (k + 1), mon (2 * (j : ℤ) - (k + 1 : ℤ)) = _
  rw [Finset.sum_range_succ', smul_add]
  have h0 : (2 * ((0 : ℕ) : ℤ) - (k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) := by omega
  have hs : ∑ j ∈ Finset.range k, (mon (2 * ((j + 1 : ℕ) : ℤ) - (k + 1 : ℤ)) : LPoly K) =
      ∑ j ∈ Finset.range k, mon (2 * (j : ℤ) + 2 - (k + 1 : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg mon (by omega)
  rw [h0, hs]
  have hnorm : -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
  rw [hnorm]
  simp only [Algebra.smul_def, map_sub]
  ring

private lemma cherednikY_mon_triangular {K : Type*} [Field K] (qh th : K) (m : ℤ) :
    (cherednikY qh th (mon m)).coeff m = yEig qh th m ∧
      ∀ j : ℤ, (cherednikY qh th (mon m)).coeff j ≠ 0 → cherednikRank j ≤ cherednikRank m := by
  cases m with
  | ofNat k =>
    cases k with
    | zero =>
      simp only [cherednikY, LinearMap.comp_apply, Int.ofNat_eq_natCast, Nat.cast_zero, mon_zero,
        demazureT, yEig, lt_irrefl, ite_false, neg_zero, zpow_zero, mul_one]
      rw [← mon_zero, lpolyLin_mon]
      simp only [demazureTBasis, map_smul, piOp_one, lpoly_coeff_smul, lpoly_coeff_one,
        ite_true, mul_one, true_and]
      intro j hj
      by_cases h0 : (0 : ℤ) = j
      · rw [← h0]
      · simp [h0] at hj
    | succ k =>
      have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
      simp only [cherednikY, LinearMap.comp_apply, Int.ofNat_eq_natCast, demazureT_mon_pos,
        map_sub, map_smul, map_sum, piOp_mon, smul_smul, neg_neg, yEig, hpos, ite_true]
      have hne : ∀ j ∈ Finset.range k,
          cherednikRank (-(2 * (j : ℤ) + 2 - ((k + 1 : ℕ) : ℤ))) <
            cherednikRank ((k + 1 : ℕ) : ℤ) := by
        intro j hj
        rw [Finset.mem_range] at hj
        apply cherednikRank_le_of_natAbs_lt
        omega
      constructor
      · rw [lpoly_coeff_sub, lpoly_coeff_smul, mon_coeff, if_pos rfl, mul_one,
          lpoly_coeff_smul, lpoly_coeff_sum]
        have hzero : ∀ j ∈ Finset.range k,
            (qh ^ (2 * (j : ℤ) + 2 - (k + 1 : ℤ)) •
              (mon (-(2 * (j : ℤ) + 2 - (k + 1 : ℤ))) : LPoly K)).coeff ((k + 1 : ℕ) : ℤ) = 0 := by
          intro j hj
          rw [lpoly_coeff_smul, mon_coeff, if_neg]
          · simp
          · intro heq
            have hlt := hne j hj
            have hnorm : (2 * (j : ℤ) + 2 - ((k + 1 : ℕ) : ℤ)) =
                (2 * (j : ℤ) + 2 - (k + 1 : ℤ)) := by omega
            rw [hnorm, heq] at hlt
            omega
        rw [Finset.sum_eq_zero hzero, mul_zero, sub_zero]
      · intro j hj
        by_contra hgt
        push Not at hgt
        apply hj
        rw [lpoly_coeff_sub, lpoly_coeff_smul, mon_coeff, if_neg, mul_zero, zero_sub,
          neg_eq_zero, lpoly_coeff_smul, lpoly_coeff_sum]
        · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
          rw [lpoly_coeff_smul, mon_coeff, if_neg]
          · simp
          · intro heq
            have hlt := hne i hi
            have hnorm : (2 * (i : ℤ) + 2 - ((k + 1 : ℕ) : ℤ)) =
                (2 * (i : ℤ) + 2 - (k + 1 : ℤ)) := by omega
            rw [hnorm, heq] at hlt
            omega
        · intro heq; rw [heq] at hgt; omega
  | negSucc k =>
    have hnotpos : ¬ ((0 : ℤ) < Int.negSucc k) := by omega
    have hmk : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    have hT : demazureT th (mon (Int.negSucc k)) =
        th • mon ((k + 1 : ℕ) : ℤ) +
          (th - th⁻¹) • ∑ j ∈ Finset.range (k + 1), mon (2 * (j : ℤ) - (k + 1 : ℤ)) := by
      rw [demazureT, lpolyLin_mon]
      simp [demazureTBasis]
    simp only [cherednikY, LinearMap.comp_apply, hT, map_add, map_smul, map_sum, piOp_mon,
      smul_smul, yEig, hnotpos, ite_false]
    have hlt_all : ∀ i ∈ Finset.range (k + 1),
        cherednikRank (-(2 * (i : ℤ) - (k + 1 : ℤ))) < cherednikRank (Int.negSucc k) := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0
        have : -(2 * ((0 : ℕ) : ℤ) - (k + 1 : ℤ)) = ((k + 1 : ℕ) : ℤ) := by omega
        rw [this, hmk]
        exact cherednikRank_pos_lt_neg (k + 1) (by omega)
      · apply cherednikRank_le_of_natAbs_lt
        omega
    constructor
    · rw [lpoly_coeff_add, lpoly_coeff_smul, mon_coeff, show -((k + 1 : ℕ) : ℤ) = Int.negSucc k by
        omega, if_pos rfl, mul_one, lpoly_coeff_smul, lpoly_coeff_sum]
      have hzero : ∀ i ∈ Finset.range (k + 1),
          (qh ^ (2 * (i : ℤ) - (k + 1 : ℤ)) •
            (mon (-(2 * (i : ℤ) - (k + 1 : ℤ))) : LPoly K)).coeff (Int.negSucc k) = 0 := by
        intro i hi
        rw [lpoly_coeff_smul, mon_coeff, if_neg]
        · simp
        · intro heq; have := hlt_all i hi; rw [heq] at this; omega
      rw [Finset.sum_eq_zero hzero, mul_zero, add_zero, hmk, neg_neg]
    · intro j hj
      by_contra hgt
      push Not at hgt
      apply hj
      rw [lpoly_coeff_add, lpoly_coeff_smul, mon_coeff, if_neg, mul_zero, zero_add,
        lpoly_coeff_smul, lpoly_coeff_sum]
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
        rw [lpoly_coeff_smul, mon_coeff, if_neg]
        · simp
        · intro heq; have := hlt_all i hi; rw [heq] at this; omega
      · intro heq
        have : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := by omega
        rw [this] at heq; rw [heq] at hgt; omega

private lemma cherednikY_coeff_top {K : Type*} [Field K] (qh th : K) {f : LPoly K} {m : ℤ}
    (hf : ∀ j : ℤ, f.coeff j ≠ 0 → cherednikRank j ≤ cherednikRank m) :
    (cherednikY qh th f).coeff m = yEig qh th m * f.coeff m := by
  conv_lhs => rw [lpoly_eq_sum f, map_sum]
  rw [lpoly_coeff_sum]
  have hterm : ∀ j ∈ f.coeff.support,
      (cherednikY qh th (f.coeff j • mon j)).coeff m =
        if j = m then yEig qh th m * f.coeff m else 0 := by
    intro j hj
    rw [map_smul, lpoly_coeff_smul]
    split_ifs with hjm
    · subst hjm; rw [(cherednikY_mon_triangular qh th j).1]; ring
    · have hle : cherednikRank j ≤ cherednikRank m := hf j (Finsupp.mem_support_iff.mp hj)
      have hlt : cherednikRank j < cherednikRank m :=
        lt_of_le_of_ne hle (fun heq => hjm (cherednikRank_injective heq))
      have h0 : (cherednikY qh th (mon j)).coeff m = 0 := by
        by_contra hne
        have := (cherednikY_mon_triangular qh th j).2 m hne
        omega
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hm : m ∈ f.coeff.support
  · simp [hm]
  · simp [hm, Finsupp.notMem_support_iff.mp hm]

private lemma cherednikY_preserves_rank {K : Type*} [Field K] (qh th : K) {f : LPoly K} {r : ℕ}
    (hf : ∀ j : ℤ, f.coeff j ≠ 0 → cherednikRank j ≤ r) :
    ∀ j : ℤ, (cherednikY qh th f).coeff j ≠ 0 → cherednikRank j ≤ r := by
  intro j hj
  by_contra hgt
  push Not at hgt
  apply hj
  rw [lpoly_eq_sum f, map_sum, lpoly_coeff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_smul, lpoly_coeff_smul]
  have hle : cherednikRank i ≤ r := hf i (Finsupp.mem_support_iff.mp hi)
  have h0 : (cherednikY qh th (mon i)).coeff j = 0 := by
    by_contra hne
    have := (cherednikY_mon_triangular qh th i).2 j hne
    omega
  rw [h0, mul_zero]

private lemma nsMacdonald_unique {K : Type*} [Field K] (qh th : K) (m : ℤ)
    (hdist : ∀ a : ℤ, cherednikRank a < cherednikRank m → yEig qh th a ≠ yEig qh th m)
    {f₁ f₂ : LPoly K} (h1 : IsNSMacdonald qh th m f₁) (h2 : IsNSMacdonald qh th m f₂) :
    f₁ = f₂ := by
  by_contra hne
  set d : LPoly K := f₁ - f₂
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hsupp : d.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hd
    apply lpoly_ext
    intro j
    have : j ∉ d.coeff.support := by rw [he]; simp
    exact Finsupp.notMem_support_iff.mp this
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image d.coeff.support cherednikRank hsupp
  have hdj₀ : d.coeff j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
  have hle_m : cherednikRank j₀ ≤ cherednikRank m := by
    by_cases h1j : f₁.coeff j₀ ≠ 0
    · exact h1.2.1 j₀ h1j
    · push Not at h1j
      have h2j : f₂.coeff j₀ ≠ 0 := by
        intro h; apply hdj₀; simp [d, h1j, h]
      exact h2.2.1 j₀ h2j
  have hlt_m : cherednikRank j₀ < cherednikRank m := by
    refine lt_of_le_of_ne hle_m fun heq => ?_
    have hjeq : j₀ = m := cherednikRank_injective heq
    subst hjeq
    apply hdj₀
    simp [d, h1.1, h2.1]
  have hd_bound : ∀ j : ℤ, d.coeff j ≠ 0 → cherednikRank j ≤ cherednikRank j₀ := fun j hj =>
    hmax j (Finsupp.mem_support_iff.mpr hj)
  have hYd : cherednikY qh th d = yEig qh th m • d := by
    simp only [d, map_sub, h1.2.2, h2.2.2, smul_sub]
  have hcoeff := congrArg (fun g : LPoly K => g.coeff j₀) hYd
  rw [cherednikY_coeff_top qh th hd_bound, lpoly_coeff_smul] at hcoeff
  exact hdist j₀ hlt_m (mul_right_cancel₀ hdj₀ hcoeff)

private lemma solve_lower_eig {K : Type*} [Field K] (qh th : K) (lam : K) :
    ∀ r : ℕ, (∀ a : ℤ, cherednikRank a < r → yEig qh th a ≠ lam) →
      ∀ g : LPoly K, (∀ j : ℤ, g.coeff j ≠ 0 → cherednikRank j < r) →
        ∃ u : LPoly K, (∀ j : ℤ, u.coeff j ≠ 0 → cherednikRank j < r) ∧
          cherednikY qh th u - lam • u = g := by
  intro r
  induction r with
  | zero =>
    intro _ g hg
    refine ⟨0, by simp, ?_⟩
    apply lpoly_ext
    intro j
    have : g.coeff j = 0 := by
      by_contra h; have := hg j h; omega
    simp [this]
  | succ r ih =>
    intro hdist g hg
    set m0 : ℤ := cherednikInv r
    have hrm0 : cherednikRank m0 = r := cherednikRank_inv r
    have hne : yEig qh th m0 - lam ≠ 0 :=
      sub_ne_zero.mpr (hdist m0 (by omega))
    set c : K := g.coeff m0 / (yEig qh th m0 - lam)
    set g' : LPoly K := g - (cherednikY qh th (c • mon m0) - lam • (c • mon m0))
    have hg' : ∀ j : ℤ, g'.coeff j ≠ 0 → cherednikRank j < r := by
      intro j hj
      by_contra hge
      push Not at hge
      apply hj
      by_cases hjr : cherednikRank j = r
      · have hjm : j = m0 := cherednikRank_injective (by rw [hjr, hrm0])
        subst hjm
        simp only [g', map_smul, lpoly_coeff_sub, lpoly_coeff_smul,
          (cherednikY_mon_triangular qh th m0).1, mon_coeff, ite_true, mul_one]
        have : c * yEig qh th m0 - lam * c = g.coeff m0 := by
          dsimp only [c]; field_simp [hne]
        rw [this, sub_self]
      · have hgt : r < cherednikRank j := by omega
        have hg0 : g.coeff j = 0 := by
          by_contra h; have := hg j h; omega
        have hY0 : (cherednikY qh th (mon m0)).coeff j = 0 := by
          by_contra h; have := (cherednikY_mon_triangular qh th m0).2 j h; omega
        have hm0j : (mon m0 : LPoly K).coeff j = 0 := by
          rw [mon_coeff, if_neg]; intro heq; rw [← heq, hrm0] at hgt; omega
        simp [g', map_smul, hg0, hY0, hm0j]
    obtain ⟨u', hu'b, hu'eq⟩ := ih (fun a ha => hdist a (by omega)) g' hg'
    refine ⟨c • mon m0 + u', ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m0
      · rw [hjm, hrm0]; omega
      · have hm0j : (mon m0 : LPoly K).coeff j = 0 := by
          rw [mon_coeff, if_neg]; exact Ne.symm hjm
        have : u'.coeff j ≠ 0 := by
          intro h; apply hj; simp [hm0j, h]
        have := hu'b j this; omega
    · simp only [map_add, smul_add]
      have : (cherednikY qh th (c • mon m0) + cherednikY qh th u') -
          (lam • (c • mon m0) + lam • u') =
          (cherednikY qh th (c • mon m0) - lam • (c • mon m0)) +
            (cherednikY qh th u' - lam • u') := by abel
      rw [this, hu'eq]
      simp only [g']
      abel

private lemma exists_unique_nsMacdonald {K : Type*} [Field K] (qh th : K) (m : ℤ)
    (hdist : ∀ a : ℤ, cherednikRank a < cherednikRank m → yEig qh th a ≠ yEig qh th m) :
    ∃! f : LPoly K, IsNSMacdonald qh th m f := by
  set g : LPoly K := -(cherednikY qh th (mon m) - yEig qh th m • mon m)
  have hg : ∀ j : ℤ, g.coeff j ≠ 0 → cherednikRank j < cherednikRank m := by
    intro j hj
    by_cases hjm : j = m
    · exfalso; apply hj; subst hjm
      simp [g, (cherednikY_mon_triangular qh th j).1, mon_coeff]
    · have hY : (cherednikY qh th (mon m)).coeff j ≠ 0 := by
        intro h; apply hj
        simp [g, h, mon_coeff, Ne.symm hjm]
      exact lt_of_le_of_ne ((cherednikY_mon_triangular qh th m).2 j hY)
        (fun heq => hjm (cherednikRank_injective heq))
  obtain ⟨u, hub, hueq⟩ := solve_lower_eig qh th (yEig qh th m) (cherednikRank m) hdist g hg
  have hmain : IsNSMacdonald qh th m (mon m + u) := by
    refine ⟨?_, ?_, ?_⟩
    · have hu0 : u.coeff m = 0 := by
        by_contra h; have := hub m h; omega
      simp [mon_coeff, hu0]
    · intro j hj
      by_cases hjm : j = m
      · rw [hjm]
      · have hu : u.coeff j ≠ 0 := by
          intro h; apply hj; simp [mon_coeff, Ne.symm hjm, h]
        exact le_of_lt (hub j hu)
    · rw [map_add, smul_add]
      have h1 : cherednikY qh th u - yEig qh th m • u =
          -(cherednikY qh th (mon m) - yEig qh th m • mon m) := hueq
      exact eq_of_sub_eq_zero (by
        calc (cherednikY qh th (mon m) + cherednikY qh th u) -
              (yEig qh th m • mon m + yEig qh th m • u)
            = (cherednikY qh th (mon m) - yEig qh th m • mon m) +
              (cherednikY qh th u - yEig qh th m • u) := by abel
          _ = 0 := by rw [h1]; abel)
  exact ⟨mon m + u, hmain, fun f' hf' => nsMacdonald_unique qh th m hdist hf' hmain⟩

private lemma zpow_ne_one_of_not_root {K : Type*} [Field K] {qh : K} (_hq : qh ≠ 0)
    (hnr : ∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1) {z : ℤ} (hz : z ≠ 0) : qh ^ z ≠ 1 := by
  intro h
  have h2 : qh ^ (2 * z) = 1 := by
    rw [mul_comm, zpow_mul, h, one_zpow]
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  apply hnr z.natAbs hpos
  cases z with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h2 ⊢
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
    exact_mod_cast h2
  | negSucc k =>
    have hk : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hk] at h2
    have h3 : (qh ^ 2) ^ (k + 1) = (qh ^ (2 * -((k + 1 : ℕ) : ℤ)))⁻¹ := by
      rw [mul_neg, zpow_neg, inv_inv, zpow_mul]
      norm_cast
    simp only [Int.natAbs_negSucc]
    rw [h3, h2, inv_one]

private lemma zpow_ne_neg_one_of_not_root {K : Type*} [Field K] {qh : K} (hq : qh ≠ 0)
    (h2ne : (2 : K) ≠ 0) (hnr : ∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1) (z : ℤ) : qh ^ z ≠ -1 := by
  intro h
  by_cases hz : z = 0
  · subst hz; rw [zpow_zero] at h
    apply h2ne
    have : (1 : K) + 1 = 0 := by linear_combination h
    linear_combination this
  · apply zpow_ne_one_of_not_root hq hnr (show 2 * z ≠ 0 by omega)
    rw [mul_comm, zpow_mul, h]
    norm_num

private lemma yEig_injective_neg {K : Type*} [Field K] {qh th : K} {n : ℕ}
    (h2ne : (2 : K) ≠ 0) (hq : qh ≠ 0) (ht : th ≠ 0)
    (hnr : ∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1) (hspec : th ^ 2 = -(qh ^ n)⁻¹)
    {a b : ℤ} (heq : yEig qh th a = yEig qh th b) : a = b := by
  have hsame : ∀ x y : ℤ, qh ^ (-x) = qh ^ (-y) → x = y := by
    intro x y h
    by_contra hne
    have : qh ^ (y - x) = 1 := by
      rw [show y - x = -x - -y by omega, zpow_sub₀ hq, h, div_self (zpow_ne_zero _ hq)]
    exact zpow_ne_one_of_not_root hq hnr (by omega) this
  have hopp : ∀ x y : ℤ, th⁻¹ * qh ^ (-x) ≠ th * qh ^ (-y) := by
    intro x y h
    have h1 : th ^ 2 = qh ^ (y - x) := by
      have : th⁻¹ * qh ^ (-x) * (th * qh ^ y) = th * qh ^ (-y) * (th * qh ^ y) := by rw [h]
      have hL : th⁻¹ * qh ^ (-x) * (th * qh ^ y) = qh ^ (y - x) := by
        rw [show y - x = -x + y by omega, zpow_add₀ hq]
        field_simp [ht]
      have hR : th * qh ^ (-y) * (th * qh ^ y) = th ^ 2 := by
        rw [mul_mul_mul_comm, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one, sq]
      rw [hL, hR] at this
      exact this.symm
    have h2 : qh ^ (y - x + (n : ℤ)) = -1 := by
      rw [zpow_add₀ hq, zpow_natCast, ← h1, hspec, neg_mul, inv_mul_cancel₀ (pow_ne_zero n hq)]
    exact zpow_ne_neg_one_of_not_root hq h2ne hnr _ h2
  simp only [yEig] at heq
  split_ifs at heq with ha hb
  · exact hsame a b (mul_left_cancel₀ (inv_ne_zero ht) heq)
  · exact (hopp a b heq).elim
  · exact (hopp b a heq.symm).elim
  · exact hsame a b (mul_left_cancel₀ ht heq)

private lemma yEig_ne_neg_n_pos {K : Type*} [Field K] {qh th : K} {n : ℕ}
    (hq : qh ≠ 0) (ht : th ≠ 0)
    (hnr : ∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1) (hspec : th ^ 2 = (qh ^ n)⁻¹)
    {a : ℤ} (ha : a ≠ -(n : ℤ)) : yEig qh th a ≠ yEig qh th (-(n : ℤ)) := by
  have hnotpos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
  simp only [yEig, hnotpos, ite_false, neg_neg]
  split_ifs with hpos
  · intro heq
    have h1 : th ^ 2 = qh ^ (-(n : ℤ) - a) := by
      have hmul := congrArg (fun z => th * qh ^ (-(n : ℤ)) * z) heq
      have hL : th * qh ^ (-(n : ℤ)) * (th⁻¹ * qh ^ (-a)) = qh ^ (-(n : ℤ) - a) := by
        rw [show -(n : ℤ) - a = -(n : ℤ) + (-a) by omega, zpow_add₀ hq]
        field_simp [ht]
      have hR : th * qh ^ (-(n : ℤ)) * (th * qh ^ (n : ℤ)) = th ^ 2 := by
        rw [mul_mul_mul_comm, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one, sq]
      rw [hL, hR] at hmul
      exact hmul.symm
    have h2 : qh ^ (-a) = 1 := by
      have : qh ^ (-(n : ℤ) - a) * qh ^ (n : ℤ) = (qh ^ n)⁻¹ * qh ^ n := by
        rw [← h1, hspec, zpow_natCast]
      rw [← zpow_add₀ hq, show -(n : ℤ) - a + (n : ℤ) = -a by omega,
        inv_mul_cancel₀ (pow_ne_zero n hq)] at this
      exact this
    exact zpow_ne_one_of_not_root hq hnr (by omega) h2
  · intro heq
    have hqeq : qh ^ (-a) = qh ^ (n : ℤ) := mul_left_cancel₀ ht heq
    have h1 : qh ^ (-a - (n : ℤ)) = 1 := by
      rw [zpow_sub₀ hq, hqeq, div_self (zpow_ne_zero _ hq)]
    exact zpow_ne_one_of_not_root hq hnr (by omega) h1

/-! ### Part 4: Closed-form polynomial `closedNegMac` -/

private lemma reflS_closedNegMac {K : Type*} [Field K] {qh th sgn : K} {n : ℕ}
    (hq : qh ≠ 0) (hn : 0 < n) (hsgn : sgn = 1 ∨ (sgn = -1 ∧ Odd n))
    (hspec : th ^ 2 = -(sgn * (qh ^ n)⁻¹)) :
    (1 - th ^ 2 • mon (2 : ℤ)) * reflS (closedNegMac qh n sgn) =
      (mon (2 : ℤ) - th ^ 2 • (1 : LPoly K)) * closedNegMac qh n sgn := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | ⟨rfl, _⟩ <;> ring
  have hsgn_pow : sgn ^ (n - 1) = 1 := by
    rcases hsgn with rfl | ⟨rfl, ⟨k, hk⟩⟩
    · simp
    · rw [hk, show 2 * k + 1 - 1 = 2 * k by omega, pow_mul]; norm_num
  cases n with
  | zero => omega
  | succ m =>
    set f := fun j : ℕ =>
      (1 : LPoly K) + (sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ))) • mon (2 : ℤ)
    have hclosed : closedNegMac qh (m + 1) sgn =
        mon (-((m + 1 : ℕ) : ℤ)) * ((∏ j ∈ Finset.range m, f j) * f m) := by
      simp only [closedNegMac, Nat.cast_add, Nat.cast_one, Finset.prod_range_succ, f]
    have hfm : f m = 1 - th ^ 2 • mon (2 : ℤ) := by
      simp only [f]
      have hexp : ((m + 1 : ℤ) - 2 - 2 * (m : ℤ)) = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, hspec, neg_smul, sub_neg_eq_add]
    have hsfm : mon (2 : ℤ) * reflS (f m) = mon (2 : ℤ) - th ^ 2 • (1 : LPoly K) := by
      rw [hfm, map_sub, map_smul, reflS_one, reflS_mon, mul_sub, mul_one, mul_smul_comm,
        mon_mul_neg]
    have hsm : reflS (closedNegMac qh (m + 1) sgn) =
        mon (-((m + 1 : ℕ) : ℤ)) *
          ((∏ j ∈ Finset.range m, (mon (2 : ℤ) * reflS (f j))) * (mon (2 : ℤ) * reflS (f m))) := by
      rw [hclosed, reflS_mul, reflS_mul, reflS_mon, reflS_prod, neg_neg]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hpow : (mon (2 : ℤ) : LPoly K) ^ m * mon (2 : ℤ) = mon (2 * (m + 1 : ℤ)) := by
        have hgen : ∀ k : ℕ,
            (mon (2 : ℤ) : LPoly K) ^ k * mon (2 : ℤ) = mon (2 * (k + 1 : ℤ)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, mul_assoc, ← mul_assoc ((mon (2 : ℤ) : LPoly K) ^ k), ih, mon_mul]
            exact congrArg mon (by omega)
        exact hgen m
      have hcombine : mon (-((m + 1 : ℕ) : ℤ)) * ((mon (2 : ℤ) : LPoly K) ^ m * mon (2 : ℤ)) =
          mon ((m + 1 : ℕ) : ℤ) := by
        rw [hpow, mon_mul]; congr 1; omega
      calc mon ((m + 1 : ℕ) : ℤ) * ((∏ x ∈ Finset.range m, reflS (f x)) * reflS (f m))
          = (mon (-((m + 1 : ℕ) : ℤ)) * ((mon (2 : ℤ)) ^ m * mon (2 : ℤ))) *
              ((∏ x ∈ Finset.range m, reflS (f x)) * reflS (f m)) := by rw [hcombine]
        _ = mon (-((m + 1 : ℕ) : ℤ)) *
              (((mon (2 : ℤ)) ^ m * ∏ x ∈ Finset.range m, reflS (f x)) *
                (mon (2 : ℤ) * reflS (f m))) := by ring
    have hprod_eq : ∏ j ∈ Finset.range m, (mon (2 : ℤ) * reflS (f j)) =
        ∏ j ∈ Finset.range m, f j := by
      have hfac : ∀ j ∈ Finset.range m,
          mon (2 : ℤ) * reflS (f j) =
            (sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ))) • f (m - 1 - j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        simp only [f, map_add, map_smul, reflS_one, reflS_mon, mul_add, mul_one, mul_smul_comm,
          mon_mul_neg, smul_add, smul_smul]
        rw [add_comm]
        congr 1
        have hexp : ((m + 1 : ℤ) - 2 - 2 * (j : ℤ)) +
            ((m + 1 : ℤ) - 2 - 2 * ((m - 1 - j : ℕ) : ℤ)) = 0 := by omega
        have hc : sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ)) *
            (sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * ((m - 1 - j : ℕ) : ℤ))) = 1 := by
          calc sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ)) *
                (sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * ((m - 1 - j : ℕ) : ℤ)))
              = (sgn * sgn) * (qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ)) *
                  qh ^ ((m + 1 : ℤ) - 2 - 2 * ((m - 1 - j : ℕ) : ℤ))) := by ring
            _ = 1 := by rw [hsgn_sq, ← zpow_add₀ hq, hexp, zpow_zero, mul_one]
        rw [hc, one_smul]
      rw [Finset.prod_congr rfl hfac]
      have hsmul_prod :
          ∏ j ∈ Finset.range m,
            (sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ))) • f (m - 1 - j) =
          (∏ j ∈ Finset.range m, (sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ)))) •
            ∏ j ∈ Finset.range m, f (m - 1 - j) := by
        clear hfac hclosed hfm hsfm hsm
        induction Finset.range m using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, ih, smul_mul_smul_comm]
      rw [hsmul_prod]
      have hscal : ∏ j ∈ Finset.range m, (sgn * qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ))) = 1 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        have hs1 : sgn ^ m = 1 := by simpa using hsgn_pow
        have hqsum : ∑ j ∈ Finset.range m, ((m + 1 : ℤ) - 2 - 2 * (j : ℤ)) = 0 := by
          have hgen : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((k + 1 : ℤ) - 2 - 2 * (j : ℤ)) = 0 := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ]
              have hadd : ∑ j ∈ Finset.range k, (((k + 1 : ℕ) : ℤ) + 1 - 2 - 2 * (j : ℤ)) =
                  (∑ j ∈ Finset.range k, ((k : ℤ) + 1 - 2 - 2 * (j : ℤ))) + (k : ℤ) := by
                calc ∑ j ∈ Finset.range k, (((k + 1 : ℕ) : ℤ) + 1 - 2 - 2 * (j : ℤ))
                    = ∑ j ∈ Finset.range k, (((k : ℤ) + 1 - 2 - 2 * (j : ℤ)) + 1) :=
                        Finset.sum_congr rfl fun j _ => by omega
                  _ = (∑ j ∈ Finset.range k, ((k : ℤ) + 1 - 2 - 2 * (j : ℤ))) +
                        ∑ _j ∈ Finset.range k, (1 : ℤ) := Finset.sum_add_distrib
                  _ = _ := by simp
              rw [hadd, ih]; omega
          exact hgen m
        have hq1 : ∏ j ∈ Finset.range m, qh ^ ((m + 1 : ℤ) - 2 - 2 * (j : ℤ)) = 1 := by
          have : ∀ s : Finset ℕ, ∀ e : ℕ → ℤ,
              ∏ j ∈ s, qh ^ e j = qh ^ (∑ j ∈ s, e j) := by
            intro s e
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hq]
          rw [this, hqsum, zpow_zero]
        rw [hs1, hq1, mul_one]
      rw [hscal, one_smul, Finset.prod_range_reflect]
    rw [hsm, hprod_eq, hclosed, hsfm, hfm]
    ring

private lemma piOp_closedNegMac {K : Type*} [Field K] {qh sgn : K} {n : ℕ}
    (hq : qh ≠ 0) (hsgn : sgn = 1 ∨ sgn = -1) :
    piOp qh (closedNegMac qh n sgn) = sgn ^ n • closedNegMac qh n sgn := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
  set f := fun j : ℕ =>
    (1 : LPoly K) + (sgn * qh ^ ((n : ℤ) - 2 - 2 * (j : ℤ))) • mon (2 : ℤ)
  have hclosed : closedNegMac qh n sgn = mon (-(n : ℤ)) * ∏ j ∈ Finset.range n, f j := rfl
  rw [hclosed, piOp_mul hq, piOp_mon, neg_neg, piOp_prod hq]
  have hfac : ∀ j ∈ Finset.range n,
      mon (2 : ℤ) * piOp qh (f j) =
        (sgn * qh ^ ((n : ℤ) - 2 * (j : ℤ))) • f (n - 1 - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [f, map_add, map_smul, piOp_one, piOp_mon, smul_smul, mul_add, mul_one,
      mul_smul_comm, mon_mul_neg, smul_add]
    rw [add_comm]
    have h1 : sgn * qh ^ ((n : ℤ) - 2 - 2 * (j : ℤ)) * qh ^ (2 : ℤ) =
        sgn * qh ^ ((n : ℤ) - 2 * (j : ℤ)) := by
      rw [mul_assoc, ← zpow_add₀ hq]; congr 2; omega
    have h2 : sgn * qh ^ ((n : ℤ) - 2 * (j : ℤ)) *
        (sgn * qh ^ ((n : ℤ) - 2 - 2 * ((n - 1 - j : ℕ) : ℤ))) = 1 := by
      have hexp : ((n : ℤ) - 2 * (j : ℤ)) +
          ((n : ℤ) - 2 - 2 * ((n - 1 - j : ℕ) : ℤ)) = 0 := by omega
      calc sgn * qh ^ ((n : ℤ) - 2 * (j : ℤ)) *
            (sgn * qh ^ ((n : ℤ) - 2 - 2 * ((n - 1 - j : ℕ) : ℤ)))
          = (sgn * sgn) * (qh ^ ((n : ℤ) - 2 * (j : ℤ)) *
              qh ^ ((n : ℤ) - 2 - 2 * ((n - 1 - j : ℕ) : ℤ))) := by ring
        _ = 1 := by rw [hsgn_sq, ← zpow_add₀ hq, hexp, zpow_zero, mul_one]
    congr 1
    · rw [h1]
    · rw [h2, one_smul]
  have hpow : (mon (2 : ℤ) : LPoly K) ^ n = mon (2 * (n : ℤ)) := by
    have hgen : ∀ k : ℕ, (mon (2 : ℤ) : LPoly K) ^ k = mon (2 * (k : ℤ)) := by
      intro k
      induction k with
      | zero => simp [mon_zero]
      | succ k ih => rw [pow_succ, ih, mon_mul]; exact congrArg mon (by omega)
    exact hgen n
  have hpull : mon (n : ℤ) * ∏ j ∈ Finset.range n, piOp qh (f j) =
      mon (-(n : ℤ)) * ∏ j ∈ Finset.range n, (mon (2 : ℤ) * piOp qh (f j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hpow, ← mul_assoc,
      mon_mul]
    congr 1; congr 1; omega
  rw [smul_mul_assoc, hpull, Finset.prod_congr rfl hfac]
  have hsmul_prod :
      ∏ j ∈ Finset.range n, (sgn * qh ^ ((n : ℤ) - 2 * (j : ℤ))) • f (n - 1 - j) =
        (∏ j ∈ Finset.range n, (sgn * qh ^ ((n : ℤ) - 2 * (j : ℤ)))) •
          ∏ j ∈ Finset.range n, f (n - 1 - j) := by
    clear hfac hpull hclosed
    induction Finset.range n using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, ih, smul_mul_smul_comm]
  rw [hsmul_prod, Finset.prod_range_reflect, mul_smul_comm, smul_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]
  have hqprod : ∏ j ∈ Finset.range n, qh ^ ((n : ℤ) - 2 * (j : ℤ)) = qh ^ (n : ℤ) := by
    have hzp : ∀ s : Finset ℕ, ∀ e : ℕ → ℤ, ∏ j ∈ s, qh ^ e j = qh ^ (∑ j ∈ s, e j) := by
      intro s e
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hq]
    rw [hzp]
    congr 1
    have hgen : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((k : ℤ) - 2 * (j : ℤ)) = (k : ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hadd : ∑ j ∈ Finset.range k, (((k + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) =
            (∑ j ∈ Finset.range k, ((k : ℤ) - 2 * (j : ℤ))) + (k : ℤ) := by
          calc ∑ j ∈ Finset.range k, (((k + 1 : ℕ) : ℤ) - 2 * (j : ℤ))
              = ∑ j ∈ Finset.range k, (((k : ℤ) - 2 * (j : ℤ)) + 1) :=
                  Finset.sum_congr rfl fun j _ => by omega
            _ = (∑ j ∈ Finset.range k, ((k : ℤ) - 2 * (j : ℤ))) +
                  ∑ _j ∈ Finset.range k, (1 : ℤ) := Finset.sum_add_distrib
            _ = _ := by simp
        rw [hadd, ih]; omega
    exact hgen n
  rw [hqprod]
  have hscal : qh ^ (-(n : ℤ)) * (sgn ^ n * qh ^ (n : ℤ)) = sgn ^ n := by
    rw [mul_left_comm, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one]
  rw [hscal]

private lemma demazureT_closedNegMac {K : Type*} [Field K] {qh th sgn : K} {n : ℕ}
    (hq : qh ≠ 0) (ht : th ≠ 0) (hn : 0 < n)
    (hsgn : sgn = 1 ∨ (sgn = -1 ∧ Odd n))
    (hspec : th ^ 2 = -(sgn * (qh ^ n)⁻¹)) :
    demazureT th (closedNegMac qh n sgn) = (-th⁻¹) • closedNegMac qh n sgn := by
  set e : LPoly K := closedNegMac qh n sgn
  have h1 : (1 - th ^ 2 • mon (2 : ℤ) : LPoly K) ≠ 0 := one_sub_smul_mon2_ne_zero _
  have h2 : (mon (2 : ℤ) - 1 : LPoly K) ≠ 0 := mon2_sub_one_ne_zero
  apply lpoly_mul_cancel_left (mul_ne_zero h1 h2)
  have hs := reflS_closedNegMac hq hn hsgn hspec
  calc (1 - th ^ 2 • mon 2) * (mon 2 - 1) * demazureT th e
      = (1 - th ^ 2 • mon 2) * ((mon 2 - 1) * demazureT th e) := by ring
    _ = (1 - th ^ 2 • mon 2) *
          ((th • mon 2 - th⁻¹ • 1) * reflS e - (th - th⁻¹) • e) := by rw [dl_mul]
    _ = (th • mon 2 - th⁻¹ • 1) * ((1 - th ^ 2 • mon 2) * reflS e) -
          (th - th⁻¹) • ((1 - th ^ 2 • mon 2) * e) := by rw [mul_sub, mul_smul_comm]; ring_nf
    _ = (th • mon 2 - th⁻¹ • 1) * ((mon 2 - th ^ 2 • 1) * e) -
          (th - th⁻¹) • ((1 - th ^ 2 • mon 2) * e) := by rw [hs]
    _ = (1 - th ^ 2 • mon 2) * (mon 2 - 1) * ((-th⁻¹) • e) := by
        simp only [Algebra.smul_def, map_neg, map_sub, map_pow]
        have hth : algebraMap K (LPoly K) th * algebraMap K (LPoly K) th⁻¹ - 1 = 0 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one, sub_self]
        linear_combination e * algebraMap K (LPoly K) th * (1 - mon (2 : ℤ) ^ 2) * hth

private lemma prod_one_add_mon2_props {K : Type*} [Field K] :
    ∀ (m : ℕ) (c : ℕ → K), (∀ j < m, c j ≠ 0) →
      let p : LPoly K := ∏ j ∈ Finset.range m, (1 + c j • mon (2 : ℤ))
      p.coeff 0 = 1 ∧ p.coeff (2 * (m : ℤ)) ≠ 0 ∧
        ∀ j : ℤ, p.coeff j ≠ 0 → 0 ≤ j ∧ j ≤ 2 * (m : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro c _
    refine ⟨by simp, by simp, fun j hj => ?_⟩
    by_contra h
    rw [Finset.prod_range_zero, lpoly_coeff_one, if_neg] at hj
    · exact hj rfl
    · omega
  | succ k ih =>
    intro c hc
    obtain ⟨h0, htop, hsupp⟩ := ih c (fun j hj => hc j (by omega))
    set pk : LPoly K := ∏ j ∈ Finset.range k, (1 + c j • mon (2 : ℤ))
    set p : LPoly K := pk * (1 + c k • mon (2 : ℤ))
    have hp_eq : (∏ j ∈ Finset.range (k + 1), (1 + c j • mon (2 : ℤ))) = p :=
      Finset.prod_range_succ _ k
    have hcoeff : ∀ j : ℤ, p.coeff j = pk.coeff j + c k * pk.coeff (j - 2) := by
      intro j
      change (pk * (1 + c k • mon (2 : ℤ))).coeff j = _
      rw [mul_add, mul_one, mul_smul_comm, mul_comm pk (mon 2), lpoly_coeff_add,
        lpoly_coeff_smul, mon_mul_coeff]
    have hneg2 : pk.coeff (-2) = 0 := by
      by_contra h; have := (hsupp (-2) h).1; omega
    have hgt : pk.coeff (2 * ((k + 1 : ℕ) : ℤ)) = 0 := by
      by_contra h; have := (hsupp _ h).2; omega
    dsimp only
    rw [hp_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcoeff, zero_sub, hneg2, h0, mul_zero, add_zero]
    · rw [hcoeff, hgt, zero_add, show 2 * ((k + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) by omega]
      exact mul_ne_zero (hc k (by omega)) htop
    · intro j hj
      rw [hcoeff] at hj
      by_cases h1 : pk.coeff j ≠ 0
      · have := hsupp j h1; omega
      · push Not at h1
        have h2 : pk.coeff (j - 2) ≠ 0 := by
          intro h; apply hj; rw [h1, h, mul_zero, add_zero]
        have := hsupp (j - 2) h2; omega

private lemma closedNegMac_isNSMacdonald {K : Type*} [Field K] {qh th sgn : K} {n : ℕ}
    (hq : qh ≠ 0) (ht : th ≠ 0) (hn : 0 < n)
    (hsgn : sgn = 1 ∨ (sgn = -1 ∧ Odd n))
    (hspec : th ^ 2 = -(sgn * (qh ^ n)⁻¹)) :
    IsNSMacdonald qh th (-(n : ℤ)) (closedNegMac qh n sgn) := by
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | ⟨rfl, _⟩ <;> norm_num
  have hsgn_or : sgn = 1 ∨ sgn = -1 := hsgn.imp id And.left
  have hpp := prod_one_add_mon2_props n
    (fun j => sgn * qh ^ ((n : ℤ) - 2 - 2 * (j : ℤ)))
    (fun j _ => mul_ne_zero hsgn_ne (zpow_ne_zero _ hq))
  obtain ⟨hp0, _, hpsupp⟩ := hpp
  set p : LPoly K :=
    ∏ j ∈ Finset.range n, (1 + (sgn * qh ^ ((n : ℤ) - 2 - 2 * (j : ℤ))) • mon (2 : ℤ))
  have he : closedNegMac qh n sgn = mon (-(n : ℤ)) * p := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [he, mon_mul_coeff, show -(n : ℤ) - -(n : ℤ) = 0 by omega, hp0]
  · intro j hj
    rw [he, mon_mul_coeff] at hj
    have hb := hpsupp (j - -(n : ℤ)) hj
    exact cherednikRank_le_neg_of_abs_le (by omega) (by omega)
  · simp only [cherednikY, LinearMap.comp_apply, demazureT_closedNegMac hq ht hn hsgn hspec,
      map_smul, piOp_closedNegMac hq hsgn_or, smul_smul]
    congr 1
    have hnotpos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
    simp only [yEig, hnotpos, ite_false, neg_neg, zpow_natCast]
    have hsp : sgn ^ n = sgn := by
      rcases hsgn with rfl | ⟨rfl, ⟨k, hk⟩⟩
      · simp
      · rw [hk, pow_add, pow_mul]; norm_num
    rw [hsp]
    have hqn : qh ^ n ≠ 0 := pow_ne_zero n hq
    have hsq : th * th = -(sgn * (qh ^ n)⁻¹) := by rwa [← sq]
    have hmul : th * qh ^ n * th = -sgn := by
      calc th * qh ^ n * th = (th * th) * qh ^ n := by ring
        _ = -(sgn * (qh ^ n)⁻¹) * qh ^ n := by rw [hsq]
        _ = -sgn := by field_simp [hqn]
    apply mul_left_cancel₀ ht
    calc th * (-th⁻¹ * sgn) = -(th * th⁻¹) * sgn := by ring
      _ = -sgn := by rw [mul_inv_cancel₀ ht, neg_one_mul]
      _ = th * (th * qh ^ n) := by linear_combination -hmul

private lemma reflS_eq_self_imp_T {K : Type*} [Field K] {th : K} {f : LPoly K}
    (hs : reflS f = f) : demazureT th f = th • f := by
  apply lpoly_mul_cancel_left mon2_sub_one_ne_zero
  rw [dl_formula, hs, sub_self, smul_zero, add_zero, mul_smul_comm]

private lemma not_star_star {K : Type*} [Field K] {qh th : K} {n : ℕ} {f : LPoly K}
    (_hq : qh ≠ 0) (ht : th ≠ 0) (hn : 0 < n)
    (hnr : ∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1)
    (htsq : th ^ 2 = -(qh ^ n)⁻¹ ∨ th ^ 2 = (qh ^ n)⁻¹)
    (hf0 : f ≠ 0) (hTf : demazureT th f = (-th⁻¹) • f) :
    demazureT th f ≠ th • f ∧ reflS f ≠ f := by
  have hne : demazureT th f ≠ th • f := by
    intro heq
    rw [hTf] at heq
    have hscal : (-th⁻¹ - th) • f = 0 := by rw [sub_smul, heq, sub_self]
    have h0 : -th⁻¹ - th = 0 := (smul_eq_zero.mp hscal).resolve_right hf0
    have hth2 : th ^ 2 = -1 := by
      have := congrArg (fun z => z * th) h0
      simp only [zero_mul, sub_mul, neg_mul, inv_mul_cancel₀ ht, ← sq] at this
      linear_combination -this
    have hq4 : (qh ^ 2) ^ n = 1 := by
      have hsq : (th ^ 2) ^ 2 = 1 := by rw [hth2]; norm_num
      rcases htsq with h | h <;> rw [h] at hsq
      · rw [neg_sq, inv_pow, ← pow_mul, mul_comm, pow_mul] at hsq
        exact inv_eq_one.mp hsq
      · rw [inv_pow, ← pow_mul, mul_comm, pow_mul] at hsq
        exact inv_eq_one.mp hsq
    exact hnr n hn hq4
  exact ⟨hne, fun hs => hne (reflS_eq_self_imp_T hs)⟩

/-! ### Part 5: Intertwiners `B_n` and `B_{-n}` at `t = -q^(-n/2)` -/

private lemma intertwinerB_spec_neg {K : Type*} [Field K] {qh th : K} {n : ℕ}
    (hq : qh ≠ 0) (ht : th ≠ 0) (hn : 0 < n)
    (hnr : ∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1)
    (hspec : th ^ 2 = -(qh ^ n)⁻¹) :
    intertwinerBPos qh th n = th • (demazureT th - th • LinearMap.id) ∧
    intertwinerBNeg qh th n = th • (demazureT th + th⁻¹ • LinearMap.id) := by
  have _hqn : qh ^ n ≠ 0 := pow_ne_zero n hq
  have hq2n : (qh ^ 2) ^ n = (th ^ 2)⁻¹ ^ 2 := by
    have : qh ^ n = -(th ^ 2)⁻¹ := by
      rw [hspec, inv_neg, inv_inv, neg_neg]
    rw [← pow_mul, mul_comm 2 n, pow_mul, this, neg_sq]
  have ht2_ne : th ^ 2 ≠ 1 := by
    intro h
    have : (qh ^ 2) ^ n = 1 := by rw [hq2n, h]; norm_num
    exact hnr n hn this
  have ht2_ne0 : th ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hinv_ne : (th ^ 2)⁻¹ ≠ 1 := fun h => ht2_ne (inv_eq_one.mp h)
  have hc1 : (th - th⁻¹) / (th ^ 2 * (qh ^ 2) ^ n - 1) = -th := by
    have hd : th ^ 2 * (qh ^ 2) ^ n - 1 = (th ^ 2)⁻¹ - 1 := by
      rw [hq2n]; field_simp [ht2_ne0]
    rw [hd]
    have hd0 : (th ^ 2)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hinv_ne
    field_simp [ht, hd0]
    ring
  have hc2 : (th - th⁻¹) / ((th ^ 2)⁻¹ * ((qh ^ 2) ^ n)⁻¹ - 1) = th⁻¹ := by
    have hd : (th ^ 2)⁻¹ * ((qh ^ 2) ^ n)⁻¹ - 1 = th ^ 2 - 1 := by
      rw [hq2n]; field_simp [ht2_ne0]
    rw [hd]
    have hd0 : th ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht2_ne
    field_simp [ht, hd0]
  constructor
  · rw [intertwinerBPos, hc1]; ext x; simp [sub_eq_add_neg]
  · simp only [intertwinerBNeg, hc2]

private lemma demazureT_rank_bound {K : Type*} [Field K] (th : K) (m : ℤ) :
    ∀ j : ℤ, (demazureT th (mon m)).coeff j ≠ 0 →
      cherednikRank j ≤ cherednikRank (-(m.natAbs : ℤ)) := by
  cases m with
  | ofNat k =>
    cases k with
    | zero =>
      intro j hj
      rw [demazureT, lpolyLin_mon] at hj
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.natAbs_zero, neg_zero] at hj ⊢
      change (th • (1 : LPoly K)).coeff j ≠ 0 at hj
      rw [lpoly_coeff_smul, lpoly_coeff_one] at hj
      by_cases h0 : (0 : ℤ) = j
      · rw [← h0]
      · simp [h0] at hj
    | succ k =>
      intro j hj
      change cherednikRank j ≤ cherednikRank (-((k + 1 : ℕ) : ℤ))
      rw [Int.ofNat_eq_natCast, demazureT_mon_pos] at hj
      by_contra hgt
      push Not at hgt
      apply hj
      rw [lpoly_coeff_sub, lpoly_coeff_smul, mon_coeff, if_neg, mul_zero, zero_sub, neg_eq_zero,
        lpoly_coeff_smul, lpoly_coeff_sum]
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [mon_coeff, if_neg]
        intro heq; subst heq
        have := cherednikRank_le_neg_of_abs_le (n := k + 1) (j := 2 * (i : ℤ) + 2 - (k + 1 : ℤ))
          (by omega) (by omega)
        omega
      · intro heq; rw [heq] at hgt; omega
  | negSucc k =>
    intro j hj
    rw [demazureT, lpolyLin_mon] at hj
    simp only [Int.natAbs_negSucc, Nat.succ_eq_add_one, demazureTBasis] at hj ⊢
    by_contra hgt
    push Not at hgt
    apply hj
    rw [lpoly_coeff_add, lpoly_coeff_smul, mon_coeff, if_neg, mul_zero, zero_add,
      lpoly_coeff_smul, lpoly_coeff_sum]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [mon_coeff, if_neg]
      intro heq; subst heq
      have := cherednikRank_le_neg_of_abs_le (n := k + 1) (j := 2 * (i : ℤ) - (k + 1 : ℤ))
        (by omega) (by omega)
      omega
    · intro heq; subst heq
      have := cherednikRank_le_neg_of_abs_le (n := k + 1) (j := (k : ℤ) + 1)
        (by omega) (by omega)
      omega

private lemma intertwinerBPos_apply_en {K : Type*} [Field K] {qh th : K} {n : ℕ}
    (hq : qh ≠ 0) (ht : th ≠ 0) (hn : 0 < n) (hspec : th ^ 2 = -(qh ^ n)⁻¹)
    {en : LPoly K} (hen : IsNSMacdonald qh th (n : ℤ) en) :
    IsNSMacdonald qh th (-(n : ℤ)) (th • (demazureT th en - th • en)) := by
  have hlam : yEig qh th (n : ℤ) = -th := by
    have hpos : (0 : ℤ) < (n : ℤ) := by omega
    simp only [yEig, hpos, ite_true, zpow_neg, zpow_natCast]
    have : (qh ^ n)⁻¹ = -(th ^ 2) := by linear_combination hspec
    rw [this]; field_simp [ht]
  have hlam_neg : yEig qh th (-(n : ℤ)) = -th⁻¹ := by
    have hnotpos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
    simp only [yEig, hnotpos, ite_false, neg_neg, zpow_natCast]
    have : qh ^ n = -(th ^ 2)⁻¹ := by rw [hspec, inv_neg, inv_inv, neg_neg]
    rw [this]; field_simp [ht]
  have hYT : cherednikY qh th (demazureT th en) =
      (th - th⁻¹) • cherednikY qh th en + demazureT th (cherednikYInv qh th en) := by
    simp only [cherednikY, LinearMap.comp_apply, demazureT_sq ht, map_add, map_smul,
      cherednikYInv, demazureT_TInv ht]
  have hYInv_en : cherednikYInv qh th en = (-th⁻¹) • en := by
    have h1 := congrArg (cherednikYInv qh th) hen.2.2
    rw [cherednikYInv_Y hq ht, map_smul, hlam] at h1
    have h2 := congrArg (fun x => (-th⁻¹) • x) h1
    simp only [smul_smul] at h2
    have hc : -th⁻¹ * -th = 1 := by field_simp [ht]
    rw [hc, one_smul] at h2
    exact h2.symm
  have hrank_lt : ∀ j : ℤ, cherednikRank j < cherednikRank (n : ℤ) →
      cherednikRank (-(j.natAbs : ℤ)) < cherednikRank (-(n : ℤ)) := by
    intro j hj
    have hjabs : j.natAbs < n := by
      by_contra hge
      push Not at hge
      cases n with
      | zero => omega
      | succ k =>
        cases j with
        | ofNat i =>
          cases i with
          | zero => simp [cherednikRank] at hj hge
          | succ i => simp [cherednikRank] at hj hge; omega
        | negSucc i =>
          simp [cherednikRank] at hj hge; omega
    apply cherednikRank_le_of_natAbs_lt
    rw [Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hjabs
  have hT_coeff : (demazureT th en).coeff (-(n : ℤ)) = th⁻¹ := by
    conv_lhs => rw [lpoly_eq_sum en, map_sum]
    rw [lpoly_coeff_sum]
    have hterm : ∀ j ∈ en.coeff.support,
        (demazureT th (en.coeff j • mon j)).coeff (-(n : ℤ)) =
          if j = (n : ℤ) then th⁻¹ else 0 := by
      intro j hj
      rw [map_smul, lpoly_coeff_smul]
      split_ifs with hjn
      · subst hjn
        rw [hen.1, one_mul]
        cases n with
        | zero => omega
        | succ k =>
          rw [demazureT_mon_pos, lpoly_coeff_sub, lpoly_coeff_smul, mon_coeff, if_pos rfl,
            mul_one, lpoly_coeff_smul, lpoly_coeff_sum]
          have hz : ∀ i ∈ Finset.range k,
              (mon (2 * (i : ℤ) + 2 - (k + 1 : ℤ)) : LPoly K).coeff (-((k + 1 : ℕ) : ℤ)) = 0 := by
            intro i hi; rw [Finset.mem_range] at hi; rw [mon_coeff, if_neg]; omega
          rw [Finset.sum_eq_zero hz, mul_zero, sub_zero]
      · have hle : cherednikRank j ≤ cherednikRank (n : ℤ) :=
          hen.2.1 j (Finsupp.mem_support_iff.mp hj)
        have hlt : cherednikRank j < cherednikRank (n : ℤ) :=
          lt_of_le_of_ne hle (fun heq => hjn (cherednikRank_injective heq))
        have h0 : (demazureT th (mon j)).coeff (-(n : ℤ)) = 0 := by
          by_contra hne
          have := demazureT_rank_bound th j (-(n : ℤ)) hne
          have := hrank_lt j hlt
          omega
        rw [h0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : (n : ℤ) ∈ en.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hen.1]; norm_num)
    simp [hmem]
  have hT_supp : ∀ j : ℤ, (demazureT th en).coeff j ≠ 0 →
      cherednikRank j ≤ cherednikRank (-(n : ℤ)) := by
    intro j hj
    by_contra hgt; push Not at hgt; apply hj
    rw [lpoly_eq_sum en, map_sum, lpoly_coeff_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, lpoly_coeff_smul]
    have hle : cherednikRank i ≤ cherednikRank (n : ℤ) := hen.2.1 i (Finsupp.mem_support_iff.mp hi)
    have h0 : (demazureT th (mon i)).coeff j = 0 := by
      by_contra hne
      have hb := demazureT_rank_bound th i j hne
      by_cases hin : i = (n : ℤ)
      · subst hin; simp at hb; omega
      · have := hrank_lt i (lt_of_le_of_ne hle (fun heq => hin (cherednikRank_injective heq)))
        omega
    rw [h0, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hen0 : en.coeff (-(n : ℤ)) = 0 := by
      by_contra hne
      have := hen.2.1 (-(n : ℤ)) hne
      have := cherednikRank_pos_lt_neg n hn
      omega
    rw [lpoly_coeff_smul, lpoly_coeff_sub, lpoly_coeff_smul, hT_coeff, hen0, mul_zero, sub_zero,
      mul_inv_cancel₀ ht]
  · intro j hj
    by_contra hgt; push Not at hgt; apply hj
    have h1 : (demazureT th en).coeff j = 0 := by
      by_contra hne; have := hT_supp j hne; omega
    have h2 : en.coeff j = 0 := by
      by_contra hne
      have := hen.2.1 j hne
      have := cherednikRank_pos_lt_neg n hn
      omega
    simp [h1, h2]
  · rw [map_smul, map_sub, map_smul, hYT, hen.2.2, hlam, hYInv_en, map_smul, hlam_neg]
    simp only [smul_smul, smul_sub, smul_add]
    apply lpoly_ext
    intro j
    simp only [lpoly_coeff_add, lpoly_coeff_sub, lpoly_coeff_smul]
    field_simp [ht]
    ring

/-! ### Part 6: DAHA-invariance of `(e_{-n})` and `finrank = 2 * n` -/

private lemma ideal_invariant_neg {K : Type*} [Field K] {qh th : K} {n : ℕ}
    (hq : qh ≠ 0) (ht : th ≠ 0) (hn : 0 < n) (hspec : th ^ 2 = -(qh ^ n)⁻¹)
    {f : LPoly K} (hf : f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K))) :
    demazureT th f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K)) ∧
    piOp qh f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K)) := by
  set e : LPoly K := closedNegMac qh n 1
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨g, rfl⟩ := hf
  constructor
  · rw [Ideal.mem_span_singleton]
    refine ⟨(-th⁻¹) • (g + (mon (2 : ℤ) - th ^ 2 • (1 : LPoly K)) * divDiff g), ?_⟩
    have h1 : (1 - th ^ 2 • mon (2 : ℤ) : LPoly K) ≠ 0 := one_sub_smul_mon2_ne_zero _
    have h2 : (mon (2 : ℤ) - 1 : LPoly K) ≠ 0 := mon2_sub_one_ne_zero
    apply lpoly_mul_cancel_left (mul_ne_zero h1 h2)
    have hse : (1 - th ^ 2 • mon (2 : ℤ)) * reflS e =
        (mon (2 : ℤ) - th ^ 2 • (1 : LPoly K)) * e :=
      reflS_closedNegMac hq hn (Or.inl rfl) (by simpa using hspec)
    have hsg : reflS g = g + (mon (2 : ℤ) - 1) * divDiff g := by
      have := divDiff_spec g; linear_combination -this
    calc (1 - th ^ 2 • mon 2) * (mon 2 - 1) * demazureT th (e * g)
        = (1 - th ^ 2 • mon 2) * ((mon 2 - 1) * demazureT th (e * g)) := by ring
      _ = (1 - th ^ 2 • mon 2) *
            ((th • mon 2 - th⁻¹ • 1) * (reflS e * reflS g) - (th - th⁻¹) • (e * g)) := by
          rw [dl_mul, reflS_mul]
      _ = (th • mon 2 - th⁻¹ • 1) * reflS g * ((1 - th ^ 2 • mon 2) * reflS e) -
            (th - th⁻¹) • ((1 - th ^ 2 • mon 2) * (e * g)) := by
          rw [mul_sub, mul_smul_comm]; ring_nf
      _ = (th • mon 2 - th⁻¹ • 1) * (g + (mon 2 - 1) * divDiff g) *
            ((mon 2 - th ^ 2 • 1) * e) -
            (th - th⁻¹) • ((1 - th ^ 2 • mon 2) * (e * g)) := by rw [hse, hsg]
      _ = (1 - th ^ 2 • mon 2) * (mon 2 - 1) *
            (e * ((-th⁻¹) • (g + (mon 2 - th ^ 2 • 1) * divDiff g))) := by
          simp only [Algebra.smul_def, map_neg, map_sub, map_pow]
          have hth : algebraMap K (LPoly K) th * algebraMap K (LPoly K) th⁻¹ - 1 = 0 := by
            rw [← map_mul, mul_inv_cancel₀ ht, map_one, sub_self]
          linear_combination
            e * algebraMap K (LPoly K) th *
              (g * (1 - mon (2 : ℤ) ^ 2) -
                divDiff g * mon (2 : ℤ) * (mon (2 : ℤ) - algebraMap K (LPoly K) th ^ 2) *
                  (mon (2 : ℤ) - 1)) * hth
  · rw [Ideal.mem_span_singleton]
    refine ⟨piOp qh g, ?_⟩
    rw [piOp_mul hq, piOp_closedNegMac hq (Or.inl rfl), one_pow, one_smul]

private lemma quotient_finrank_neg {K : Type} [Field K] {qh : K} {n : ℕ} (hq : qh ≠ 0) :
    Module.finrank K (LPoly K ⧸ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K))) = 2 * n := by
  set e : LPoly K := closedNegMac qh n 1
  set p : LPoly K :=
    ∏ j ∈ Finset.range n, (1 + ((1 : K) * qh ^ ((n : ℤ) - 2 - 2 * (j : ℤ))) • mon (2 : ℤ))
  have hpe : p = mon (n : ℤ) * e := by
    change p = mon (n : ℤ) * (mon (-(n : ℤ)) * p)
    rw [← mul_assoc, mon_mul_neg, one_mul]
  have hIeq : Ideal.span ({e} : Set (LPoly K)) = Ideal.span ({p} : Set (LPoly K)) := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨mon (-(n : ℤ)), by rw [hpe, mul_comm, ← mul_assoc, mon_neg_mul, one_mul]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨mon (n : ℤ), by rw [hpe, mul_comm]⟩
  obtain ⟨hp0, hptop, hpsupp⟩ := prod_one_add_mon2_props n
    (fun j => (1 : K) * qh ^ ((n : ℤ) - 2 - 2 * (j : ℤ)))
    (fun j _ => mul_ne_zero one_ne_zero (zpow_ne_zero _ hq))
  change p.coeff 0 = 1 at hp0
  change p.coeff (2 * (n : ℤ)) ≠ 0 at hptop
  change ∀ j : ℤ, p.coeff j ≠ 0 → 0 ≤ j ∧ j ≤ 2 * (n : ℤ) at hpsupp
  set I : Ideal (LPoly K) := Ideal.span ({e} : Set (LPoly K))
  have hp_mem : p ∈ I := by rw [hIeq]; exact Ideal.subset_span rfl
  let mk : LPoly K →ₗ[K] (LPoly K ⧸ I) := I.mkQ
  let v : Fin (2 * n) → (LPoly K ⧸ I) := fun i => mk (mon (i : ℤ))
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_mem : (∑ i : Fin (2 * n), c i • mon (i : ℤ)) ∈ I := by
      have : mk (∑ i : Fin (2 * n), c i • mon (i : ℤ)) = 0 := by
        simpa [mk, v, map_sum, map_smul] using hc
      exact (Submodule.Quotient.mk_eq_zero I).mp this
    set f : LPoly K := ∑ i : Fin (2 * n), c i • mon (i : ℤ)
    rw [hIeq, Ideal.mem_span_singleton] at hsum_mem
    obtain ⟨g, hfg⟩ := hsum_mem
    have hg0 : g = 0 := by
      by_contra hne
      have hsupp : g.coeff.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he; apply hne; apply lpoly_ext; intro j
        exact Finsupp.notMem_support_iff.mp (by rw [he]; simp)
      set m0 := g.coeff.support.min' hsupp
      set m1 := g.coeff.support.max' hsupp
      have hm0 : g.coeff m0 ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
      have hm1 : g.coeff m1 ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
      have hm0_le : m0 ≤ m1 := Finset.min'_le _ _ (Finset.max'_mem _ _)
      have hf_lo : f.coeff m0 ≠ 0 := by
        rw [hfg, mul_comm, lpoly_coeff_mul]
        have hterm : ∀ a ∈ g.coeff.support,
            g.coeff a * p.coeff (m0 - a) = if a = m0 then g.coeff m0 else 0 := by
          intro a ha
          split_ifs with ham
          · subst ham; rw [sub_self, hp0, mul_one]
          · have hlt : m0 < a := lt_of_le_of_ne (Finset.min'_le _ a ha) (Ne.symm ham)
            have : p.coeff (m0 - a) = 0 := by
              by_contra h; have := (hpsupp _ h).1; omega
            rw [this, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
          if_pos (Finset.min'_mem _ _)]
        exact hm0
      have hf_hi : f.coeff (m1 + 2 * (n : ℤ)) ≠ 0 := by
        rw [hfg, mul_comm, lpoly_coeff_mul]
        have hterm : ∀ a ∈ g.coeff.support,
            g.coeff a * p.coeff (m1 + 2 * (n : ℤ) - a) =
              if a = m1 then g.coeff m1 * p.coeff (2 * (n : ℤ)) else 0 := by
          intro a ha
          split_ifs with ham
          · subst ham; ring_nf
          · have hlt : a < m1 := lt_of_le_of_ne (Finset.le_max' _ a ha) ham
            have : p.coeff (m1 + 2 * (n : ℤ) - a) = 0 := by
              by_contra h; have := (hpsupp _ h).2; omega
            rw [this, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
          if_pos (Finset.max'_mem _ _)]
        exact mul_ne_zero hm1 hptop
      have hf_bound : ∀ j : ℤ, f.coeff j ≠ 0 → 0 ≤ j ∧ j < 2 * (n : ℤ) := by
        intro j hj
        by_contra hbad
        apply hj
        simp only [f, lpoly_coeff_sum, lpoly_coeff_smul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mon_coeff, if_neg]
        · simp
        · intro heq; apply hbad; omega
      have hb0 := hf_bound m0 hf_lo
      have hb1 := hf_bound (m1 + 2 * (n : ℤ)) hf_hi
      omega
    have hf0 : f = 0 := by rw [hfg, hg0, mul_zero]
    intro i
    have hi := congrArg (fun x : LPoly K => x.coeff (i : ℤ)) hf0
    simp only [f, lpoly_coeff_sum, lpoly_coeff_smul, mon_coeff, lpoly_coeff_zero, mul_ite,
      mul_one, mul_zero] at hi
    have huniq : ∀ j : Fin (2 * n), ((j : ℤ) = (i : ℤ)) ↔ j = i := fun j => by
      constructor
      · intro h; exact Fin.ext (by omega)
      · intro h; rw [h]
    simpa [huniq] using hi
  have hsp : Submodule.span K (Set.range v) = ⊤ := by
    have hnat : ∀ k : ℕ, mk (mon (k : ℤ)) ∈ Submodule.span K (Set.range v) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        by_cases hk : k < 2 * n
        · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
        · push Not at hk
          set q : LPoly K := mon (2 * (n : ℤ)) - (p.coeff (2 * (n : ℤ)))⁻¹ • p
          have hq_eq : mk (mon (k : ℤ)) = mk (mon ((k - 2 * n : ℕ) : ℤ) * q) := by
            apply (Submodule.Quotient.eq I).mpr
            have hdiff : mon (k : ℤ) - mon ((k - 2 * n : ℕ) : ℤ) * q =
                (p.coeff (2 * (n : ℤ)))⁻¹ • (mon ((k - 2 * n : ℕ) : ℤ) * p) := by
              simp only [q, mul_sub, mul_smul_comm, mon_mul]
              have : ((k - 2 * n : ℕ) : ℤ) + 2 * (n : ℤ) = (k : ℤ) := by omega
              rw [this]; abel
            rw [hdiff]
            rw [Algebra.smul_def]; exact I.mul_mem_left _ (I.mul_mem_left _ hp_mem)
          rw [hq_eq, lpoly_eq_sum (mon ((k - 2 * n : ℕ) : ℤ) * q), map_sum]
          refine Submodule.sum_mem _ fun j hj => ?_
          rw [map_smul]
          refine Submodule.smul_mem _ _ ?_
          have hne : (mon ((k - 2 * n : ℕ) : ℤ) * q).coeff j ≠ 0 :=
            Finsupp.mem_support_iff.mp hj
          rw [mon_mul_coeff] at hne
          set r := j - ((k - 2 * n : ℕ) : ℤ)
          have hr_lt : r < 2 * (n : ℤ) := by
            by_contra hge; push Not at hge; apply hne
            by_cases heq : r = 2 * (n : ℤ)
            · simp only [q, lpoly_coeff_sub, lpoly_coeff_smul, mon_coeff, heq, ite_true,
                inv_mul_cancel₀ hptop, sub_self]
            · have hp0' : p.coeff r = 0 := by
                by_contra h; have := (hpsupp r h).2; omega
              simp [q, mon_coeff, Ne.symm heq, hp0']
          have hr_ge : 0 ≤ r := by
            by_contra hlt; push Not at hlt; apply hne
            have hp0' : p.coeff r = 0 := by
              by_contra h; have := (hpsupp r h).1; omega
            have hm0' : (mon (2 * (n : ℤ)) : LPoly K).coeff r = 0 := by
              rw [mon_coeff, if_neg]; omega
            simp [q, hm0', hp0']
          have hj_nat : j = (j.toNat : ℤ) := by omega
          rw [hj_nat]
          exact ih j.toNat (by omega)
    have hneg : ∀ k : ℕ, mk (mon (Int.negSucc k)) ∈ Submodule.span K (Set.range v) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        set m' : ℤ := Int.negSucc k
        set q : LPoly K := 1 - p
        have hq_eq : mk (mon m') = mk (mon m' * q) := by
          apply (Submodule.Quotient.eq I).mpr
          have : mon m' - mon m' * q = mon m' * p := by
            simp only [q, mul_sub, mul_one]; abel
          rw [this]
          exact I.mul_mem_left _ hp_mem
        rw [hq_eq, lpoly_eq_sum (mon m' * q), map_sum]
        refine Submodule.sum_mem _ fun j hj => ?_
        rw [map_smul]; refine Submodule.smul_mem _ _ ?_
        have hne : (mon m' * q).coeff j ≠ 0 := Finsupp.mem_support_iff.mp hj
        rw [mon_mul_coeff] at hne
        have hpos : 0 < j - m' := by
          by_contra hle; push Not at hle; apply hne
          by_cases h0 : j - m' = 0
          · simp [q, h0, hp0]
          · have hpz : p.coeff (j - m') = 0 := by
              by_contra h; have := (hpsupp _ h).1; omega
            simp [q, lpoly_coeff_one, Ne.symm h0, hpz]
        by_cases hj0 : 0 ≤ j
        · rw [show j = (j.toNat : ℤ) by omega]; exact hnat j.toNat
        · push Not at hj0
          rw [show j = Int.negSucc (j.natAbs - 1) by omega]
          exact ih (j.natAbs - 1) (by omega)
    have hint : ∀ m : ℤ, mk (mon m) ∈ Submodule.span K (Set.range v) := by
      intro m
      cases m with
      | ofNat k => exact hnat k
      | negSucc k => exact hneg k
    rw [eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective I x
    change mk f ∈ _
    rw [lpoly_eq_sum f, map_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hint m)
  let B := Module.Basis.mk hli (le_of_eq hsp.symm)
  rw [Module.finrank, ← B.mk_eq_rank'', Cardinal.mk_fintype, Fintype.card_fin,
    Cardinal.toNat_natCast]

/-! ### Part 7: Assembly of both negative and positive specializations -/

private lemma part3_neg_spec (K : Type) [Field K] (qh th : K) (n : ℕ)
    (h2ne : (2 : K) ≠ 0) (hq : qh ≠ 0) (ht : th ≠ 0) (hn : 0 < n)
    (hnr : ∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1) (hspec : th ^ 2 = -(qh ^ n)⁻¹) :
    (∀ m : ℤ, ∃! f : LPoly K, IsNSMacdonald qh th m f) ∧
    intertwinerBPos qh th n = th • (demazureT th - th • LinearMap.id) ∧
    intertwinerBNeg qh th n = th • (demazureT th + th⁻¹ • LinearMap.id) ∧
    (∀ en en_neg : LPoly K,
      IsNSMacdonald qh th (n : ℤ) en →
      IsNSMacdonald qh th (-(n : ℤ)) en_neg →
      intertwinerBPos qh th n en = en_neg ∧
      intertwinerBNeg qh th n en_neg = 0 ∧
      en_neg = closedNegMac qh n 1 ∧
      demazureT th en_neg = (-th⁻¹) • en_neg ∧
      demazureT th en_neg ≠ th • en_neg ∧
      reflS en_neg ≠ en_neg ∧
      piOp qh en_neg = en_neg ∧
      demazureT0 qh th en_neg = (-th⁻¹) • en_neg) ∧
    (∀ f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K)),
      demazureT th f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K)) ∧
      piOp qh f ∈ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K))) ∧
    Module.finrank K (LPoly K ⧸ Ideal.span ({closedNegMac qh n 1} : Set (LPoly K))) =
      2 * n := by
  have hdist : ∀ m a : ℤ, cherednikRank a < cherednikRank m → yEig qh th a ≠ yEig qh th m := by
    intro m a hlt heq
    have := yEig_injective_neg h2ne hq ht hnr hspec heq
    subst this; omega
  obtain ⟨hBp, hBn⟩ := intertwinerB_spec_neg hq ht hn hnr hspec
  have hcm : IsNSMacdonald qh th (-(n : ℤ)) (closedNegMac qh n 1) :=
    closedNegMac_isNSMacdonald hq ht hn (Or.inl rfl) (by simpa using hspec)
  have hTcm : demazureT th (closedNegMac qh n 1) = (-th⁻¹) • closedNegMac qh n 1 :=
    demazureT_closedNegMac hq ht hn (Or.inl rfl) (by simpa using hspec)
  have hpicm : piOp qh (closedNegMac qh n 1) = closedNegMac qh n 1 := by
    rw [piOp_closedNegMac hq (Or.inl rfl), one_pow, one_smul]
  have hcm_ne : closedNegMac qh n 1 ≠ 0 := by
    intro h; have := hcm.1; rw [h, lpoly_coeff_zero] at this; exact zero_ne_one this
  obtain ⟨hTne, hsne⟩ := not_star_star hq ht hn hnr (Or.inl hspec) hcm_ne hTcm
  refine ⟨fun m => exists_unique_nsMacdonald qh th m (hdist m), hBp, hBn, ?_,
    fun f hf => ideal_invariant_neg hq ht hn hspec hf, quotient_finrank_neg hq⟩
  intro en en_neg hen hen_neg
  have heq_cm : en_neg = closedNegMac qh n 1 :=
    nsMacdonald_unique qh th (-(n : ℤ)) (hdist (-(n : ℤ))) hen_neg hcm
  have hBen : intertwinerBPos qh th n en = en_neg := by
    rw [hBp]
    exact nsMacdonald_unique qh th (-(n : ℤ)) (hdist (-(n : ℤ)))
      (intertwinerBPos_apply_en hq ht hn hspec hen) hen_neg
  have hTneg : demazureT th en_neg = (-th⁻¹) • en_neg := by rw [heq_cm, hTcm]
  have hpineg : piOp qh en_neg = en_neg := by rw [heq_cm, hpicm]
  have hBneg : intertwinerBNeg qh th n en_neg = 0 := by
    rw [hBn]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hTneg,
      neg_smul, neg_add_cancel, smul_zero]
  have hT0neg : demazureT0 qh th en_neg = (-th⁻¹) • en_neg := by
    simp only [demazureT0, LinearMap.comp_apply, hpineg, hTneg, map_smul]
  exact ⟨hBen, hBneg, heq_cm, hTneg, by rwa [heq_cm], by rwa [heq_cm], hpineg, hT0neg⟩

private lemma part4_pos_contrast (K : Type) [Field K] (qh th : K) (n : ℕ)
    (h2ne : (2 : K) ≠ 0) (hq : qh ≠ 0) (ht : th ≠ 0) (hn : 0 < n)
    (hnr : ∀ m : ℕ, 0 < m → (qh ^ 2) ^ m ≠ 1) (hspec : th ^ 2 = (qh ^ n)⁻¹) :
    (Odd n →
      (∃! f : LPoly K, IsNSMacdonald qh th (-(n : ℤ)) f) ∧
      IsNSMacdonald qh th (-(n : ℤ)) (closedNegMac qh n (-1)) ∧
      demazureT th (closedNegMac qh n (-1)) = (-th⁻¹) • closedNegMac qh n (-1) ∧
      demazureT th (closedNegMac qh n (-1)) ≠ th • closedNegMac qh n (-1) ∧
      reflS (closedNegMac qh n (-1)) ≠ closedNegMac qh n (-1) ∧
      piOp qh (closedNegMac qh n (-1)) = -closedNegMac qh n (-1) ∧
      piOp qh (closedNegMac qh n (-1)) ≠ closedNegMac qh n (-1)) ∧
    (∀ r : ℕ, 0 < r → n = 2 * r →
      yEig qh th (r : ℤ) = yEig qh th (-(r : ℤ)) ∧
      th ^ 2 * (qh ^ 2) ^ r - 1 = 0) := by
  constructor
  · intro hodd
    have hdist : ∀ a : ℤ, cherednikRank a < cherednikRank (-(n : ℤ)) →
        yEig qh th a ≠ yEig qh th (-(n : ℤ)) := fun a hlt =>
      yEig_ne_neg_n_pos hq ht hnr hspec (fun heq => by rw [heq] at hlt; omega)
    have hsp' : th ^ 2 = -((-1 : K) * (qh ^ n)⁻¹) := by simp [hspec]
    have hcm : IsNSMacdonald qh th (-(n : ℤ)) (closedNegMac qh n (-1)) :=
      closedNegMac_isNSMacdonald hq ht hn (Or.inr ⟨rfl, hodd⟩) hsp'
    have hTcm : demazureT th (closedNegMac qh n (-1)) = (-th⁻¹) • closedNegMac qh n (-1) :=
      demazureT_closedNegMac hq ht hn (Or.inr ⟨rfl, hodd⟩) hsp'
    have hcm_ne : closedNegMac qh n (-1) ≠ 0 := by
      intro h; have := hcm.1; rw [h, lpoly_coeff_zero] at this; exact zero_ne_one this
    obtain ⟨hTne, hsne⟩ := not_star_star hq ht hn hnr (Or.inr hspec) hcm_ne hTcm
    have hpi : piOp qh (closedNegMac qh n (-1)) = -closedNegMac qh n (-1) := by
      rw [piOp_closedNegMac hq (Or.inr rfl), Odd.neg_one_pow hodd, neg_one_smul]
    have hpine : piOp qh (closedNegMac qh n (-1)) ≠ closedNegMac qh n (-1) := by
      rw [hpi]
      intro h
      have h2f : (2 : K) • closedNegMac qh n (-1) = 0 := by
        rw [two_smul]; linear_combination -h
      exact h2ne ((smul_eq_zero.mp h2f).resolve_right hcm_ne)
    exact ⟨exists_unique_nsMacdonald qh th (-(n : ℤ)) hdist, hcm, hTcm, hTne, hsne, hpi, hpine⟩
  · intro r hr hnr_eq
    subst hnr_eq
    have hq2r : (qh ^ 2) ^ r = qh ^ (2 * r) := by rw [← pow_mul]
    have hden : th ^ 2 * (qh ^ 2) ^ r - 1 = 0 := by
      rw [hspec, hq2r, inv_mul_cancel₀ (pow_ne_zero (2 * r) hq), sub_self]
    have hpos : (0 : ℤ) < (r : ℤ) := by omega
    have hnotpos : ¬ ((0 : ℤ) < -(r : ℤ)) := by omega
    have heig : yEig qh th (r : ℤ) = yEig qh th (-(r : ℤ)) := by
      simp only [yEig, hpos, hnotpos, ite_true, ite_false, neg_neg, zpow_neg, zpow_natCast]
      have hqr : qh ^ r ≠ 0 := pow_ne_zero r hq
      apply mul_left_cancel₀ ht
      have hsq : th ^ 2 * qh ^ (2 * r) = 1 := by
        rw [← hq2r]; linear_combination hden
      have hqr2 : qh ^ r * qh ^ r = qh ^ (2 * r) := by rw [← pow_add]; congr 1; omega
      field_simp [ht, hqr]
      rw [← hqr2] at hsq
      linear_combination -hsq
    exact ⟨heig, hden⟩

end OMA.P_mo_234091

/-- Complete formal proof for MathOverflow 234091. -/
theorem OMA.solution : type_of% @OMA.S_mo_234091.main :=
  ⟨OMA.P_mo_234091.part1_log_param,
   fun _ _ qh th hq ht => OMA.P_mo_234091.part2_daha qh th hq ht,
   fun K _ qh th n h2 hq ht hn hnr hspec =>
     OMA.P_mo_234091.part3_neg_spec K qh th n h2 hq ht hn hnr hspec,
   fun K _ qh th n h2 hq ht hn hnr hspec =>
     OMA.P_mo_234091.part4_pos_contrast K qh th n h2 hq ht hn hnr hspec⟩
