import OMAStatements.S_mo_382740
import Mathlib.Tactic.Abel

/-!
# Proof of MathOverflow 382740: Computing `m_3` of an `Ext`-algebra

We prove all four parts of `OMA.S_mo_382740.main`:
1. Homotopy Transfer Theorem (Kadeishvili / HPL): strict associativity of `m₂` and the
   Stasheff `A_4` (Hochschild 3-cocycle) identity for `m₃` over any super DG-algebra and
   homotopy contraction.
2. Massey Product Theorem & Indeterminacy: cocycle property and exact Massey indeterminacy
   under change of bounding cochains `(u', v')`.
3. Gauge Stability: `δ_HH(f₂)` satisfies the Stasheff `A_4` cocycle identity for every
   parity-reversing `ℚ`-bilinear `f₂`, hence so does `m₃ + δ_HH(f₂)`.
4. Concrete Non-Formal `Ext`-Algebra (`R = ℚ[x]/(x³)`): verification of all DGA, strong
   deformation retract, and side-condition axioms for `PeriodicEnd3`, explicit computation
   `m₂(y, y) = 0`, `m₃(y, y, y) = -z ≠ 0`, and non-vanishing of `[m₃] ∈ HH³`.
-/

namespace OMA.P_mo_382740

open OMA.S_mo_382740

/-! ### Section 1: Part (1) — Homotopy Transfer Theorem (`m₂` assoc & Stasheff `A_4`) -/

section HomotopyTransferProof

variable {A H : Type} [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
variable (σ : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A)
variable (σH : H →ₗ[ℚ] H) (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A)

private lemma d_mul_i (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h) (a b : H) :
    d (i a * i b) = 0 := by
  rw [hDGA.2.2.2, hC.2.2.1 a, hC.2.2.1 b, zero_mul, mul_zero, add_zero]

private lemma i_m2_eq (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h) (a b : H) :
    i (transferredM2 i p a b) = i a * i b - d (h (i a * i b)) := by
  have hht := hC.2.2.2.2.1 (i a * i b)
  rw [d_mul_i σ d σH i p h hDGA hC a b, map_zero, add_zero] at hht
  unfold transferredM2
  rw [← hht]
  abel

private lemma p_d_mul_i (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h) (x : A) (c : H) :
    p (d x * i c) = 0 := by
  have h1 : d (x * i c) = d x * i c := by
    rw [hDGA.2.2.2, hC.2.2.1 c, mul_zero, add_zero]
  rw [← h1, hC.2.2.2.1]

private lemma p_i_mul_d (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h) (a : H) (x : A) :
    p (i (σH a) * d x) = 0 := by
  have h1 : d (i a * x) = i (σH a) * d x := by
    rw [hDGA.2.2.2, hC.2.2.1 a, zero_mul, zero_add, hC.2.2.2.2.2.1 a]
  rw [← h1, hC.2.2.2.1]

private lemma m2_sigma (hC : IsContraction σ d σH i p h) (a b : H) :
    σH (transferredM2 i p a b) = transferredM2 i p (σH a) (σH b) := by
  unfold transferredM2
  rw [← hC.2.2.2.2.2.2.1, map_mul, hC.2.2.2.2.2.1 a, hC.2.2.2.2.2.1 b]

private lemma m2_assoc (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h) (a b c : H) :
    transferredM2 i p (transferredM2 i p a b) c =
      transferredM2 i p a (transferredM2 i p b c) := by
  change p (i (transferredM2 i p a b) * i c) = p (i a * i (transferredM2 i p b c))
  rw [i_m2_eq σ d σH i p h hDGA hC a b, i_m2_eq σ d σH i p h hDGA hC b c]
  rw [sub_mul, mul_sub, map_sub, map_sub, p_d_mul_i σ d σH i p h hDGA hC]
  have h2 : p (i a * d (h (i b * i c))) = 0 := by
    have := p_i_mul_d σ d σH i p h hDGA hC (σH a) (h (i b * i c))
    rw [hC.1 a] at this
    exact this
  rw [h2, sub_zero, sub_zero, mul_assoc]

private lemma d_massey_rep (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h) (a b c : H) :
    d (h (i a * i b) * i c - i (σH a) * h (i b * i c)) =
      i a * i (transferredM2 i p b c) - i (transferredM2 i p a b) * i c := by
  rw [map_sub, hDGA.2.2.2, hDGA.2.2.2, hC.2.2.1 c, hC.2.2.1 (σH a), mul_zero, add_zero,
    zero_mul, zero_add, hC.2.2.2.2.2.1 (σH a), hC.1 a]
  have h1 : d (h (i a * i b)) = i a * i b - i (transferredM2 i p a b) := by
    have := i_m2_eq σ d σH i p h hDGA hC a b
    rw [this]; abel
  have h2 : d (h (i b * i c)) = i b * i c - i (transferredM2 i p b c) := by
    have := i_m2_eq σ d σH i p h hDGA hC b c
    rw [this]; abel
  rw [h1, h2, sub_mul, mul_sub, mul_assoc]
  abel

private lemma i_m3_eq (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h) (a b c : H) :
    i (transferredM3 σH i p h a b c) =
      (h (i a * i b) * i c - i (σH a) * h (i b * i c)) -
        d (h (h (i a * i b) * i c - i (σH a) * h (i b * i c))) -
        h (i a * i (transferredM2 i p b c)) +
        h (i (transferredM2 i p a b) * i c) := by
  set W := h (i a * i b) * i c - i (σH a) * h (i b * i c)
  have hht : W - i (p W) = d (h W) + (h (i a * i (transferredM2 i p b c)) -
      h (i (transferredM2 i p a b) * i c)) := by
    have h0 := hC.2.2.2.2.1 W
    rw [d_massey_rep σ d σH i p h hDGA hC a b c] at h0
    rw [← map_sub]
    exact h0
  unfold transferredM3
  have : i (p W) = W - (d (h W) + (h (i a * i (transferredM2 i p b c)) -
      h (i (transferredM2 i p a b) * i c))) := by
    rw [← hht]; abel
  rw [this]
  abel

private lemma m3_stasheff_a4 (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h) :
    IsStasheffA4 σH (transferredM2 i p) (transferredM3 σH i p h) := by
  intro a b c d'
  set m2 := transferredM2 i p
  set m3 := transferredM3 σH i p h
  set uab := h (i a * i b)
  set ubc := h (i b * i c)
  set ucd := h (i c * i d')
  set Wabc := uab * i c - i (σH a) * ubc
  set Wbcd := ubc * i d' - i (σH b) * ucd
  have hL1 : m2 (m3 a b c) d' =
      p (Wabc * i d' - h (i a * i (m2 b c)) * i d' + h (i (m2 a b) * i c) * i d') := by
    change p (i (m3 a b c) * i d') = _
    rw [i_m3_eq σ d σH i p h hDGA hC a b c]
    rw [add_mul, sub_mul, sub_mul, map_add, map_sub, map_sub]
    rw [p_d_mul_i σ d σH i p h hDGA hC (h Wabc) d', sub_zero, ← map_sub, ← map_add]
  have hL2 : m2 (σH a) (m3 b c d') =
      p (i (σH a) * Wbcd - i (σH a) * h (i b * i (m2 c d')) +
        i (σH a) * h (i (m2 b c) * i d')) := by
    change p (i (σH a) * i (m3 b c d')) = _
    rw [i_m3_eq σ d σH i p h hDGA hC b c d']
    rw [mul_add, mul_sub, mul_sub, map_add, map_sub, map_sub]
    rw [p_i_mul_d σ d σH i p h hDGA hC a (h Wbcd), sub_zero, ← map_sub, ← map_add]
  have hR1 : m3 (m2 a b) c d' =
      p (h (i (m2 a b) * i c) * i d' - i (σH (m2 a b)) * ucd) := rfl
  have hR2 : m3 a (m2 b c) d' =
      p (h (i a * i (m2 b c)) * i d' - i (σH a) * h (i (m2 b c) * i d')) := rfl
  have hR3 : m3 a b (m2 c d') =
      p (uab * i (m2 c d') - i (σH a) * h (i b * i (m2 c d'))) := rfl
  rw [hL1, hL2, hR1, hR2, hR3]
  rw [← sub_eq_zero]
  simp only [← map_add, ← map_sub]
  have hkey :
      (Wabc * i d' - h (i a * i (m2 b c)) * i d' + h (i (m2 a b) * i c) * i d') +
      (i (σH a) * Wbcd - i (σH a) * h (i b * i (m2 c d')) + i (σH a) * h (i (m2 b c) * i d')) -
      ((h (i (m2 a b) * i c) * i d' - i (σH (m2 a b)) * ucd) -
       (h (i a * i (m2 b c)) * i d' - i (σH a) * h (i (m2 b c) * i d')) +
       (uab * i (m2 c d') - i (σH a) * h (i b * i (m2 c d')))) =
      d (σ uab * ucd) := by
    have hduab : d uab = i a * i b - i (m2 a b) := by
      have := i_m2_eq σ d σH i p h hDGA hC a b
      change i (m2 a b) = i a * i b - d uab at this
      rw [this]; abel
    have hducd : d ucd = i c * i d' - i (m2 c d') := by
      have := i_m2_eq σ d σH i p h hDGA hC c d'
      change i (m2 c d') = i c * i d' - d ucd at this
      rw [this]; abel
    have hσduab : d (σ uab) = -(i (σH a) * i (σH b) - i (σH (m2 a b))) := by
      rw [hDGA.2.2.1, hduab, map_sub, map_mul, hC.2.2.2.2.2.1 a, hC.2.2.2.2.2.1 b,
        hC.2.2.2.2.2.1 (m2 a b)]
    rw [hDGA.2.2.2, hDGA.1 uab, hσduab, hducd]
    dsimp only [Wabc, Wbcd]
    simp only [sub_mul, mul_sub, neg_mul, mul_assoc]
    abel
  rw [hkey, hC.2.2.2.1]

/-! ### Section 2: Part (2) — Massey Product Theorem & Indeterminacy -/

private lemma massey_product_thm (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h)
    (a b c : H) (hab : transferredM2 i p a b = 0) (hbc : transferredM2 i p b c = 0) :
    d (h (i a * i b) * i c - i (σH a) * h (i b * i c)) = 0 ∧
    ∀ u' v' : A, d u' = i a * i b → d v' = i b * i c →
      d (u' * i c - i (σH a) * v') = 0 ∧
      p (u' * i c - i (σH a) * v') - transferredM3 σH i p h a b c =
        transferredM2 i p (p (u' - h (i a * i b))) c -
          transferredM2 i p (σH a) (p (v' - h (i b * i c))) := by
  constructor
  · rw [d_massey_rep σ d σH i p h hDGA hC a b c, hab, hbc, map_zero, mul_zero, zero_mul, sub_self]
  · intro u' v' hu' hv'
    constructor
    · rw [map_sub, hDGA.2.2.2, hDGA.2.2.2, hC.2.2.1 c, hC.2.2.1 (σH a), mul_zero, add_zero,
        zero_mul, zero_add, hC.2.2.2.2.2.1 (σH a), hC.1 a, hu', hv', mul_assoc, sub_self]
    · set u := h (i a * i b)
      set v := h (i b * i c)
      have hdu : d u = i a * i b := by
        have h0 := i_m2_eq σ d σH i p h hDGA hC a b
        rw [hab, map_zero] at h0
        exact (sub_eq_zero.mp h0.symm).symm
      have hdv : d v = i b * i c := by
        have h0 := i_m2_eq σ d σH i p h hDGA hC b c
        rw [hbc, map_zero] at h0
        exact (sub_eq_zero.mp h0.symm).symm
      have hΔu : u' - u = i (p (u' - u)) + d (h (u' - u)) := by
        have hdΔu : d (u' - u) = 0 := by rw [map_sub, hu', hdu, sub_self]
        have hht := hC.2.2.2.2.1 (u' - u)
        rw [hdΔu, map_zero, add_zero] at hht
        rw [← hht]; abel
      have hΔv : v' - v = i (p (v' - v)) + d (h (v' - v)) := by
        have hdΔv : d (v' - v) = 0 := by rw [map_sub, hv', hdv, sub_self]
        have hht := hC.2.2.2.2.1 (v' - v)
        rw [hdΔv, map_zero, add_zero] at hht
        rw [← hht]; abel
      unfold transferredM3 transferredM2
      rw [← map_sub]
      have hrew : (u' * i c - i (σH a) * v') - (u * i c - i (σH a) * v) =
          (u' - u) * i c - i (σH a) * (v' - v) := by
        simp only [sub_mul, mul_sub]; abel
      conv_lhs => rw [hrew, hΔu, hΔv]
      rw [add_mul, mul_add, map_sub, map_add, map_add,
        p_d_mul_i σ d σH i p h hDGA hC (h (u' - u)) c,
        p_i_mul_d σ d σH i p h hDGA hC a (h (v' - v)), add_zero, add_zero]

/-! ### Section 3: Part (3) — Gauge Stability in `HH³` -/

private lemma m2_add_left (x y z : H) :
    transferredM2 i p (x + y) z = transferredM2 i p x z + transferredM2 i p y z := by
  unfold transferredM2
  rw [map_add, add_mul, map_add]

private lemma m2_add_right (x y z : H) :
    transferredM2 i p x (y + z) = transferredM2 i p x y + transferredM2 i p x z := by
  unfold transferredM2
  rw [map_add, mul_add, map_add]

private lemma m2_sub_left (x y z : H) :
    transferredM2 i p (x - y) z = transferredM2 i p x z - transferredM2 i p y z := by
  unfold transferredM2
  rw [map_sub, sub_mul, map_sub]

private lemma m2_sub_right (x y z : H) :
    transferredM2 i p x (y - z) = transferredM2 i p x y - transferredM2 i p x z := by
  unfold transferredM2
  rw [map_sub, mul_sub, map_sub]

private lemma gauge_stability (hDGA : IsSuperDGA σ d) (hC : IsContraction σ d σH i p h)
    (f2 : H →ₗ[ℚ] H →ₗ[ℚ] H) (_hf : ∀ x y : H, σH (f2 x y) = -f2 (σH x) (σH y)) :
    IsStasheffA4 σH (transferredM2 i p)
      (fun a b c =>
        transferredM3 σH i p h a b c +
          hochschildCoboundary σH (transferredM2 i p) f2 a b c) := by
  have hm3 := m3_stasheff_a4 σ d σH i p h hDGA hC
  have hδ : IsStasheffA4 σH (transferredM2 i p)
      (hochschildCoboundary σH (transferredM2 i p) f2) := by
    intro a b c d'
    unfold hochschildCoboundary
    simp only [m2_sub_left, m2_add_left, m2_sub_right, m2_add_right,
      m2_assoc σ d σH i p h hDGA hC, m2_sigma σ d σH i p h hC]
    abel
  intro a b c d'
  rw [m2_add_left, m2_add_right]
  have h1 := hm3 a b c d'
  have h2 := hδ a b c d'
  have hsum := congrArg₂ (· + ·) h1 h2
  calc
    transferredM2 i p (transferredM3 σH i p h a b c) d' +
        transferredM2 i p (hochschildCoboundary σH (transferredM2 i p) f2 a b c) d' +
        (transferredM2 i p (σH a) (transferredM3 σH i p h b c d') +
          transferredM2 i p (σH a) (hochschildCoboundary σH (transferredM2 i p) f2 b c d'))
      = (transferredM2 i p (transferredM3 σH i p h a b c) d' +
          transferredM2 i p (σH a) (transferredM3 σH i p h b c d')) +
        (transferredM2 i p (hochschildCoboundary σH (transferredM2 i p) f2 a b c) d' +
          transferredM2 i p (σH a) (hochschildCoboundary σH (transferredM2 i p) f2 b c d')) := by
          abel
    _ = _ := by rw [hsum]; simp only [sub_eq_add_neg, neg_add]; abel

end HomotopyTransferProof

/-! ### Section 4: Part (4) — Concrete Non-Formal `Ext`-Algebra for `R = ℚ[x]/(x³)` -/

private lemma pe_add (x y : PeriodicEnd3) :
    x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.o0 + y.o0, x.o1 + y.o1⟩ := rfl
private lemma pe_sub (x y : PeriodicEnd3) :
    x - y = ⟨x.e0 - y.e0, x.e1 - y.e1, x.o0 - y.o0, x.o1 - y.o1⟩ := rfl
private lemma pe_neg (x : PeriodicEnd3) :
    -x = ⟨-x.e0, -x.e1, -x.o0, -x.o1⟩ := rfl
private lemma pe_mul (x y : PeriodicEnd3) :
    x * y = ⟨x.e0 * y.e0 + x.o0 * y.o1, x.e1 * y.e1 + x.o1 * y.o0,
             x.e0 * y.o0 + x.o0 * y.e1, x.e1 * y.o1 + x.o1 * y.e0⟩ := rfl
private lemma pe_zero : (0 : PeriodicEnd3) = ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩ := rfl
private lemma tp_add (x y : TruncPoly3) :
    x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := rfl
private lemma tp_sub (x y : TruncPoly3) :
    x - y = ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩ := rfl
private lemma tp_neg (x : TruncPoly3) :
    -x = ⟨-x.c0, -x.c1, -x.c2⟩ := rfl
private lemma tp_mul (x y : TruncPoly3) :
    x * y = ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0,
             x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩ := rfl

private lemma periodicEnd3_isSuperDGA : IsSuperDGA periodicSigma periodicDiff := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rcases x with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [periodicSigma, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      tp_neg, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  · intro x
    rcases x with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [periodicDiff, LinearMap.coe_mk, AddHom.coe_mk, pe_zero,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  · intro x
    rcases x with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [periodicDiff, periodicSigma, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, pe_neg, tp_neg,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  · intro x y
    rcases x with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    rcases y with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [periodicDiff, periodicSigma, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, pe_add, pe_mul, tp_add, tp_mul, tp_neg,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

private lemma periodicEnd3_isContraction :
    IsContraction periodicSigma periodicDiff extSigma extInc extProj extHom := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp only [extSigma, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  · intro x
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp only [extProj, extInc, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  · intro x
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp only [periodicDiff, extInc, LinearMap.coe_mk, AddHom.coe_mk, pe_zero,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  · intro a
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [extProj, periodicDiff, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
    repeat' (first | exact trivial | constructor | ring)
  · intro a
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [extInc, extProj, extHom, periodicDiff, LinearMap.coe_mk, AddHom.coe_mk,
      pe_add, pe_sub, tp_add, tp_sub, PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  · intro x
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp only [periodicSigma, extSigma, extInc, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tp_neg,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor)
  · intro a
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [extProj, extSigma, periodicSigma, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tp_neg, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  · intro a
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [extHom, periodicSigma, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, pe_neg, tp_neg,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)

private lemma periodicEnd3_side_conditions :
    (∀ x : ExtSpace3, extHom (extInc x) = 0) ∧
    (∀ a : PeriodicEnd3, extProj (extHom a) = 0) ∧
    (∀ a : PeriodicEnd3, extHom (extHom a) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp only [extHom, extInc, LinearMap.coe_mk, AddHom.coe_mk, pe_zero]
  · intro a
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [extProj, extHom, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, sub_self,
      add_zero, and_self]
  · intro a
    rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [extHom, LinearMap.coe_mk, AddHom.coe_mk, pe_zero]

private lemma extY_nonformal :
    transferredM2 extInc extProj extY extY = 0 ∧
    transferredM3 extSigma extInc extProj extHom extY extY extY = -extZ ∧
    (-extZ : ExtSpace3) ≠ 0 ∧
    ∀ f2 : ExtSpace3 →ₗ[ℚ] ExtSpace3 →ₗ[ℚ] ExtSpace3,
      (∀ x y : ExtSpace3, extSigma (f2 x y) = -f2 (extSigma x) (extSigma y)) →
      transferredM3 extSigma extInc extProj extHom extY extY extY +
        hochschildCoboundary extSigma (transferredM2 extInc extProj) f2 extY extY extY ≠ 0 := by
  have hm2yy : transferredM2 extInc extProj extY extY = 0 := by
    simp only [transferredM2, extY, extInc, extProj, LinearMap.coe_mk, AddHom.coe_mk,
      pe_mul, tp_mul, tp_add, Prod.mk_eq_zero]
    repeat' (first | exact trivial | constructor | ring)
  have hm3yyy : transferredM3 extSigma extInc extProj extHom extY extY extY = -extZ := by
    simp only [transferredM3, extY, extZ, extSigma, extInc, extProj, extHom,
      LinearMap.coe_mk, AddHom.coe_mk, pe_mul, pe_sub, tp_mul, tp_add, tp_sub,
      Prod.neg_mk, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor | ring)
  have hne : (-extZ : ExtSpace3) ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : ExtSpace3 => x.1.1) h
    simp only [extZ, Prod.fst_neg, Prod.fst_zero, neg_eq_zero, one_ne_zero] at h1
  refine ⟨hm2yy, hm3yyy, hne, ?_⟩
  intro f2 hf2
  have hσy : extSigma extY = -extY := by
    simp only [extSigma, extY, LinearMap.coe_mk, AddHom.coe_mk, Prod.neg_mk, Prod.mk.injEq]
    repeat' (first | exact trivial | constructor)
  have hσf : extSigma (f2 extY extY) = -(f2 extY extY) := by
    rw [hf2 extY extY, hσy, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  rcases hfeq : f2 extY extY with ⟨⟨e0, e1⟩, ⟨o0, o1⟩⟩
  rw [hfeq] at hσf
  have he0 : e0 = 0 := by
    have h0 := congrArg (fun x : ExtSpace3 => x.1.1) hσf
    simp only [extSigma, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_neg] at h0
    have h2 : (2 : ℚ) * e0 = 0 := by
      calc (2 : ℚ) * e0 = e0 + e0 := by ring
        _ = e0 + (-e0) := by nth_rw 2 [h0]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have he1 : e1 = 0 := by
    have h1 := congrArg (fun x : ExtSpace3 => x.1.2) hσf
    simp only [extSigma, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_neg, Prod.fst_neg] at h1
    have h2 : (2 : ℚ) * e1 = 0 := by
      calc (2 : ℚ) * e1 = e1 + e1 := by ring
        _ = e1 + (-e1) := by nth_rw 2 [h1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hδ0 :
      hochschildCoboundary extSigma (transferredM2 extInc extProj) f2 extY extY extY = 0 := by
    unfold hochschildCoboundary
    rw [hm2yy, map_zero, LinearMap.zero_apply, map_zero, sub_zero, add_zero, hσy, hfeq, he0, he1]
    simp only [transferredM2, extY, extInc, extProj, LinearMap.coe_mk, AddHom.coe_mk,
      pe_mul, tp_mul, tp_add, Prod.neg_mk, Prod.sub_def, Prod.mk_eq_zero]
    repeat' (first | exact trivial | constructor | ring)
  rw [hm3yyy, hδ0, add_zero]
  exact hne

end OMA.P_mo_382740

theorem OMA.solution : type_of% @OMA.S_mo_382740.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A H _ _ _ _ σ d σH i p h hDGA hC
    exact ⟨OMA.P_mo_382740.m2_assoc σ d σH i p h hDGA hC,
           OMA.P_mo_382740.m3_stasheff_a4 σ d σH i p h hDGA hC⟩
  · intro A H _ _ _ _ σ d σH i p h hDGA hC a b c hab hbc
    exact OMA.P_mo_382740.massey_product_thm σ d σH i p h hDGA hC a b c hab hbc
  · intro A H _ _ _ _ σ d σH i p h hDGA hC f2 hf
    exact OMA.P_mo_382740.gauge_stability σ d σH i p h hDGA hC f2 hf
  · refine ⟨OMA.P_mo_382740.periodicEnd3_isSuperDGA,
            OMA.P_mo_382740.periodicEnd3_isContraction,
            OMA.P_mo_382740.periodicEnd3_side_conditions.1,
            OMA.P_mo_382740.periodicEnd3_side_conditions.2.1,
            OMA.P_mo_382740.periodicEnd3_side_conditions.2.2,
            OMA.P_mo_382740.extY_nonformal.1,
            OMA.P_mo_382740.extY_nonformal.2.1,
            OMA.P_mo_382740.extY_nonformal.2.2.1,
            OMA.P_mo_382740.extY_nonformal.2.2.2⟩
