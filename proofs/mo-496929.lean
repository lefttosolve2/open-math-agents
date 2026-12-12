import OMAStatements.S_mo_496929
import Mathlib

/-!
The pointwise identities are polynomial identities. For gauge invariance, the trace
of U Omega U* differs from the trace of Omega by a combination of the entries of
U* U - 1, and c_2 gets multiplied by det(U U*), which differs from 1 by a
combination of the entries of U U* - 1; both are checked by linear_combination.
Skew-Hermiticity of U Omega U* is an identity. The APS statements are linear
arithmetic, the last one a congruence modulo 3.
-/

open OMA.S_mo_496929 in
theorem OMA.solution : type_of% @OMA.S_mo_496929.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · rintro A _ ⟨a, b, c, d⟩
    constructor
    · simp only [c2Form, pfaffian4, realifyU2]
      ring
    · simp only [c1Form, c2Form, negTraceSq4, realifyU2]
      ring
  · rintro K _ _ ⟨a, b, c, d⟩
    simp only [c1Form, p1Form, pfaffian4, realifyU2]
    ring
  · intro A _ U Ω hU
    have hcx : ∀ (x y : Cx A), x.re = y.re → x.im = y.im → x = y := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
      exact congrArg₂ Cx.mk h1 h2
    have hmat : ∀ (X Y : Mat2Cx A), X.m00 = Y.m00 → X.m01 = Y.m01 → X.m10 = Y.m10 →
        X.m11 = Y.m11 → X = Y := by
      rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h1 h2 h3 h4
      have e1 : a = a' := h1
      have e2 : b = b' := h2
      have e3 : c = c' := h3
      have e4 : d = d' := h4
      rw [e1, e2, e3, e4]
    have hpf : ∀ Ω : SkewHerm2 A, pfaffian4 (realifyU2 Ω) = c2Form Ω := by
      rintro ⟨a, b, c, d⟩
      simp only [c2Form, pfaffian4, realifyU2]
      ring
    have hnt : ∀ Ω : SkewHerm2 A,
        negTraceSq4 (realifyU2 Ω) = 2 * (c1Form Ω * c1Form Ω - 2 * c2Form Ω) := by
      rintro ⟨a, b, c, d⟩
      simp only [c1Form, c2Form, negTraceSq4, realifyU2]
      ring
    obtain ⟨h1, h2⟩ := hU
    obtain ⟨⟨r0, i0⟩, ⟨r1, i1⟩, ⟨r2, i2⟩, ⟨r3, i3⟩⟩ := U
    obtain ⟨a, b, c, d⟩ := Ω
    have e00r := congrArg (fun m : Mat2Cx A => m.m00.re) h1
    have e11r := congrArg (fun m : Mat2Cx A => m.m11.re) h1
    have e10r := congrArg (fun m : Mat2Cx A => m.m10.re) h1
    have e10i := congrArg (fun m : Mat2Cx A => m.m10.im) h1
    have e01r := congrArg (fun m : Mat2Cx A => m.m01.re) h1
    have e01i := congrArg (fun m : Mat2Cx A => m.m01.im) h1
    have f00r := congrArg (fun m : Mat2Cx A => m.m00.re) h2
    have f11r := congrArg (fun m : Mat2Cx A => m.m11.re) h2
    have f01r := congrArg (fun m : Mat2Cx A => m.m01.re) h2
    have f01i := congrArg (fun m : Mat2Cx A => m.m01.im) h2
    simp only [mat2Mul, mat2Adj, mat2One, cxAdd, cxMul, cxConj] at e00r e11r e10r e10i e01r e01i
    simp only [mat2Mul, mat2Adj, mat2One, cxAdd, cxMul, cxConj] at f00r f11r f01r f01i
    have hc1 : c1Form (conjU2 ⟨⟨r0, i0⟩, ⟨r1, i1⟩, ⟨r2, i2⟩, ⟨r3, i3⟩⟩ ⟨a, b, c, d⟩) =
        c1Form ⟨a, b, c, d⟩ := by
      simp only [c1Form, conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
      linear_combination
        -(a * e00r + c * e10i + d * e10r - c * e01i + d * e01r + b * e11r)
    have hc2 : c2Form (conjU2 ⟨⟨r0, i0⟩, ⟨r1, i1⟩, ⟨r2, i2⟩, ⟨r3, i3⟩⟩ ⟨a, b, c, d⟩) =
        c2Form ⟨a, b, c, d⟩ := by
      simp only [c2Form, conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
      linear_combination (a * b - c * c - d * d) *
        ((r2 * r2 + i2 * i2 + r3 * r3 + i3 * i3) * f00r + f11r
          - (r2 * r0 + i2 * i0 + r3 * r1 + i3 * i1) * f01r
          + (i2 * r0 - r2 * i0 + i3 * r1 - r3 * i1) * f01i)
    refine ⟨?_, hc1, hc2, ?_, ?_⟩
    · refine hmat _ _ (hcx _ _ ?_ ?_) (hcx _ _ ?_ ?_) (hcx _ _ ?_ ?_) (hcx _ _ ?_ ?_)
      · simp only [conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
        ring
      · rfl
      · rfl
      · rfl
      · simp only [conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
        ring
      · simp only [conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
        ring
      · simp only [conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
        ring
      · rfl
    · rw [hpf, hpf]
      exact hc2
    · rw [hnt, hnt, hc1, hc2]
  · intro σ χ η h
    simp only [apsC1Sq]
    push_cast
    linarith
  · intro σ₁ σ₂ χ₁ χ₂ η₁ η₂ h
    simp only [apsC1Sq]
    push_cast
    linarith
  · intro σ χ n h
    simp only [apsC1Sq] at h
    have h2 : (9 * σ + 6 * χ - 2 : ℤ) = 3 * n := by
      have h3 : ((9 * σ + 6 * χ - 2 : ℤ) : ℚ) = ((3 * n : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h3
    omega
