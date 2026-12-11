import OMAStatements.S_mo_253171
import Mathlib

/-!
Every conjunct is an explicit integer identity once the definitions are unfolded:
the incidence equation is linear in the solved coordinate, and the cubic form values
are polynomial identities.  The only non-linear step is that q(2p+q) = 0 and
p(p+2q) = 0 force p = q = 0, done by splitting the second product.
-/

open OMA.S_mo_253171 in
theorem OMA.solution : type_of% @OMA.S_mo_253171.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · intro s t y1 y2
    change (1 : ℤ) * (-(s * y1 + t * y2)) + s * y1 + t * y2 = 0
    ring
  · intro s t y
    obtain ⟨y0, y1, y2⟩ := y
    change (1 : ℤ) * y0 + s * y1 + t * y2 = 0 ↔
      ((⟨1, s, t⟩ : Pt3), (⟨y0, y1, y2⟩ : Pt3)) = (⟨1, s, t⟩, ⟨-(s * y1 + t * y2), y1, y2⟩)
    constructor
    · intro h
      have h0 : y0 = -(s * y1 + t * y2) := by linarith
      rw [h0]
    · intro h
      have h2 : y0 = -(s * y1 + t * y2) := congrArg (fun p : Pt3 × Pt3 => p.2.x0) h
      linarith
  · intro u v x1 x2
    change (-(u * x1 + v * x2)) * (1 : ℤ) + x1 * u + x2 * v = 0
    ring
  · intro u v x
    obtain ⟨x0, x1, x2⟩ := x
    change x0 * (1 : ℤ) + x1 * u + x2 * v = 0 ↔
      ((⟨x0, x1, x2⟩ : Pt3), (⟨1, u, v⟩ : Pt3)) = (⟨-(u * x1 + v * x2), x1, x2⟩, ⟨1, u, v⟩)
    constructor
    · intro h
      have h0 : x0 = -(u * x1 + v * x2) := by linarith
      rw [h0]
    · intro h
      have h2 : x0 = -(u * x1 + v * x2) := congrArg (fun p : Pt3 × Pt3 => p.1.x0) h
      linarith
  · decide
  · decide
  · decide
  · decide
  · intro p q h1 h2
    change (p * 1 * 0 + p * 0 * 1 + q * 1 * 1) + (p * 0 * 0 + q * 1 * 0 + q * 0 * 1) = 0 at h1
    change (p * 0 * 1 + p * 1 * 0 + q * 0 * 0) + (p * 1 * 1 + q * 0 * 1 + q * 1 * 0) = 0 at h2
    exact ⟨by linarith, by linarith⟩
  · intro u
    obtain ⟨p, q⟩ := u
    constructor
    · change (p * p * 0 + p * q * 1 + q * p * 1) + (p * q * 0 + q * p * 0 + q * q * 1) =
        q * (2 * p + q)
      ring
    · change (p * p * 1 + p * q * 0 + q * p * 0) + (p * q * 1 + q * p * 1 + q * q * 0) =
        p * (p + 2 * q)
      ring
  · intro u
    obtain ⟨p, q⟩ := u
    change ((p * p * 0 + p * q * 1 + q * p * 1) + (p * q * 0 + q * p * 0 + q * q * 1) = 0 ∧
        (p * p * 1 + p * q * 0 + q * p * 0) + (p * q * 1 + q * p * 1 + q * q * 0) = 0) ↔
      (p = 0 ∧ q = 0)
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : q * (2 * p + q) = 0 := by linarith
      have h2' : p * (p + 2 * q) = 0 := by linarith
      rcases mul_eq_zero.mp h2' with hp | hp
      · have hq : q * q = 0 := by
          rw [hp] at h1'
          linarith
        exact ⟨hp, mul_self_eq_zero.mp hq⟩
      · have hp' : p = -2 * q := by linarith
        have hq : q * q = 0 := by
          rw [hp'] at h1'
          linarith
        have hq0 : q = 0 := mul_self_eq_zero.mp hq
        exact ⟨by linarith, hq0⟩
    · rintro ⟨hp, hq⟩
      rw [hp, hq]
      constructor <;> norm_num
