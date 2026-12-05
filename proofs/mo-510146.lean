import OMAStatements.S_mo_510146
import Mathlib

/-!
`phase` is a homomorphism from (ℝ, +) to ℂˣ with kernel 2πℤ. Cancelling a nonzero factor reduces
the periodicity claims to `phase s = 1`; the metric identity is `cos² + sin² = 1`; the invariants
determine each coordinate up to sign, and the mixed product forces a common sign.
-/

open OMA.S_mo_510146 in
open Real in
theorem OMA.solution : type_of% @OMA.S_mo_510146.main := by
  have P1 : ∀ a b : ℝ, phase (a + b) = phase a * phase b := by
    intro a b
    unfold phase
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have P2 : ∀ a, phase a ≠ 0 := fun a => Complex.exp_ne_zero _
  have P3 : ∀ s : ℝ, phase s = 1 ↔ ∃ k : ℤ, s = k * (2 * π) := by
    intro s
    unfold phase
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h : (s : ℂ) = n * (2 * π) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hn]
        ring
      exact_mod_cast h
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hn]
      push_cast
      ring
  have K : ∀ (c : ℂ) (x s : ℝ), c ≠ 0 → (c * phase (x + s) = c * phase x ↔ phase s = 1) := by
    intro c x s hc
    rw [P1, ← mul_assoc]
    exact mul_eq_left₀ (mul_ne_zero hc (P2 x))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ φ ψ t
    refine ⟨?_, ?_⟩
    · unfold euler
      have e1 : (ψ + t + φ) / 2 = (ψ + φ) / 2 + t / 2 := by ring
      have e2 : (ψ + t - φ) / 2 = (ψ - φ) / 2 + t / 2 := by ring
      have h4 : (∃ k : ℤ, t = k * (4 * π)) ↔ phase (t / 2) = 1 := by
        rw [P3]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k, by linear_combination hk / 2⟩
        · rintro ⟨k, hk⟩
          exact ⟨k, by linear_combination 2 * hk⟩
      rw [e1, e2, Prod.mk.injEq, h4]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hc : Real.cos (θ / 2) = 0
        · have hs : Real.sin (θ / 2) ≠ 0 := by
            intro hs
            have := Real.cos_sq_add_sin_sq (θ / 2)
            rw [hc, hs] at this
            norm_num at this
          exact (K _ _ _ (Complex.ofReal_ne_zero.mpr hs)).mp h2
        · exact (K _ _ _ (Complex.ofReal_ne_zero.mpr hc)).mp h1
      · intro h
        exact ⟨by rw [P1, h, mul_one], by rw [P1, h, mul_one]⟩
    · unfold euler
      have e1 : (ψ + 2 * π + φ) / 2 = (ψ + φ) / 2 + π := by ring
      have e2 : (ψ + 2 * π - φ) / 2 = (ψ - φ) / 2 + π := by ring
      have hπ : phase π = -1 := by
        unfold phase
        exact Complex.exp_pi_mul_I
      rw [e1, e2, P1, P1, hπ, Prod.neg_mk, Prod.mk.injEq]
      constructor <;> ring
  · intro u ψ t hu
    rw [K _ _ _ (Complex.ofReal_ne_zero.mpr (by positivity)), P3]
  · intro u ψ du dψ
    have h := Real.cos_sq_add_sin_sq ψ
    linear_combination ((du ^ 2 + u ^ 2 * dψ ^ 2) / 4) * h
  · intro p q
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    simp only [invMap, Prod.mk.injEq, Prod.neg_mk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with ha | ha <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with hb | hb
      · exact Or.inl ⟨ha, hb⟩
      · have h0 : c * d = 0 := by
          rw [ha, hb] at h2
          linear_combination -h2 / 2
        rcases mul_eq_zero.mp h0 with hc | hd
        · exact Or.inr ⟨by rw [ha, hc, neg_zero], hb⟩
        · exact Or.inl ⟨ha, by rw [hb, hd, neg_zero]⟩
      · have h0 : c * d = 0 := by
          rw [ha, hb] at h2
          linear_combination -h2 / 2
        rcases mul_eq_zero.mp h0 with hc | hd
        · exact Or.inl ⟨by rw [ha, hc, neg_zero], hb⟩
        · exact Or.inr ⟨ha, by rw [hb, hd, neg_zero]⟩
      · exact Or.inr ⟨ha, hb⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨by ring, by ring, by ring⟩
