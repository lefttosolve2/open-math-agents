import OMAStatements.S_arxiv_2306_08612

namespace OMA.X_arxiv_2306_08612

open Polynomial OMA.S_arxiv_2306_08612

theorem coeffs {K : Type} [Field K] {e3 e2 e1 e0 f3 f2 f1 f0 : K}
    (h : C e3 * X ^ 3 + C e2 * X ^ 2 + C e1 * X + C e0 =
      C f3 * X ^ 3 + C f2 * X ^ 2 + C f1 * X + C f0) :
    e3 = f3 ∧ e2 = f2 ∧ e1 = f1 ∧ e0 = f0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg (coeff · 3) h
    simpa [coeff_X, coeff_C, coeff_X_pow] using this
  · have := congrArg (coeff · 2) h
    simpa [coeff_X, coeff_C, coeff_X_pow] using this
  · have := congrArg (coeff · 1) h
    simpa [coeff_X, coeff_C, coeff_X_pow] using this
  · have := congrArg (coeff · 0) h
    simpa [coeff_X, coeff_C, coeff_X_pow] using this

theorem shape_form {K : Type} [Field K] (μ a b c d : K) :
    shapeAt μ (C a * X + C b) (C c * X + C d) =
      C 0 * X ^ 3 + C (a ^ 2 - μ * c ^ 2) * X ^ 2 + C (2 * (a * b - μ * c * d)) * X +
        C (b ^ 2 - μ * d ^ 2) := by
  unfold shapeAt
  simp only [map_sub, map_mul, map_pow, map_zero, map_ofNat]
  ring

theorem pos_form {K : Type} [Field K] (q : Standard K) (a b c d : K) :
    positionAt q (C a * X + C b) (C c * X + C d) =
      C (q.h * (a ^ 3 + 3 * q.μ * a * c ^ 2) + q.k * (3 * a ^ 2 * c + q.μ * c ^ 3)) * X ^ 3 +
      C (q.h * (3 * a ^ 2 * b + 3 * q.μ * (2 * a * c * d + b * c ^ 2)) +
          q.k * (3 * (a ^ 2 * d + 2 * a * b * c) + 3 * q.μ * c ^ 2 * d)) * X ^ 2 +
      C (q.h * (3 * a * b ^ 2 + 3 * q.μ * (a * d ^ 2 + 2 * b * c * d)) +
          q.k * (3 * (2 * a * b * d + b ^ 2 * c) + 3 * q.μ * c * d ^ 2)) * X +
      C (q.h * (b ^ 3 + 3 * q.μ * b * d ^ 2) + q.k * (3 * b ^ 2 * d + q.μ * d ^ 3)) := by
  unfold positionAt
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem shape_rhs {K : Type} [Field K] (l μ : K) :
    C l * shape μ = C 0 * X ^ 3 + C l * X ^ 2 + C 0 * X + C (-(l * μ)) := by
  unfold shape
  simp only [map_mul, map_zero, map_neg]
  ring

theorem pos_rhs {K : Type} [Field K] (l : K) (p : Standard K) :
    C l * position p = C (l * p.h) * X ^ 3 + C (3 * (l * p.k)) * X ^ 2 +
      C (3 * p.μ * (l * p.h)) * X + C (p.μ * (l * p.k)) := by
  unfold position
  simp only [map_mul, map_ofNat]
  ring

theorem X_main :
    ∀ (K : Type) [Field K] (_ : (2 : K) ≠ 0) (p q : Standard K),
      Cubic p → Cubic q →
      (AffineEquivalent p q ↔
        ∃ s a c : K, p.μ = q.μ*s^2 ∧ norm q.μ a c ≠ 0 ∧
          norm q.μ a c * p.h = q.h * cubeFirst q.μ a c + q.k * cubeSecond q.μ a c ∧
          norm q.μ a c * p.k =
            s * (q.μ*q.h * cubeSecond q.μ a c + q.k * cubeFirst q.μ a c)) := by
  intro K _ h2 p q hp hq
  constructor
  · rintro ⟨a, b, c, d, l, hdet, hl, hS, hP⟩
    rw [shape_form, shape_rhs] at hS
    obtain ⟨-, c2, c1, c0⟩ := coeffs hS
    have hab : a * b = q.μ * c * d := by
      have : (2 : K) * (a * b - q.μ * c * d) = 0 := c1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · linear_combination h
    obtain ⟨s, hs⟩ : ∃ s, s = (a * d - b * c) / l := ⟨_, rfl⟩
    have hsl : s * l = a * d - b * c := by rw [hs]; field_simp
    rw [← c2] at hsl
    have hN : a ^ 2 - q.μ * c ^ 2 ≠ 0 := by rw [c2]; exact hl
    have hd : d = s * a := by
      have : (a ^ 2 - q.μ * c ^ 2) * (d - s * a) = 0 := by
        linear_combination (-a) * hsl + c * hab
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hN
      · linear_combination h
    have hb : b = s * c * q.μ := by
      have : (a ^ 2 - q.μ * c ^ 2) * (b - s * c * q.μ) = 0 := by
        linear_combination (-c * q.μ) * hsl + a * hab
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hN
      · linear_combination h
    subst hd hb
    have hμ : p.μ = q.μ * s ^ 2 := by
      apply mul_left_cancel₀ hl
      linear_combination c0 + q.μ * s ^ 2 * c2
    rw [pos_form, pos_rhs] at hP
    obtain ⟨e3, -, -, e0⟩ := coeffs hP
    have hqμ : q.μ ≠ 0 := hq.1
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hp.1 (by rw [hμ]; ring)
    refine ⟨s, a, c, hμ, ?_, ?_, ?_⟩
    · unfold OMA.S_arxiv_2306_08612.norm; rw [c2]; exact hl
    · unfold OMA.S_arxiv_2306_08612.norm cubeFirst cubeSecond; rw [c2]; linear_combination -e3
    · unfold OMA.S_arxiv_2306_08612.norm cubeFirst cubeSecond; rw [c2]
      have hne : q.μ * s ^ 2 ≠ 0 := mul_ne_zero hqμ (pow_ne_zero 2 hs0)
      apply mul_left_cancel₀ hne
      rw [hμ] at e0
      linear_combination -e0
  · rintro ⟨s, a, c, hμ, hN, hh, hk⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hp.1 (by rw [hμ]; ring)
    refine ⟨a, s * c * q.μ, c, s * a, OMA.S_arxiv_2306_08612.norm q.μ a c, ?_, hN, ?_, ?_⟩
    · have : a * (s * a) - s * c * q.μ * c = s * OMA.S_arxiv_2306_08612.norm q.μ a c := by unfold OMA.S_arxiv_2306_08612.norm; ring
      rw [this]; exact mul_ne_zero hs0 hN
    · rw [shape_form, shape_rhs, hμ]
      unfold OMA.S_arxiv_2306_08612.norm
      congr 3 <;> ring_nf
    · rw [pos_form, pos_rhs, hh, hk, hμ]
      unfold cubeFirst cubeSecond
      congr 3 <;> ring_nf

end OMA.X_arxiv_2306_08612

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08612.main := OMA.X_arxiv_2306_08612.X_main
