import OMAStatements.S_arxiv_2306_08612
import Mathlib

open Polynomial

namespace OMA.P2306

variable {K : Type} [Field K]

theorem nf_shape (μ a b c d : K) :
    OMA.S_arxiv_2306_08612.shapeAt μ (C a * X + C b) (C c * X + C d) =
      C (a ^ 2 - μ * c ^ 2) * X ^ 2 + C (2 * (a * b - μ * c * d)) * X + C (b ^ 2 - μ * d ^ 2) := by
  simp only [OMA.S_arxiv_2306_08612.shapeAt, map_sub, map_mul, map_pow, map_ofNat]
  ring

theorem nf_pos (h k μ a b c d : K) :
    OMA.S_arxiv_2306_08612.positionAt ⟨h, k, μ⟩ (C a * X + C b) (C c * X + C d) =
      C (h * (a ^ 3 + 3 * μ * a * c ^ 2) + k * (3 * a ^ 2 * c + μ * c ^ 3)) * X ^ 3 +
      C (h * (3 * a ^ 2 * b + 3 * μ * (2 * a * c * d + b * c ^ 2)) +
          k * (3 * (a ^ 2 * d + 2 * a * b * c) + 3 * μ * c ^ 2 * d)) * X ^ 2 +
      C (h * (3 * a * b ^ 2 + 3 * μ * (a * d ^ 2 + 2 * b * c * d)) +
          k * (3 * (2 * a * b * d + b ^ 2 * c) + 3 * μ * c * d ^ 2)) * X +
      C (h * (b ^ 3 + 3 * μ * b * d ^ 2) + k * (3 * b ^ 2 * d + μ * d ^ 3)) := by
  simp only [OMA.S_arxiv_2306_08612.positionAt, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem c3 (α β γ δ : K) : (C α * X ^ 3 + C β * X ^ 2 + C γ * X + C δ).coeff 3 = α := by
  simp [coeff_X_pow, coeff_X, coeff_C]

theorem c0 (α β γ δ : K) : (C α * X ^ 3 + C β * X ^ 2 + C γ * X + C δ).coeff 0 = δ := by
  simp [coeff_X_pow, coeff_X, coeff_C]

theorem q2 (α β γ : K) : (C α * X ^ 2 + C β * X + C γ).coeff 2 = α := by
  simp [coeff_X_pow, coeff_X, coeff_C]

theorem q1 (α β γ : K) : (C α * X ^ 2 + C β * X + C γ).coeff 1 = β := by
  simp [coeff_X_pow, coeff_X, coeff_C]

theorem q0 (α β γ : K) : (C α * X ^ 2 + C β * X + C γ).coeff 0 = γ := by
  simp [coeff_X_pow, coeff_X, coeff_C]

theorem shape_nf (l μ : K) :
    C l * OMA.S_arxiv_2306_08612.shape μ = C l * X ^ 2 + C 0 * X + C (-(l * μ)) := by
  simp only [OMA.S_arxiv_2306_08612.shape, map_neg, map_mul, map_zero]
  ring

theorem pos_nf (l h k μ : K) :
    C l * OMA.S_arxiv_2306_08612.position ⟨h, k, μ⟩ =
      C (l * h) * X ^ 3 + C (3 * (l * k)) * X ^ 2 + C (3 * μ * (l * h)) * X + C (μ * (l * k)) := by
  simp only [OMA.S_arxiv_2306_08612.position, map_mul, map_ofNat]
  ring

theorem cubic_congr {α β γ δ α' β' γ' δ' : K} (h1 : α = α') (h2 : β = β') (h3 : γ = γ')
    (h4 : δ = δ') : C α * X ^ 3 + C β * X ^ 2 + C γ * X + C δ =
      C α' * X ^ 3 + C β' * X ^ 2 + C γ' * X + C δ' := by
  rw [h1, h2, h3, h4]

theorem quad_congr {α β γ α' β' γ' : K} (h1 : α = α') (h2 : β = β') (h3 : γ = γ') :
    C α * X ^ 2 + C β * X + C γ = C α' * X ^ 2 + C β' * X + C γ' := by
  rw [h1, h2, h3]

end OMA.P2306

open OMA.P2306 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08612.main := by
  intro K _ h2 p q hp hq
  obtain ⟨hp1, hp2, μp⟩ := p
  obtain ⟨hq1, hq2, μq⟩ := q
  obtain ⟨hμp, _⟩ := hp
  obtain ⟨hμq, _⟩ := hq
  simp only at hμp hμq ⊢
  constructor
  · rintro ⟨a, b, c, d, l, hdet, hl, hs, hpos⟩
    rw [nf_shape, shape_nf] at hs
    rw [nf_pos, pos_nf] at hpos
    have s2 := congrArg (fun P => Polynomial.coeff P 2) hs
    have s1 := congrArg (fun P => Polynomial.coeff P 1) hs
    have s0 := congrArg (fun P => Polynomial.coeff P 0) hs
    have p3 := congrArg (fun P => Polynomial.coeff P 3) hpos
    have p0 := congrArg (fun P => Polynomial.coeff P 0) hpos
    simp only [q2, q1, q0, c3, c0] at s2 s1 s0 p3 p0
    have hab : a * b = μq * c * d := by
      have : a * b - μq * c * d = 0 := by
        rcases mul_eq_zero.1 s1 with h | h
        · exact absurd h h2
        · exact h
      linear_combination this
    obtain ⟨t, hb, hd⟩ : ∃ t, b = t * μq * c ∧ d = t * a := by
      by_cases ha : a = 0
      · subst ha
        have hc : c ≠ 0 := by
          intro hc; apply hdet; subst hc; ring
        have hd0 : d = 0 := by
          have : μq * c * d = 0 := by linear_combination -hab
          rcases mul_eq_zero.1 this with h | h
          · rcases mul_eq_zero.1 h with h' | h'
            · exact absurd h' hμq
            · exact absurd h' hc
          · exact h
        refine ⟨b / (μq * c), ?_, ?_⟩
        · field_simp
        · rw [hd0]; ring
      · refine ⟨d / a, ?_, ?_⟩
        · field_simp
          linear_combination hab
        · field_simp
    subst hb hd
    have hμ : μp = μq * t ^ 2 := by
      have : l * (μp - μq * t ^ 2) = 0 := by
        linear_combination s0 + (μq * t ^ 2) * s2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hl
      · linear_combination h
    have ht : t ≠ 0 := by
      intro ht; apply hμp; rw [hμ, ht]; ring
    refine ⟨t, a, c, hμ, ?_, ?_, ?_⟩
    · show a ^ 2 - μq * c ^ 2 ≠ 0
      rw [s2]; exact hl
    · show (a ^ 2 - μq * c ^ 2) * hp1 = _
      simp only [OMA.S_arxiv_2306_08612.cubeFirst, OMA.S_arxiv_2306_08612.cubeSecond]
      linear_combination (-1 : K) * p3 + hp1 * s2
    · show (a ^ 2 - μq * c ^ 2) * hp2 = _
      simp only [OMA.S_arxiv_2306_08612.cubeFirst, OMA.S_arxiv_2306_08612.cubeSecond]
      have hne : t ^ 2 * μq ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) hμq
      apply mul_left_cancel₀ hne
      rw [hμ] at p0
      linear_combination (-1 : K) * p0 + t ^ 2 * μq * hp2 * s2
  · rintro ⟨s, a, c, hμ, hN, h3, h4⟩
    simp only [OMA.S_arxiv_2306_08612.norm] at hN h3 h4
    have hs : s ≠ 0 := by
      intro hs; apply hμp; rw [hμ, hs]; ring
    refine ⟨a, s * μq * c, c, s * a, a ^ 2 - μq * c ^ 2, ?_, hN, ?_, ?_⟩
    · have : a * (s * a) - s * μq * c * c = s * (a ^ 2 - μq * c ^ 2) := by ring
      rw [this]; exact mul_ne_zero hs hN
    · rw [nf_shape, shape_nf, hμ]
      exact quad_congr (by ring) (by ring) (by ring)
    · rw [nf_pos, pos_nf, h3, h4, hμ]
      simp only [OMA.S_arxiv_2306_08612.cubeFirst, OMA.S_arxiv_2306_08612.cubeSecond]
      exact cubic_congr (by ring) (by ring) (by ring) (by ring)
