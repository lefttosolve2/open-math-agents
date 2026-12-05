import OMAStatements.S_arxiv_2608_25975
import Mathlib

open OMA.S_arxiv_2608_25975

theorem OMA.homq_2608 (a b c d e f X Y U : ℤ) :
    ((hom a b c d e f X Y U : ℤ) : ℚ) = hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) := by
  simp only [hom]; push_cast; ring

theorem OMA.line_2608 (a b c d e f : ℤ) (x0 y0 h k : ℚ)
    (hQ : (a : ℚ) * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2 = 0)
    (hκ : (2 * a * x0 + b * y0) * h + (b * x0 + 2 * c * y0) * k + (d * x0 + e * y0) ≠ 0) :
    ∃ x y : ℚ, conic a b c d e f x y = 0 := by
  set κ := (2 * a * x0 + b * y0) * h + (b * x0 + 2 * c * y0) * k + (d * x0 + e * y0) with hκdef
  set s := -(conic a b c d e f h k) / κ with hs
  refine ⟨h + s * x0, k + s * y0, ?_⟩
  have e1 : conic a b c d e f (h + s * x0) (k + s * y0) =
      conic a b c d e f h k + s * κ + s ^ 2 * ((a : ℚ) * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2) := by
    simp only [conic, hκdef]; ring
  rw [e1, hQ, mul_zero, add_zero, hs, div_mul_cancel₀ _ hκ]
  ring

theorem OMA.inf_2608 (a b c d e f : ℤ)
    (hdet : (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det ≠ 0) (x0 y0 : ℚ)
    (hne : ¬ (x0 = 0 ∧ y0 = 0))
    (hQ : (a : ℚ) * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2 = 0) :
    ∃ x y : ℚ, conic a b c d e f x y = 0 := by
  have hD : (((!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det : ℤ) : ℚ) =
      2 * a * (2 * c * (2 * f) - e * e) - b * (b * (2 * f) - e * d) + d * (b * e - 2 * c * d) := by
    rw [Matrix.det_fin_three]; simp; ring
  set D : ℚ := (((!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det : ℤ) : ℚ) with hDdef
  have hD0 : D ≠ 0 := by rw [hDdef]; exact_mod_cast hdet
  by_cases hγ : (d : ℚ) * x0 + e * y0 = 0
  · by_cases hα : 2 * (a : ℚ) * x0 + b * y0 = 0
    · by_cases hβ : (b : ℚ) * x0 + 2 * c * y0 = 0
      · exfalso
        have h1 : D * x0 = 0 := by
          rw [hD]
          linear_combination (4 * (c : ℚ) * f - e ^ 2) * hα + ((d : ℚ) * e - 2 * b * f) * hβ +
            ((b : ℚ) * e - 2 * c * d) * hγ
        have h2 : D * y0 = 0 := by
          rw [hD]
          linear_combination ((d : ℚ) * e - 2 * b * f) * hα + (4 * (a : ℚ) * f - d ^ 2) * hβ +
            ((b : ℚ) * d - 2 * a * e) * hγ
        apply hne
        exact ⟨(mul_eq_zero.mp h1).resolve_left hD0, (mul_eq_zero.mp h2).resolve_left hD0⟩
      · exact OMA.line_2608 a b c d e f x0 y0 0 1 hQ (by rw [hγ]; simpa using hβ)
    · exact OMA.line_2608 a b c d e f x0 y0 1 0 hQ (by rw [hγ]; simpa using hα)
  · exact OMA.line_2608 a b c d e f x0 y0 0 0 hQ (by simpa using hγ)

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f _ hdet
  have hiv : (∃ x y : ℚ, conic a b c d e f x y = 0) →
      ∃ X Y U : ℤ, U ≠ 0 ∧ hom a b c d e f X Y U = 0 := by
    rintro ⟨x, y, hxy⟩
    refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, by positivity, ?_⟩
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have : ((hom a b c d e f (x.num * y.den) (y.num * x.den) (x.den * y.den) : ℤ) : ℚ) = 0 := by
      rw [OMA.homq_2608]
      simp only [hom, conic] at hxy ⊢
      push_cast
      rw [hx, hy]
      linear_combination ((x.den : ℚ) * y.den) ^ 2 * hxy
    exact_mod_cast this
  have h12 : (∃ x y : ℚ, conic a b c d e f x y = 0) ↔
      ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
    constructor
    · intro h
      obtain ⟨X, Y, U, hU, hh⟩ := hiv h
      exact ⟨X, Y, U, fun h' => hU (by simp only [Prod.mk.injEq] at h'; exact h'.2.2), hh⟩
    · rintro ⟨X, Y, U, hne, hh⟩
      have hq : hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) = 0 := by
        rw [← OMA.homq_2608]; exact_mod_cast hh
      by_cases hU : U = 0
      · subst hU
        apply OMA.inf_2608 a b c d e f hdet X Y
        · rintro ⟨h1, h2⟩
          apply hne
          have h1' : X = 0 := by exact_mod_cast h1
          have h2' : Y = 0 := by exact_mod_cast h2
          rw [h1', h2']
        · simp only [hom] at hq; push_cast at hq; linear_combination hq
      · have hUq : (U : ℚ) ≠ 0 := by exact_mod_cast hU
        refine ⟨X / U, Y / U, ?_⟩
        simp only [hom, conic] at hq ⊢
        field_simp
        linear_combination hq
  refine ⟨h12, ?_, fun h => hiv h⟩
  constructor
  · rintro ⟨X, Y, U, hne, hh⟩
    refine ⟨X, Y, U, fun h' => hne ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h' ⊢
      exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2.1, by exact_mod_cast h'.2.2⟩
    · rw [← OMA.homq_2608]; exact_mod_cast hh
  · rintro ⟨x, y, u, hne, hh⟩
    set D : ℕ := x.den * y.den * u.den with hDdef
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have hu : (u.num : ℚ) = u * u.den := (Rat.mul_den_eq_num u).symm
    refine ⟨x.num * y.den * u.den, y.num * x.den * u.den, u.num * x.den * y.den, ?_, ?_⟩
    · intro h'
      simp only [Prod.mk.injEq, mul_eq_zero, Rat.num_eq_zero, Nat.cast_eq_zero, Rat.den_ne_zero,
        or_false] at h'
      apply hne
      rw [h'.1, h'.2.1, h'.2.2]
    · have : ((hom a b c d e f (x.num * y.den * u.den) (y.num * x.den * u.den)
          (u.num * x.den * y.den) : ℤ) : ℚ) = 0 := by
        rw [OMA.homq_2608]
        simp only [hom] at hh ⊢
        push_cast
        rw [hx, hy, hu]
        linear_combination ((x.den : ℚ) * y.den * u.den) ^ 2 * hh
      exact_mod_cast this
