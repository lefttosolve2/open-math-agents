import OMAStatements.S_arxiv_2608_25975
import Mathlib

open OMA.S_arxiv_2608_25975

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f habc hdet
  have hD : (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f] : Matrix (Fin 3) (Fin 3) ℤ).det
      = 8 * a * c * f - 2 * a * e ^ 2 - 2 * b ^ 2 * f + 2 * b * d * e - 2 * c * d ^ 2 := by
    rw [Matrix.det_fin_three]; simp; ring
  rw [hD] at hdet
  have L1 : ∀ X Y U : ℤ, ((hom a b c d e f X Y U : ℤ) : ℚ)
      = hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) := by
    intro X Y U
    unfold hom
    push_cast
    ring
  have Lhomog : ∀ x y u t : ℚ, hom a b c d e f (x * t) (y * t) (u * t)
      = t ^ 2 * hom a b c d e f x y u := by
    intro x y u t
    unfold hom
    ring
  have Laff : ∀ x y : ℚ, hom a b c d e f x y 1 = conic a b c d e f x y := by
    intro x y
    unfold hom conic
    ring
  have LF : ∀ x y : ℚ, conic a b c d e f x y = 0 →
      ∃ X Y U : ℤ, U ≠ 0 ∧ hom a b c d e f X Y U = 0 := by
    intro x y hxy
    refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, ?_, ?_⟩
    · exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
    · have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
      have h : ((hom a b c d e f (x.num * y.den : ℤ) (y.num * x.den : ℤ) (x.den * y.den : ℤ) : ℤ)
          : ℚ) = 0 := by
        rw [L1]
        push_cast
        rw [hx, hy]
        have e1 : hom a b c d e f (x * (x.den : ℚ) * (y.den : ℚ)) (y * (y.den : ℚ) * (x.den : ℚ))
            ((x.den : ℚ) * (y.den : ℚ))
            = ((x.den : ℚ) * (y.den : ℚ)) ^ 2 * hom a b c d e f x y 1 := by
          rw [← Lhomog]
          congr 1 <;> ring
        rw [e1, Laff, hxy, mul_zero]
      exact_mod_cast h
  have LB : ∀ X Y U : ℤ, U ≠ 0 → hom a b c d e f X Y U = 0 →
      ∃ x y : ℚ, conic a b c d e f x y = 0 := by
    intro X Y U hU h
    have hU' : (U : ℚ) ≠ 0 := by exact_mod_cast hU
    have hQ : hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) = 0 := by
      rw [← L1, h]; simp
    refine ⟨X / U, Y / U, ?_⟩
    have e1 : hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ)
        = (U : ℚ) ^ 2 * hom a b c d e f (X / U : ℚ) (Y / U) 1 := by
      rw [← Lhomog]
      congr 1 <;> field_simp
    rw [e1, Laff] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero 2 hU')
  have LB0 : ∀ X Y : ℤ, (X ≠ 0 ∨ Y ≠ 0) → hom a b c d e f X Y (0 : ℤ) = 0 →
      ∃ x y : ℚ, conic a b c d e f x y = 0 := by
    intro X Y hXY h0
    have hZ : a * X ^ 2 + b * X * Y + c * Y ^ 2 = 0 := by
      unfold hom at h0
      simpa using h0
    have hQ : (a : ℚ) * X ^ 2 + b * X * Y + c * Y ^ 2 = 0 := by exact_mod_cast hZ
    by_cases hγ : d * X + e * Y = 0
    · have hγ' : (d : ℚ) * X + e * Y = 0 := by exact_mod_cast hγ
      by_cases hα : 2 * a * X + b * Y = 0
      · by_cases hβ : b * X + 2 * c * Y = 0
        · exfalso
          have hX : (8 * a * c * f - 2 * a * e ^ 2 - 2 * b ^ 2 * f + 2 * b * d * e
              - 2 * c * d ^ 2) * X = 0 := by
            linear_combination (4 * c * f - e ^ 2) * hα + (d * e - 2 * b * f) * hβ
              + (b * e - 2 * c * d) * hγ
          have hY : (8 * a * c * f - 2 * a * e ^ 2 - 2 * b ^ 2 * f + 2 * b * d * e
              - 2 * c * d ^ 2) * Y = 0 := by
            linear_combination (d * e - 2 * b * f) * hα + (4 * a * f - d ^ 2) * hβ
              + (b * d - 2 * a * e) * hγ
          rcases hXY with h | h
          · exact hdet ((mul_eq_zero.mp hX).resolve_right h)
          · exact hdet ((mul_eq_zero.mp hY).resolve_right h)
        · have hβ' : (b : ℚ) * X + 2 * c * Y ≠ 0 := by exact_mod_cast hβ
          refine ⟨(-(c + e + f : ℚ) / (b * X + 2 * c * Y)) * X,
            1 + (-(c + e + f : ℚ) / (b * X + 2 * c * Y)) * Y, ?_⟩
          have ht : (-(c + e + f : ℚ) / (b * X + 2 * c * Y)) * (b * X + 2 * c * Y)
              = -(c + e + f : ℚ) := div_mul_cancel₀ _ hβ'
          generalize (-(c + e + f : ℚ) / (b * X + 2 * c * Y)) = t at ht
          have key : conic a b c d e f (t * X) (1 + t * Y)
              = t ^ 2 * (a * X ^ 2 + b * X * Y + c * Y ^ 2)
                + t * (b * X + 2 * c * Y) + t * (d * X + e * Y) + (c + e + f) := by
            unfold conic; ring
          rw [key, hQ, hγ', ht]; ring
      · have hα' : 2 * (a : ℚ) * X + b * Y ≠ 0 := by exact_mod_cast hα
        refine ⟨1 + (-(a + d + f : ℚ) / (2 * a * X + b * Y)) * X,
          (-(a + d + f : ℚ) / (2 * a * X + b * Y)) * Y, ?_⟩
        have ht : (-(a + d + f : ℚ) / (2 * a * X + b * Y)) * (2 * a * X + b * Y)
            = -(a + d + f : ℚ) := div_mul_cancel₀ _ hα'
        generalize (-(a + d + f : ℚ) / (2 * a * X + b * Y)) = t at ht
        have key : conic a b c d e f (1 + t * X) (t * Y)
            = t ^ 2 * (a * X ^ 2 + b * X * Y + c * Y ^ 2)
              + t * (2 * a * X + b * Y) + t * (d * X + e * Y) + (a + d + f) := by
          unfold conic; ring
        rw [key, hQ, hγ', ht]; ring
    · have hγ' : (d : ℚ) * X + e * Y ≠ 0 := by exact_mod_cast hγ
      refine ⟨(-(f : ℚ) / (d * X + e * Y)) * X, (-(f : ℚ) / (d * X + e * Y)) * Y, ?_⟩
      have ht : (-(f : ℚ) / (d * X + e * Y)) * (d * X + e * Y) = -(f : ℚ) :=
        div_mul_cancel₀ _ hγ'
      generalize (-(f : ℚ) / (d * X + e * Y)) = t at ht
      have key : conic a b c d e f (t * X) (t * Y)
          = t ^ 2 * (a * X ^ 2 + b * X * Y + c * Y ^ 2) + t * (d * X + e * Y) + f := by
        unfold conic; ring
      rw [key, hQ, ht]; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, h⟩
    obtain ⟨X, Y, U, hU, hh⟩ := LF x y h
    refine ⟨X, Y, U, ?_, hh⟩
    intro heq
    simp only [Prod.mk.injEq] at heq
    exact hU heq.2.2
  · rintro ⟨X, Y, U, hne, h⟩
    by_cases hU : U = 0
    · subst hU
      apply LB0 X Y _ h
      by_contra hcon
      push_neg at hcon
      apply hne
      rw [hcon.1, hcon.2]
    · exact LB X Y U hU h
  · rintro ⟨X, Y, U, hne, h⟩
    refine ⟨X, Y, U, ?_, ?_⟩
    · intro heq
      simp only [Prod.mk.injEq] at heq
      apply hne
      have h1 : X = 0 := by exact_mod_cast heq.1
      have h2 : Y = 0 := by exact_mod_cast heq.2.1
      have h3 : U = 0 := by exact_mod_cast heq.2.2
      rw [h1, h2, h3]
    · rw [← L1, h]; simp
  · rintro ⟨x, y, u, hne, h⟩
    have hDen : ((x.den : ℚ) * y.den * u.den) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr x.den_ne_zero)
        (Nat.cast_ne_zero.mpr y.den_ne_zero)) (Nat.cast_ne_zero.mpr u.den_ne_zero)
    have hX : ((x.num * y.den * u.den : ℤ) : ℚ) = x * ((x.den : ℚ) * y.den * u.den) := by
      push_cast; rw [← Rat.mul_den_eq_num x]; ring
    have hY : ((y.num * x.den * u.den : ℤ) : ℚ) = y * ((x.den : ℚ) * y.den * u.den) := by
      push_cast; rw [← Rat.mul_den_eq_num y]; ring
    have hU : ((u.num * x.den * y.den : ℤ) : ℚ) = u * ((x.den : ℚ) * y.den * u.den) := by
      push_cast; rw [← Rat.mul_den_eq_num u]; ring
    refine ⟨x.num * y.den * u.den, y.num * x.den * u.den, u.num * x.den * y.den, ?_, ?_⟩
    · intro heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2, h3⟩ := heq
      apply hne
      have hx0 : x = 0 := by
        rw [h1] at hX
        exact (mul_eq_zero.mp (by simpa using hX.symm)).resolve_right hDen
      have hy0 : y = 0 := by
        rw [h2] at hY
        exact (mul_eq_zero.mp (by simpa using hY.symm)).resolve_right hDen
      have hu0 : u = 0 := by
        rw [h3] at hU
        exact (mul_eq_zero.mp (by simpa using hU.symm)).resolve_right hDen
      rw [hx0, hy0, hu0]
    · have h' : ((hom a b c d e f (x.num * y.den * u.den : ℤ) (y.num * x.den * u.den : ℤ)
          (u.num * x.den * y.den : ℤ) : ℤ) : ℚ) = 0 := by
        rw [L1, hX, hY, hU, Lhomog, h, mul_zero]
      exact_mod_cast h'
  · rintro ⟨x, y, h⟩
    exact LF x y h
