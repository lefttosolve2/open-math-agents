import OMAStatements.S_arxiv_2608_25975
import Mathlib

-- The conic lemma of arXiv:2608.25975 (subsection "Problem (P1)"). Clearing denominators gives
-- (i) ⇒ (ii) with l ≠ 0 and (iii) ⇒ (ii). For (ii) ⇒ (i) with a point P = (x0, y0, 0) at infinity, the
-- form restricted to the affine line R + t P is Q(R) + t ⟨R, M P⟩ (Q(P) = 0), where M is the matrix of
-- the form; M P ≠ 0 since det M ≠ 0, so for R = (0,0), (1,0) or (0,1) the slope is nonzero and
-- t = -Q(R) / ⟨R, M P⟩ gives a rational point.

namespace OMA.Proof_arxiv_2608_25975

open OMA.S_arxiv_2608_25975

lemma hom_cast (a b c d e f x y u : ℤ) :
    ((hom a b c d e f x y u : ℤ) : ℚ) = hom a b c d e f (x : ℚ) (y : ℚ) (u : ℚ) := by
  simp only [hom]; push_cast; ring

lemma i_to_ii (a b c d e f : ℤ) (x y : ℚ) (h : conic a b c d e f x y = 0) :
    ∃ k h l : ℤ, l ≠ 0 ∧ hom a b c d e f k h l = 0 := by
  refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, by positivity, ?_⟩
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  have e : ((hom a b c d e f (x.num * y.den) (y.num * x.den) (x.den * y.den) : ℤ) : ℚ) =
      ((x.den : ℚ) * y.den) ^ 2 * conic a b c d e f x y := by
    rw [hom_cast]; simp only [hom, conic]; push_cast; rw [hx, hy]; ring
  rw [h, mul_zero] at e
  exact_mod_cast e

lemma iii_to_ii (a b c d e f : ℤ) (x y u : ℚ) (hne : (x, y, u) ≠ (0, 0, 0))
    (h : hom a b c d e f x y u = 0) :
    ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
  set D : ℚ := (x.den : ℚ) * y.den * u.den with hD
  have hD0 : D ≠ 0 := by positivity
  have hx : ((x.num * y.den * u.den : ℤ) : ℚ) = x * D := by
    rw [hD]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hy : ((y.num * x.den * u.den : ℤ) : ℚ) = y * D := by
    rw [hD]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have hu : ((u.num * x.den * y.den : ℤ) : ℚ) = u * D := by
    rw [hD]; push_cast; rw [← Rat.mul_den_eq_num u]; ring
  refine ⟨x.num * y.den * u.den, y.num * x.den * u.den, u.num * x.den * y.den, ?_, ?_⟩
  · intro h0
    simp only [Prod.mk.injEq] at h0
    apply hne
    have e1 := hx; have e2 := hy; have e3 := hu
    rw [h0.1] at e1; rw [h0.2.1] at e2; rw [h0.2.2] at e3
    simp only [Int.cast_zero] at e1 e2 e3
    simp only [Prod.mk.injEq]
    exact ⟨(mul_eq_zero.1 e1.symm).resolve_right hD0, (mul_eq_zero.1 e2.symm).resolve_right hD0,
      (mul_eq_zero.1 e3.symm).resolve_right hD0⟩
  · have e : ((hom a b c d e f (x.num * y.den * u.den) (y.num * x.den * u.den)
        (u.num * x.den * y.den) : ℤ) : ℚ) = D ^ 2 * hom a b c d e f x y u := by
      rw [hom_cast, hx, hy, hu]; simp only [hom]; ring
    rw [h, mul_zero] at e
    exact_mod_cast e

lemma ii_to_i (a b c d e f : ℤ) (hdet : (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det ≠ 0)
    (x0 y0 u0 : ℤ) (hne : (x0, y0, u0) ≠ (0, 0, 0)) (h : hom a b c d e f x0 y0 u0 = 0) :
    ∃ x y : ℚ, conic a b c d e f x y = 0 := by
  rcases eq_or_ne u0 0 with hu | hu
  · subst hu
    have hP : a * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2 = 0 := by
      simpa [hom] using h
    set v1 := 2 * a * x0 + b * y0
    set v2 := b * x0 + 2 * c * y0
    set v3 := d * x0 + e * y0
    have hv : ¬ (v1 = 0 ∧ v2 = 0 ∧ v3 = 0) := by
      rintro ⟨h1, h2, h3⟩
      apply hdet
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨![x0, y0, 0], ?_, ?_⟩
      · intro h0
        apply hne
        have := congrFun h0 0; have := congrFun h0 1
        simp_all
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
    -- the line R + t P
    have key : ∀ r1 r2 : ℚ, r1 * v1 + r2 * v2 + v3 ≠ 0 → ∃ x y : ℚ, conic a b c d e f x y = 0 := by
      intro r1 r2 hL
      set L : ℚ := r1 * v1 + r2 * v2 + v3
      refine ⟨r1 + (-conic a b c d e f r1 r2 / L) * x0, r2 + (-conic a b c d e f r1 r2 / L) * y0, ?_⟩
      have hP' : (a : ℚ) * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2 = 0 := by exact_mod_cast hP
      have expand : ∀ t : ℚ, conic a b c d e f (r1 + t * x0) (r2 + t * y0) =
          conic a b c d e f r1 r2 + t * L + t ^ 2 * (a * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2) := by
        intro t
        simp only [conic, L, v1, v2, v3]; push_cast; ring
      rw [expand, hP']
      field_simp
      ring
    by_cases h3 : v3 = 0
    · by_cases h1 : v1 = 0
      · have h2 : v2 ≠ 0 := fun h2 => hv ⟨h1, h2, h3⟩
        exact key 0 1 (by rw [h3]; push_cast; simpa using h2)
      · exact key 1 0 (by rw [h3]; push_cast; simpa using h1)
    · exact key 0 0 (by simpa using h3)
  · refine ⟨x0 / u0, y0 / u0, ?_⟩
    have hu' : (u0 : ℚ) ≠ 0 := by exact_mod_cast hu
    have e : conic a b c d e f (x0 / u0) (y0 / u0) = hom a b c d e f (x0 : ℚ) y0 u0 / u0 ^ 2 := by
      simp only [conic, hom]; field_simp
    rw [e, ← hom_cast, h]; simp

theorem main_proof : ∀ a b c d e f : ℤ, (a, b, c) ≠ (0, 0, 0) →
    (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det ≠ 0 →
    ((∃ x y : ℚ, conic a b c d e f x y = 0) ↔
      ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) ∧
    ((∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) ↔
      ∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) ∧
    ((∃ x y : ℚ, conic a b c d e f x y = 0) →
      ∃ x y u : ℤ, u ≠ 0 ∧ hom a b c d e f x y u = 0) := by
  intro a b c d e f _ hdet
  refine ⟨⟨fun ⟨x, y, hxy⟩ => ?_, fun ⟨x, y, u, hne, h⟩ => ii_to_i a b c d e f hdet x y u hne h⟩,
    ⟨fun ⟨x, y, u, hne, h⟩ => ⟨x, y, u, ?_, by rw [← hom_cast, h]; simp⟩,
      fun ⟨x, y, u, hne, h⟩ => iii_to_ii a b c d e f x y u hne h⟩,
    fun ⟨x, y, hxy⟩ => ?_⟩
  · obtain ⟨k, h, l, hl, hh⟩ := i_to_ii a b c d e f x y hxy
    exact ⟨k, h, l, by simp [hl], hh⟩
  · intro h0
    apply hne
    simp only [Prod.mk.injEq] at h0 ⊢
    exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2.1, by exact_mod_cast h0.2.2⟩
  · obtain ⟨k, h, l, hl, hh⟩ := i_to_ii a b c d e f x y hxy
    exact ⟨k, h, l, hl, hh⟩

end OMA.Proof_arxiv_2608_25975

open OMA.Proof_arxiv_2608_25975 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := main_proof
