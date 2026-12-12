import OMAStatements.S_mo_245575
import Mathlib

/-!
Idea. Part 1: in characteristic two the two maps are mutually inverse (the corrections
are multiples of 2), and substituting the inverse map into the equation of J gives exactly
`t^4` times the equation of X plus an explicit multiple of 2; since `t = s^2` is nonzero
this yields the equivalence. Part 2: the shift `x2 = x + t^3 + t` changes the right-hand
side by an explicit multiple of 2; for the degree bound, `w^2` has degree at most 8 and
`X^2 * w` at most 6, so the coefficient of `X^9` equals 1. Part 3: evaluating the
functional identity at the points (0,0), (0,1), (1,0), (-1,0), (1,1) forces `w = s = r = 0`
and then `u^4 = d^2`, `u^6 = d^3`, hence `d = u^2`, contradicting that `d` is not a square;
the base-changed equation is `s^6` times the original one. Part 4 is a ring identity.
-/

open OMA.S_mo_245575 in
theorem OMA.solution : type_of% @OMA.S_mo_245575.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 s hs
    have hT : (s ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hs)
    have ha : ∀ p : K × K, moPhi s (moPhiInv s p) = p := by
      rintro ⟨x, y⟩
      have hx : ((s ^ 2) ^ 2 * x + s + s) / (s ^ 2) ^ 2 = x := by
        rw [div_eq_iff hT]
        linear_combination s * h2
      show (((s ^ 2) ^ 2 * x + s + s) / (s ^ 2) ^ 2,
          (s ^ 2) ^ 2 * (y + ((s ^ 2) ^ 2 + 1 + x ^ 2) * s) / (s ^ 2) ^ 2 +
            ((s ^ 2) ^ 2 + 1 + (((s ^ 2) ^ 2 * x + s + s) / (s ^ 2) ^ 2) ^ 2) * s) = (x, y)
      rw [hx, mul_div_cancel_left₀ _ hT, Prod.mk.injEq]
      exact ⟨rfl, by linear_combination (((s ^ 2) ^ 2 + 1 + x ^ 2) * s) * h2⟩
    have hb : ∀ p : K × K, moPhiInv s (moPhi s p) = p := by
      rintro ⟨X, Y⟩
      obtain ⟨x, hx⟩ : ∃ x : K, x = (X + s) / (s ^ 2) ^ 2 := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : K, w = Y / (s ^ 2) ^ 2 := ⟨_, rfl⟩
      have hx' : x * (s ^ 2) ^ 2 = X + s := (eq_div_iff hT).mp hx
      have hw' : w * (s ^ 2) ^ 2 = Y := (eq_div_iff hT).mp hw
      show ((s ^ 2) ^ 2 * ((X + s) / (s ^ 2) ^ 2) + s,
          (s ^ 2) ^ 2 * (Y / (s ^ 2) ^ 2 +
            ((s ^ 2) ^ 2 + 1 + ((X + s) / (s ^ 2) ^ 2) ^ 2) * s +
            ((s ^ 2) ^ 2 + 1 + ((X + s) / (s ^ 2) ^ 2) ^ 2) * s)) = (X, Y)
      rw [← hx, ← hw, Prod.mk.injEq]
      exact ⟨by linear_combination hx' + s * h2,
        by linear_combination hw' + ((s ^ 2) ^ 2 * (((s ^ 2) ^ 2 + 1 + x ^ 2) * s)) * h2⟩
    have hid : ∀ x y : K,
        ((s ^ 2) ^ 2 * (y + ((s ^ 2) ^ 2 + 1 + x ^ 2) * s)) ^ 2 +
          (s ^ 2) ^ 2 * ((s ^ 2) ^ 2 * (y + ((s ^ 2) ^ 2 + 1 + x ^ 2) * s)) -
          (((s ^ 2) ^ 2 * x + s) ^ 3 + s ^ 2 * ((s ^ 2) ^ 2 + 1) * ((s ^ 2) ^ 2 * x + s) ^ 2 +
            s ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + 1) * ((s ^ 2) ^ 2 * x + s) +
            (s ^ 2) ^ 2 * ((s ^ 2) ^ 5 + (s ^ 2) ^ 3 + (s ^ 2) ^ 2 + 1)) =
        (s ^ 2) ^ 4 * (y ^ 2 + y -
          s ^ 2 * (((x ^ 2) ^ 2 + x * x ^ 2 * s ^ 2 + x ^ 2 * (s ^ 2) ^ 2 + x * (s ^ 2) ^ 3 +
            (s ^ 2) ^ 4) + (x ^ 2 + x * s ^ 2 + (s ^ 2) ^ 2))) := by
      intro x y
      linear_combination ((s ^ 2) ^ 4 * y * ((s ^ 2) ^ 2 + 1 + x ^ 2) * s + (s ^ 2) ^ 9 +
        (s ^ 2) ^ 5 * x ^ 4 + (s ^ 2) ^ 7 + (s ^ 2) ^ 7 * x ^ 2 + (s ^ 2) ^ 5 * x ^ 2 -
        s * (s ^ 2) ^ 4 * x ^ 2 - 2 * (s ^ 2) ^ 3 * x - s * s ^ 2 - (s ^ 2) ^ 5 * x * s -
        (s ^ 2) ^ 3 * x * s - (s ^ 2) ^ 4 - (s ^ 2) ^ 2) * h2
    have gen : ∀ A B C D E : K, E ≠ 0 → A - B = E * (C - D) → (C = D ↔ A = B) := by
      intro A B C D E hE h
      constructor
      · intro h1
        linear_combination h + E * h1
      · intro h1
        have h3 : E * (C - D) = 0 := by linear_combination h1 - h
        rcases mul_eq_zero.mp h3 with h0 | h0
        · exact absurd h0 hE
        · exact sub_eq_zero.mp h0
    have key : ∀ x y : K,
        moSurfaceX (s ^ 2) (x, y) ↔ moSurfaceJ (s ^ 2) (moPhiInv s (x, y)) := by
      intro x y
      have h := gen _ _ _ _ _ (pow_ne_zero 4 (pow_ne_zero 2 hs)) (hid x y)
      exact h
    refine ⟨ha, hb, ?_⟩
    intro p
    have h : moSurfaceX (s ^ 2) (moPhi s p) ↔
        moSurfaceJ (s ^ 2) (moPhiInv s (moPhi s p)) := key _ _
    rw [hb p] at h
    exact h
  · intro K _ h2
    refine ⟨?_, ?_⟩
    · intro t x y2
      have hJR : (x + t ^ 3 + t) ^ 3 + t * (t ^ 2 + 1) * (x + t ^ 3 + t) ^ 2 +
          t * (t ^ 5 + t ^ 3 + 1) * (x + t ^ 3 + t) + t ^ 2 * (t ^ 5 + t ^ 3 + t ^ 2 + 1) =
          x ^ 3 + (t ^ 4 + t ^ 2 + t) * x + (t ^ 9 + t ^ 7) := by
        linear_combination (2 * (t ^ 3 + t) * x ^ 2 + (3 * t ^ 6 + 5 * t ^ 4 + 2 * t ^ 2) * x +
          (t ^ 3 + t) ^ 3 + t ^ 7 + t ^ 5 + t ^ 4 + t ^ 2) * h2
      show y2 ^ 2 + t ^ 2 * y2 = (x + t ^ 3 + t) ^ 3 + t * (t ^ 2 + 1) * (x + t ^ 3 + t) ^ 2 +
          t * (t ^ 5 + t ^ 3 + 1) * (x + t ^ 3 + t) + t ^ 2 * (t ^ 5 + t ^ 3 + t ^ 2 + 1) ↔
        y2 ^ 2 + t ^ 2 * y2 = x ^ 3 + (t ^ 4 + t ^ 2 + t) * x + (t ^ 9 + t ^ 7)
      rw [hJR]
    · intro w hw
      apply Polynomial.le_natDegree_of_ne_zero
      have h1 : (w ^ 2).coeff 9 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt Polynomial.natDegree_pow_le (by omega))
      have h3 : (Polynomial.X ^ 2 * w).coeff 9 = 0 := by
        have h := Polynomial.coeff_X_pow_mul w 2 7
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show w.natDegree < 7 by omega)] at h
        exact h
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, h1, h3,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
      norm_num
  · intro K _ h2 h3 a b d ha hb hns hiso
    obtain ⟨u, r, s, w, hu, h⟩ := hiso
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have hm := h (-1) 0
    have h11 := h 1 1
    have hB : 2 * u ^ 3 * w = 0 := by linear_combination h01 - h00
    have hA : 2 * u ^ 5 * s = 0 := by linear_combination h11 - h10 - h01 + h00
    have hw : w = 0 := by
      rcases mul_eq_zero.mp hB with h0 | h0
      · exact absurd h0 (mul_ne_zero h2 (pow_ne_zero 3 hu))
      · exact h0
    have hs : s = 0 := by
      rcases mul_eq_zero.mp hA with h0 | h0
      · exact absurd h0 (mul_ne_zero h2 (pow_ne_zero 5 hu))
      · exact h0
    rw [hw, hs] at h00 h10 hm
    have hC : 2 * 3 * u ^ 4 * r = 0 := by linear_combination 2 * h00 - h10 - hm
    have hr : r = 0 := by
      rcases mul_eq_zero.mp hC with h0 | h0
      · exact absurd h0 (mul_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero 4 hu))
      · exact h0
    rw [hr] at h00 h10 hm
    have hD : 2 * a * u ^ 2 * (u ^ 4 - d ^ 2) = 0 := by linear_combination h10 - hm
    have hF : b * (u ^ 6 - d ^ 3) = 0 := by linear_combination h00
    have h4 : u ^ 4 - d ^ 2 = 0 := by
      rcases mul_eq_zero.mp hD with h0 | h0
      · exact absurd h0 (mul_ne_zero (mul_ne_zero h2 ha) (pow_ne_zero 2 hu))
      · exact h0
    have h6 : u ^ 6 - d ^ 3 = 0 := by
      rcases mul_eq_zero.mp hF with h0 | h0
      · exact absurd h0 hb
      · exact h0
    have h7 : u ^ 4 * (d - u ^ 2) = 0 := by linear_combination d * h4 - h6
    rcases mul_eq_zero.mp h7 with h0 | h0
    · exact pow_ne_zero 4 hu h0
    · exact hns u (sub_eq_zero.mp h0).symm
  · intro L _ a b s hs x y
    show y ^ 2 = x ^ 3 + a * x + b ↔
      (s ^ 3 * y) ^ 2 = (s ^ 2 * x) ^ 3 + a * (s ^ 2) ^ 2 * (s ^ 2 * x) + b * (s ^ 2) ^ 3
    constructor
    · intro h
      linear_combination s ^ 6 * h
    · intro h
      have h6 : s ^ 6 * (y ^ 2 - (x ^ 3 + a * x + b)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h6 with h0 | h0
      · exact absurd h0 (pow_ne_zero 6 hs)
      · exact sub_eq_zero.mp h0
  · intro K _ a b d
    constructor
    · show -16 * (4 * (a * d ^ 2) ^ 3 + 27 * (b * d ^ 3) ^ 2) =
        d ^ 6 * (-16 * (4 * a ^ 3 + 27 * b ^ 2))
      ring
    · ring
