import OMAStatements.S_mo_251138
import Mathlib

/-!
All conjuncts are explicit integer identities.  The only real content is that the
form on the fibre of X equals minus one half of the sum of the four squares
(a - 2 b_i)^2, which gives evenness, non-positivity and the Zariski lemma.
The statements about the four exceptional curves are finite checks.
-/

open OMA.S_mo_251138 in
theorem OMA.solution : type_of% @OMA.S_mo_251138.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u v
    change ((-u, -v) : Int × Int) = (u, v) ↔ u = 0 ∧ v = 0
    constructor
    · intro h
      have h1 : -u = u := congrArg Prod.fst h
      have h2 : -v = v := congrArg Prod.snd h
      exact ⟨by omega, by omega⟩
    · rintro ⟨hu, hv⟩
      rw [hu, hv]
      rfl
  · intro u v
    change ((-u * -u, -u * -v, -v * -v) : Int × Int × Int) = (u * u, u * v, v * v) ∧
      (u * u) * (v * v) - (u * v) * (u * v) = 0
    constructor
    · rw [neg_mul_neg, neg_mul_neg, neg_mul_neg]
    · ring
  · intro u s
    refine ⟨?_, ?_, ?_⟩
    · change ((-u, -u * s) : Int × Int) = (-u, -(u * s))
      rw [neg_mul]
    · change ((-u, s) : Int × Int) = (u, s) ↔ u = 0
      constructor
      · intro h
        have h1 : -u = u := congrArg Prod.fst h
        omega
      · intro h
        rw [h]
        rfl
    · change ((-u * -u, s) : Int × Int) = (u * u, s)
      rw [neg_mul_neg]
  · intro r v
    refine ⟨?_, ?_, ?_⟩
    · change ((r * -v, -v) : Int × Int) = (-(r * v), -v)
      rw [mul_neg]
    · change ((r, -v) : Int × Int) = (r, v) ↔ v = 0
      constructor
      · intro h
        have h1 : -v = v := congrArg Prod.snd h
        omega
      · intro h
        rw [h]
        rfl
    · change ((r, -v * -v) : Int × Int) = (r, v * v)
      rw [neg_mul_neg]
  · intro D
    obtain ⟨a, b⟩ := D
    have key : pairX ⟨a, b⟩ ⟨a, b⟩ = (-2) * a * a + a * (b 0 + b 1 + b 2 + b 3) +
        a * (b 0 + b 1 + b 2 + b 3) -
        2 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 3 * b 3) := rfl
    have hfib : pairX fiberX ⟨a, b⟩ = (-2) * 2 * a + 2 * (b 0 + b 1 + b 2 + b 3) +
        a * (1 + 1 + 1 + 1) - 2 * (1 * b 0 + 1 * b 1 + 1 * b 2 + 1 * b 3) := rfl
    have h1 : ∃ q : Int, pairX ⟨a, b⟩ ⟨a, b⟩ = 2 * q :=
      ⟨-a * a + a * (b 0 + b 1 + b 2 + b 3) -
        (b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 3 * b 3), by rw [key]; ring⟩
    have h2 : pairX ⟨a, b⟩ ⟨a, b⟩ ≤ 0 := by
      rw [key]
      nlinarith [sq_nonneg (a - 2 * b 0), sq_nonneg (a - 2 * b 1), sq_nonneg (a - 2 * b 2),
        sq_nonneg (a - 2 * b 3)]
    have h3 : pairX ⟨a, b⟩ ⟨a, b⟩ ≠ -1 := by
      intro h
      obtain ⟨q, hq⟩ := h1
      rw [hq] at h
      omega
    have h4 : pairX ⟨a, b⟩ ⟨a, b⟩ = 0 ↔
        a = 2 * b 0 ∧ b 1 = b 0 ∧ b 2 = b 0 ∧ b 3 = b 0 := by
      constructor
      · intro h
        rw [key] at h
        have e0 : (a - 2 * b 0) ^ 2 = 0 := by
          nlinarith [sq_nonneg (a - 2 * b 0), sq_nonneg (a - 2 * b 1),
            sq_nonneg (a - 2 * b 2), sq_nonneg (a - 2 * b 3)]
        have e1 : (a - 2 * b 1) ^ 2 = 0 := by
          nlinarith [sq_nonneg (a - 2 * b 0), sq_nonneg (a - 2 * b 1),
            sq_nonneg (a - 2 * b 2), sq_nonneg (a - 2 * b 3)]
        have e2 : (a - 2 * b 2) ^ 2 = 0 := by
          nlinarith [sq_nonneg (a - 2 * b 0), sq_nonneg (a - 2 * b 1),
            sq_nonneg (a - 2 * b 2), sq_nonneg (a - 2 * b 3)]
        have e3 : (a - 2 * b 3) ^ 2 = 0 := by
          nlinarith [sq_nonneg (a - 2 * b 0), sq_nonneg (a - 2 * b 1),
            sq_nonneg (a - 2 * b 2), sq_nonneg (a - 2 * b 3)]
        have f0 : a - 2 * b 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp e0
        have f1 : a - 2 * b 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp e1
        have f2 : a - 2 * b 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp e2
        have f3 : a - 2 * b 3 = 0 := (pow_eq_zero_iff two_ne_zero).mp e3
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rintro ⟨g0, g1, g2, g3⟩
        rw [key, g0, g1, g2, g3]
        ring
    have h5 : pairX fiberX ⟨a, b⟩ = 0 := by
      rw [hfib]
      ring
    exact ⟨h1, h2, h3, h4, h5⟩
  · decide
  · intro D1 D2
    obtain ⟨a1, b1⟩ := D1
    obtain ⟨a2, b2⟩ := D2
    change (-4) * a1 * a2 + a1 * (2 * b2 0 + 2 * b2 1 + 2 * b2 2 + 2 * b2 3) +
        a2 * (2 * b1 0 + 2 * b1 1 + 2 * b1 2 + 2 * b1 3) -
        (2 * b1 0 * (2 * b2 0) + 2 * b1 1 * (2 * b2 1) + 2 * b1 2 * (2 * b2 2) +
          2 * b1 3 * (2 * b2 3)) =
      2 * ((-2) * a1 * a2 + a1 * (b2 0 + b2 1 + b2 2 + b2 3) +
        a2 * (b1 0 + b1 1 + b1 2 + b1 3) -
        2 * (b1 0 * b2 0 + b1 1 * b2 1 + b1 2 * b2 2 + b1 3 * b2 3))
    ring
  · intro D
    obtain ⟨c, e⟩ := D
    change (-4) * 1 * c + 1 * (e 0 + e 1 + e 2 + e 3) + c * (1 + 1 + 1 + 1) -
      (1 * e 0 + 1 * e 1 + 1 * e 2 + 1 * e 3) = 0
    ring
  · decide
  · decide
