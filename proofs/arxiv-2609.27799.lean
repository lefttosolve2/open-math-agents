import OMAStatements.S_arxiv_2609_27799
import Mathlib

/-!
In coordinates `combination a b c d e = (-b - c + d + e, a + b - c - d, b + 3 c + d)`.
A vector `(v₁, v₂, v₃)` is `combination (v₂ - v₃) v₃ 0 0 (v₁ + v₃)`. The two displayed relations
are checked by computation. The combination vanishes exactly when `b = -3 c - d`,
`a = 4 c + 2 d` and `e = -2 c - 2 d`, i.e. for the unique pair of coefficients `(c, c + d)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  have key : ∀ a b c d e : ℤ, OMA.S_arxiv_2609_27799.combination a b c d e =
      (-b - c + d + e, a + b - c - d, b + 3 * c + d) := by
    intro a b c d e
    show (a * 0 + b * (-1) + c * (-1) + d * 1 + e * 1,
      a * 1 + b * 1 + c * (-1) + d * (-1) + e * 0,
      a * 0 + b * 1 + c * 3 + d * 1 + e * 0) = _
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨?_, by decide, by decide, fun a b c d e => ?_⟩
  · rintro ⟨v1, v2, v3⟩
    refine ⟨v2 - v3, v3, 0, 0, v1 + v3, ?_⟩
    rw [key, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · rw [key, Prod.mk_eq_zero, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(c, c + d), ?_, ?_⟩
      · show a = 2 * c + 2 * (c + d) ∧ b = -2 * c - (c + d) ∧ c = c ∧ d = -c + (c + d) ∧
          e = -2 * (c + d)
        omega
      · rintro ⟨s, t⟩ ⟨_, _, h5, h6, _⟩
        change c = s at h5
        change d = -s + t at h6
        rw [Prod.mk.injEq]
        omega
    · rintro ⟨⟨s, t⟩, ⟨h4, h5, h6, h7, h8⟩, _⟩
      change a = 2 * s + 2 * t at h4
      change b = -2 * s - t at h5
      change c = s at h6
      change d = -s + t at h7
      change e = -2 * t at h8
      omega
