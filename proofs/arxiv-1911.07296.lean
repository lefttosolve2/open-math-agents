import OMAStatements.S_arxiv_1911_07296
import Mathlib

-- Problem: arXiv 1911.07296, Theorem 1.1: primary conjugacy is transitive when xy ∈ {yx, (xy)^n}.
-- Upstream: formal-conjectures statements/arxiv-1911.07296.lean:0 (declaration OMA.S_arxiv_1911_07296.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `a = uv`, `b = vu = st`, `c = ts` in `S¹`. If `a = b` or `b = c` there is nothing to show.
Otherwise `u, v, s, t ∈ S`, `uv ≠ vu` and `ts ≠ st`, so the hypothesis gives `a^n = a` and
`c^n = c`. With `x = u b^(n-2) s` and `y = t v`:
`xy = u b^(n-1) v = (uv)^n = a` and `yx = t b^(n-1) s = (ts)^n = c`. -/

namespace OMA.PConjTrans

open OMA.S_arxiv_1911_07296

universe u

theorem pow_succ_mul {M : Type*} [Monoid M] (U V : M) (k : ℕ) :
    (U * V) ^ (k + 1) = U * (V * U) ^ k * V := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (U * V) (k + 1), ih, pow_succ (V * U) k]
    simp only [mul_assoc]

theorem idem {S : Type u} [Semigroup S] (n : ℕ)
    (hS : ∀ x y : S, x * y = y * x ∨ ((x * y : S) : WithOne S) = ((x * y : S) : WithOne S) ^ n)
    (a b : S) (x y : WithOne S) (ha : (a : WithOne S) = x * y) (hb : (b : WithOne S) = y * x)
    (hab : a ≠ b) : (a : WithOne S) ^ n = a := by
  induction x using WithOne.recOneCoe with
  | one =>
    have h : (a : WithOne S) = b := by rw [ha, hb, one_mul, mul_one]
    exact absurd (WithOne.coe_injective h) hab
  | coe x' =>
    induction y using WithOne.recOneCoe with
    | one =>
      have h : (a : WithOne S) = b := by rw [ha, hb, one_mul, mul_one]
      exact absurd (WithOne.coe_injective h) hab
    | coe y' =>
      rw [← WithOne.coe_mul] at ha hb
      have ha' := WithOne.coe_injective ha
      have hb' := WithOne.coe_injective hb
      rcases hS x' y' with h | h
      · exact absurd (show a = b by rw [ha', hb', h]) hab
      · rw [ha]
        exact h.symm

theorem solve :
    ∀ (S : Type u) [Semigroup S] (n : ℕ), 1 < n →
      (∀ x y : S, x * y = y * x ∨ ((x * y : S) : WithOne S) = ((x * y : S) : WithOne S) ^ n) →
      ∀ a b c : S, PConj a b → PConj b c → PConj a c := by
  intro S _ n hn hS a b c ⟨u, v, hau, hbv⟩ ⟨s, t, hbs, hct⟩
  by_cases hab : a = b
  · subst hab
    exact ⟨s, t, hbs, hct⟩
  by_cases hbc : b = c
  · subst hbc
    exact ⟨u, v, hau, hbv⟩
  have hA : (a : WithOne S) ^ n = a := idem n hS a b u v hau hbv hab
  have hC : (c : WithOne S) ^ n = c := by
    have hcb : c ≠ b := fun h => hbc h.symm
    exact idem n hS c b t s hct hbs hcb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨u * (b : WithOne S) ^ m * s, t * v, ?_, ?_⟩
  · have e : u * (b : WithOne S) ^ m * s * (t * v) = (u * v) ^ (m + 2) := by
      rw [show m + 2 = (m + 1) + 1 by ring, pow_succ_mul u v (m + 1), ← hbv,
        pow_succ (b : WithOne S) m, hbs]
      simp only [mul_assoc]
    rw [e, ← hau, hA]
  · have e : t * v * (u * (b : WithOne S) ^ m * s) = (t * s) ^ (m + 2) := by
      rw [show m + 2 = (m + 1) + 1 by ring, pow_succ_mul t s (m + 1), ← hbs,
        pow_succ' (b : WithOne S) m, hbv]
      simp only [mul_assoc]
    rw [e, ← hct, hC]

end OMA.PConjTrans

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_07296.main := OMA.PConjTrans.solve
