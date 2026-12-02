import OMAStatements.S_mo_123122

/-!
Every polynomial is `A + X B` with `A = a (X ^ 2)` and `B = b (X ^ 2)` (even and odd parts).
Substituting `-X` fixes `A` and `B`, so `g (X) g (-X) = A ^ 2 - X ^ 2 B ^ 2`, which is
`(a ^ 2 - X b ^ 2) (X ^ 2)`. Substitution of `X ^ 2` is injective, which gives one direction;
conversely `g = A - X B` works.
-/

open Polynomial

namespace MO123122

theorem even_odd (g : ℚ[X]) : ∃ a b : ℚ[X], g = a.comp (X ^ 2) + X * b.comp (X ^ 2) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a1, b1, h1⟩ := hp
    obtain ⟨a2, b2, h2⟩ := hq
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    rw [add_comp, add_comp, mul_add]
    calc p + q = (a1.comp (X ^ 2) + X * b1.comp (X ^ 2))
          + (a2.comp (X ^ 2) + X * b2.comp (X ^ 2)) := by rw [← h1, ← h2]
      _ = a1.comp (X ^ 2) + a2.comp (X ^ 2)
          + (X * b1.comp (X ^ 2) + X * b2.comp (X ^ 2)) := by ring
  | monomial n c =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · refine ⟨monomial m c, 0, ?_⟩
      rw [monomial_comp, zero_comp, mul_zero, add_zero, ← pow_mul, C_mul_X_pow_eq_monomial]
    · refine ⟨0, monomial m c, ?_⟩
      rw [monomial_comp, zero_comp, zero_add, ← pow_mul, ← C_mul_X_pow_eq_monomial, pow_succ]
      ring

theorem comp_sq_injective : Function.Injective fun p : ℚ[X] => p.comp (X ^ 2) := by
  intro p q hpq
  apply Polynomial.expand_injective (R := ℚ) (n := 2) (by norm_num)
  rw [coe_expand]
  exact hpq

theorem comp_neg (p : ℚ[X]) : (p.comp (X ^ 2)).comp (-X) = p.comp (X ^ 2) := by
  rw [comp_assoc, pow_comp, X_comp, neg_sq]

end MO123122

open MO123122 in
theorem OMA.solution : type_of% @OMA.S_mo_123122.main := by
  intro f
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, rfl⟩ := even_odd g
    refine ⟨a, b, comp_sq_injective ?_⟩
    have h1 : (a.comp (X ^ 2) + X * b.comp (X ^ 2)).comp (-X)
        = a.comp (X ^ 2) - X * b.comp (X ^ 2) := by
      rw [add_comp, mul_comp, X_comp, comp_neg, comp_neg]
      ring
    rw [h1] at hg
    show f.comp (X ^ 2) = (a ^ 2 - X * b ^ 2).comp (X ^ 2)
    rw [hg, sub_comp, mul_comp, pow_comp, pow_comp, X_comp]
    ring
  · rintro ⟨a, b, rfl⟩
    refine ⟨a.comp (X ^ 2) - X * b.comp (X ^ 2), ?_⟩
    have h1 : (a.comp (X ^ 2) - X * b.comp (X ^ 2)).comp (-X)
        = a.comp (X ^ 2) + X * b.comp (X ^ 2) := by
      rw [sub_comp, mul_comp, X_comp, comp_neg, comp_neg]
      ring
    rw [h1, sub_comp, mul_comp, pow_comp, pow_comp, X_comp]
    ring
