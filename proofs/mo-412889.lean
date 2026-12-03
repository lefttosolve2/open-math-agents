import OMAStatements.S_mo_412889
import Mathlib

/-!
Write `E χ = exp (∑ s, χ s * X s)`. Expanding the product of the two sums, the left side is
`(1 / |G|) ^ 2 * ∑ χ, ∑ ψ, E χ * E ψ * ∑ g, χ (-g) * ψ (-(h - g))`. The inner sum equals
`ψ (-h) * ∑ g, (ψ - χ) g`, which by orthogonality of characters is `ψ (-h) * |G|` if `χ = ψ`
and `0` otherwise. The double sum collapses to `(1 / |G|) * ∑ χ, χ (-h) * E χ ^ 2`, and
`E χ ^ 2 = exp (∑ s, χ s * (2 * X s))`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412889.main := by
  intro G _ _ X h
  classical
  have orth : ∀ χ ψ : AddChar G ℂ, ∑ g, χ (-g) * ψ (-(h - g)) =
      if χ = ψ then ψ (-h) * (Fintype.card G : ℂ) else 0 := by
    intro χ ψ
    have e1 : ∀ g, χ (-g) * ψ (-(h - g)) = ψ (-h) * (ψ - χ) g := by
      intro g
      rw [AddChar.sub_apply, show -(h - g) = g + -h by abel, AddChar.map_add_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun g _ => e1 g), ← Finset.mul_sum, AddChar.sum_eq_ite]
    by_cases hχψ : χ = ψ
    · rw [if_pos (sub_eq_zero.mpr hχψ.symm), if_pos hχψ]
    · rw [if_neg (fun e => hχψ (sub_eq_zero.mp e).symm), if_neg hχψ, mul_zero]
  have key : ∀ (E : AddChar G ℂ → ℂ) (c : ℂ), c * (Fintype.card G : ℂ) = 1 →
      ∑ g, (c * ∑ χ : AddChar G ℂ, χ (-g) * E χ) * (c * ∑ ψ : AddChar G ℂ, ψ (-(h - g)) * E ψ)
        = c * ∑ χ : AddChar G ℂ, χ (-h) * (E χ * E χ) := by
    intro E c hc
    have e2 : ∀ g, (c * ∑ χ : AddChar G ℂ, χ (-g) * E χ) *
        (c * ∑ ψ : AddChar G ℂ, ψ (-(h - g)) * E ψ) =
        ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
          c * c * (E χ * E ψ) * (χ (-g) * ψ (-(h - g))) := by
      intro g
      rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      ring
    rw [Finset.sum_congr rfl fun g _ => e2 g, Finset.sum_comm]
    have step : ∀ χ : AddChar G ℂ, ∑ g, ∑ ψ : AddChar G ℂ,
        c * c * (E χ * E ψ) * (χ (-g) * ψ (-(h - g))) =
        c * c * (Fintype.card G : ℂ) * (χ (-h) * (E χ * E χ)) := by
      intro χ
      rw [Finset.sum_comm]
      have e3 : ∀ ψ : AddChar G ℂ, ∑ g, c * c * (E χ * E ψ) * (χ (-g) * ψ (-(h - g))) =
          c * c * (E χ * E ψ) * ∑ g, χ (-g) * ψ (-(h - g)) :=
        fun ψ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl fun ψ _ => e3 ψ]
      simp only [orth, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      ring
    rw [Finset.sum_congr rfl fun χ _ => step χ, ← Finset.mul_sum, mul_assoc c c, hc, mul_one]
  have hcard : 1 / (Fintype.card G : ℂ) * (Fintype.card G : ℂ) = 1 :=
    one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have k := key (fun χ => Complex.exp (∑ s, χ s * X s)) _ hcard
  simp only [OMA.S_mo_412889.tau]
  rw [k]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Complex.exp_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  ring
