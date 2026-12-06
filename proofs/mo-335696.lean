import OMAStatements.S_mo_335696
import Mathlib

/-!
# Proof of MO 335696: A line meets a circle in at most two points

Setting `zᵢ = b * xᵢ - a * yᵢ`, the identity `(a^2 + b^2) * (xᵢ^2 + yᵢ^2) = c^2 + zᵢ^2`
gives `z₁^2 = z₂^2 = z₃^2`, so at least two of `z₁, z₂, z₃` coincide. Since `a^2 + b^2 > 0`,
matching both `a * x + b * y = c` and `b * x - a * y = z` forces the two points to agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab hl1 hl2 hl3 hc1 hc2 hc3
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · positivity
    · positivity
  let z₁ : ℝ := b * x₁ - a * y₁
  let z₂ : ℝ := b * x₂ - a * y₂
  let z₃ : ℝ := b * x₃ - a * y₃
  have hz : ∀ u v : ℝ, a * u + b * v = c → u ^ 2 + v ^ 2 = r ^ 2 →
      (b * u - a * v) ^ 2 = (a ^ 2 + b ^ 2) * r ^ 2 - c ^ 2 := by
    intro u v hl hc
    calc
      (b * u - a * v) ^ 2 = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) - (a * u + b * v) ^ 2 := by ring
      _ = (a ^ 2 + b ^ 2) * r ^ 2 - c ^ 2 := by rw [hc, hl]
  have hz1 : z₁ ^ 2 = (a ^ 2 + b ^ 2) * r ^ 2 - c ^ 2 := hz x₁ y₁ hl1 hc1
  have hz2 : z₂ ^ 2 = (a ^ 2 + b ^ 2) * r ^ 2 - c ^ 2 := hz x₂ y₂ hl2 hc2
  have hz3 : z₃ ^ 2 = (a ^ 2 + b ^ 2) * r ^ 2 - c ^ 2 := hz x₃ y₃ hl3 hc3
  have h12 : z₁ = z₂ ∨ z₁ = -z₂ := sq_eq_sq_iff_eq_or_eq_neg.mp (hz1.trans hz2.symm)
  have h13 : z₁ = z₃ ∨ z₁ = -z₃ := sq_eq_sq_iff_eq_or_eq_neg.mp (hz1.trans hz3.symm)
  have hpair : ∀ u₁ v₁ u₂ v₂ : ℝ, a * u₁ + b * v₁ = c → a * u₂ + b * v₂ = c →
      b * u₁ - a * v₁ = b * u₂ - a * v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ hu1 hu2 hz
    have hx : (a ^ 2 + b ^ 2) * (u₁ - u₂) = 0 := by linear_combination a * (hu1 - hu2) + b * hz
    have hy : (a ^ 2 + b ^ 2) * (v₁ - v₂) = 0 := by linear_combination b * (hu1 - hu2) - a * hz
    have hux : u₁ - u₂ = 0 := (mul_eq_zero.mp hx).resolve_left hab_pos.ne'
    have huy : v₁ - v₂ = 0 := (mul_eq_zero.mp hy).resolve_left hab_pos.ne'
    exact ⟨sub_eq_zero.mp hux, sub_eq_zero.mp huy⟩
  rcases h12 with heq12 | hneg12
  · exact Or.inl (hpair x₁ y₁ x₂ y₂ hl1 hl2 heq12)
  · rcases h13 with heq13 | hneg13
    · exact Or.inr (Or.inl (hpair x₁ y₁ x₃ y₃ hl1 hl3 heq13))
    · exact Or.inr (Or.inr (hpair x₂ y₂ x₃ y₃ hl2 hl3 (by dsimp [z₂, z₃] at *; linarith)))
