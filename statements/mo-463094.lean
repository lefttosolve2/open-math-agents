import Mathlib

/-!
# MathOverflow 463094: Existence of a almost increase ω₁^ω₁ sequence mod [ω₁]^{<ω₁} with length ω₂

Source: https://mathoverflow.net/questions/463094
Credit: @YevhenDiachenko0

The textbook sequence: for `α < ω₁`, `g_α` is the constant function `α`; for `ω₁ ≤ α < ω₂`, with
`h_α : ω₁ → α` a bijection, `g_α(γ) = ot(h_α[γ])` (order type of the image of `γ = {ξ | ξ < γ}`).
The question asks why, for `α ≥ ω₁` and `β < α`, `g_α` is almost larger than `g_β` modulo the
ideal `[ω₁]^{<ω₁}` of countable subsets of `ω₁`, i.e. why `{γ < ω₁ | g_α(γ) ≤ g_β(γ)}` is
countable. The bijections `h_α` are arbitrary (they are a parameter `h`); `ω₁, ω₂` are the initial
ordinals of `ℵ₁, ℵ₂`. Order types live in `Ordinal.{1}`, so `g_α = α` is lifted. The value of
`g h α` for `α ≥ ω₂` is a junk value never used.
-/

namespace OMA.S_mo_463094

/-- `ω₁`, the initial ordinal of `ℵ₁`. -/
noncomputable def w1 : Ordinal.{0} := (Cardinal.aleph 1).ord

/-- `ω₂`, the initial ordinal of `ℵ₂`. -/
noncomputable def w2 : Ordinal.{0} := (Cardinal.aleph 2).ord

/-- The order type of a set of ordinals. -/
noncomputable def ot (S : Set Ordinal.{0}) : Ordinal.{1} :=
  Ordinal.type ((· < ·) : S → S → Prop)

/-- The textbook sequence built from the chosen bijections `h α : ω₁ ≃ α` (`ω₁ ≤ α < ω₂`). -/
noncomputable def g (h : ∀ α : Ordinal.{0}, w1 ≤ α → α < w2 → (Set.Iio w1 ≃ Set.Iio α))
    (α γ : Ordinal.{0}) : Ordinal.{1} :=
  if hα : w1 ≤ α ∧ α < w2 then
    ot ((fun x => ((h α hα.1 hα.2 x : Set.Iio α) : Ordinal.{0})) ''
      {x : Set.Iio w1 | (x : Ordinal.{0}) < γ})
  else Ordinal.lift.{1} α

theorem main : ∀ h : (∀ α : Ordinal.{0}, w1 ≤ α → α < w2 → (Set.Iio w1 ≃ Set.Iio α)),
    ∀ α β : Ordinal.{0}, w1 ≤ α → α < w2 → β < α →
      Set.Countable {γ : Ordinal.{0} | γ < w1 ∧ g h α γ ≤ g h β γ} := by
  sorry

end OMA.S_mo_463094
