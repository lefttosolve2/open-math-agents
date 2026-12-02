import Mathlib

/-!
# MathOverflow 417087: Algebraic characterisation of the end space of a proper geodesic space in terms of non-continuous functions

Source: https://mathoverflow.net/questions/417087
Credit: @YevhenDiachenko0

For a proper geodesic metric space `X` the asker wants to prove `B_f(X) = C_f(X) + B_c(X)` and
`C_c(X) = B_c(X) ∩ C_d(X)`, where (per the post, after its edit, all functions `X → ℝ`):
`C_f` = continuous `f` with `f(X \ K)` finite for some compact `K`;
`C_c` = continuous `f` vanishing outside some compact `K`;
`B_f` = all `f` that are locally constant outside some compact `K` (the restriction of `f` to
`X \ K` is locally constant); `B_c` = all `f` vanishing outside some compact `K`.
`C_d` is not defined in the post: the second-isomorphism-theorem argument there needs
`C_d = C_f`, and the other natural reading is "all continuous functions", so both readings are
stated. `+` is the pointwise sum of sets of functions. Geodesic: any two points `x, y` are joined
by some `γ : ℝ → X` with `γ 0 = x`, `γ (dist x y) = y`, and `γ` isometric on `[0, dist x y]`.
-/

namespace OMA.S_mo_417087

open scoped Pointwise

/-- Geodesic metric space. -/
def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- `C_f(X)`. -/
def Cf (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ ∃ K : Set X, IsCompact K ∧ (f '' Kᶜ).Finite}

/-- `C_c(X)`. -/
def Cc (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f x = 0}

/-- `B_f(X)`: locally constant outside a compact subset. -/
def Bf (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∃ K : Set X, IsCompact K ∧ IsLocallyConstant (fun x : (Kᶜ : Set X) => f x)}

/-- `B_c(X)`: zero outside a compact subset. -/
def Bc (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f x = 0}

theorem main : ∀ (X : Type) [MetricSpace X] [ProperSpace X], IsGeodesic X →
    Bf X = Cf X + Bc X ∧ Cc X = Bc X ∩ Cf X ∧ Cc X = Bc X ∩ {f | Continuous f} := by
  sorry

end OMA.S_mo_417087
