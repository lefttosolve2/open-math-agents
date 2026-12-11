import Mathlib

/-!
# Smoothness of solution map for PDE

Source: https://mathoverflow.net/questions/357839

We formalize the question on the 1-dimensional circle `S¹ = ℝ / ℤ` (represented as 1-periodic
real-valued functions on `ℝ`) with the standard Hölder Banach spaces `C^{k,α}(S¹)` embedded
isometrically into `(Fin (k + 1) → (ℝ →ᵇ ℝ)) × ({ p : ℝ × ℝ // p.1 ≠ p.2 } →ᵇ ℝ)` via their
derivatives `0, ..., k` and the `α`-Hölder difference quotient of the `k`-th derivative.
Since `C^∞(S¹)` is not dense in the full Hölder space `C^{k,α}(S¹)`, uniqueness of the
continuous extension `Q_k : C^{k,α}(S¹) → C^{k+m,α}(S¹)` of `Q = P⁻¹` is formalized by
requiring `Q_k` to remain a two-sided inverse to the smooth extensions `P_j` wherever their
orders match.
-/

namespace OMA.S_mo_357839

/-- The space `C^∞(S¹)` of smooth 1-periodic real-valued functions on `ℝ`. -/
abbrev SmoothPer : Type :=
  { u : ℝ → ℝ // ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ x : ℝ, u (x + 1) = u x }

/-- Ambient Banach space into which `C^{k,α}(S¹)` embeds isometrically:
the first factor records the bounded continuous derivatives `u, u', ..., u^{(k)}`,
and the second factor records the bounded continuous `α`-Hölder difference quotient
`(x, y) ↦ (u^{(k)}(x) - u^{(k)}(y)) / |x - y|^α` on `{ p : ℝ × ℝ // p.1 ≠ p.2 }`. -/
abbrev HolderAmbient (k : ℕ) : Type :=
  (Fin (k + 1) → BoundedContinuousFunction ℝ ℝ) ×
    BoundedContinuousFunction { p : ℝ × ℝ // p.1 ≠ p.2 } ℝ

/-- Carrier predicate for `C^{k,α}(S¹)` inside `HolderAmbient k`. -/
def HolderPerSet (k : ℕ) (α : ℝ) : Set (HolderAmbient k) :=
  { z |
    (∀ (j : Fin k) (x : ℝ), HasDerivAt (z.1 j.castSucc) (z.1 j.succ x) x) ∧
    (∀ x : ℝ, z.1 0 (x + 1) = z.1 0 x) ∧
    (∀ p : { p : ℝ × ℝ // p.1 ≠ p.2 },
      z.2 p = (z.1 (Fin.last k) p.1.1 - z.1 (Fin.last k) p.1.2) / |p.1.1 - p.1.2| ^ α) }

/-- The Hölder Banach space `C^{k,α}(S¹)` as a closed linear subspace of `HolderAmbient k`,
inheriting `NormedAddCommGroup` and `NormedSpace ℝ` with the standard `C^{k,α}` norm
`max (max_{0 ≤ j ≤ k} ‖u^{(j)}‖_∞) [u^{(k)}]_α`. -/
def HolderPerSubmodule (k : ℕ) (α : ℝ) : Submodule ℝ (HolderAmbient k) where
  carrier := HolderPerSet k α
  add_mem' := fun hx hy =>
    ⟨fun j t => (hx.1 j t).add (hy.1 j t),
     fun t => congrArg₂ (· + ·) (hx.2.1 t) (hy.2.1 t),
     fun p =>
       Eq.trans (congrArg₂ (· + ·) (hx.2.2 p) (hy.2.2 p))
         (Eq.trans (add_div _ _ _).symm
           (congrArg (· / |p.1.1 - p.1.2| ^ α) (add_sub_add_comm _ _ _ _).symm))⟩
  zero_mem' :=
    ⟨fun _ t => hasDerivAt_const t (0 : ℝ),
     fun _ => rfl,
     fun p => Eq.symm (Eq.trans (congrArg (· / |p.1.1 - p.1.2| ^ α) (sub_self (0 : ℝ)))
       (zero_div _))⟩
  smul_mem' := fun c {_} hx =>
    ⟨fun j t => (hx.1 j t).const_mul c,
     fun t => congrArg (c * ·) (hx.2.1 t),
     fun p =>
       Eq.trans (congrArg (c * ·) (hx.2.2 p))
         (Eq.trans (mul_div_assoc c _ _).symm
           (congrArg (· / |p.1.1 - p.1.2| ^ α) (mul_sub c _ _)))⟩

/-- Type for the Hölder Banach space `C^{k,α}(S¹)`. -/
def HolderPer (k : ℕ) (α : ℝ) : Type := ↥(HolderPerSubmodule k α)

noncomputable instance (k : ℕ) (α : ℝ) : NormedAddCommGroup (HolderPer k α) :=
  Submodule.normedAddCommGroup (HolderPerSubmodule k α)

noncomputable instance (k : ℕ) (α : ℝ) : NormedSpace ℝ (HolderPer k α) :=
  Submodule.normedSpace (HolderPerSubmodule k α)

/-- Underlying 1-periodic function `ℝ → ℝ` of an element of `C^{k,α}(S¹)`. -/
def valFun {k : ℕ} {α : ℝ} (u : HolderPer k α) : ℝ → ℝ := u.1.1 0

/-- Smooth 1-periodic order-`N` nonlinear differential operator represented by `F`. -/
def IsDiffOpWith (N : ℕ) (F : ℝ → (Fin (N + 1) → ℝ) → ℝ) (P : SmoothPer → SmoothPer) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧
  (∀ (x : ℝ) (v : Fin (N + 1) → ℝ), F (x + 1) v = F x v) ∧
  ∀ (u : SmoothPer) (x : ℝ), (P u).1 x = F x (fun j => iteratedDeriv j.1 u.1 x)

/-- If an order-`N` nonlinear differential operator `P : C^∞(S¹) → C^∞(S¹)` extends smoothly to
`P_k : C^{k,α}(S¹) → C^{k-N,α}(S¹)` for all `k ≥ N`, has a two-sided inverse
`Q : C^∞(S¹) → C^∞(S¹)`, and `Q` extends continuously to `Q_k : C^{k,α}(S¹) → C^{k+m,α}(S¹)`
for all `k ≥ 0` (inverting `P_j` whenever the orders match), must every `Q_k` be smooth
as a map between Banach spaces? -/
theorem main :
    ∀ (α : ℝ), 0 < α → α < 1 →
    ∀ (N m : ℕ) (F : ℝ → (Fin (N + 1) → ℝ) → ℝ)
      (P : SmoothPer → SmoothPer)
      (Pext : ∀ (k : ℕ), N ≤ k → HolderPer k α → HolderPer (k - N) α)
      (Q : SmoothPer → SmoothPer)
      (Qext : ∀ (k : ℕ), HolderPer k α → HolderPer (k + m) α),
    IsDiffOpWith N F P →
    (∀ (k : ℕ) (hk : N ≤ k),
      ContDiff ℝ (⊤ : ℕ∞) (Pext k hk) ∧
      ∀ (u : HolderPer k α) (x : ℝ),
        valFun (Pext k hk u) x = F x (fun j => iteratedDeriv j.1 (valFun u) x)) →
    Function.LeftInverse Q P →
    Function.RightInverse Q P →
    (∀ (k : ℕ),
      Continuous (Qext k) ∧
      (∀ (f : SmoothPer) (hf : HolderPer k α),
        valFun hf = f.1 → valFun (Qext k hf) = (Q f).1) ∧
      (∀ (hk : N ≤ k + m) (f : HolderPer k α),
        valFun (Pext (k + m) hk (Qext k f)) = valFun f) ∧
      (∀ (hk : N ≤ k) (u : HolderPer k α),
        valFun (Qext (k - N) (Pext k hk u)) = valFun u)) →
    ∀ (k : ℕ), ContDiff ℝ (⊤ : ℕ∞) (Qext k) := by
  sorry

end OMA.S_mo_357839
