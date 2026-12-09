import Mathlib

/-!
# Sobolev space for manifold with boundary

Source: https://mathoverflow.net/questions/200670

Resolves the closed-interval `[0, 1]` case of MO 200670 in both readings:
1. (Affirmative for suitable equivalent `L²_k`-inner products): There exist a sequence of smooth
   functions `f : ℕ → ℝ → ℝ` and, for every `k : ℕ`, a real inner product `B k` on the Sobolev
   space `H^k((0, 1))` whose induced norm is equivalent to the standard `H^k((0, 1))` norm, such
   that `(f n)` is pairwise orthogonal under `B k` (with strictly positive norm) and has dense
   finite linear span in `H^k((0, 1))` for all `k ≥ 0`.
2. (Negative for the standard `L²_k`-inner products): No indexed family of smooth functions on
   `[0, 1]` is simultaneously pairwise orthogonal in the standard `H^k((0, 1))` inner product
   `∑_{j ≤ k} ∫_0^1 u^(j) v^(j)` for all `k ≥ 0` and has dense finite linear span in `H^k((0, 1))`
   for all `k ≥ 0`.
-/

namespace OMA.S_mo_200670

open MeasureTheory

/-- Lebesgue measure restricted to `(0, 1)`. -/
noncomputable abbrev mu01 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The real Hilbert space `L²((0, 1))`. -/
abbrev L2Ioo : Type := Lp ℝ 2 mu01

/-- Ambient Hilbert space `(L²((0, 1)))^(k+1)` carrying the standard `H^k((0, 1))` inner product
`⟨u, v⟩ = ∑_{j ≤ k} ∫_0^1 u_j v_j` and norm `‖u‖² = ∑_{j ≤ k} ∫_0^1 u_j²`. -/
abbrev SobolevAmbient (k : ℕ) : Type := PiLp 2 (fun _ : Fin (k + 1) => L2Ioo)

/-- Distributional weak derivative on `(0, 1)` tested against `C_c^∞((0, 1))`. -/
def IsWeakDeriv (u v : L2Ioo) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 →
    ∫ x in Set.Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * deriv φ x =
      - ∫ x in Set.Ioo (0 : ℝ) 1, (v : ℝ → ℝ) x * φ x

/-- Membership in the classical Sobolev space `H^k((0, 1)) = W^{k,2}((0, 1))`: a tuple
`(u_0, u_1, ..., u_k) ∈ (L²((0, 1)))^(k+1)` where `u_{j+1}` is the weak derivative of `u_j`. -/
def IsSobolev (k : ℕ) (u : SobolevAmbient k) : Prop :=
  ∀ i : Fin k, IsWeakDeriv (u i.castSucc) (u i.succ)

/-- `u ∈ H^k((0, 1))` represents the smooth function `f : ℝ → ℝ` and its classical derivatives
up to order `k`. -/
def RepresentsSmooth (k : ℕ) (f : ℝ → ℝ) (u : SobolevAmbient k) : Prop :=
  ∀ i : Fin (k + 1), (u i : ℝ → ℝ) =ᵐ[mu01] iteratedDeriv i.val f

/-- `B` is a real inner product on `H^k((0, 1))` whose induced norm is equivalent to the standard
`H^k((0, 1))` Sobolev norm. -/
def IsEquivSobolevInner (k : ℕ) (B : SobolevAmbient k → SobolevAmbient k → ℝ) : Prop :=
  (∀ u v, IsSobolev k u → IsSobolev k v → B u v = B v u) ∧
  (∀ u v w, IsSobolev k u → IsSobolev k v → IsSobolev k w → B (u + v) w = B u w + B v w) ∧
  (∀ (c : ℝ) u v, IsSobolev k u → IsSobolev k v → B (c • u) v = c * B u v) ∧
  (∃ c C : ℝ, 0 < c ∧
    ∀ u, IsSobolev k u → c * ‖u‖ ^ 2 ≤ B u u ∧ B u u ≤ C * ‖u‖ ^ 2)

/-- `u : ι → SobolevAmbient k` has dense finite linear span in `H^k((0, 1))` in the `H^k` norm. -/
def HasDenseSpan {ι : Type*} (k : ℕ) (u : ι → SobolevAmbient k) : Prop :=
  ∀ w : SobolevAmbient k, IsSobolev k w → ∀ ε : ℝ, 0 < ε →
    ∃ s : Finset ι, ∃ a : ι → ℝ, ‖w - ∑ i ∈ s, a i • u i‖ < ε

/-- Main theorem settling MO 200670 on `[0, 1]` for both suitable equivalent `L²_k`-inner
products (affirmative) and the standard `L²_k`-inner products (negative). -/
theorem main :
    (∃ (f : ℕ → ℝ → ℝ) (u : ∀ k : ℕ, ℕ → SobolevAmbient k)
        (B : ∀ k : ℕ, SobolevAmbient k → SobolevAmbient k → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ k n, IsSobolev k (u k n) ∧ RepresentsSmooth k (f n) (u k n)) ∧
      (∀ k, IsEquivSobolevInner k (B k)) ∧
      (∀ k i j, i ≠ j → B k (u k i) (u k j) = 0) ∧
      (∀ k n, 0 < B k (u k n) (u k n)) ∧
      (∀ k, HasDenseSpan k (u k))) ∧
    (¬ ∃ (ι : Type) (f : ι → ℝ → ℝ) (u : ∀ k : ℕ, ι → SobolevAmbient k),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∀ k i, IsSobolev k (u k i) ∧ RepresentsSmooth k (f i) (u k i)) ∧
      (∀ k i j, i ≠ j → inner ℝ (u k i) (u k j) = 0) ∧
      (∀ k, HasDenseSpan k (u k))) := by
  sorry

end OMA.S_mo_200670
