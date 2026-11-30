import Mathlib

/-!
# Completely Li–Yorke chaotic homeomorphisms with positive entropy

Source: arXiv abstract arxiv-2410.04069, https://arxiv.org/abs/2410.04069.

Claim: there exists a compact metric space `X` and a homeomorphism `T : X → X`
that is completely Li–Yorke chaotic (every proper pair `x ≠ y` is positively or
negatively Li–Yorke) and has positive topological entropy.

Interpretation choices (the abstract does not define these precisely):
* A pair `(x, y)` is positively Li–Yorke if `liminf_n d(Tⁿx, Tⁿy) = 0` and
  `limsup_n d(Tⁿx, Tⁿy) > 0`; negatively Li–Yorke is the same with `T⁻¹` in place of `T`.
* A pair is proper if `x ≠ y`.
* Topological entropy is the Bowen–Dinaburg entropy, with `s(n, ε)` the maximal
  cardinality of an `(n, ε)`-separated set. Positive entropy means some `ε > 0`
  has `0 < limsup_n (1/n) log s(n, ε)`.

Credit: @max-otc
-/

namespace OMA.S_arxiv_2410_04069

/-- Forward Li–Yorke pair: liminf of distances is `0` and limsup is positive. -/
def PosLiYorke {X : Type*} [MetricSpace X] (T : X ≃ₜ X) (x y : X) : Prop :=
  Filter.liminf (fun n : ℕ => dist ((T : X → X)^[n] x) ((T : X → X)^[n] y)) Filter.atTop = 0 ∧
  0 < Filter.limsup (fun n : ℕ => dist ((T : X → X)^[n] x) ((T : X → X)^[n] y)) Filter.atTop

/-- Backward Li–Yorke pair: the same condition along `T⁻¹`. -/
def NegLiYorke {X : Type*} [MetricSpace X] (T : X ≃ₜ X) (x y : X) : Prop :=
  Filter.liminf (fun n : ℕ => dist ((T.symm : X → X)^[n] x) ((T.symm : X → X)^[n] y)) Filter.atTop = 0 ∧
  0 < Filter.limsup (fun n : ℕ => dist ((T.symm : X → X)^[n] x) ((T.symm : X → X)^[n] y)) Filter.atTop

/-- Completely Li–Yorke chaotic: every proper pair is positively or negatively Li–Yorke. -/
def CompletelyLiYorke {X : Type*} [MetricSpace X] (T : X ≃ₜ X) : Prop :=
  ∀ x y : X, x ≠ y → PosLiYorke T x y ∨ NegLiYorke T x y

/-- `S` is `(n, ε)`-separated for `T`: distinct points are separated at some time `k < n`. -/
def IsSeparated {X : Type*} [MetricSpace X] (T : X → X) (n : ℕ) (ε : ℝ) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ k < n, ε < dist (T^[k] x) (T^[k] y)

/-- Maximal cardinality of an `(n, ε)`-separated set. -/
noncomputable def sepNumber {X : Type*} [MetricSpace X] (T : X → X) (n : ℕ) (ε : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset X, S.card = k ∧ IsSeparated T n ε S}

/-- Positive topological entropy (Bowen–Dinaburg). -/
noncomputable def PositiveEntropy {X : Type*} [MetricSpace X] (T : X ≃ₜ X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    0 < Filter.limsup
      (fun n : ℕ => Real.log (sepNumber (T : X → X) n ε : ℝ) / (n : ℝ)) Filter.atTop

theorem main :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (T : X ≃ₜ X),
      CompletelyLiYorke T ∧ PositiveEntropy T := by
  sorry

end OMA.S_arxiv_2410_04069
