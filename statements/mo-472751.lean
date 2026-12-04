import Mathlib

/-!
# Is the topological dimension of spacetime fixed for causally isomorphic spacetimes?

Source: https://mathoverflow.net/questions/472751
Credit: @bufoproover

Suppose two time-oriented spacetimes are not homeomorphic in their manifold
topologies. On each spacetime, write p ≪ q when there is a future-directed
timelike path from p to q. Suppose there is a bijection φ between the spacetimes
such that, for every p and q in the first spacetime, p ≪ q if and only if
φ(p) ≪ φ(q) in the second. If both spacetimes are causal, meaning that neither
has a closed future-directed non-spacelike path, must their topological
dimensions agree? The statement formalizes the negative answer.

A spacetime is a connected, Hausdorff, second-countable smooth real manifold
without boundary. The model for dimension n + 1 is Euclidean space with
coordinates indexed by Fin (n + 1), for n a natural number. This model
dimension is the topological dimension of the manifold. The Lorentzian
metric has one negative direction, indexed by 0, and all other directions
positive. Its diagonal evaluation on the tangent bundle is smooth, and
the time orientation is represented by a continuous timelike field T.
A path is a finite nonempty concatenation of C¹ pieces parametrized on
[0, 1], with derivatives taken within that interval, including at its
endpoints. Each velocity v satisfies g(v, T) < 0 and satisfies g(v, v) < 0
for a timelike path or g(v, v) ≤ 0 for a non-spacelike path. In particular,
zero velocities do not count. A path is closed when its endpoints agree.
The bijection preserving ≪ need not be continuous.
-/

namespace OMA.S_mo_472751

open scoped Manifold ContDiff BigOperators

abbrev MetricField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] :=
  (p : M) → TangentSpace (𝓡 (n + 1)) p →L[ℝ]
    TangentSpace (𝓡 (n + 1)) p →L[ℝ] ℝ

abbrev TimeField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] :=
  (p : M) → TangentSpace (𝓡 (n + 1)) p

def IsTimeOrientedLorentzian {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M] (g : MetricField n M) (T : TimeField n M) : Prop :=
  (∀ p : M, ∃ e : TangentSpace (𝓡 (n + 1)) p ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
    ∀ v w, g p v w =
      -(e v 0 * e w 0) + ∑ i : Fin n, e v i.succ * e w i.succ) ∧
  ContMDiff ((𝓡 (n + 1)).prod (𝓡 (n + 1))) (𝓘(ℝ, ℝ)) ∞
    (fun v : TangentBundle (𝓡 (n + 1)) M => g v.proj v.snd v.snd) ∧
  Continuous (fun p : M => (⟨p, T p⟩ : TangentBundle (𝓡 (n + 1)) M)) ∧
  (∀ p : M, g p (T p) (T p) < 0)

def FuturePath {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    (r : ℝ → ℝ → Prop) (g : MetricField n M) (T : TimeField n M) : M → M → Prop :=
  Relation.TransGen (fun p q =>
    ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 (n + 1)) 1 γ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let v := (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 (n + 1)) γ (Set.Icc 0 1) t) (1 : ℝ)
        r (g (γ t) v v) 0 ∧ g (γ t) v (T (γ t)) < 0)

def IsCausal {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    (g : MetricField n M) (T : TimeField n M) : Prop :=
  ∀ p : M, ¬ FuturePath (n := n) (· ≤ ·) g T p p

theorem main :
    ¬ (∀ (n₁ n₂ : ℕ) (M₁ M₂ : Type*)
      [TopologicalSpace M₁] [TopologicalSpace M₂]
      [T2Space M₁] [T2Space M₂]
      [SecondCountableTopology M₁] [SecondCountableTopology M₂]
      [ConnectedSpace M₁] [ConnectedSpace M₂]
      [ChartedSpace (EuclideanSpace ℝ (Fin (n₁ + 1))) M₁]
      [ChartedSpace (EuclideanSpace ℝ (Fin (n₂ + 1))) M₂]
      [IsManifold (𝓡 (n₁ + 1)) ∞ M₁] [IsManifold (𝓡 (n₂ + 1)) ∞ M₂]
      (g₁ : MetricField n₁ M₁) (g₂ : MetricField n₂ M₂)
      (T₁ : TimeField n₁ M₁) (T₂ : TimeField n₂ M₂),
      IsTimeOrientedLorentzian (n := n₁) g₁ T₁ →
      IsTimeOrientedLorentzian (n := n₂) g₂ T₂ →
      ¬ Nonempty (M₁ ≃ₜ M₂) →
      IsCausal (n := n₁) g₁ T₁ →
      IsCausal (n := n₂) g₂ T₂ →
      (∃ φ : M₁ ≃ M₂, ∀ p q : M₁,
        FuturePath (n := n₁) (· < ·) g₁ T₁ p q ↔
          FuturePath (n := n₂) (· < ·) g₂ T₂ (φ p) (φ q)) →
      n₁ + 1 = n₂ + 1) := by
  sorry

end OMA.S_mo_472751
