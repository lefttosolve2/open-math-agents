import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Basic

/-!
# Orbit-preserving maps on the real Stiefel manifold `V_{n, 2}`

Source: https://mathoverflow.net/questions/499570

Let `V_{n, 2}` be the real Stiefel manifold of orthonormal `2`-frames in `ℝ^n`, let
`a(v₁, v₂) = (-v₁, -v₂)` be the antipodal involution, and let `p : V_{n, 2} → PV_{n, 2}` be the
quotient map to the projective Stiefel manifold `PV_{n, 2} = V_{n, 2} / (x ~ a(x))`.

Define the space of orbit-preserving continuous self-maps
`F(V_{n, 2}) = {f : V_{n, 2} → V_{n, 2} | p(f(a(x))) = p(f(x))}`
and the homotopy-relaxed space
`F̂(V_{n, 2}) = {f : V_{n, 2} → V_{n, 2} | f ∘ a ≃ f or f ∘ a ≃ a ∘ f}`,
where `≃` denotes free homotopy, both equipped with the subspace topology inherited from the
compact-open topology on `C(V_{n, 2}, V_{n, 2})`.

MathOverflow 499570 asks whether `π₀(F(V_{n, 2}), id)` and `π₀(F̂(V_{n, 2}), id)` are the same.
For `n ≥ 3`, `V_{n, 2}` is connected, so `F(V_{n, 2})` coincides with
`{f | f ∘ a = f or f ∘ a = a ∘ f}` and sits inside `F̂(V_{n, 2})`. We formalize the question as
whether the inclusion-induced map on path components is bijective for every `n ≥ 3`.
-/

namespace OMA.S_mo_499570

/-- The real Stiefel manifold `V_{n, 2}` of orthonormal `2`-frames in `ℝ^n`. -/
abbrev Stiefel2 (n : ℕ) : Type :=
  {p : (Fin n → ℝ) × (Fin n → ℝ) //
    (∑ i, p.1 i ^ 2) = 1 ∧ (∑ i, p.2 i ^ 2) = 1 ∧ (∑ i, p.1 i * p.2 i) = 0}

/-- The antipodal map `a(v₁, v₂) = (-v₁, -v₂)` on `V_{n, 2}` as a bare function. -/
def antipodalFun {n : ℕ} (p : Stiefel2 n) : Stiefel2 n :=
  ⟨(-p.1.1, -p.1.2),
    (Finset.sum_congr rfl fun i _ => neg_sq (p.1.1 i)).trans p.2.1,
    (Finset.sum_congr rfl fun i _ => neg_sq (p.1.2 i)).trans p.2.2.1,
    (Finset.sum_congr rfl fun i _ => neg_mul_neg (p.1.1 i) (p.1.2 i)).trans p.2.2.2⟩

/-- The antipodal map `a(v₁, v₂) = (-v₁, -v₂)` as a continuous self-map of `V_{n, 2}`. -/
def antipodal (n : ℕ) : C(Stiefel2 n, Stiefel2 n) :=
  ⟨antipodalFun,
    Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).neg.prodMk
        (continuous_snd.comp continuous_subtype_val).neg)
      _⟩

/-- The antipodal equivalence relation `(v₁, v₂) ~ (-v₁, -v₂)` on `V_{n, 2}`. -/
def antipodalSetoid (n : ℕ) : Setoid (Stiefel2 n) where
  r x y := x = y ∨ x = antipodalFun y
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun heq => Or.inl heq.symm) fun heq =>
        Or.inr ((Subtype.ext (Prod.ext (neg_neg _).symm (neg_neg _).symm)).trans
          (congrArg antipodalFun heq.symm))
      trans := fun hxy hyz => hxy.elim (fun h => h ▸ hyz) fun h1 =>
        hyz.elim (fun h2 => Or.inr (h1.trans (congrArg antipodalFun h2))) fun h2 =>
          Or.inl (h1.trans ((congrArg antipodalFun h2).trans
            (Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))))) }

/-- The projective Stiefel manifold `PV_{n, 2} = V_{n, 2} / (x ~ a(x))`. -/
abbrev ProjStiefel2 (n : ℕ) : Type :=
  Quotient (antipodalSetoid n)

/-- The quotient covering map `p : V_{n, 2} → PV_{n, 2}`. -/
def proj (n : ℕ) : Stiefel2 n → ProjStiefel2 n :=
  Quotient.mk (antipodalSetoid n)

/-- The set `F(V_{n, 2})` of orbit-preserving continuous self-maps of `V_{n, 2}`. -/
def OrbitPreservingSet (n : ℕ) : Set C(Stiefel2 n, Stiefel2 n) :=
  {f | ∀ x : Stiefel2 n, proj n (f (antipodal n x)) = proj n (f x)}

/-- The subspace `F(V_{n, 2}) ⊆ C(V_{n, 2}, V_{n, 2})`. -/
abbrev OrbitPreserving (n : ℕ) : Type :=
  {f : C(Stiefel2 n, Stiefel2 n) // f ∈ OrbitPreservingSet n}

/-- The set `F̂(V_{n, 2})` of maps orbit-preserving up to free homotopy. -/
def HomotopyOrbitPreservingSet (n : ℕ) : Set C(Stiefel2 n, Stiefel2 n) :=
  {f | (f.comp (antipodal n)).Homotopic f ∨
    (f.comp (antipodal n)).Homotopic ((antipodal n).comp f)}

/-- The subspace `F̂(V_{n, 2}) ⊆ C(V_{n, 2}, V_{n, 2})`. -/
abbrev HomotopyOrbitPreserving (n : ℕ) : Type :=
  {f : C(Stiefel2 n, Stiefel2 n) // f ∈ HomotopyOrbitPreservingSet n}

/-- The set of path components `π₀(X)` of a topological space `X`. -/
abbrev Pi0 (X : Type) [TopologicalSpace X] : Type :=
  Quotient (pathSetoid X)

/-- The map on `π₀` induced by the inclusion `F(V_{n, 2}) ⊆ F̂(V_{n, 2})`. -/
def inclusionPi0 (n : ℕ)
    (h : OrbitPreservingSet n ⊆ HomotopyOrbitPreservingSet n) :
    Pi0 (OrbitPreserving n) → Pi0 (HomotopyOrbitPreserving n) :=
  Quotient.map (fun f => ⟨f.1, h f.2⟩)
    (fun _ _ hJ => Joined.map hJ
      (Continuous.subtype_mk continuous_subtype_val fun f => h f.2))

/-- Whether the inclusion `F(V_{n, 2}) ↪ F̂(V_{n, 2})` induces a bijection on path components
for every `n ≥ 3`. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∀ h : OrbitPreservingSet n ⊆ HomotopyOrbitPreservingSet n,
        Function.Bijective (inclusionPi0 n h) := by
  sorry

end OMA.S_mo_499570
