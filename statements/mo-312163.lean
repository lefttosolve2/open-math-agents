import Mathlib

/-!
# A Question on Plancherel decomposition of p-adic groups

Source: https://mathoverflow.net/questions/312163

Let `G` be a unimodular locally profinite (e.g., reductive `p`-adic) group with bi-invariant
Haar measure `μ`, and let `π` be an irreducible admissible smooth unitary representation of `G`
on a complex inner product space `V`. We formalize the space `C_c^∞(G)` of locally constant,
compactly supported complex-valued functions on `G`, the canonical `G`-equivariant surjection
`Φ : C_c^∞(G) ↠ Hom_G(C_c^∞(G), π)^⋆ ⊗ π` (where `Hom_G(C_c^∞(G), π)^⋆` denotes the smooth dual
of the smooth `G`-intertwiner space), and the Plancherel trace form
`(f₁, f₂)_π = tr(π(f₁) π(f₂)^⋆)`. The theorem states that `Φ` exists uniquely and is
surjective, and that the trace form `(f₁, f₂)_π` factors uniquely through `Φ` as a `G`-invariant
positive-semidefinite Hermitian sesquilinear form on `Hom_G(C_c^∞(G), π)^⋆ ⊗ π`.
-/

open MeasureTheory TensorProduct

namespace OMA.S_mo_312163

universe u

/-- A topological group is locally profinite (a td-group) if the identity admits a neighborhood
basis consisting of compact open subgroups. -/
def IsLocallyProfinite (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ nhds (1 : G), ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ U

/-- The complex vector space `C_c^∞(G)` of locally constant, compactly supported functions
`G → ℂ`. -/
def CcInfty (G : Type u) [TopologicalSpace G] : Submodule ℂ (G → ℂ) where
  carrier := {f : G → ℂ | IsLocallyConstant f ∧ HasCompactSupport f}
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨IsLocallyConstant.const (0 : ℂ), HasCompactSupport.zero⟩
  smul_mem' := fun c _ hf => ⟨hf.1.comp (c • ·), hf.2.smul_left⟩

/-- Left translation `(L_g f)(x) = f(g⁻¹ * x)` on `C_c^∞(G)`. -/
def leftTrans {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) : CcInfty G →ₗ[ℂ] CcInfty G where
  toFun f :=
    ⟨fun x => f.1 (g⁻¹ * x),
      ⟨f.2.1.comp_continuous (continuous_const_mul g⁻¹),
        f.2.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right translation `(R_g f)(x) = f(x * g)` on `C_c^∞(G)`. -/
def rightTrans {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) : CcInfty G →ₗ[ℂ] CcInfty G where
  toFun f :=
    ⟨fun x => f.1 (x * g),
      ⟨f.2.1.comp_continuous (continuous_mul_const g),
        f.2.2.comp_homeomorph (Homeomorph.mulRight g)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The standard involution `f^⋆(x) = conj(f(x⁻¹))` on `C_c^∞(G)`. -/
def starCc {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : CcInfty G) : CcInfty G :=
  ⟨fun x => star (f.1 x⁻¹),
    ⟨(f.2.1.comp_continuous continuous_inv).comp star,
      (f.2.2.comp_homeomorph (Homeomorph.inv G)).comp_left (star_zero ℂ)⟩⟩

/-- The `K`-fixed subspace `V^K` of a unitary representation `π`. -/
def fixedSubspace {G V : Type u} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (K : OpenSubgroup G) : Submodule ℂ V where
  carrier := {v : V | ∀ k ∈ K, π k v = v}
  add_mem' := fun hv hw k hk => (map_add (π k) _ _).trans (congrArg₂ (· + ·) (hv k hk) (hw k hk))
  zero_mem' := fun k _ => map_zero (π k)
  smul_mem' := fun c _ hv k hk => (map_smul (π k) c _).trans (congrArg (c • ·) (hv k hk))

/-- A representation `π` is smooth if every vector is fixed by some compact open subgroup. -/
def IsSmoothRep {G V : Type u} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∀ v : V, ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ v ∈ fixedSubspace π K

/-- A representation `π` is admissible if `V^K` is finite-dimensional for every compact open
subgroup `K`. -/
def IsAdmissibleRep {G V : Type u} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∀ K : OpenSubgroup G, IsCompact (K : Set G) → FiniteDimensional ℂ (fixedSubspace π K)

/-- A representation `π` is irreducible if `V` is nontrivial and has no proper nonzero
`G`-invariant subspace. -/
def IsIrreducibleRep {G V : Type u} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ (g : G) (v : V), v ∈ W → π g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The space `Hom_G(C_c^∞(G), π)` of `G`-equivariant linear maps for left translation. -/
def HomG {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) : Submodule ℂ (CcInfty G →ₗ[ℂ] V) where
  carrier := {l : CcInfty G →ₗ[ℂ] V | ∀ (g : G) (f : CcInfty G), l (leftTrans g f) = π g (l f)}
  add_mem' := fun hl hm g f =>
    (congrArg₂ (· + ·) (hl g f) (hm g f)).trans (map_add (π g) _ _).symm
  zero_mem' := fun g _ => (map_zero (π g)).symm
  smul_mem' := fun c _ hl g f =>
    (congrArg (c • ·) (hl g f)).trans (map_smul (π g) c _).symm

/-- The left `G`-action on `Hom_G(C_c^∞(G), π)` induced by right translation:
`(h · l)(f) = l(R_{h⁻¹} f)`. -/
def rightActHom {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (h : G) : HomG π →ₗ[ℂ] HomG π where
  toFun l :=
    ⟨l.1.comp (rightTrans h⁻¹), fun g f =>
      (congrArg l.1
        (Subtype.ext (funext fun x => congrArg f.1 (mul_assoc g⁻¹ x h⁻¹).symm) :
          rightTrans h⁻¹ (leftTrans g f) = leftTrans g (rightTrans h⁻¹ f))).trans
        (l.2 g (rightTrans h⁻¹ f))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The smooth part of `Hom_G(C_c^∞(G), π)` under the right-translation `G`-action. -/
def SmoothHomG {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) : Submodule ℂ (HomG π) where
  carrier :=
    {l : HomG π | l = 0 ∨ ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      ∀ k ∈ K, rightActHom π k l = l}
  add_mem' := fun {x y} hl hm =>
    Or.elim hl
      (fun h0 => h0.symm ▸ (zero_add y).symm ▸ hm)
      (fun ⟨K₁, hK₁, h₁⟩ =>
        Or.elim hm
          (fun h0 => h0.symm ▸ (add_zero x).symm ▸ Or.inr ⟨K₁, hK₁, h₁⟩)
          (fun ⟨K₂, _, h₂⟩ =>
            Or.inr ⟨K₁ ⊓ K₂, hK₁.inter_right K₂.isClosed, fun k hk =>
              (map_add (rightActHom π k) x y).trans
                (congrArg₂ (· + ·) (h₁ k hk.1) (h₂ k hk.2))⟩))
  zero_mem' := Or.inl rfl
  smul_mem' := fun c x hl =>
    Or.elim hl
      (fun h0 => Or.inl (h0.symm ▸ smul_zero c))
      (fun ⟨K, hK, h⟩ =>
        Or.inr ⟨K, hK, fun k hk =>
          (map_smul (rightActHom π k) c x).trans (congrArg (c • ·) (h k hk))⟩)

/-- Conjugate of an open subgroup `K` by `g`: `g K g⁻¹ = (conj g⁻¹)⁻¹(K)`. -/
def conjOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (K : OpenSubgroup G) : OpenSubgroup G :=
  K.comap (MulAut.conj g⁻¹).toMonoidHom
    ((continuous_mul_const g⁻¹⁻¹).comp (continuous_const_mul g⁻¹))

/-- The left `G`-action on `SmoothHomG π` induced by `rightActHom`. -/
def rightActSmoothHom {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (h : G) : SmoothHomG π →ₗ[ℂ] SmoothHomG π where
  toFun l :=
    ⟨rightActHom π h l.1,
      Or.elim l.2
        (fun h0 => Or.inl (h0.symm ▸ map_zero (rightActHom π h)))
        (fun ⟨K, hK, hfix⟩ =>
          Or.inr ⟨conjOpenSubgroup h K,
            ((Homeomorph.mulLeft h⁻¹).trans (Homeomorph.mulRight h⁻¹⁻¹)).isCompact_preimage.mpr hK,
            fun k hk =>
              let p1 : (h⁻¹ * k * h)⁻¹ = h⁻¹ * (k⁻¹ * h) :=
                (mul_inv_rev (h⁻¹ * k) h).trans
                  (congrArg (h⁻¹ * ·) ((mul_inv_rev h⁻¹ k).trans (congrArg (k⁻¹ * ·) (inv_inv h))))
              let p2 : (h⁻¹ * k * h)⁻¹ * h⁻¹ = h⁻¹ * k⁻¹ :=
                (congrArg (· * h⁻¹) p1).trans
                  ((mul_assoc h⁻¹ (k⁻¹ * h) h⁻¹).trans
                    (congrArg (h⁻¹ * ·) (mul_inv_cancel_right k⁻¹ h)))
              Subtype.ext (LinearMap.ext fun f =>
                (congrArg l.1.1
                  (Subtype.ext (funext fun x =>
                    congrArg f.1
                      ((mul_assoc x h⁻¹ k⁻¹).trans
                        ((congrArg (x * ·) p2.symm).trans
                          (mul_assoc x (h⁻¹ * k * h)⁻¹ h⁻¹).symm))) :
                    rightTrans h⁻¹ (rightTrans k⁻¹ f) =
                      rightTrans (h⁻¹ * k * h)⁻¹ (rightTrans h⁻¹ f))).trans
                  (congrArg (fun m : HomG π => m.1 (rightTrans h⁻¹ f))
                    (hfix (h⁻¹ * k * h)
                      ((congrArg (· ∈ K) (congrArg (h⁻¹ * k * ·) (inv_inv h))).mp hk))))⟩)⟩
  map_add' _ _ := Subtype.ext (map_add (rightActHom π h) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (rightActHom π h) _ _)

/-- The smooth dual `Hom_G(C_c^∞(G), π)^⋆` of the smooth intertwiner space. -/
def HomGStar {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) : Submodule ℂ (Module.Dual ℂ (SmoothHomG π)) where
  carrier :=
    {α : Module.Dual ℂ (SmoothHomG π) |
      α = 0 ∨ ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
        ∀ k ∈ K, ∀ l : SmoothHomG π, α (rightActSmoothHom π k l) = α l}
  add_mem' := fun {x y} hα hβ =>
    Or.elim hα
      (fun h0 => h0.symm ▸ (zero_add y).symm ▸ hβ)
      (fun ⟨K₁, hK₁, h₁⟩ =>
        Or.elim hβ
          (fun h0 => h0.symm ▸ (add_zero x).symm ▸ Or.inr ⟨K₁, hK₁, h₁⟩)
          (fun ⟨K₂, _, h₂⟩ =>
            Or.inr ⟨K₁ ⊓ K₂, hK₁.inter_right K₂.isClosed, fun k hk l =>
              congrArg₂ (· + ·) (h₁ k hk.1 l) (h₂ k hk.2 l)⟩))
  zero_mem' := Or.inl rfl
  smul_mem' := fun c _ hα =>
    Or.elim hα
      (fun h0 => Or.inl (h0.symm ▸ smul_zero c))
      (fun ⟨K, hK, h⟩ =>
        Or.inr ⟨K, hK, fun k hk l => congrArg (c • ·) (h k hk l)⟩)

/-- The left `G`-action on `Hom_G(C_c^∞(G), π)^⋆ ⊗ π`, acting on the second factor via `π`. -/
def tensorLeftAct {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) :
    (HomGStar π ⊗[ℂ] V) →ₗ[ℂ] (HomGStar π ⊗[ℂ] V) :=
  TensorProduct.map LinearMap.id (π g).toLinearMap

/-- Canonical evaluation embedding `Hom_G(C_c^∞(G), π)^⋆ ⊗ π → Hom_ℂ(SmoothHomG π, V)`. -/
def evalTensor {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) :
    (HomGStar π ⊗[ℂ] V) →ₗ[ℂ] (SmoothHomG π →ₗ[ℂ] V) :=
  TensorProduct.lift
    { toFun := fun α =>
        { toFun := fun v =>
            { toFun := fun l => α.1 l • v
              map_add' := fun l₁ l₂ =>
                (congrArg (· • v) (map_add α.1 l₁ l₂)).trans (add_smul _ _ v)
              map_smul' := fun c l =>
                (congrArg (· • v) (map_smul α.1 c l)).trans (mul_smul c _ v) }
          map_add' := fun v₁ v₂ => LinearMap.ext fun l => smul_add (α.1 l) v₁ v₂
          map_smul' := fun c v => LinearMap.ext fun l => smul_comm (α.1 l) c v }
      map_add' := fun _ _ => LinearMap.ext fun v => LinearMap.ext fun _ => add_smul _ _ v
      map_smul' := fun c _ => LinearMap.ext fun v => LinearMap.ext fun _ => mul_smul c _ v }

/-- Canonical evaluation of `f ∈ C_c^∞(G)` on `SmoothHomG π`: `f ↦ (l ↦ l(f))`. -/
def evalCc {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) :
    CcInfty G →ₗ[ℂ] (SmoothHomG π →ₗ[ℂ] V) where
  toFun f :=
    { toFun := fun l => l.1.1 f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' f₁ f₂ := LinearMap.ext fun l => map_add l.1.1 f₁ f₂
  map_smul' c f := LinearMap.ext fun l => map_smul l.1.1 c f

/-- The integrated representation operator `π(f) = ∫_G f(g) π(g) dμ(g)` on `V`, defined weakly
against the complex inner product (no completeness assumption on `V` is needed). -/
noncomputable def piOp {G V : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : Measure G) (π : G →* (V ≃ₗᵢ[ℂ] V)) (f : CcInfty G) : V →ₗ[ℂ] V :=
  Classical.epsilon fun T : V →ₗ[ℂ] V =>
    ∀ v w : V, inner ℂ w (T v) = ∫ g, f.1 g * inner ℂ w (π g v) ∂μ

/-- Trace of a finite-rank linear endomorphism `T : V →ₗ[ℂ] V`, defined canonically via the
restriction of `T` to its range. -/
noncomputable def finiteRankTrace {V : Type u} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) : ℂ :=
  LinearMap.trace ℂ (LinearMap.range T) (T.restrict fun x _ => LinearMap.mem_range_self T x)

/-- The Plancherel trace form `(f₁, f₂)_π = tr(π(f₁) π(f₂)^⋆)` on `C_c^∞(G)`. -/
noncomputable def traceForm {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : Measure G) (π : G →* (V ≃ₗᵢ[ℂ] V)) (f₁ f₂ : CcInfty G) : ℂ :=
  finiteRankTrace ((piOp μ π f₁).comp (piOp μ π (starCc f₂)))

/-- A `G`-invariant positive-semidefinite Hermitian sesquilinear form on `Hom_G(C_c^∞(G), π)^⋆ ⊗ π`
(linear in the first variable, conjugate-linear in the second). -/
def IsGInvariantSemiposHermitian {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V))
    (B : (HomGStar π ⊗[ℂ] V) → (HomGStar π ⊗[ℂ] V) → ℂ) : Prop :=
  (∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y) ∧
  (∀ (c : ℂ) x y, B (c • x) y = c * B x y) ∧
  (∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂) ∧
  (∀ (c : ℂ) x y, B x (c • y) = star c * B x y) ∧
  (∀ x y, B y x = star (B x y)) ∧
  (∀ x, 0 ≤ (B x x).re ∧ (B x x).im = 0) ∧
  (∀ g x y, B (tensorLeftAct π g x) (tensorLeftAct π g y) = B x y)

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (π : G →* (V ≃ₗᵢ[ℂ] V)),
      IsLocallyProfinite G →
      IsSmoothRep π →
      IsAdmissibleRep π →
      IsIrreducibleRep π →
      ∃! Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V),
        (evalTensor π).comp Φ = evalCc π ∧
        (∀ g f, Φ (leftTrans g f) = tensorLeftAct π g (Φ f)) ∧
        Function.Surjective Φ ∧
        ∃! B : (HomGStar π ⊗[ℂ] V) → (HomGStar π ⊗[ℂ] V) → ℂ,
          IsGInvariantSemiposHermitian π B ∧
          ∀ f₁ f₂ : CcInfty G, traceForm μ π f₁ f₂ = B (Φ f₁) (Φ f₂) := by
  sorry

end OMA.S_mo_312163
