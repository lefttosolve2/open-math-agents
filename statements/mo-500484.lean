import Mathlib

/-!
# Explicit homotopy equivalence BDiff(ℝ^d) → BGL(d)

Source: https://mathoverflow.net/questions/500484

Let `BGL(d)` and `BDiff(ℝ^d)` be the simplicial spaces defined as the nerves of the topological
groups `GL(d, ℝ)` and `Diff(ℝ^d)` (smooth diffeomorphisms of `ℝ^d` with the `C^∞` compact-open
topology). We ask for an explicit homotopy equivalence (hence weak homotopy equivalence)
`f : BDiff(ℝ^d) → BGL(d)` between their fat and thin geometric realizations, retracting onto the
canonical inclusion `BGL(d) ↪ BDiff(ℝ^d)`.
-/

namespace OMA.S_mo_500484

/-- Euclidean space `ℝ^d` modeled as `Fin d → ℝ`. -/
abbrev Euc (d : ℕ) : Type := Fin d → ℝ

/-- The general linear group `GL(d, ℝ)` as continuous linear automorphisms of `ℝ^d`. -/
structure GLR (d : ℕ) where
  equiv : Euc d ≃L[ℝ] Euc d

/-- Group structure on `GL(d, ℝ)` given by composition of linear automorphisms. -/
instance instGroupGLR (d : ℕ) : Group (GLR d) where
  mul A B := ⟨B.equiv.trans A.equiv⟩
  one := ⟨ContinuousLinearEquiv.refl ℝ (Euc d)⟩
  inv A := ⟨A.equiv.symm⟩
  mul_assoc _ _ _ := congrArg GLR.mk (DFunLike.ext _ _ fun _ => rfl)
  one_mul _ := congrArg GLR.mk (DFunLike.ext _ _ fun _ => rfl)
  mul_one _ := congrArg GLR.mk (DFunLike.ext _ _ fun _ => rfl)
  inv_mul_cancel A := congrArg GLR.mk (DFunLike.ext _ _ fun x => A.equiv.symm_apply_apply x)

/-- Standard operator-norm topology on `GL(d, ℝ)` induced by `(A, A⁻¹)`. -/
noncomputable instance instTopologicalSpaceGLR (d : ℕ) : TopologicalSpace (GLR d) :=
  TopologicalSpace.induced
    (fun A : GLR d => (A.equiv.toContinuousLinearMap, A.equiv.symm.toContinuousLinearMap))
    inferInstance

/-- The group `Diff(ℝ^d)` of smooth (`C^∞`) diffeomorphisms of `ℝ^d`. -/
abbrev Diff (d : ℕ) : Type :=
  { e : Euc d ≃ Euc d // ContDiff ℝ (⊤ : ℕ∞) e ∧ ContDiff ℝ (⊤ : ℕ∞) e.symm }

/-- Group structure on `Diff(ℝ^d)` given by composition of diffeomorphisms. -/
instance instGroupDiff (d : ℕ) : Group (Diff d) where
  mul f g := ⟨g.1.trans f.1, f.2.1.comp g.2.1, g.2.2.comp f.2.2⟩
  one := ⟨Equiv.refl (Euc d), contDiff_id, contDiff_id⟩
  inv f := ⟨f.1.symm, f.2.2, f.2.1⟩
  mul_assoc _ _ _ := Subtype.ext (Equiv.ext fun _ => rfl)
  one_mul _ := Subtype.ext (Equiv.ext fun _ => rfl)
  mul_one _ := Subtype.ext (Equiv.ext fun _ => rfl)
  inv_mul_cancel f := Subtype.ext (Equiv.ext fun x => f.1.symm_apply_apply x)

/-- The `m`-th jet pair `(D^m f, D^m f⁻¹)` of a smooth diffeomorphism in the compact-open
topology. -/
noncomputable def jetMap (d m : ℕ) (f : Diff d) :
    C(Euc d, ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc d) (Euc d)) ×
    C(Euc d, ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc d) (Euc d)) :=
  (⟨iteratedFDeriv ℝ m f.1, f.2.1.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)⟩,
   ⟨iteratedFDeriv ℝ m f.1.symm, f.2.2.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)⟩)

/-- Standard `C^∞` compact-open topology on `Diff(ℝ^d)`, the initial topology induced by all
derivatives `D^m f` and `D^m f⁻¹` with the compact-open topology. -/
noncomputable instance instTopologicalSpaceDiff (d : ℕ) : TopologicalSpace (Diff d) :=
  ⨅ m : ℕ, TopologicalSpace.induced (jetMap d m) inferInstance

/-- Canonical group inclusion `GL(d, ℝ) ↪ Diff(ℝ^d)`. -/
def inclGLR (d : ℕ) (A : GLR d) : Diff d :=
  ⟨A.equiv.toEquiv, A.equiv.contDiff, A.equiv.symm.contDiff⟩

/-- The standard topological `n`-simplex `Δ^n ⊂ ℝ^{n+1}`. -/
abbrev StdSimplex (n : ℕ) : Type :=
  { t : Fin (n + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 }

/-- Simplicial pushforward `α_* : Δ^m → Δ^n` along a monotone map `α : [m] → [n]`. -/
def simplexMap {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (t : StdSimplex m) : StdSimplex n :=
  ⟨fun j => ∑ i ∈ Finset.univ.filter (fun i => α i = j), t.1 i,
   ⟨fun _ => Finset.sum_nonneg fun i _ => t.2.1 i,
    Eq.trans (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) t.1) t.2.2⟩⟩

/-- Prefix composition `g_{k-1} * ... * g_0` of an `n`-tuple of composable group elements. -/
def prefixProd {G : Type*} [Group G] : {n : ℕ} → (Fin n → G) → (k : ℕ) → k ≤ n → G
  | _, _, 0, _ => 1
  | _ + 1, g, k + 1, hk => g ⟨k, hk⟩ * prefixProd g k (Nat.le_of_succ_le hk)

/-- Simplicial pullback `α^* : G^n → G^m` on the nerve of a group `G` along `α : [m] → [n]`. -/
def nerveMap {G : Type*} [Group G] {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (g : Fin n → G) : Fin m → G :=
  fun k =>
    prefixProd g (α k.succ).1 (Nat.le_of_lt_succ (α k.succ).2) *
    (prefixProd g (α k.castSucc).1 (Nat.le_of_lt_succ (α k.castSucc).2))⁻¹

/-- Disjoint union `⨆_n (Δ^n × G^n)` forming the pre-quotient of the realization of `BG`. -/
abbrev NerveTotal (G : Type*) : Type _ :=
  Σ n : ℕ, StdSimplex n × (Fin n → G)

/-- Face identifications defining the fat geometric realization `‖BG‖`. -/
inductive FatRel (G : Type*) [Group G] : NerveTotal G → NerveTotal G → Prop
  | step {m n : ℕ} (α : Fin (m + 1) ↪o Fin (n + 1)) (t : StdSimplex m) (g : Fin n → G) :
      FatRel G ⟨m, t, nerveMap α.toOrderHom g⟩ ⟨n, simplexMap α.toOrderHom t, g⟩

/-- Face and degeneracy identifications defining the thin geometric realization `|BG|`. -/
inductive ThinRel (G : Type*) [Group G] : NerveTotal G → NerveTotal G → Prop
  | step {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (t : StdSimplex m) (g : Fin n → G) :
      ThinRel G ⟨m, t, nerveMap α g⟩ ⟨n, simplexMap α t, g⟩

/-- Fat geometric realization `‖BG‖` of the nerve of a topological group `G`. -/
def FatRealization (G : Type*) [Group G] : Type _ :=
  Quot (FatRel G)

/-- Thin geometric realization `|BG|` of the nerve of a topological group `G`. -/
def ThinRealization (G : Type*) [Group G] : Type _ :=
  Quot (ThinRel G)

/-- Quotient topology on `‖BG‖`. -/
instance instTopologicalSpaceFatRealization (G : Type*) [Group G] [TopologicalSpace G] :
    TopologicalSpace (FatRealization G) :=
  instTopologicalSpaceQuot

/-- Quotient topology on `|BG|`. -/
instance instTopologicalSpaceThinRealization (G : Type*) [Group G] [TopologicalSpace G] :
    TopologicalSpace (ThinRealization G) :=
  instTopologicalSpaceQuot

/-- Levelwise inclusion `⨆_n (Δ^n × GL(d)^n) → ⨆_n (Δ^n × Diff(ℝ^d)^n)`. -/
def inclTotal (d : ℕ) : NerveTotal (GLR d) → NerveTotal (Diff d) :=
  fun ⟨n, t, A⟩ => ⟨n, t, fun k => inclGLR d (A k)⟩

/-- For every `d : ℕ`, both `GL(d, ℝ)` and `Diff(ℝ^d)` are topological groups, and there exist
homotopy equivalences (hence weak homotopy equivalences) `f : ‖BDiff(ℝ^d)‖ → ‖BGL(d)‖` and
`f : |BDiff(ℝ^d)| → |BGL(d)|` whose homotopy inverse is the canonical inclusion
`BGL(d) ↪ BDiff(ℝ^d)` and which strictly retract onto `BGL(d)`. -/
theorem main :
    ∀ d : ℕ,
      IsTopologicalGroup (GLR d) ∧
      IsTopologicalGroup (Diff d) ∧
      (∃ e : ContinuousMap.HomotopyEquiv
          (FatRealization (Diff d)) (FatRealization (GLR d)),
        (∀ x : NerveTotal (GLR d), e.invFun (Quot.mk _ x) = Quot.mk _ (inclTotal d x)) ∧
        (∀ x : NerveTotal (GLR d), e.toFun (Quot.mk _ (inclTotal d x)) = Quot.mk _ x)) ∧
      (∃ e : ContinuousMap.HomotopyEquiv
          (ThinRealization (Diff d)) (ThinRealization (GLR d)),
        (∀ x : NerveTotal (GLR d), e.invFun (Quot.mk _ x) = Quot.mk _ (inclTotal d x)) ∧
        (∀ x : NerveTotal (GLR d), e.toFun (Quot.mk _ (inclTotal d x)) = Quot.mk _ x)) := by
  sorry

end OMA.S_mo_500484
