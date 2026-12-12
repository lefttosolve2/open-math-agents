import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_local_free_R1_H3_R1
import Mathlib

/-!
# Trace test for maps into a syzygy

A residue functional separating h(x) gives a rank-one endomorphism of the
first free module with trace s. The extension criterion for Ext¹ (from
local_free.R1.H1, PR 178301) factors this endomorphism through the second
free module. The composite in the opposite order is zero, contradicting
cyclicity of trace. The argument works over any commutative local ring.
-/

namespace LocalFreeTrace

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing TensorProduct

universe u

theorem ext_one_iff_extend {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] :
    Subsingleton (Ext T.X₃ N 1) ↔ ∀ f : T.X₁ ⟶ N, ∃ g : T.X₂ ⟶ N, CategoryStruct.comp T.f g = f := by
  constructor
  · intro h f
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hT N (Ext.mk₀ f) (add_zero 1)
      (Subsingleton.elim _ _)
    refine ⟨Ext.homEquiv₀ v, (Ext.mk₀_bijective _ _).injective ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Ext.eq_zero_of_projective _)
      (add_zero 1)
    obtain ⟨g, hg⟩ := h (Ext.homEquiv₀ v)
    have hv : v = (Ext.mk₀ T.f).comp (Ext.mk₀ g) (add_zero 0) := by
      rw [Ext.mk₀_comp_mk₀, hg, Ext.mk₀_homEquiv₀_apply]
    rw [hv]
    exact hT.extClass_comp_assoc _


/-- If a nonzero socle scalar kills x, every map from X into the first
syzygy of N sends x into its radical, provided Ext¹(N, ker f) vanishes.
Neither presentation needs to be minimal. -/
theorem syzygy_map_mem_radical_of_socle
    {A : Type u} [CommRing A] [IsLocalRing A] {X N : ModuleCat.{u} A}
    {p q : ℕ} (f : (Fin p → A) →ₗ[A] X) (hf : Function.Surjective f)
    (g : (Fin q → A) →ₗ[A] N) (hg : Function.Surjective g)
    (van : Subsingleton (Ext N (ModuleCat.of A (LinearMap.ker f)) 1))
    (h : X →ₗ[A] LinearMap.ker g) (x : X)
    (s : A) (hs : s ≠ 0) (soc : ∀ a ∈ maximalIdeal A, a * s = 0) (kill : s • x = 0) :
    h x ∈ maximalIdeal A • (⊤ : Submodule A (LinearMap.ker g)) := by
  classical
  by_contra outside
  let k := ResidueField A
  let L := LinearMap.ker g
  let red := TensorProduct.mk A k L 1
  have nz : red (h x) ≠ 0 := by
    change h x ∉ LinearMap.ker (TensorProduct.mk A (A ⧸ maximalIdeal A) L 1)
    rwa [LinearMap.ker_tensorProductMk]
  let : Module.Free k (k ⊗[A] L) := Module.Free.of_divisionRing k _
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k nz
  let π := (φ.restrictScalars A).comp red
  have πx : π (h x) = 1 := hφ
  let j : k →ₗ[A] A := (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A A s) soc
  have jone : j 1 = s := by
    change (1 : A) • s = s
    exact one_smul _ _
  obtain ⟨e, he⟩ := hf x
  let b := j.comp π
  have into (y : L) : b y • e ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_smul, he]
    change j (π y) • x = 0
    obtain ⟨a, ha⟩ := (maximalIdeal A).mkQ_surjective (π y)
    rw [← ha]
    change (a * s) • x = 0
    rw [mul_smul, kill, smul_zero]
  let z := (b.smulRight e).codRestrict (LinearMap.ker f) into
  obtain ⟨v, hv⟩ := (ext_one_iff_extend _ (LinearMap.shortExact_shortComplexKer hg)).1 van
    (ModuleCat.ofHom z)
  have vz : v.hom.comp L.subtype = z := congrArg (fun t => t.hom) hv
  let U := L.subtype.comp (h.comp f)
  let V := (LinearMap.ker f).subtype.comp v.hom
  have uv : U.comp V = 0 := by
    apply LinearMap.ext
    intro y
    change (h (f (v.hom y).val)).val = 0
    rw [LinearMap.mem_ker.mp (v.hom y).property, map_zero]
    rfl
  have vu : V.comp U = (b.comp (h.comp f)).smulRight e := by
    apply LinearMap.ext
    intro y
    exact congrArg Subtype.val (DFunLike.congr_fun vz (h (f y)))
  have eq := LinearMap.trace_comp_comm' U V
  rw [uv, map_zero, vu, LinearMap.trace_smulRight] at eq
  apply hs
  change j (π (h (f e))) = 0 at eq
  rwa [he, πx, jone] at eq

end LocalFreeTrace

theorem OMA.solution : OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1_H3_R1.H1 := by
  intro A _ _ X N p q f hf g hg van h x s hs soc kill
  exact LocalFreeTrace.syzygy_map_mem_radical_of_socle f hf g hg van h x s hs soc kill
