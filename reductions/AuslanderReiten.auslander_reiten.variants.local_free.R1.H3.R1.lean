import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_local_free_R1
import Mathlib

/-!
# Trace obstruction to a missing residue-field Ext gap

For a counterexample take the kernel X of a minimal finite free cover.
The ring socle annihilates X. Shift Ext along any chain of finite free
presentations. The trace test then forces every map from X to every
syzygy of X of order at least two to vanish on reduction modulo m.
The remaining problem is to detect positive self-Ext on this restricted
class. No minimality is imposed on the subsequent presentations.

The dimension shifts and localization argument are from local_free.R1.H2
(PR 178301). The minimal cover argument comes from the same local ARC
development. The trace test has a separate proof in the accompanying file.
-/

namespace OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1_H3_R1

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing TensorProduct

universe u

private theorem exists_cover_with_minimal_relations {R : Type u} [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f ∧
      ∀ (x : LinearMap.ker f) (i : Fin n), x.val i ∈ maximalIdeal R := by
  classical
  let k := ResidueField R
  let : Module.Free k (k ⊗[R] M) := Module.Free.of_divisionRing k _
  let b := Module.finBasis k (k ⊗[R] M)
  let q := TensorProduct.mk R k M 1
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice
    (fun i => TensorProduct.mk_surjective R M k (residue_surjective) (b i))
  let f := Fintype.linearCombination R v
  have hf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    change (Fintype.linearCombination R v).range = ⊤
    rw [Fintype.range_linearCombination]
    exact span_eq_top_of_tmul_eq_basis _ b hv
  refine ⟨_, f, hf, ?_⟩
  intro x i
  have hx : ∑ i, (x.val i) • v i = 0 := x.property
  have hsum : Fintype.linearCombination k (fun i => b i) (fun i => residue R (x.val i)) = 0 := by
    change ∑ i, (algebraMap R k (x.val i)) • b i = 0
    simpa only [map_sum, map_smul, map_zero, q, hv, algebraMap_smul] using congrArg q hx
  have hcoeff := (linearIndependent_iff_injective_fintypeLinearCombination.mp b.linearIndependent)
    (hsum.trans (map_zero _).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hcoeff i)

private theorem subsingleton_ext_fin_power {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {i : ℕ} (h : Subsingleton (Ext M (ModuleCat.of R R) i)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (Fin n → R)) i) := by
  let F := fun _ : Fin n => ModuleCat.of R R
  let e := ModuleCat.biproductIsoPi F
  let : Subsingleton (Ext M (biproduct F) i) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit F) i).injective.subsingleton
  let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e.symm)
  exact iso.toEquiv.subsingleton_congr.2 (inferInstanceAs (Subsingleton (Ext M (biproduct F) i)))

/-- Dimension shifting in the target along a finite free presentation.
In every positive degree, vanishing for the quotient is equivalent to vanishing
one degree higher for the kernel. -/
theorem subsingleton_ext_kernel_succ_iff {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    {n : ℕ} (f : (Fin n → R) →ₗ[R] N) (hf : Function.Surjective f) {i : ℕ} (hi : 0 < i) :
    Subsingleton (Ext M (ModuleCat.of R (LinearMap.ker f)) (i + 1)) ↔
      Subsingleton (Ext M N i) := by
  have hS := LinearMap.shortExact_shortComplexKer hf
  constructor
  · intro h
    let := subsingleton_ext_fin_power M (hMR i hi) n
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ M hS x rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · intro h
    let := subsingleton_ext_fin_power M (hMR (i + 1) (Nat.zero_lt_succ i)) n
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ M hS x (Subsingleton.elim _ _) rfl
    rw [Subsingleton.elim y 0, Ext.zero_comp]

private theorem ext_succ_iff_kernel {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] (n : ℕ) :
    Subsingleton (Ext T.X₃ N (n + 2)) ↔ Subsingleton (Ext T.X₁ N (n + 1)) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N x (add_comm 1 (n + 1))
      (Subsingleton.elim _ _)
    rw [Ext.eq_zero_of_projective v, Ext.comp_zero]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Ext.eq_zero_of_projective _)
      (add_comm 1 (n + 1))
    rw [Subsingleton.elim v 0, Ext.comp_zero]

theorem ext_vanishing_for_syzygy {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext M M i)) :
    let K := ModuleCat.of R (LinearMap.ker f)
    (∀ i > 0, Subsingleton (Ext K (ModuleCat.of R R) i)) ∧
      (∀ i > 0, Subsingleton (Ext K K i)) := by
  let K := ModuleCat.of R (LinearMap.ker f)
  have hT := LinearMap.shortExact_shortComplexKer hf
  constructor
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact (ext_succ_iff_kernel _ hT j).1 (hMR _ (by omega))
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    apply (ext_succ_iff_kernel K hT j).1
    exact (subsingleton_ext_kernel_succ_iff M M hMR f hf (Nat.zero_lt_succ j)).2
      (hMM _ (Nat.zero_lt_succ j))

theorem freeLocus_subset_kernel {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f) :
    Module.freeLocus R M ⊆ Module.freeLocus R (LinearMap.ker f) := by
  intro q hq
  let S := q.asIdeal.primeCompl
  let A := Localization.AtPrime q.asIdeal
  let T := f.shortComplexKer
  let F := ModuleCat.localizedModuleFunctor S
  have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
  let : Module.Free (Localization S) (M.localizedModule S) :=
    (Module.mem_freeLocus_of_isLocalization q A _ (M.localizedModuleMkLinearMap S)).mp hq
  let : Module.Projective (Localization S) (M.localizedModule S) := Module.Projective.of_free
  let : Projective (T.map F).X₃ := (M.localizedModule S).projective_of_categoryTheory_projective
  let : IsLocalizedModule S (T.X₂.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule _ _
  let : Module.Projective A (T.X₂.localizedModule S) :=
    Module.projective_of_isLocalizedModule S (T.X₂.localizedModuleMkLinearMap S)
  let : Projective (T.map F).X₂ := (T.X₂.localizedModule S).projective_of_categoryTheory_projective
  let spl := (hT.map_of_exact F).splittingOfProjective
  let ret : Retract (T.map F).X₁ (T.map F).X₂ := ⟨(T.map F).f, spl.r, spl.f_r⟩
  let : Projective (T.map F).X₁ := ret.projective
  let : Module.Projective A (T.X₁.localizedModule S) := (T.map F).X₁.projective_of_module_projective
  let : IsLocalizedModule S (T.X₁.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule _ _
  let : Module.Finite A (T.X₁.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (T.X₁.localizedModuleMkLinearMap S)
  apply (Module.mem_freeLocus_of_isLocalization q A _ (T.X₁.localizedModuleMkLinearMap S)).mpr
  exact Module.free_of_flat_of_isLocalRing

private theorem socle_witness {A : Type} [CommRing A] [IsLocalRing A]
    (d : ¬ Subsingleton (Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 0)) :
    ∃ s : A, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s = 0 := by
  let e : Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 0 ≃ₗ[A]
      Module.Dual A (ResidueField A) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  have : Nontrivial (Module.Dual A (ResidueField A)) :=
    not_subsingleton_iff_nontrivial.mp (mt e.toEquiv.subsingleton_congr.mpr d)
  obtain ⟨v, hv⟩ := exists_ne (0 : Module.Dual A (ResidueField A))
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hv
  refine ⟨v z, hz, ?_⟩
  intro a ha
  have az : a • z = 0 := by
    change residue A a * z = 0
    rw [(residue_eq_zero_iff a).mpr ha, zero_mul]
  rw [← smul_eq_mul, ← v.map_smul, az, map_zero]

/-- Shifting the source any number of times preserves all the positive
vanishings against a fixed target. -/
private theorem vanish_along_kernels {A : Type} [CommRing A] {K N : ModuleCat A}
    (chain : Relation.ReflTransGen
      (fun Y Z : ModuleCat A => ∃ (r : ℕ) (d : (Fin r → A) →ₗ[A] Y),
        Function.Surjective d ∧ Z = ModuleCat.of A (LinearMap.ker d)) K N)
    (van : ∀ i > 0, Subsingleton (Ext K K i)) :
    ∀ n : ℕ, Subsingleton (Ext N K (n+1)) := by
  induction chain with
  | refl => exact fun n => van _ (Nat.zero_lt_succ n)
  | tail _ step ih =>
    obtain ⟨r, d, hd, rfl⟩ := step
    intro n
    exact (ext_succ_iff_kernel K (LinearMap.shortExact_shortComplexKer hd) n).1 (ih (n+1))

/-- A trace obstruction involving two independent free presentations. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] (X N : ModuleCat.{0} A)
    (p q : ℕ) (f : (Fin p → A) →ₗ[A] X) (_ : Function.Surjective f)
    (g : (Fin q → A) →ₗ[A] N) (_ : Function.Surjective g),
    Subsingleton (Ext N (ModuleCat.of A (LinearMap.ker f)) 1) →
    ∀ (h : X →ₗ[A] LinearMap.ker g) (x : X)
      (s : A), s ≠ 0 → (∀ a ∈ maximalIdeal A, a * s = 0) → s • x = 0 →
      h x ∈ maximalIdeal A • (⊤ : Submodule A (LinearMap.ker g))

/-- The remaining self-extension problem. For a nonzero X killed by
the ring socle, consider all finite free resolutions of X. If every map
from X to every syzygy of order at least two vanishes modulo the maximal
ideal, must some positive self-extension be nonzero? The relation below
takes one finite free presentation kernel at each step. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Countable A],
    (∃ s : A, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s = 0) →
    ∀ (X : ModuleCat A) [Module.Finite A X] [Nontrivial X],
      (∀ s : A, (∀ a ∈ maximalIdeal A, a * s = 0) → ∀ x : X, s • x = 0) →
      (∀ t : PrimeSpectrum A, t.asIdeal ≠ maximalIdeal A → t ∈ Module.freeLocus A X) →
      (∀ n : ℕ, Subsingleton (Ext X (ModuleCat.of A A) (n+1))) →
      (∀ (p : ℕ) (f : (Fin p → A) →ₗ[A] X), Function.Surjective f →
        ∀ N : ModuleCat A, Relation.ReflTransGen
          (fun Y Z : ModuleCat A => ∃ (r : ℕ) (d : (Fin r → A) →ₗ[A] Y),
            Function.Surjective d ∧ Z = ModuleCat.of A (LinearMap.ker d))
          (ModuleCat.of A (LinearMap.ker f)) N →
          ∀ (q : ℕ) (g : (Fin q → A) →ₗ[A] N), Function.Surjective g →
            ∀ (h : X →ₗ[A] LinearMap.ker g) (x : X),
              h x ∈ maximalIdeal A • (⊤ : Submodule A (LinearMap.ker g))) →
      ∃ i : ℕ, ¬ Subsingleton (Ext X X (i+1))

theorem main : H1 → H2 → OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1.H3 := by
  intro traceTest obstruction A _ _ _ _ depth M _ punct er em
  obtain ⟨p, f, hf, minimal⟩ := exists_cover_with_minimal_relations M
  let X := ModuleCat.of A (LinearMap.ker f)
  rcases subsingleton_or_nontrivial X with trivialKernel | nonzero
  · have hk : Subsingleton (LinearMap.ker f) := trivialKernel
    have inj := LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hk)
    let : Module.Projective A M := Module.Projective.of_equiv' (LinearEquiv.ofBijective f ⟨inj, hf⟩)
    let : Projective M := M.projective_of_categoryTheory_projective
    exact ⟨0, Ext.subsingleton_of_projective M _ 0⟩
  have positiveR (i : ℕ) (hi : 0 < i) : Subsingleton (Ext M (ModuleCat.of A A) i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact er j
  have positiveM (i : ℕ) (hi : 0 < i) : Subsingleton (Ext M M i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact em j
  obtain ⟨xr, xx⟩ := ext_vanishing_for_syzygy M f hf positiveR positiveM
  have kill (s : A) (soc : ∀ a ∈ maximalIdeal A, a * s = 0) (x : X) : s • x = 0 := by
    apply Subtype.ext
    funext i
    exact (mul_comm s _).trans (soc _ (minimal x i))
  have xp : ∀ t : PrimeSpectrum A, t.asIdeal ≠ maximalIdeal A → t ∈ Module.freeLocus A X :=
    fun t ht => freeLocus_subset_kernel M f hf (punct t ht)
  have sw := socle_witness depth
  suffices bad : ∃ i : ℕ, ¬ Subsingleton (Ext X X (i+1)) by
    obtain ⟨i, hi⟩ := bad
    exact (hi (xx _ (Nat.zero_lt_succ i))).elim
  apply obstruction A sw X kill xp (fun i => xr _ (Nat.zero_lt_succ i))
  intro r d hd N chain q g hg h x
  obtain ⟨s, hs, soc⟩ := sw
  have kk := (ext_vanishing_for_syzygy X d hd xr xx).2
  exact traceTest A X N r q d hd g hg (vanish_along_kernels chain kk 0) h x s hs soc (kill s soc x)

end OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1_H3_R1
