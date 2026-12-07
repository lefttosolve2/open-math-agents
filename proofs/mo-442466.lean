import OMAStatements.S_mo_442466
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Matrix

/-!
# Disproof of MathOverflow 442466

We disprove both parts of `OMA.S_mo_442466.main` in complex dimension `n = 3` for the connected
complex simple Lie group `G = SL(2, ℂ)`, a fixed cocompact lattice `Γ ≤ SL(2, ℂ)`, and minimal
number of abelian generators `r = 2`:

1. **Cohomology torsion construction**: For any finitely generated group `Γ` admitting a surjective
   homomorphism `ψ : Γ → ℤ` and any integer `N ≥ 1`, let `Γ` act on `M_N = ℤ²` by the unipotent
   shear `(a, b) ↦ (a, b + N · ψ(g) · a)`. Then `M_N` is finitely generated with minimal number of
   generators `r = 2`, the torsion subgroup of `H¹(Γ, M_N)` is finite, and the `1`-cocycles
   `g ↦ (k · ψ(g), 0)` (`0 ≤ k < N`) represent `N` distinct torsion classes in `H¹(Γ, M_N)`,
   giving `|H¹(Γ, M_N)_tors| ≥ N`.
2. **Complex semisimple Lie group structure on `SL(2, ℂ)`**: We equip `SL(2, ℂ)` with its
   connected, complex-analytic `3`-dimensional Lie group structure and construct a Lie algebra
   isomorphism `GroupLieAlgebra (complexModel 3) SL(2, ℂ) ≃ₗ⁅ℂ⁆ 𝔰𝔩₂(ℂ)`, proving that `𝔰𝔩₂(ℂ)` is
   simple and hence semisimple over `ℂ`.
3. **Cocompact lattice in `SL(2, ℂ)` with `b₁ ≥ 1`**: We construct the compact right-angled
   hyperbolic dodecahedron in Minkowski space `ℝ^{1,3}`, prove via Deodhar root positivity and
   hyperbolic tiling that its reflection group is a discrete cocompact right-angled Coxeter group
   with an infinite dihedral quotient (from two opposite non-adjacent faces), lift it through the
   Hermitian `Pin` double cover `SL(2, ℂ) ⋊ ℤ/2`, and pass to an index-`4` finitely generated
   cocompact lattice `Γ ≤ SL(2, ℂ)` surjecting onto `ℤ`.
-/

namespace Mo442466

section Cohomology

/-- Minimal number of generators of `Fin 2 → ℤ` as an abelian group is `2`. -/
lemma minAbelianGen_fin2_int :
    sInf {k : ℕ | ∃ S : Finset (Fin 2 → ℤ),
      S.card = k ∧ AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤} = 2 := by
  classical
  let e₀ : Fin 2 → ℤ := ![1, 0]
  let e₁ : Fin 2 → ℤ := ![0, 1]
  have h2 : 2 ∈ {k : ℕ | ∃ S : Finset (Fin 2 → ℤ),
      S.card = k ∧ AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤} := by
    refine ⟨{e₀, e₁}, ?_, ?_⟩
    · rw [Finset.card_pair]
      intro h
      have := congr_fun h 0
      simp [e₀, e₁] at this
    · rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • e₀ + v 1 • e₁ := by
        ext i; fin_cases i <;> simp [e₀, e₁]
      rw [hv]
      exact AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ fun k ⟨S, hcard, hcl⟩ => ?_)
  by_contra hlt
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · have hemp : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hemp
    have hmem : e₀ ∈ (⊤ : AddSubgroup (Fin 2 → ℤ)) := trivial
    rw [← hcl, Finset.coe_empty, AddSubgroup.closure_empty, AddSubgroup.mem_bot] at hmem
    have := congr_fun hmem 0
    simp [e₀] at this
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard
    have h0 : e₀ ∈ AddSubgroup.closure ({w} : Set (Fin 2 → ℤ)) := by
      rw [← Finset.coe_singleton, hcl]; trivial
    have h1 : e₁ ∈ AddSubgroup.closure ({w} : Set (Fin 2 → ℤ)) := by
      rw [← Finset.coe_singleton, hcl]; trivial
    rw [AddSubgroup.mem_closure_singleton] at h0 h1
    obtain ⟨a, ha⟩ := h0
    obtain ⟨b, hb⟩ := h1
    have ha0 : a * w 0 = 1 := by simpa [e₀] using congr_fun ha 0
    have ha1 : a * w 1 = 0 := by simpa [e₀] using congr_fun ha 1
    have hb0 : b * w 0 = 0 := by simpa [e₁] using congr_fun hb 0
    have hb1 : b * w 1 = 1 := by simpa [e₁] using congr_fun hb 1
    nlinarith

lemma fg_fin2_int : AddGroup.FG (Fin 2 → ℤ) := by
  let e₀ : Fin 2 → ℤ := ![1, 0]
  let e₁ : Fin 2 → ℤ := ![0, 1]
  refine AddGroup.fg_iff.mpr ⟨{e₀, e₁}, ?_, by simp⟩
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • e₀ + v 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  rw [hv]
  exact AddSubgroup.add_mem _
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)

/-- Shear linear endomorphism `(x, y) ↦ (x + m * y, y)` of `ℤ²`. -/
def shearLin (m : ℤ) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v 0 + m * v 1, v 1]
  map_add' u v := by
    ext i; fin_cases i
    · simp; ring
    · simp
  map_smul' r v := by
    ext i; fin_cases i
    · simp; ring
    · simp

lemma shearLin_zero : shearLin 0 = LinearMap.id := by
  ext v i; fin_cases i <;> simp [shearLin]

lemma shearLin_comp (m₁ m₂ : ℤ) : (shearLin m₁).comp (shearLin m₂) = shearLin (m₁ + m₂) := by
  ext v i; fin_cases i
  · simp [shearLin]; ring
  · simp [shearLin]

/-- Unipotent shear representation of `Γ` on `ℤ²` induced by `ψ : Γ →* Multiplicative ℤ`
with step parameter `N`. -/
def shearRep {Γ : Type} [Group Γ] (ψ : Γ →* Multiplicative ℤ) (N : ℕ) : Rep.{0, 0, 0} ℤ Γ :=
  Rep.of
    { toFun := fun g => shearLin ((N : ℤ) * Multiplicative.toAdd (ψ g))
      map_one' := by
        simp only [map_one, toAdd_one, mul_zero]
        exact shearLin_zero
      map_mul' := fun g h => by
        simp only [map_mul, toAdd_mul, mul_add]
        exact (shearLin_comp _ _).symm }

/-- Any finitely generated torsion `ℤ`-module is finite. -/
lemma finite_of_fg_torsion (T : Type*) [AddCommGroup T] [Module.Finite ℤ T]
    (htor : ∀ x : T, IsOfFinAddOrder x) : Finite T := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := T)
  have hord : ∀ s : S, ∃ d : ℕ, 0 < d ∧ d • (s : T) = 0 := fun s =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mp (htor s.1)
  choose d hd_pos hd_zero using hord
  let F : (∀ s : S, Fin (d s)) → T := fun f => ∑ s : S, (f s).1 • (s : T)
  have hsurj : Function.Surjective F := by
    intro x
    have hx : x ∈ Submodule.span ℤ (S : Set T) := by rw [hS]; trivial
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hx
    refine ⟨fun s => ⟨((c s.1) % (d s : ℤ)).toNat, ?_⟩, ?_⟩
    · have hdp : (0 : ℤ) < (d s : ℤ) := Nat.cast_pos.mpr (hd_pos s)
      have hnn : 0 ≤ (c s.1) % (d s : ℤ) := Int.emod_nonneg _ hdp.ne'
      have hlt : (c s.1) % (d s : ℤ) < (d s : ℤ) := Int.emod_lt_of_pos _ hdp
      omega
    · dsimp only [F]
      rw [← hc, ← Finset.sum_coe_sort S (fun a => c a • a)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hdp : (0 : ℤ) < (d s : ℤ) := Nat.cast_pos.mpr (hd_pos s)
      have hnn : 0 ≤ (c s.1) % (d s : ℤ) := Int.emod_nonneg _ hdp.ne'
      have hcast : (((c s.1 % (d s : ℤ)).toNat : ℕ) : ℤ) = c s.1 % (d s : ℤ) :=
        Int.toNat_of_nonneg hnn
      rw [← natCast_zsmul, hcast]
      have hdiv : c s.1 = (d s : ℤ) * (c s.1 / (d s : ℤ)) + c s.1 % (d s : ℤ) :=
        (Int.mul_ediv_add_emod (c s.1) (d s : ℤ)).symm
      conv_rhs => rw [hdiv, add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hd_zero s, zsmul_zero,
        zero_add]
  have : ∀ s : S, NeZero (d s) := fun s => ⟨(hd_pos s).ne'⟩
  exact Finite.of_surjective F hsurj

/-- The torsion subgroup of any finitely generated abelian group is finite. -/
lemma finite_torsion_of_fg (A : Type*) [AddCommGroup A] (hfg : AddGroup.FG A) :
    Finite (AddCommGroup.torsion A) := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hfg
  let Tsub : Submodule ℤ A := (AddCommGroup.torsion A).toIntSubmodule
  exact finite_of_fg_torsion Tsub fun x => by
    obtain ⟨d, hd, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d, hd, Subtype.ext h0⟩

/-- For any finitely generated `Γ` and `M : Rep ℤ Γ` with `Module.Finite ℤ M.V`, the torsion
subgroup of `groupCohomology.H1 M` is finite. -/
lemma finite_torsion_H1 {Γ : Type} [Group Γ] (hfg : Group.FG Γ) (M : Rep.{0, 0, 0} ℤ Γ)
    [Module.Finite ℤ M.V] :
    Finite (AddCommGroup.torsion (groupCohomology.H1 M)) := by
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hfg
  have : Finite S := hSfin.to_subtype
  let res : groupCohomology.cocycles₁ M →ₗ[ℤ] (S → M.V) :=
    { toFun := fun f s => f.1 s.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have hcoc := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
    have h0 : f.1 1 = 0 := groupCohomology.cocycles₁_map_one f
    have hsub : ∀ g ∈ Subgroup.closure S, f.1 g = 0 := by
      intro g hg
      refine Subgroup.closure_induction (fun s hs => congr_fun hf ⟨s, hs⟩) h0 ?_ ?_ hg
      · intro x y _ _ hx hy
        rw [hcoc x y, hx, hy, map_zero, add_zero]
      · intro x _ hx
        have h1 := hcoc x⁻¹ x
        rw [inv_mul_cancel, h0, hx, map_zero, zero_add] at h1
        exact h1.symm
    ext g
    exact hsub g (by rw [hS]; trivial)
  have hfg_coc : Module.Finite ℤ (groupCohomology.cocycles₁ M) :=
    Module.Finite.of_injective res hinj
  have hsurj : Function.Surjective (groupCohomology.H1π M).hom :=
    (ModuleCat.epi_iff_surjective (groupCohomology.H1π M)).mp inferInstance
  have hfg_H1 : AddGroup.FG (groupCohomology.H1 M) := by
    obtain ⟨T, hT⟩ := hfg_coc.1
    refine AddGroup.fg_iff.mpr ⟨(groupCohomology.H1π M).hom '' (T : Set _),
      eq_top_iff.mpr fun y _ => ?_, T.finite_toSet.image _⟩
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ Submodule.span ℤ (T : Set (groupCohomology.cocycles₁ M)) := by rw [hT]; trivial
    refine Submodule.span_induction (fun t ht => AddSubgroup.subset_closure ⟨t, ht, rfl⟩)
      (by rw [map_zero]; exact AddSubgroup.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
      (fun c a _ ha => by
        rw [map_zsmul]
        exact AddSubgroup.zsmul_mem _ ha c) hx
  exact finite_torsion_of_fg (groupCohomology.H1 M) hfg_H1

/-- Main cohomology lower bound: if `Γ` is finitely generated and admits a surjection onto `ℤ`,
then for every `N ≥ 1`, `shearRep ψ N` has `AddGroup.FG`, `minAbelianGen = 2`, and
`N ≤ Nat.card (AddCommGroup.torsion (groupCohomology.H1 (shearRep ψ N)))`. -/
theorem shearRep_h1_torsion_ge {Γ : Type} [Group Γ] (hfg : Group.FG Γ)
    (ψ : Γ →* Multiplicative ℤ) (g₀ : Γ) (hg₀ : Multiplicative.toAdd (ψ g₀) = 1)
    {N : ℕ} (hN : 0 < N) :
    AddGroup.FG (shearRep ψ N).V ∧
      sInf {k : ℕ | ∃ S : Finset (shearRep ψ N).V,
        S.card = k ∧ AddSubgroup.closure (S : Set (shearRep ψ N).V) = ⊤} = 2 ∧
      N ≤ Nat.card (AddCommGroup.torsion (groupCohomology.H1 (shearRep ψ N))) := by
  let M := shearRep ψ N
  have hfgM : AddGroup.FG M.V := fg_fin2_int
  have hgenM : sInf {k : ℕ | ∃ S : Finset M.V,
      S.card = k ∧ AddSubgroup.closure (S : Set M.V) = ⊤} = 2 := minAbelianGen_fin2_int
  refine ⟨hfgM, hgenM, ?_⟩
  have : Module.Finite ℤ M.V := by
    change Module.Finite ℤ (Fin 2 → ℤ)
    infer_instance
  have : Finite (AddCommGroup.torsion (groupCohomology.H1 M)) := finite_torsion_H1 hfg M
  let rawC : Γ → M.V := fun g => (![Multiplicative.toAdd (ψ g), 0] : Fin 2 → ℤ)
  have hrawC : rawC ∈ groupCohomology.cocycles₁ M := by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro g h
    change (![Multiplicative.toAdd (ψ (g * h)), 0] : Fin 2 → ℤ) =
      shearLin ((N : ℤ) * Multiplicative.toAdd (ψ g)) ![Multiplicative.toAdd (ψ h), 0] +
        ![Multiplicative.toAdd (ψ g), 0]
    ext i; fin_cases i <;> simp [shearLin, add_comm]
  let c1 : groupCohomology.cocycles₁ M := ⟨rawC, hrawC⟩
  let z1 : groupCohomology.H1 M := (groupCohomology.H1π M).hom c1
  have hz1_N : N • z1 = 0 := by
    have hsm : N • z1 = (groupCohomology.H1π M).hom (N • c1) := (map_nsmul _ _ _).symm
    rw [hsm, groupCohomology.H1π_eq_zero_iff]
    let v : M.V := (![0, 1] : Fin 2 → ℤ)
    refine ⟨v, ?_⟩
    funext g
    change shearLin ((N : ℤ) * Multiplicative.toAdd (ψ g)) (![0, 1] : Fin 2 → ℤ) -
        (![0, 1] : Fin 2 → ℤ) =
      N • (![Multiplicative.toAdd (ψ g), 0] : Fin 2 → ℤ)
    ext i; fin_cases i <;> simp [shearLin]
  let emb : Fin N → AddCommGroup.torsion (groupCohomology.H1 M) := fun k =>
    ⟨k.1 • z1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨N, hN, by rw [← mul_nsmul, mul_comm, mul_nsmul, hz1_N, smul_zero]⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have heq : (a.1 : ℤ) • z1 = (b.1 : ℤ) • z1 := by
      simpa only [natCast_zsmul] using congr_arg Subtype.val hab
    have hsub : ((a.1 : ℤ) - (b.1 : ℤ)) • z1 = 0 := by
      rw [sub_eq_add_neg, add_zsmul, neg_zsmul, heq, add_neg_cancel]
    have hpi : (groupCohomology.H1π M).hom (((a.1 : ℤ) - (b.1 : ℤ)) • c1) = 0 := by
      rwa [map_zsmul]
    rw [groupCohomology.H1π_eq_zero_iff] at hpi
    obtain ⟨v, hv⟩ := hpi
    let w : Fin 2 → ℤ := v
    have hfg0 : (shearLin ((N : ℤ) * Multiplicative.toAdd (ψ g₀)) w - w) =
        ((a.1 : ℤ) - (b.1 : ℤ)) • (![Multiplicative.toAdd (ψ g₀), 0] : Fin 2 → ℤ) :=
      congr_fun hv g₀
    have hval : (N : ℤ) * w 1 = (a.1 : ℤ) - (b.1 : ℤ) := by
      have h0 := congr_fun hfg0 0
      simp only [shearLin, hg₀, mul_one, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        Pi.smul_apply, Matrix.cons_val_zero, add_sub_cancel_left, smul_eq_mul] at h0
      exact h0
    have hab0 : (a.1 : ℤ) - (b.1 : ℤ) = 0 := by
      have ha := a.2
      have hb := b.2
      by_cases hv0 : w 1 = 0
      · rw [hv0, mul_zero] at hval; exact hval.symm
      · rcases lt_or_gt_of_ne hv0 with hvn | hvp
        · have : (N : ℤ) * w 1 ≤ -(N : ℤ) := by nlinarith
          omega
        · have : (N : ℤ) ≤ (N : ℤ) * w 1 := by nlinarith
          omega
    exact Fin.ext (by omega)
  calc N = Nat.card (Fin N) := (Nat.card_fin N).symm
    _ ≤ Nat.card (AddCommGroup.torsion (groupCohomology.H1 M)) :=
        Nat.card_le_card_of_injective emb hemb_inj

end Cohomology

section SL2CLieGroup

open Set Topology Matrix
open scoped ContDiff Manifold

abbrev SL2C : Type := Matrix.SpecialLinearGroup (Fin 2) ℂ

noncomputable abbrev cModel3 : ModelWithCorners ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  modelWithCornersSelf ℂ (Fin 3 → ℂ)

/-! ### Part 2A: Connectedness of `SL(2, ℂ)` -/

private def upperShear (u : ℂ) : SL2C :=
  ⟨!![1, u; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lowerShear (u : ℂ) : SL2C :=
  ⟨!![1, 0; u, 1], by simp [Matrix.det_fin_two]⟩

private lemma joined_one_upperShear (u : ℂ) : Joined (1 : SL2C) (upperShear u) := by
  refine ⟨{ toFun := fun t => upperShear ((t : ℝ) * u)
            continuous_toFun := Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j => by
                fin_cases i <;> fin_cases j <;> dsimp [upperShear] <;> fun_prop) _
            source' := by ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear]
            target' := by ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear] }⟩

private lemma joined_one_lowerShear (u : ℂ) : Joined (1 : SL2C) (lowerShear u) := by
  refine ⟨{ toFun := fun t => lowerShear ((t : ℝ) * u)
            continuous_toFun := Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j => by
                fin_cases i <;> fin_cases j <;> dsimp [lowerShear] <;> fun_prop) _
            source' := by ext i j; fin_cases i <;> fin_cases j <;> simp [lowerShear]
            target' := by ext i j; fin_cases i <;> fin_cases j <;> simp [lowerShear] }⟩

private lemma joined_mul {a b : SL2C} (ha : Joined 1 a) (hb : Joined 1 b) :
    Joined 1 (a * b) := by
  obtain ⟨γa⟩ := ha
  obtain ⟨γb⟩ := hb
  exact ⟨{ toFun := fun t => γa t * γb t
           continuous_toFun := γa.continuous.mul γb.continuous
           source' := by simp
           target' := by simp }⟩

lemma connectedSpace_SL2C : ConnectedSpace SL2C := by
  have hrow : ∀ A : SL2C, A.1 1 0 ≠ 0 → Joined 1 A := by
    intro A hc
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact A.2
    have hfac : A = upperShear ((A.1 0 0 - 1) / A.1 1 0) * lowerShear (A.1 1 0) *
        upperShear ((A.1 1 1 - 1) / A.1 1 0) := by
      apply Subtype.ext
      change A.1 = (upperShear ((A.1 0 0 - 1) / A.1 1 0)).1 * (lowerShear (A.1 1 0)).1 *
        (upperShear ((A.1 1 1 - 1) / A.1 1 0)).1
      ext i j
      fin_cases i <;> fin_cases j <;>
        dsimp [upperShear, lowerShear] <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · field_simp [hc]; ring
      · field_simp [hc]; linear_combination -hdet
      · ring
      · field_simp [hc]; ring
    rw [hfac]
    exact joined_mul (joined_mul (joined_one_upperShear _) (joined_one_lowerShear _))
      (joined_one_upperShear _)
  have hall : ∀ A : SL2C, Joined 1 A := by
    intro A
    by_cases hc : A.1 1 0 ≠ 0
    · exact hrow A hc
    · push Not at hc
      have hdet : A.1 0 0 * A.1 1 1 = 1 := by
        have h := A.2
        rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
        exact h
      have hd : A.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
      let B : SL2C := A * lowerShear 1
      have hBc : B.1 1 0 ≠ 0 := by
        have hval : B.1 1 0 = A.1 1 1 := by
          change (A.1 * (lowerShear 1).1) 1 0 = A.1 1 1
          simp [lowerShear, Matrix.mul_apply, Fin.sum_univ_two, hc]
        rwa [hval]
      have hA : A = B * lowerShear (-1) := by
        apply Subtype.ext
        change A.1 = A.1 * (lowerShear 1).1 * (lowerShear (-1)).1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lowerShear, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hA]
      exact joined_mul (hrow B hBc) (joined_one_lowerShear (-1))
  have : PathConnectedSpace SL2C :=
    { nonempty := ⟨1⟩
      joined := fun a b => (hall a).symm.trans (hall b) }
  exact inferInstance

/-! ### Part 2B: Complex-analytic (`C^ω`) 3-dimensional Lie group structure on `SL(2, ℂ)` -/

noncomputable def sl2BaseInv (v : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![v 0 + 1, v 1; v 2, (1 + v 1 * v 2) / (v 0 + 1)]

lemma det_sl2BaseInv {v : Fin 3 → ℂ} (hv : v 0 + 1 ≠ 0) : (sl2BaseInv v).det = 1 := by
  simp only [sl2BaseInv, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hv]; ring

private lemma continuous_sl2_entry (i j : Fin 2) : Continuous (fun A : SL2C => A.1 i j) := by
  have h1 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i) := continuous_apply i
  have h2 : Continuous (fun r : Fin 2 → ℂ => r j) := continuous_apply j
  exact h2.comp (h1.comp continuous_subtype_val)

noncomputable def sl2BaseInvFun (v : Fin 3 → ℂ) : SL2C :=
  if h : v 0 + 1 ≠ 0 then (⟨sl2BaseInv v, det_sl2BaseInv h⟩ : SL2C) else (1 : SL2C)

private lemma sl2BaseInvFun_eq {v : Fin 3 → ℂ} (hv : v 0 + 1 ≠ 0) :
    sl2BaseInvFun v = (⟨sl2BaseInv v, det_sl2BaseInv hv⟩ : SL2C) :=
  dif_pos hv

noncomputable def sl2BaseChart : OpenPartialHomeomorph SL2C (Fin 3 → ℂ) where
  toFun A := ![A.1 0 0 - 1, A.1 0 1, A.1 1 0]
  invFun := sl2BaseInvFun
  source := {A : SL2C | A.1 0 0 ≠ 0}
  target := {v : Fin 3 → ℂ | v 0 + 1 ≠ 0}
  map_source' A hA := by show (A.1 0 0 - 1) + 1 ≠ 0; simpa using hA
  map_target' v hv := by
    have hv' : v 0 + 1 ≠ 0 := hv
    show (sl2BaseInvFun v).1 0 0 ≠ 0
    rw [sl2BaseInvFun_eq hv']
    exact hv'
  left_inv' A hA := by
    have hA0 : A.1 0 0 ≠ 0 := hA
    have hA' : (![A.1 0 0 - 1, A.1 0 1, A.1 1 0] : Fin 3 → ℂ) 0 + 1 ≠ 0 := by simpa using hA0
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact A.2
    rw [sl2BaseInvFun_eq hA']
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [sl2BaseInv]
    · ring
    · field_simp [hA0]; linear_combination -hdet
  right_inv' v hv := by
    rw [sl2BaseInvFun_eq hv]
    ext k; fin_cases k <;> simp [sl2BaseInv]
  open_source := isOpen_ne.preimage (continuous_sl2_entry 0 0)
  open_target := isOpen_ne.preimage ((continuous_apply 0).add continuous_const)
  continuousOn_toFun := by
    refine Continuous.continuousOn (continuous_pi fun k => ?_)
    fin_cases k
    · exact (continuous_sl2_entry 0 0).sub continuous_const
    · exact continuous_sl2_entry 0 1
    · exact continuous_sl2_entry 1 0
  continuousOn_invFun := by
    have hcont : ContinuousOn (fun v : Fin 3 → ℂ => sl2BaseInv v) {v | v 0 + 1 ≠ 0} :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => by
        fin_cases i <;> fin_cases j <;> dsimp [sl2BaseInv]
        · exact ((continuous_apply 0).add continuous_const).continuousOn
        · exact (continuous_apply 1).continuousOn
        · exact (continuous_apply 2).continuousOn
        · exact (continuous_const.add
            ((continuous_apply 1).mul (continuous_apply 2))).continuousOn.div
            ((continuous_apply 0).add continuous_const).continuousOn fun _ hv => hv
    intro v hv
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ hv]
    have h1 : Continuous (fun w : {u : Fin 3 → ℂ | u 0 + 1 ≠ 0} =>
        (⟨sl2BaseInv w.1, det_sl2BaseInv w.2⟩ : SL2C)) :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont) _
    refine (h1.continuousAt (x := ⟨v, hv⟩)).congr ?_
    exact Filter.Eventually.of_forall fun w => (sl2BaseInvFun_eq w.2).symm

/-- Left-translated complex chart around `g : SL2C`. -/
noncomputable def sl2Chart (g : SL2C) : OpenPartialHomeomorph SL2C (Fin 3 → ℂ) :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans sl2BaseChart

lemma sl2Chart_apply (g A : SL2C) : sl2Chart g A = sl2BaseChart (g⁻¹ * A) := rfl

lemma sl2Chart_symm_apply (g : SL2C) (v : Fin 3 → ℂ) :
    (sl2Chart g).symm v = g * sl2BaseInvFun v := by
  change (Homeomorph.mulLeft g⁻¹).symm (sl2BaseChart.symm v) = g * sl2BaseInvFun v
  rw [Homeomorph.mulLeft_symm, inv_inv]; rfl

lemma sl2Chart_self (g : SL2C) : sl2Chart g g = 0 := by
  rw [sl2Chart_apply, inv_mul_cancel]
  show ![((1 : SL2C).1 0 0) - 1, (1 : SL2C).1 0 1, (1 : SL2C).1 1 0] = 0
  ext k; fin_cases k <;> simp

lemma mem_sl2Chart_source (g : SL2C) : g ∈ (sl2Chart g).source := by
  refine ⟨trivial, ?_⟩
  change (g⁻¹ * g).1 0 0 ≠ 0
  rw [inv_mul_cancel]
  exact one_ne_zero

noncomputable instance instChartedSpaceSL2C : ChartedSpace (Fin 3 → ℂ) SL2C where
  atlas := Set.range sl2Chart
  chartAt := sl2Chart
  mem_chart_source := mem_sl2Chart_source
  chart_mem_atlas g := ⟨g, rfl⟩

private lemma analyticAt_sl2BaseInv {v : Fin 3 → ℂ} (hv : v 0 + 1 ≠ 0) (i j : Fin 2) :
    AnalyticAt ℂ (fun u : Fin 3 → ℂ => sl2BaseInv u i j) v := by
  have hp : ∀ k : Fin 3, AnalyticAt ℂ (fun u : Fin 3 → ℂ => u k) v := fun k =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).analyticAt v
  fin_cases i <;> fin_cases j <;> dsimp [sl2BaseInv]
  · exact (hp 0).add analyticAt_const
  · exact hp 1
  · exact hp 2
  · exact (analyticAt_const.add ((hp 1).mul (hp 2))).div ((hp 0).add analyticAt_const) hv

private lemma analyticAt_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hF : ∀ i j, AnalyticAt ℂ (fun u => F u i j) x)
    (hG : ∀ i j, AnalyticAt ℂ (fun u => G u i j) x) (i j : Fin 2) :
    AnalyticAt ℂ (fun u => (F u * G u) i j) x := by
  have heq : (fun u => (F u * G u) i j) =
      (fun u => F u i 0 * G u 0 j + F u i 1 * G u 1 j) := by
    ext u; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact ((hF i 0).mul (hG 0 j)).add ((hF i 1).mul (hG 1 j))

private lemma analyticAt_toChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hF : ∀ i j, AnalyticAt ℂ (fun u => F u i j) x) :
    AnalyticAt ℂ (fun u => (![F u 0 0 - 1, F u 0 1, F u 1 0] : Fin 3 → ℂ)) x := by
  let b₀ : Fin 3 → ℂ := ![1, 0, 0]
  let b₁ : Fin 3 → ℂ := ![0, 1, 0]
  let b₂ : Fin 3 → ℂ := ![0, 0, 1]
  have heq : (fun u => (![F u 0 0 - 1, F u 0 1, F u 1 0] : Fin 3 → ℂ)) =
      fun u => (F u 0 0 - 1) • b₀ + (F u 0 1) • b₁ + (F u 1 0) • b₂ := by
    ext u k; fin_cases k <;> simp [b₀, b₁, b₂]
  rw [heq]
  exact ((((hF 0 0).sub analyticAt_const).smul analyticAt_const).add
    ((hF 0 1).smul analyticAt_const)).add ((hF 1 0).smul analyticAt_const)

instance instIsManifoldSL2C : IsManifold cModel3 ω SL2C := by
  refine isManifold_of_contDiffOn cModel3 ω SL2C fun e₁ e₂ he₁ he₂ => ?_
  rcases he₁ with ⟨g₁, rfl⟩
  rcases he₂ with ⟨g₂, rfl⟩
  intro v hv
  have hv0 : v 0 + 1 ≠ 0 := hv.1.1.1
  let F : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun u => (g₂⁻¹ * g₁).1 * sl2BaseInv u
  have hana : AnalyticAt ℂ (fun u => (![F u 0 0 - 1, F u 0 1, F u 1 0] : Fin 3 → ℂ)) v :=
    analyticAt_toChart (analyticAt_matMul (fun _ _ => analyticAt_const)
      (analyticAt_sl2BaseInv hv0))
  refine (hana.congr ?_).contDiffAt.contDiffWithinAt
  filter_upwards [(isOpen_ne.preimage ((continuous_apply 0).add continuous_const)).mem_nhds hv0]
    with u hu
  symm
  show sl2Chart g₂ ((sl2Chart g₁).symm u) = _
  rw [sl2Chart_symm_apply, sl2Chart_apply, sl2BaseInvFun_eq hu]
  let Pu : SL2C := ⟨sl2BaseInv u, det_sl2BaseInv hu⟩
  change sl2BaseChart (g₂⁻¹ * (g₁ * Pu)) = _
  rw [← mul_assoc]; rfl

instance instLieGroupSL2C : LieGroup cModel3 ω SL2C where
  contMDiff_mul := by
    intro ⟨a, b⟩
    rw [contMDiffAt_iff]
    refine ⟨continuous_mul.continuousAt, ?_⟩
    have hopen : IsOpen {p : (Fin 3 → ℂ) × (Fin 3 → ℂ) | p.1 0 + 1 ≠ 0 ∧ p.2 0 + 1 ≠ 0} :=
      (isOpen_ne.preimage (((continuous_apply 0).comp continuous_fst).add continuous_const)).inter
        (isOpen_ne.preimage (((continuous_apply 0).comp continuous_snd).add continuous_const))
    let p₀ : (Fin 3 → ℂ) × (Fin 3 → ℂ) := (0, 0)
    have hp₀ : p₀.1 0 + 1 ≠ 0 ∧ p₀.2 0 + 1 ≠ 0 := by simp [p₀]
    let F : (Fin 3 → ℂ) × (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun p => b⁻¹.1 * sl2BaseInv p.1 * b.1 * sl2BaseInv p.2
    have h1 : ∀ i j,
        AnalyticAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => sl2BaseInv p.1 i j) p₀ :=
      fun i j => (analyticAt_sl2BaseInv hp₀.1 i j).comp
        ((ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).analyticAt p₀)
    have h2 : ∀ i j,
        AnalyticAt ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => sl2BaseInv p.2 i j) p₀ :=
      fun i j => (analyticAt_sl2BaseInv hp₀.2 i j).comp
        ((ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).analyticAt p₀)
    have hF : ∀ i j, AnalyticAt ℂ (fun p => F p i j) p₀ :=
      analyticAt_matMul (analyticAt_matMul (analyticAt_matMul
        (fun _ _ => analyticAt_const) h1) (fun _ _ => analyticAt_const)) h2
    have hana := (analyticAt_toChart hF).congr (by
      filter_upwards [hopen.mem_nhds hp₀] with p ⟨hp1, hp2⟩
      symm
      show sl2Chart (a * b) ((sl2Chart a).symm p.1 * (sl2Chart b).symm p.2) = _
      rw [sl2Chart_symm_apply, sl2Chart_symm_apply, sl2Chart_apply,
        sl2BaseInvFun_eq hp1, sl2BaseInvFun_eq hp2]
      let P1 : SL2C := ⟨sl2BaseInv p.1, det_sl2BaseInv hp1⟩
      let P2 : SL2C := ⟨sl2BaseInv p.2, det_sl2BaseInv hp2⟩
      have hgrp : (a * b)⁻¹ * (a * P1 * (b * P2)) = b⁻¹ * P1 * b * P2 := by group
      change sl2BaseChart ((a * b)⁻¹ * (a * P1 * (b * P2))) = _
      rw [hgrp]; rfl)
    have hpt : (extChartAt (cModel3.prod cModel3) (a, b)) (a, b) = p₀ :=
      Prod.ext (sl2Chart_self a) (sl2Chart_self b)
    rw [hpt]
    exact hana.contDiffAt.contDiffWithinAt
  contMDiff_inv := by
    intro a
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    have hpt : extChartAt cModel3 a a = (0 : Fin 3 → ℂ) := sl2Chart_self a
    rw [hpt]
    have h0 : (0 : Fin 3 → ℂ) 0 + 1 ≠ 0 := by simp
    let adjInv : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun v => !![(1 + v 1 * v 2) / (v 0 + 1), -v 1; -v 2, v 0 + 1]
    have hadj_ana : ∀ i j, AnalyticAt ℂ (fun v => adjInv v i j) 0 := by
      have hp : ∀ k : Fin 3, AnalyticAt ℂ (fun u : Fin 3 → ℂ => u k) 0 := fun k =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).analyticAt 0
      intro i j; fin_cases i <;> fin_cases j <;> dsimp [adjInv]
      · exact (analyticAt_const.add ((hp 1).mul (hp 2))).div ((hp 0).add analyticAt_const) h0
      · exact (hp 1).neg
      · exact (hp 2).neg
      · exact (hp 0).add analyticAt_const
    let F : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun v => a.1 * adjInv v * a⁻¹.1
    have hF : ∀ i j, AnalyticAt ℂ (fun v => F v i j) 0 :=
      analyticAt_matMul (analyticAt_matMul (fun _ _ => analyticAt_const) hadj_ana)
        (fun _ _ => analyticAt_const)
    have hana := (analyticAt_toChart hF).congr (by
      filter_upwards [(isOpen_ne.preimage ((continuous_apply 0).add continuous_const)).mem_nhds h0]
        with v hv
      symm
      show sl2Chart a⁻¹ ((sl2Chart a).symm v)⁻¹ = _
      let Pv : SL2C := ⟨sl2BaseInv v, det_sl2BaseInv hv⟩
      have hinv : Pv⁻¹.1 = adjInv v := by
        have hv' : v 0 + 1 ≠ 0 := hv
        have hmul : sl2BaseInv v * adjInv v = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp [sl2BaseInv, adjInv] <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
              Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          · change (v 0 + 1) * ((1 + v 1 * v 2) / (v 0 + 1)) + v 1 * -v 2 = 1
            field_simp [hv']; ring
          · change (v 0 + 1) * -v 1 + v 1 * (v 0 + 1) = 0; ring
          · change v 2 * ((1 + v 1 * v 2) / (v 0 + 1)) + (1 + v 1 * v 2) / (v 0 + 1) * -v 2 = 0
            ring
          · change v 2 * -v 1 + (1 + v 1 * v 2) / (v 0 + 1) * (v 0 + 1) = 1
            field_simp [hv']; ring
        have h1 : Pv⁻¹.1 * sl2BaseInv v * adjInv v = Pv⁻¹.1 := by
          rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
        have h2 : Pv⁻¹.1 * sl2BaseInv v = 1 :=
          congr_arg Subtype.val (inv_mul_cancel Pv)
        rw [h2, Matrix.one_mul] at h1
        exact h1.symm
      rw [sl2Chart_symm_apply, sl2Chart_apply, sl2BaseInvFun_eq hv]
      have hgrp : a⁻¹⁻¹ * (a * Pv)⁻¹ = a * Pv⁻¹ * a⁻¹ := by group
      change sl2BaseChart (a⁻¹⁻¹ * (a * Pv)⁻¹) = _
      rw [hgrp]
      change ![(a.1 * Pv⁻¹.1 * a⁻¹.1) 0 0 - 1,
        (a.1 * Pv⁻¹.1 * a⁻¹.1) 0 1,
        (a.1 * Pv⁻¹.1 * a⁻¹.1) 1 0] = _
      rw [hinv])
    exact hana.contDiffAt.contDiffWithinAt

/-! ### Part 2C: Semisimplicity of `GroupLieAlgebra cModel3 SL2C` (`≅ 𝔰𝔩₂(ℂ)`) -/

private def sl2Mat (v : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![v 0, v 1; v 2, -v 0]

private def sl2Proj (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![M 0 0, M 0 1, M 1 0]

private lemma sl2_mpullback_inv (u : GroupLieAlgebra cModel3 SL2C) :
    VectorField.mpullback cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
      (mulInvariantVectorField u) =ᶠ[𝓝 (0 : Fin 3 → ℂ)]
      fun x : Fin 3 → ℂ => sl2Proj (sl2BaseInv x * sl2Mat u) := by
  have h0 : (0 : Fin 3 → ℂ) 0 + 1 ≠ 0 := by simp
  have hx_open : IsOpen {y : Fin 3 → ℂ | y 0 + 1 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).add continuous_const)
  filter_upwards [hx_open.mem_nhds h0] with x hx
  have hx' : x 0 + 1 ≠ 0 := hx
  let A : SL2C := ⟨sl2BaseInv x, det_sl2BaseInv hx'⟩
  have hsymm : (extChartAt cModel3 (1 : SL2C)).symm x = A := by
    show (sl2Chart 1).symm x = A
    rw [sl2Chart_symm_apply, one_mul, sl2BaseInvFun_eq hx']
  have hAx : A ∈ (extChartAt cModel3 (1 : SL2C)).source := by
    rw [extChartAt_source]
    show A ∈ (sl2Chart 1).source
    refine ⟨trivial, ?_⟩
    show (1⁻¹ * A).1 0 0 ≠ 0
    rw [inv_one, one_mul]
    exact hx'
  rw [VectorField.mpullback_apply, hsymm]
  simp only [mulInvariantVectorField]
  let ψ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun y =>
    ![(sl2BaseInv x * sl2BaseInv y) 0 0 - 1,
      (sl2BaseInv x * sl2BaseInv y) 0 1,
      (sl2BaseInv x * sl2BaseInv y) 1 0]
  let dψ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun z => sl2Proj (sl2BaseInv x * sl2Mat z)
      map_add' := fun a b => by
        ext k; fin_cases k <;>
          simp [sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      map_smul' := fun c a => by
        ext k; fin_cases k <;>
          simp [sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have hhd_ψ : HasFDerivAt ψ (LinearMap.toContinuousLinearMap dψ) 0 := by
    rw [hasFDerivAt_pi']
    have hp : ∀ k : Fin 3, HasFDerivAt (fun y : Fin 3 → ℂ => y k)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k) 0 :=
      fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).hasFDerivAt
    have h00 : HasFDerivAt (fun y : Fin 3 → ℂ => y 0 + 1)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0) 0 := by
      simpa using (hp 0).add_const (1 : ℂ)
    have h11 : HasFDerivAt (fun y : Fin 3 → ℂ => (1 + y 1 * y 2) / (y 0 + 1))
        (-ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0) 0 := by
      have hprod : HasFDerivAt (fun y : Fin 3 → ℂ => y 1 * y 2)
          (0 : (Fin 3 → ℂ) →L[ℂ] ℂ) 0 := by
        convert (hp 1).mul (hp 2) using 1
        ext z; simp
      have hdiv := (hprod.const_add (1 : ℂ)).div h00 (by simp)
      convert hdiv using 1
      ext z; simp
    intro k; fin_cases k
    · convert ((h00.const_mul (sl2BaseInv x 0 0)).add
        ((hp 2).const_mul (sl2BaseInv x 0 1))).sub_const (1 : ℂ) using 1
      · ext y; simp [ψ, sl2BaseInv, Matrix.mul_apply, Fin.sum_univ_two]
      · ext z; simp [dψ, sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · convert ((hp 1).const_mul (sl2BaseInv x 0 0)).add
        (h11.const_mul (sl2BaseInv x 0 1)) using 1
      · ext y; simp [ψ, sl2BaseInv, Matrix.mul_apply, Fin.sum_univ_two]
      · ext z; simp [dψ, sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · convert (h00.const_mul (sl2BaseInv x 1 0)).add
        ((hp 2).const_mul (sl2BaseInv x 1 1)) using 1
      · ext y; simp [ψ, sl2BaseInv, Matrix.mul_apply, Fin.sum_univ_two]
      · ext z; simp [dψ, sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hmd_mul : MDifferentiableAt cModel3 cModel3 (fun g : SL2C => A * g) 1 :=
    ((contMDiff_const (c := A).mul (contMDiff_id (I := cModel3) (n := ω))).contMDiffAt
      (x := (1 : SL2C))).mdifferentiableAt (by simp)
  have hcomp_eq : fderiv ℂ
      (extChartAt cModel3 (1 : SL2C) ∘ (fun g : SL2C => A * g) ∘
        (extChartAt cModel3 (1 : SL2C)).symm) 0 = fderiv ℂ ψ 0 := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hx_open.mem_nhds h0] with y hy
    show sl2Chart 1 (A * (sl2Chart 1).symm y) = ψ y
    rw [sl2Chart_symm_apply, one_mul, sl2Chart_apply, inv_one, one_mul, sl2BaseInvFun_eq hy]
    rfl
  have hmem_tgt : ∀ {y : Fin 3 → ℂ}, y 0 + 1 ≠ 0 →
      y ∈ (extChartAt cModel3 (1 : SL2C)).target := by
    intro y hy
    rw [extChartAt_target]
    refine ⟨?_, mem_range_self y⟩
    show y ∈ (sl2Chart 1).target
    exact ⟨hy, trivial⟩
  have hmd_symm : ∀ {y : Fin 3 → ℂ}, y 0 + 1 ≠ 0 →
      MDifferentiableAt cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm y := by
    intro y hy
    exact ((contMDiffOn_extChartAt_symm (I := cModel3) (n := ω) (1 : SL2C)).mdifferentiableOn
      (by simp)).mdifferentiableAt
      (Filter.mem_of_superset (hx_open.mem_nhds hy) fun _ hz => hmem_tgt hz)
  have hmd_e : MDifferentiableAt cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source])
  have hxt : x ∈ (extChartAt cModel3 (1 : SL2C)).target := hmem_tgt hx'
  have hmd_es : MDifferentiableAt cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm x :=
    hmd_symm hx'
  have hinv_comp : ∀ z : TangentSpace cModel3 x,
      mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A
        (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm x z) = z := by
    intro z
    have hev : ((extChartAt cModel3 (1 : SL2C)) ∘ (extChartAt cModel3 (1 : SL2C)).symm) =ᶠ[𝓝 x]
        id := by
      filter_upwards [hx_open.mem_nhds hx'] with y hy
      exact (extChartAt cModel3 (1 : SL2C)).right_inv (hmem_tgt hy)
    have hcomp := mfderiv_comp x (I := cModel3) (I' := cModel3) (I'' := cModel3)
      (by rw [hsymm]; exact hmd_e) hmd_es
    have h1 := DFunLike.congr_fun hcomp z
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    change z = mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C))
      ((extChartAt cModel3 (1 : SL2C)).symm x)
      (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm x z) at h1
    rw [hsymm] at h1
    exact h1.symm
  have hinv_comp2 : ∀ z : TangentSpace cModel3 A,
      mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm x
        (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A z) = z := by
    intro z
    have hA_mem : (extChartAt cModel3 (1 : SL2C)).source ∈ 𝓝 A :=
      (isOpen_extChartAt_source (I := cModel3) (1 : SL2C)).mem_nhds hAx
    have hev : ((extChartAt cModel3 (1 : SL2C)).symm ∘ (extChartAt cModel3 (1 : SL2C))) =ᶠ[𝓝 A]
        id := by
      filter_upwards [hA_mem] with B hB
      exact (extChartAt cModel3 (1 : SL2C)).left_inv hB
    have hAx_eq : extChartAt cModel3 (1 : SL2C) A = x := by
      rw [← hsymm]; exact (extChartAt cModel3 (1 : SL2C)).right_inv hxt
    have hcomp := mfderiv_comp A (I := cModel3) (I' := cModel3) (I'' := cModel3)
      (by rw [hAx_eq]; exact hmd_es) hmd_e
    have h1 := DFunLike.congr_fun hcomp z
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    change z = mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
      (extChartAt cModel3 (1 : SL2C) A)
      (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A z) at h1
    rw [hAx_eq] at h1
    exact h1.symm
  let eCLM : TangentSpace cModel3 A ≃L[ℂ] TangentSpace cModel3 x :=
    ContinuousLinearEquiv.equivOfInverse
      (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A)
      (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm x)
      hinv_comp2 hinv_comp
  change (ContinuousLinearMap.inverse (eCLM.symm :
      TangentSpace cModel3 x →L[ℂ] TangentSpace cModel3 A))
      (mfderiv cModel3 cModel3 (fun g : SL2C => A * g) 1 u) = _
  rw [ContinuousLinearMap.inverse_equiv eCLM.symm, ContinuousLinearEquiv.symm_symm]
  change mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A
      (mfderiv cModel3 cModel3 (fun g : SL2C => A * g) 1 u) = _
  have h1s : (extChartAt cModel3 (1 : SL2C)).symm 0 = (1 : SL2C) := by
    show (sl2Chart 1).symm 0 = 1
    rw [sl2Chart_symm_apply, one_mul, sl2BaseInvFun_eq h0]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2BaseInv]
  have hmd0 : MDifferentiableAt cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm 0 :=
    hmd_symm h0
  have h1e : ∀ z : Fin 3 → ℂ,
      (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm (0 : Fin 3 → ℂ) z :
        Fin 3 → ℂ) = z := by
    intro z
    let gfn := writtenInExtChartAt cModel3 cModel3 (0 : Fin 3 → ℂ)
      (extChartAt cModel3 (1 : SL2C)).symm
    have hmf : (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
        (0 : Fin 3 → ℂ) z : Fin 3 → ℂ) =
        fderivWithin ℂ gfn (range cModel3) (extChartAt cModel3 (0 : Fin 3 → ℂ) 0) z := by
      simp only [mfderiv, hmd0, ↓reduceIte, gfn]; rfl
    have hw : gfn =ᶠ[𝓝 (0 : Fin 3 → ℂ)] id := by
      filter_upwards [hx_open.mem_nhds h0] with y hy
      have h1 : gfn y = extChartAt cModel3 (1 : SL2C) ((extChartAt cModel3 (1 : SL2C)).symm y) := by
        simp only [gfn, writtenInExtChartAt, Function.comp_apply, h1s]
        rfl
      rw [h1]
      exact (extChartAt cModel3 (1 : SL2C)).right_inv (hmem_tgt hy)
    have hr : range cModel3 = (univ : Set (Fin 3 → ℂ)) := range_id
    have he0 : extChartAt cModel3 (0 : Fin 3 → ℂ) 0 = (0 : Fin 3 → ℂ) := rfl
    rw [hmf, hr, fderivWithin_univ, he0, hw.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  have hchain : (mfderiv cModel3 cModel3
      (extChartAt cModel3 (1 : SL2C) ∘ (fun g : SL2C => A * g) ∘
        (extChartAt cModel3 (1 : SL2C)).symm) 0 u : Fin 3 → ℂ) =
      mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A
        (mfderiv cModel3 cModel3 (fun g : SL2C => A * g) 1 u) := by
    have hmd_m0 : MDifferentiableAt cModel3 cModel3 (fun g : SL2C => A * g)
        ((extChartAt cModel3 (1 : SL2C)).symm 0) := by rwa [h1s]
    have hmd_e0 : MDifferentiableAt cModel3 cModel3 (extChartAt cModel3 (1 : SL2C))
        (((fun g : SL2C => A * g) ∘ (extChartAt cModel3 (1 : SL2C)).symm) 0) := by
      change MDifferentiableAt cModel3 cModel3 (extChartAt cModel3 (1 : SL2C))
        (A * (extChartAt cModel3 (1 : SL2C)).symm 0)
      rwa [h1s, mul_one]
    have hc1 := mfderiv_comp (0 : Fin 3 → ℂ) hmd_e0 (hmd_m0.comp 0 hmd0)
    have hc2 := mfderiv_comp (0 : Fin 3 → ℂ) hmd_m0 hmd0
    have happ := DFunLike.congr_fun hc1 u
    rw [hc2] at happ
    let Lcomp : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z =>
      mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C))
        (A * (extChartAt cModel3 (1 : SL2C)).symm 0)
        (mfderiv cModel3 cModel3 (fun g : SL2C => A * g)
          ((extChartAt cModel3 (1 : SL2C)).symm 0) z)
    have hL : Lcomp (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm 0 u) =
        Lcomp u := congr_arg Lcomp (h1e u)
    have hLu : Lcomp u = mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A
        (mfderiv cModel3 cModel3 (fun g : SL2C => A * g) 1 u) := by
      dsimp only [Lcomp]
      have hgen : ∀ g : SL2C, g = 1 →
          (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) (A * g)
            (mfderiv cModel3 cModel3 (fun b : SL2C => A * b) g u) : Fin 3 → ℂ) =
          mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A
            (mfderiv cModel3 cModel3 (fun b : SL2C => A * b) 1 u) := by
        rintro _ rfl
        have hgen2 : ∀ B : SL2C, B = A →
            (mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) B
              (mfderiv cModel3 cModel3 (fun b : SL2C => A * b) 1 u) : Fin 3 → ℂ) =
            mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) A
              (mfderiv cModel3 cModel3 (fun b : SL2C => A * b) 1 u) := by
          rintro _ rfl; rfl
        exact hgen2 (A * 1) (mul_one A)
      exact hgen _ h1s
    exact happ.trans (hL.trans hLu)
  rw [← hchain, mfderiv_eq_fderiv, hcomp_eq, hhd_ψ.fderiv]
  rfl

private lemma bracket_eq_sl2 (v w : GroupLieAlgebra cModel3 SL2C) :
    (⁅v, w⁆ : GroupLieAlgebra cModel3 SL2C) =
      sl2Proj (sl2Mat v * sl2Mat w - sl2Mat w * sl2Mat v) := by
  rw [GroupLieAlgebra.bracket_def]
  have hpt0 : extChartAt cModel3 (1 : SL2C) 1 = (0 : Fin 3 → ℂ) := sl2Chart_self 1
  have hderiv_X : ∀ u : Fin 3 → ℂ,
      HasFDerivAt (fun x : Fin 3 → ℂ => sl2Proj (sl2BaseInv x * sl2Mat u))
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun z => sl2Proj (sl2Mat z * sl2Mat u)
             map_add' := fun a b => by
               ext k; fin_cases k <;>
                 simp [sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
             map_smul' := fun c a => by
               ext k; fin_cases k <;>
                 simp [sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring } :
            (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))) 0 := by
    intro u
    rw [hasFDerivAt_pi']
    have hp : ∀ k : Fin 3, HasFDerivAt (fun y : Fin 3 → ℂ => y k)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k) 0 :=
      fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).hasFDerivAt
    have h00 : HasFDerivAt (fun y : Fin 3 → ℂ => y 0 + 1)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0) 0 := by
      simpa using (hp 0).add_const (1 : ℂ)
    have h11 : HasFDerivAt (fun y : Fin 3 → ℂ => (1 + y 1 * y 2) / (y 0 + 1))
        (-ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0) 0 := by
      have hprod : HasFDerivAt (fun y : Fin 3 → ℂ => y 1 * y 2)
          (0 : (Fin 3 → ℂ) →L[ℂ] ℂ) 0 := by
        convert (hp 1).mul (hp 2) using 1
        ext z; simp
      have hdiv := (hprod.const_add (1 : ℂ)).div h00 (by simp)
      convert hdiv using 1
      ext z; simp
    intro k; fin_cases k
    · convert (h00.mul_const (sl2Mat u 0 0)).add ((hp 1).mul_const (sl2Mat u 1 0)) using 1
      · ext x; simp [sl2Proj, sl2BaseInv, Matrix.mul_apply, Fin.sum_univ_two]
      · ext z; simp [sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · convert (h00.mul_const (sl2Mat u 0 1)).add ((hp 1).mul_const (sl2Mat u 1 1)) using 1
      · ext x; simp [sl2Proj, sl2BaseInv, Matrix.mul_apply, Fin.sum_univ_two]
      · ext z; simp [sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · convert ((hp 2).mul_const (sl2Mat u 0 0)).add (h11.mul_const (sl2Mat u 1 0)) using 1
      · ext x; simp [sl2Proj, sl2BaseInv, Matrix.mul_apply, Fin.sum_univ_two]
      · ext z; simp [sl2Proj, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hX0 : ∀ u : Fin 3 → ℂ, sl2Proj (sl2BaseInv 0 * sl2Mat u) = u := by
    intro u
    have h1 : sl2BaseInv 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2BaseInv]
    rw [h1, Matrix.one_mul]
    ext k; fin_cases k <;> simp [sl2Proj, sl2Mat]
  change VectorField.mlieBracketWithin cModel3 (mulInvariantVectorField v)
    (mulInvariantVectorField w) univ 1 = _
  rw [VectorField.mlieBracketWithin_apply]
  have hrc : range cModel3 = (univ : Set (Fin 3 → ℂ)) := range_id
  have hset : (extChartAt cModel3 (1 : SL2C)).symm ⁻¹' univ ∩ range cModel3 = univ := by
    rw [hrc]; simp
  have hpv : VectorField.mpullbackWithin cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
      (mulInvariantVectorField v) (range cModel3) =
      VectorField.mpullback cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
      (mulInvariantVectorField v) := by rw [hrc, VectorField.mpullbackWithin_univ]
  have hpw : VectorField.mpullbackWithin cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
      (mulInvariantVectorField w) (range cModel3) =
      VectorField.mpullback cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
      (mulInvariantVectorField w) := by rw [hrc, VectorField.mpullbackWithin_univ]
  let Pv : (Fin 3 → ℂ) → (Fin 3 → ℂ) :=
    VectorField.mpullback cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
      (mulInvariantVectorField v)
  let Pw : (Fin 3 → ℂ) → (Fin 3 → ℂ) :=
    VectorField.mpullback cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)).symm
      (mulInvariantVectorField w)
  have hinv_id : ∀ z : Fin 3 → ℂ,
      ((mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) 1).inverse z : Fin 3 → ℂ) = z := by
    intro z
    have hme1 : MDifferentiableAt cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) 1 :=
      mdifferentiableAt_extChartAt (mem_chart_source (Fin 3 → ℂ) 1)
    have h0 : (0 : Fin 3 → ℂ) 0 + 1 ≠ 0 := by simp
    let L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
      mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) 1
    have hid : L = ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      ext u k
      have happ : (L u : Fin 3 → ℂ) = fderivWithin ℂ
          (writtenInExtChartAt cModel3 cModel3 1 (extChartAt cModel3 (1 : SL2C)))
          (range cModel3) (extChartAt cModel3 (1 : SL2C) 1) u := by
        simp only [L, mfderiv, hme1, ↓reduceIte]
      have hw : writtenInExtChartAt cModel3 cModel3 1 (extChartAt cModel3 (1 : SL2C)) =ᶠ[𝓝 0]
          id := by
        have hnhds :=
          (isOpen_ne.preimage ((continuous_apply 0).add continuous_const)).mem_nhds h0
        filter_upwards [hnhds]
          with y hy
        exact (extChartAt cModel3 (1 : SL2C)).right_inv (by
          rw [extChartAt_target]
          exact ⟨show y ∈ (sl2Chart 1).target from ⟨hy, trivial⟩, mem_range_self y⟩)
      rw [hrc, hpt0, fderivWithin_univ, hw.fderiv_eq, fderiv_id,
        ContinuousLinearMap.id_apply] at happ
      exact congr_fun happ k
    change L.inverse z = z
    rw [hid, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
  rw [hpv, hpw, hset]
  let rhsVec : Fin 3 → ℂ :=
    fderivWithin ℂ Pw univ (extChartAt cModel3 (1 : SL2C) 1)
      (Pv (extChartAt cModel3 (1 : SL2C) 1)) -
    fderivWithin ℂ Pv univ (extChartAt cModel3 (1 : SL2C) 1)
      (Pw (extChartAt cModel3 (1 : SL2C) 1))
  have happ : ((mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) 1).inverse rhsVec :
      Fin 3 → ℂ) = rhsVec := hinv_id rhsVec
  change ((mfderiv cModel3 cModel3 (extChartAt cModel3 (1 : SL2C)) 1).inverse rhsVec :
      Fin 3 → ℂ) = _
  rw [happ]
  dsimp only [rhsVec]
  rw [hpt0]
  have hPv : Pv =ᶠ[𝓝 0] fun x => sl2Proj (sl2BaseInv x * sl2Mat v) := sl2_mpullback_inv v
  have hPw : Pw =ᶠ[𝓝 0] fun x => sl2Proj (sl2BaseInv x * sl2Mat w) := sl2_mpullback_inv w
  let v' : Fin 3 → ℂ := v
  let w' : Fin 3 → ℂ := w
  rw [fderivWithin_univ, fderivWithin_univ, hPw.fderiv_eq, hPv.fderiv_eq,
    hPv.self_of_nhds, hPw.self_of_nhds]
  change (fderiv ℂ (fun x => sl2Proj (sl2BaseInv x * sl2Mat w')) 0)
      (sl2Proj (sl2BaseInv 0 * sl2Mat v')) -
    (fderiv ℂ (fun x => sl2Proj (sl2BaseInv x * sl2Mat v')) 0)
      (sl2Proj (sl2BaseInv 0 * sl2Mat w')) = _
  rw [hX0 v', hX0 w', (hderiv_X w').fderiv, (hderiv_X v').fderiv]
  funext k; fin_cases k <;>
    dsimp [sl2Proj, sl2Mat] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The Lie algebra of `SL(2, ℂ)` is simple over `ℂ`, hence semisimple. -/
theorem isSemisimple_SL2C : LieAlgebra.IsSemisimple ℂ (GroupLieAlgebra cModel3 SL2C) := by
  let h : GroupLieAlgebra cModel3 SL2C := (![1, 0, 0] : Fin 3 → ℂ)
  let e : GroupLieAlgebra cModel3 SL2C := (![0, 1, 0] : Fin 3 → ℂ)
  let f : GroupLieAlgebra cModel3 SL2C := (![0, 0, 1] : Fin 3 → ℂ)
  have hbr_he : ⁅h, e⁆ = (2 : ℂ) • e := by
    rw [bracket_eq_sl2]
    change sl2Proj (sl2Mat ![1, 0, 0] * sl2Mat ![0, 1, 0] -
      sl2Mat ![0, 1, 0] * sl2Mat ![1, 0, 0]) = (2 : ℂ) • (![0, 1, 0] : Fin 3 → ℂ)
    ext k; fin_cases k
    · simp [sl2Proj, sl2Mat]
    · simp [sl2Proj, sl2Mat]; norm_num
    · simp [sl2Proj, sl2Mat]
  have hbr_hf : ⁅h, f⁆ = (-2 : ℂ) • f := by
    rw [bracket_eq_sl2]
    change sl2Proj (sl2Mat ![1, 0, 0] * sl2Mat ![0, 0, 1] -
      sl2Mat ![0, 0, 1] * sl2Mat ![1, 0, 0]) = (-2 : ℂ) • (![0, 0, 1] : Fin 3 → ℂ)
    ext k; fin_cases k
    · simp [sl2Proj, sl2Mat]
    · simp [sl2Proj, sl2Mat]
    · simp [sl2Proj, sl2Mat]; norm_num
  have hbr_ef : ⁅e, f⁆ = h := by
    rw [bracket_eq_sl2]
    change sl2Proj (sl2Mat ![0, 1, 0] * sl2Mat ![0, 0, 1] -
      sl2Mat ![0, 0, 1] * sl2Mat ![0, 1, 0]) = (![1, 0, 0] : Fin 3 → ℂ)
    ext k; fin_cases k <;> simp [sl2Proj, sl2Mat]
  have hbr_eh : ⁅e, h⁆ = (-2 : ℂ) • e := by
    rw [← lie_skew e h, hbr_he, neg_smul]
  have hbr_fh : ⁅f, h⁆ = (2 : ℂ) • f := by
    rw [← lie_skew f h, hbr_hf, neg_smul, neg_neg]
  have hbr_fe : ⁅f, e⁆ = -h := by
    rw [← lie_skew f e, hbr_ef]
  let coord : GroupLieAlgebra cModel3 SL2C → Fin 3 → ℂ := id
  have hdecomp : ∀ x : GroupLieAlgebra cModel3 SL2C,
      x = coord x 0 • h + coord x 1 • e + coord x 2 • f := by
    intro x
    have hf : coord x = coord x 0 • (![1, 0, 0] : Fin 3 → ℂ) +
        coord x 1 • (![0, 1, 0] : Fin 3 → ℂ) + coord x 2 • (![0, 0, 1] : Fin 3 → ℂ) := by
      funext k; fin_cases k <;> simp [coord]
    exact hf
  have hscale_mem : ∀ (I : LieIdeal ℂ (GroupLieAlgebra cModel3 SL2C)) (c : ℂ)
      (u : GroupLieAlgebra cModel3 SL2C), c ≠ 0 → c • u ∈ I → u ∈ I := by
    intro I c u hc hcu
    have := I.smul_mem c⁻¹ hcu
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hsimple : LieAlgebra.IsSimple ℂ (GroupLieAlgebra cModel3 SL2C) := by
    refine ⟨fun I => ?_, ?_⟩
    · by_cases hI : I = ⊥
      · exact Or.inl hI
      · refine Or.inr (eq_top_iff.mpr ?_)
        obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
          by_contra hall; push Not at hall
          exact hI (eq_bot_iff.mpr fun y hy => hall y hy)
        have htop_of_e : e ∈ I → (⊤ : LieIdeal ℂ (GroupLieAlgebra cModel3 SL2C)) ≤ I := by
          intro he
          have hh : h ∈ I := by
            have : -h ∈ I := hbr_fe ▸ I.lie_mem he
            exact neg_neg h ▸ I.neg_mem this
          have hf : f ∈ I :=
            hscale_mem I 2 f (by norm_num) (hbr_fh ▸ I.lie_mem hh)
          intro y _; rw [hdecomp y]
          exact I.add_mem (I.add_mem (I.smul_mem _ hh) (I.smul_mem _ he)) (I.smul_mem _ hf)
        by_cases hx2 : coord x 2 ≠ 0
        · apply htop_of_e
          have h1 : ⁅e, ⁅e, x⁆⁆ = (-2 * coord x 2) • e := by
            conv_lhs => rw [hdecomp x]
            simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, hbr_ef, hbr_eh,
              zero_add, smul_smul]
            rw [mul_comm]
          exact hscale_mem I (-2 * coord x 2) e (mul_ne_zero (by norm_num) hx2)
            (h1 ▸ I.lie_mem (I.lie_mem hxI))
        · push Not at hx2
          by_cases hx1 : coord x 1 ≠ 0
          · have h1 : ⁅f, ⁅f, x⁆⁆ = (-2 * coord x 1) • f := by
              conv_lhs => rw [hdecomp x, hx2]
              simp only [zero_smul, add_zero, lie_add, lie_smul, hbr_fh, hbr_fe, lie_self,
                smul_zero, zero_add, smul_neg, smul_smul, ← neg_smul]
              congr 1; ring
            have hf : f ∈ I := hscale_mem I (-2 * coord x 1) f
              (mul_ne_zero (by norm_num) hx1) (h1 ▸ I.lie_mem (I.lie_mem hxI))
            have hh : h ∈ I := hbr_ef ▸ I.lie_mem hf
            have he : e ∈ I := hscale_mem I (-2) e (by norm_num) (hbr_eh ▸ I.lie_mem hh)
            exact htop_of_e he
          · push Not at hx1
            have hx0' : coord x 0 ≠ 0 := fun h0 => hx0 (by
              rw [hdecomp x, h0, hx1, hx2]; simp)
            have hxh : coord x 0 • h ∈ I := by
              have hd := hdecomp x
              rw [hx1, hx2, zero_smul, zero_smul, add_zero, add_zero] at hd
              rwa [← hd]
            have hh : h ∈ I := hscale_mem I (coord x 0) h hx0' hxh
            have he : e ∈ I := hscale_mem I (-2) e (by norm_num) (hbr_eh ▸ I.lie_mem hh)
            exact htop_of_e he
    · intro hab
      have h0 : ⁅e, f⁆ = 0 := LieModule.IsTrivial.trivial e f
      rw [hbr_ef] at h0
      have h10 : (1 : ℂ) = 0 := congr_fun h0 0
      exact one_ne_zero h10
  exact inferInstance

end SL2CLieGroup

section HyperbolicLattice

open Set Matrix Complex

/-! ### Part 3A: Right-angled hyperbolic dodecahedron in Minkowski `ℝ^{1,3}` -/

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [phi]; nlinarith

private lemma phi_bounds : (8 : ℝ) / 5 < phi ∧ phi < 163 / 100 := by
  have hlo : (11 : ℝ) / 5 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 5 < 113 / 50 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 113 / 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [phi]; constructor <;> linarith

private lemma phi_pos : 0 < phi := by linarith [phi_bounds.1]

noncomputable def cPhi : ℝ := Real.sqrt phi

private lemma cPhi_pos : 0 < cPhi := Real.sqrt_pos.mpr phi_pos

private lemma cPhi_sq : cPhi ^ 2 = phi := Real.sq_sqrt phi_pos.le

/-- Minkowski bilinear form of signature `(-, +, +, +)` on `ℝ⁴`. -/
def mink (x y : Fin 4 → ℝ) : ℝ :=
  -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

private lemma mink_comm (x y : Fin 4 → ℝ) : mink x y = mink y x := by
  dsimp [mink]; ring

private lemma mink_add_left (x y z : Fin 4 → ℝ) : mink (x + y) z = mink x z + mink y z := by
  dsimp [mink]; ring

private lemma mink_sub_left (x y z : Fin 4 → ℝ) : mink (x - y) z = mink x z - mink y z := by
  dsimp [mink]; ring

private lemma mink_smul_left (r : ℝ) (x y : Fin 4 → ℝ) : mink (r • x) y = r * mink x y := by
  dsimp [mink]; ring

private lemma mink_add_right (x y z : Fin 4 → ℝ) : mink x (y + z) = mink x y + mink x z := by
  dsimp [mink]; ring

private lemma mink_smul_right (r : ℝ) (x y : Fin 4 → ℝ) : mink x (r • y) = r * mink x y := by
  dsimp [mink]; ring

private lemma mink_sum_right {ι : Type*} (s : Finset ι) (x : Fin 4 → ℝ) (f : ι → Fin 4 → ℝ) :
    mink x (∑ i ∈ s, f i) = ∑ i ∈ s, mink x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mink]
  | insert a s ha ih => rw [Finset.sum_insert ha, mink_add_right, ih, Finset.sum_insert ha]

/-- Parameterized dodecahedron face normal with cyclic axis `k : Fin 3` and signs `s₁, s₂ = ±1`. -/
noncomputable def dodParam (k : Fin 3) (s₁ s₂ : Bool) : Fin 4 → ℝ :=
  let a : ℝ := if s₁ then 1 else -1
  let b : ℝ := if s₂ then 1 else -1
  match k with
  | 0 => ![cPhi, 0, a, b * phi]
  | 1 => ![cPhi, a, b * phi, 0]
  | 2 => ![cPhi, b * phi, 0, a]

private def dodDecode (i : Fin 12) : Fin 3 × Bool × Bool :=
  match i with
  | 0 => (0, true, true)
  | 1 => (0, false, false)
  | 2 => (0, true, false)
  | 3 => (0, false, true)
  | 4 => (1, true, true)
  | 5 => (1, false, false)
  | 6 => (1, true, false)
  | 7 => (1, false, true)
  | 8 => (2, true, true)
  | 9 => (2, false, false)
  | 10 => (2, true, false)
  | 11 => (2, false, true)

private lemma dodDecode_surj (k : Fin 3) (s₁ s₂ : Bool) :
    ∃ i : Fin 12, dodDecode i = (k, s₁, s₂) := by
  fin_cases k <;> cases s₁ <;> cases s₂
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨11, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨8, rfl⟩

/-- The 12 outward unit-scale (`mink v v = 2`) face normals of the right-angled hyperbolic
dodecahedron. Note `dodVec 0` and `dodVec 1` are opposite (non-adjacent) faces. -/
noncomputable def dodVec (i : Fin 12) : Fin 4 → ℝ :=
  dodParam (dodDecode i).1 (dodDecode i).2.1 (dodDecode i).2.2

private lemma dodVec_zero_coord (i : Fin 12) : dodVec i 0 = cPhi := by
  rcases h : dodDecode i with ⟨k, s₁, s₂⟩
  simp only [dodVec, h]
  fin_cases k <;> rfl

private lemma mink_dodParam_self (k : Fin 3) (s₁ s₂ : Bool) :
    mink (dodParam k s₁ s₂) (dodParam k s₁ s₂) = 2 := by
  have ha : (if s₁ then (1 : ℝ) else -1) ^ 2 = 1 := by cases s₁ <;> norm_num
  have hb : (if s₂ then (1 : ℝ) else -1) ^ 2 = 1 := by cases s₂ <;> norm_num
  have hc : cPhi * cPhi = phi := by simpa [sq] using cPhi_sq
  fin_cases k <;> dsimp [dodParam, mink] <;> nlinarith [phi_sq, ha, hb, hc]

private lemma mink_dodVec_self (i : Fin 12) : mink (dodVec i) (dodVec i) = 2 :=
  mink_dodParam_self _ _ _

/-- Two dodecahedron faces are adjacent (meeting at right angles) when their normals are
Minkowski-orthogonal. -/
def dodAdj (i j : Fin 12) : Prop := mink (dodVec i) (dodVec j) = 0

private lemma dodAdj_symm {i j : Fin 12} (h : dodAdj i j) : dodAdj j i := by
  dsimp [dodAdj] at *; rwa [mink_comm]

private lemma dodAdj_irrefl (i : Fin 12) : ¬ dodAdj i i := by
  dsimp [dodAdj]; rw [mink_dodVec_self]; norm_num

private lemma dodAdj_ne {i j : Fin 12} (h : dodAdj i j) : i ≠ j :=
  fun heq => dodAdj_irrefl i (heq ▸ h)

private lemma not_dodAdj_01 : ¬ dodAdj 0 1 := by
  dsimp [dodAdj, dodVec, dodDecode, dodParam, mink]
  have hc : cPhi * cPhi = phi := by simpa [sq] using cPhi_sq
  nlinarith [phi_sq, phi_pos, hc]

private lemma not_dodAdj_02 : ¬ dodAdj 0 2 := by
  dsimp [dodAdj, dodVec, dodDecode, dodParam, mink]
  have hc : cPhi * cPhi = phi := by simpa [sq] using cPhi_sq
  nlinarith [phi_sq, phi_pos, hc]

private lemma mink_dodVec_le_neg_two {i j : Fin 12} (hne : i ≠ j) (hnadj : ¬ dodAdj i j) :
    mink (dodVec i) (dodVec j) ≤ -2 := by
  have hparam : ∀ (k₁ k₂ : Fin 3) (s₁ s₂ t₁ t₂ : Bool),
      (k₁, s₁, s₂) ≠ (k₂, t₁, t₂) →
      mink (dodParam k₁ s₁ s₂) (dodParam k₂ t₁ t₂) = 0 ∨
        mink (dodParam k₁ s₁ s₂) (dodParam k₂ t₁ t₂) ≤ -2 := by
    intro k₁ k₂ s₁ s₂ t₁ t₂ hne'
    let a₁ : ℝ := if s₁ then 1 else -1
    let b₁ : ℝ := if s₂ then 1 else -1
    let a₂ : ℝ := if t₁ then 1 else -1
    let b₂ : ℝ := if t₂ then 1 else -1
    have ha : (s₁ = t₁ ∧ a₁ * a₂ = 1) ∨ a₁ * a₂ = -1 := by
      cases s₁ <;> cases t₁ <;> simp [a₁, a₂]
    have hb : (s₂ = t₂ ∧ b₁ * b₂ = 1) ∨ b₁ * b₂ = -1 := by
      cases s₂ <;> cases t₂ <;> simp [b₁, b₂]
    have hba : b₁ * a₂ = 1 ∨ b₁ * a₂ = -1 := by
      cases s₂ <;> cases t₁ <;> simp [b₁, a₂]
    have hab : a₁ * b₂ = 1 ∨ a₁ * b₂ = -1 := by
      cases s₁ <;> cases t₂ <;> simp [a₁, b₂]
    have hc : cPhi * cPhi = phi := by simpa [sq] using cPhi_sq
    have hdiag : s₁ ≠ t₁ ∨ s₂ ≠ t₂ →
        -phi + a₁ * a₂ + b₁ * b₂ * phi ^ 2 = 0 ∨
          -phi + a₁ * a₂ + b₁ * b₂ * phi ^ 2 ≤ -2 := by
      intro hst
      rcases hb with ⟨hs2, hb1⟩ | hbm
      · rcases ha with ⟨hs1, _⟩ | ham
        · exact False.elim (hst.elim (fun h => h hs1) (fun h => h hs2))
        · left; nlinarith [phi_sq, hb1, ham]
      · right
        rcases ha with ⟨_, ha1⟩ | ham
        · nlinarith [phi_sq, phi_bounds.1, hbm, ha1]
        · nlinarith [phi_sq, phi_bounds.1, hbm, ham]
    have hoff : ∀ u : ℝ, u = 1 ∨ u = -1 → -phi + u * phi = 0 ∨ -phi + u * phi ≤ -2 := by
      intro u hu
      rcases hu with rfl | rfl
      · left; ring
      · right; linarith [phi_bounds.1]
    fin_cases k₁ <;> fin_cases k₂
    · have hst : s₁ ≠ t₁ ∨ s₂ ≠ t₂ := by
        by_contra h; push Not at h; exact hne' (by simp [h.1, h.2])
      have heq : mink (dodParam 0 s₁ s₂) (dodParam 0 t₁ t₂) =
          -phi + a₁ * a₂ + b₁ * b₂ * phi ^ 2 := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hdiag hst
    · have heq : mink (dodParam 0 s₁ s₂) (dodParam 1 t₁ t₂) = -phi + a₁ * b₂ * phi := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hoff (a₁ * b₂) hab
    · have heq : mink (dodParam 0 s₁ s₂) (dodParam 2 t₁ t₂) = -phi + b₁ * a₂ * phi := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hoff (b₁ * a₂) hba
    · have heq : mink (dodParam 1 s₁ s₂) (dodParam 0 t₁ t₂) = -phi + b₁ * a₂ * phi := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hoff (b₁ * a₂) hba
    · have hst : s₁ ≠ t₁ ∨ s₂ ≠ t₂ := by
        by_contra h; push Not at h; exact hne' (by simp [h.1, h.2])
      have heq : mink (dodParam 1 s₁ s₂) (dodParam 1 t₁ t₂) =
          -phi + a₁ * a₂ + b₁ * b₂ * phi ^ 2 := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hdiag hst
    · have heq : mink (dodParam 1 s₁ s₂) (dodParam 2 t₁ t₂) = -phi + a₁ * b₂ * phi := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hoff (a₁ * b₂) hab
    · have heq : mink (dodParam 2 s₁ s₂) (dodParam 0 t₁ t₂) = -phi + a₁ * b₂ * phi := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hoff (a₁ * b₂) hab
    · have heq : mink (dodParam 2 s₁ s₂) (dodParam 1 t₁ t₂) = -phi + b₁ * a₂ * phi := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hoff (b₁ * a₂) hba
    · have hst : s₁ ≠ t₁ ∨ s₂ ≠ t₂ := by
        by_contra h; push Not at h; exact hne' (by simp [h.1, h.2])
      have heq : mink (dodParam 2 s₁ s₂) (dodParam 2 t₁ t₂) =
          -phi + a₁ * a₂ + b₁ * b₂ * phi ^ 2 := by
        dsimp [dodParam, mink]; linear_combination -hc
      simpa [heq] using hdiag hst
  have hdec_ne : dodDecode i ≠ dodDecode j := by
    intro heq; apply hne
    fin_cases i <;> fin_cases j <;> simp [dodDecode] at heq ⊢
  rcases hparam (dodDecode i).1 (dodDecode j).1 (dodDecode i).2.1 (dodDecode i).2.2
      (dodDecode j).2.1 (dodDecode j).2.2 (by
        intro h; apply hdec_ne
        exact Prod.ext (congr_arg Prod.fst h)
          (Prod.ext (congr_arg (fun p => p.2.1) h) (congr_arg (fun p => p.2.2) h))) with h0 | hle
  · exact False.elim (hnadj h0)
  · exact hle

/-- Basepoint of the upper hyperboloid `H³`. -/
def baseX : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- The closed right-angled hyperbolic dodecahedron in `H³`. -/
def dodP : Set (Fin 4 → ℝ) :=
  {x | mink x x = -1 ∧ 0 < x 0 ∧ ∀ i : Fin 12, mink x (dodVec i) ≤ 0}

/-- Open cone containing the interior of `dodP`. -/
def dodIntP : Set (Fin 4 → ℝ) :=
  {x | ∀ i : Fin 12, mink x (dodVec i) < 0}

private lemma baseX_mem_dodP : baseX ∈ dodP := by
  refine ⟨by simp [baseX, mink], by simp [baseX], fun i => ?_⟩
  have h : mink baseX (dodVec i) = -cPhi := by simp [baseX, mink, dodVec_zero_coord]
  linarith [cPhi_pos]

private lemma baseX_mem_dodIntP : baseX ∈ dodIntP := fun i => by
  have h : mink baseX (dodVec i) = -cPhi := by simp [baseX, mink, dodVec_zero_coord]
  linarith [cPhi_pos]

private lemma continuous_mink_left (v : Fin 4 → ℝ) : Continuous (fun x => mink x v) := by
  dsimp [mink]; fun_prop

private lemma isOpen_dodIntP : IsOpen dodIntP := by
  have heq : dodIntP = ⋂ i : Fin 12, {x : Fin 4 → ℝ | mink x (dodVec i) < 0} := by
    ext x; simp [dodIntP]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_mink_left _) continuous_const

private lemma isCompact_dodP : IsCompact dodP := by
  have hcore : ∀ a b d : ℝ, 0 ≤ a → 0 ≤ b → a ≤ d → b ≤ d →
      (51 : ℝ) / 10 * (a ^ 2 + b ^ 2 + d ^ 2) ≤ 2 * (b + phi * d) ^ 2 + (d + phi * a) ^ 2 := by
    intro a b d ha hb had hbd
    nlinarith [phi_sq, phi_bounds.1, mul_nonneg ha (sub_nonneg.mpr had),
      mul_nonneg hb (sub_nonneg.mpr hbd), sq_nonneg d, mul_nonneg ha hb]
  have hbdd : dodP ⊆ Metric.closedBall (0 : Fin 4 → ℝ) 6 := by
    intro x ⟨hm, hx0, hfaces⟩
    have hparam : ∀ k s₁ s₂, mink x (dodParam k s₁ s₂) ≤ 0 := fun k s₁ s₂ => by
      obtain ⟨i, hi⟩ := dodDecode_surj k s₁ s₂
      have := hfaces i; rwa [dodVec, hi] at this
    have hsgn : ∀ u : ℝ,
        ∃ b : Bool, u * (if b then (1 : ℝ) else -1) = |u| := fun u => by
      by_cases h : 0 ≤ u
      · exact ⟨true, by simp [abs_of_nonneg h]⟩
      · push Not at h; exact ⟨false, by simp [abs_of_neg h]⟩
    have hf0 : |x 2| + phi * |x 3| ≤ cPhi * x 0 := by
      obtain ⟨b2, hb2⟩ := hsgn (x 2); obtain ⟨b3, hb3⟩ := hsgn (x 3)
      have h := hparam 0 b2 b3
      dsimp [dodParam, mink] at h; linarith [show x 3 * ((if b3 then (1 : ℝ) else -1) * phi) =
        phi * |x 3| by linear_combination phi * hb3]
    have hf1 : |x 1| + phi * |x 2| ≤ cPhi * x 0 := by
      obtain ⟨b1, hb1⟩ := hsgn (x 1); obtain ⟨b2, hb2⟩ := hsgn (x 2)
      have h := hparam 1 b1 b2
      dsimp [dodParam, mink] at h; linarith [show x 2 * ((if b2 then (1 : ℝ) else -1) * phi) =
        phi * |x 2| by linear_combination phi * hb2]
    have hf2 : |x 3| + phi * |x 1| ≤ cPhi * x 0 := by
      obtain ⟨b3, hb3⟩ := hsgn (x 3); obtain ⟨b1, hb1⟩ := hsgn (x 1)
      have h := hparam 2 b3 b1
      dsimp [dodParam, mink] at h; linarith [show x 1 * ((if b1 then (1 : ℝ) else -1) * phi) =
        phi * |x 1| by linear_combination phi * hb1]
    have ha1 := abs_nonneg (x 1); have ha2 := abs_nonneg (x 2); have ha3 := abs_nonneg (x 3)
    have hsq_le : ∀ u : ℝ, 0 ≤ u → u ≤ cPhi * x 0 → u ^ 2 ≤ phi * x 0 ^ 2 := fun u hu hle => by
      calc u ^ 2 ≤ (cPhi * x 0) ^ 2 := sq_le_sq' (by linarith) hle
        _ = phi * x 0 ^ 2 := by rw [mul_pow, cPhi_sq]
    have hs0 : (|x 2| + phi * |x 3|) ^ 2 ≤ phi * x 0 ^ 2 :=
      hsq_le _ (add_nonneg ha2 (mul_nonneg phi_pos.le ha3)) hf0
    have hs1 : (|x 1| + phi * |x 2|) ^ 2 ≤ phi * x 0 ^ 2 :=
      hsq_le _ (add_nonneg ha1 (mul_nonneg phi_pos.le ha2)) hf1
    have hs2 : (|x 3| + phi * |x 1|) ^ 2 ≤ phi * x 0 ^ 2 :=
      hsq_le _ (add_nonneg ha3 (mul_nonneg phi_pos.le ha1)) hf2
    have hsp : (51 : ℝ) / 10 * (|x 1| ^ 2 + |x 2| ^ 2 + |x 3| ^ 2) ≤ 3 * phi * x 0 ^ 2 := by
      by_cases h13 : |x 1| ≤ |x 3|
      · by_cases h23 : |x 2| ≤ |x 3|
        · linarith [hcore |x 1| |x 2| |x 3| ha1 ha2 h13 h23]
        · push Not at h23
          linarith [hcore |x 3| |x 1| |x 2| ha3 ha1 h23.le (h13.trans h23.le)]
      · push Not at h13
        by_cases h21 : |x 2| ≤ |x 1|
        · linarith [hcore |x 2| |x 3| |x 1| ha2 ha3 h21 h13.le]
        · push Not at h21
          linarith [hcore |x 3| |x 1| |x 2| ha3 ha1 (h13.trans h21).le h21.le]
    simp only [sq_abs] at hsp
    have hmsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = x 0 ^ 2 - 1 := by dsimp [mink] at hm; linarith
    have hx0_sq : x 0 ^ 2 ≤ 36 := by nlinarith [phi_bounds.2, sq_nonneg (x 0)]
    have hx1_sq : x 1 ^ 2 ≤ 36 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    have hx2_sq : x 2 ^ 2 ≤ 36 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
    have hx3_sq : x 3 ^ 2 ≤ 36 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have habs : ∀ u : ℝ, u ^ 2 ≤ 36 → ‖u‖ ≤ 6 := fun u hu => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
    intro k; fin_cases k
    · exact habs (x 0) hx0_sq
    · exact habs (x 1) hx1_sq
    · exact habs (x 2) hx2_sq
    · exact habs (x 3) hx3_sq
  have hclosed : IsClosed dodP := by
    have heq : dodP = {x : Fin 4 → ℝ | mink x x = -1} ∩ {x | 1 ≤ x 0} ∩
        ⋂ i : Fin 12, {x | mink x (dodVec i) ≤ 0} := by
      ext x
      simp only [dodP, mem_inter_iff, mem_iInter]
      change (mink x x = -1 ∧ 0 < x 0 ∧ ∀ i, mink x (dodVec i) ≤ 0) ↔
        (mink x x = -1 ∧ 1 ≤ x 0) ∧ ∀ i, mink x (dodVec i) ≤ 0
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, ?_⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, by linarith, h3⟩⟩
      dsimp [mink] at h1
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    rw [heq]
    refine ((isClosed_eq (by dsimp [mink]; fun_prop) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 0))).inter
      (isClosed_iInter fun i => isClosed_le (continuous_mink_left _) continuous_const)
  exact (isCompact_closedBall (0 : Fin 4 → ℝ) 6).of_isClosed_subset hclosed hbdd

/-! ### Part 3B: Right-angled Coxeter group `Wabs`, Deodhar root positivity, and `H³` tiling -/

/-- Minkowski reflection in the hyperplane orthogonal to `dodVec i`. -/
noncomputable def minkRefl (i : Fin 12) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := x - mink x (dodVec i) • dodVec i
  map_add' x y := by rw [mink_add_left, add_smul]; abel
  map_smul' r x := by rw [mink_smul_left, RingHom.id_apply, mul_smul, smul_sub]

private lemma minkRefl_invol (i : Fin 12) (x : Fin 4 → ℝ) :
    minkRefl i (minkRefl i x) = x := by
  dsimp [minkRefl]
  rw [mink_sub_left, mink_smul_left, mink_dodVec_self]
  ext k; simp; ring

private lemma mink_sub_right (x y z : Fin 4 → ℝ) : mink x (y - z) = mink x y - mink x z := by
  dsimp [mink]; ring

private lemma minkRefl_mink (i : Fin 12) (x y : Fin 4 → ℝ) :
    mink (minkRefl i x) (minkRefl i y) = mink x y := by
  dsimp [minkRefl]
  rw [mink_sub_left, mink_smul_left, mink_sub_right, mink_sub_right,
    mink_smul_right, mink_smul_right, mink_dodVec_self, mink_comm (dodVec i) y]
  ring

private lemma minkRefl_comm {i j : Fin 12} (h : dodAdj i j) (x : Fin 4 → ℝ) :
    minkRefl i (minkRefl j x) = minkRefl j (minkRefl i x) := by
  have hij : mink (dodVec i) (dodVec j) = 0 := h
  have hji : mink (dodVec j) (dodVec i) = 0 := dodAdj_symm h
  dsimp [minkRefl]
  rw [mink_sub_left, mink_sub_left, mink_smul_left, mink_smul_left, hji, hij,
    mul_zero, mul_zero, sub_zero, sub_zero]
  abel

private lemma mink_neg_of_hyperboloid {x y : Fin 4 → ℝ}
    (hx : mink x x = -1) (hy : mink y y = -1) (hy0 : 0 < y 0) :
    x 0 * y 0 - Real.sqrt (x 0 ^ 2 - 1) * y 0 ≤ -mink x y := by
  have hxs : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = x 0 ^ 2 - 1 := by dsimp [mink] at hx; linarith
  have hys : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = y 0 ^ 2 - 1 := by dsimp [mink] at hy; linarith
  have hcs : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤ (x 0 ^ 2 - 1) * y 0 ^ 2 := by
    have h1 : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
      nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1),
        sq_nonneg (x 2 * y 3 - x 3 * y 2)]
    have hxn : 0 ≤ x 0 ^ 2 - 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    nlinarith
  have hrt_nn : 0 ≤ Real.sqrt (x 0 ^ 2 - 1) * y 0 := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hrt_sq : (Real.sqrt (x 0 ^ 2 - 1) * y 0) ^ 2 = (x 0 ^ 2 - 1) * y 0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])]
  have hdot : x 1 * y 1 + x 2 * y 2 + x 3 * y 3 ≤ Real.sqrt (x 0 ^ 2 - 1) * y 0 := by
    nlinarith [sq_nonneg (x 1 * y 1 + x 2 * y 2 + x 3 * y 3 - Real.sqrt (x 0 ^ 2 - 1) * y 0)]
  dsimp [mink]; linarith

private lemma sqrt_sq_sub_one_lt {x : Fin 4 → ℝ} (hx : mink x x = -1) (hx0 : 0 < x 0) :
    Real.sqrt (x 0 ^ 2 - 1) < x 0 := by
  have hnn : 0 ≤ x 0 ^ 2 - 1 := by
    dsimp [mink] at hx; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hlt : Real.sqrt (x 0 ^ 2 - 1) < Real.sqrt (x 0 ^ 2) :=
    Real.sqrt_lt_sqrt hnn (by linarith)
  rwa [Real.sqrt_sq hx0.le] at hlt

private lemma minkRefl_pos_zero (i : Fin 12) {x : Fin 4 → ℝ}
    (hx : mink x x = -1) (hx0 : 0 < x 0) : 0 < (minkRefl i x) 0 := by
  let y := minkRefl i x
  have hy : mink y y = -1 := by rw [← hx]; exact minkRefl_mink i x x
  have hy0_ne : y 0 ≠ 0 := by
    intro h0; dsimp [mink] at hy
    nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  by_contra hle; push Not at hle
  have hyn : 0 < (-y) 0 := by simp; exact lt_of_le_of_ne hle hy0_ne
  have hnym : mink (-y) (-y) = -1 := by dsimp [mink] at hy ⊢; linarith
  have hge := mink_neg_of_hyperboloid hx hnym hyn
  have hsub_pos : 0 < x 0 - Real.sqrt (x 0 ^ 2 - 1) :=
    sub_pos.mpr (sqrt_sq_sub_one_lt hx hx0)
  have hprod_pos : 0 < -mink x (-y) :=
    lt_of_lt_of_le (by nlinarith) hge
  have hmxy : mink x y = -1 - (mink x (dodVec i)) ^ 2 := by
    dsimp [y, minkRefl]
    rw [mink_sub_right, mink_smul_right, hx, sq]
  have hmneg : -mink x (-y) = mink x y := by dsimp [mink]; ring
  nlinarith [sq_nonneg (mink x (dodVec i))]

/-- Defining relations of the right-angled dodecahedral Coxeter group `Wabs`. -/
def dodRels : Set (FreeGroup (Fin 12)) :=
  {r | (∃ i : Fin 12, r = FreeGroup.of i * FreeGroup.of i) ∨
       (∃ i j : Fin 12, dodAdj i j ∧
         r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i * FreeGroup.of j))}

abbrev Wabs : Type := PresentedGroup dodRels

def wGen (i : Fin 12) : Wabs := PresentedGroup.of i

private lemma wGen_mul_self (i : Fin 12) : wGen i * wGen i = 1 := by
  have h : (QuotientGroup.mk (FreeGroup.of i * FreeGroup.of i) : Wabs) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨i, rfl⟩))
  exact h

private lemma wGen_inv (i : Fin 12) : (wGen i)⁻¹ = wGen i :=
  inv_eq_of_mul_eq_one_left (wGen_mul_self i)

private lemma wGen_comm {i j : Fin 12} (h : dodAdj i j) : wGen i * wGen j = wGen j * wGen i := by
  have hrel : wGen i * wGen j * (wGen i * wGen j) = 1 :=
    (QuotientGroup.eq_one_iff
      (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i * FreeGroup.of j))).mpr
      (Subgroup.subset_normalClosure (Or.inr ⟨i, j, h, rfl⟩))
  calc wGen i * wGen j = (wGen i * wGen j)⁻¹ := (inv_eq_of_mul_eq_one_left hrel).symm
    _ = (wGen j)⁻¹ * (wGen i)⁻¹ := mul_inv_rev _ _
    _ = wGen j * wGen i := by rw [wGen_inv, wGen_inv]

private lemma wLift_rel {H : Type*} [Group H] (f : Fin 12 → H)
    (hsq : ∀ i, f i * f i = 1)
    (hcomm : ∀ i j, dodAdj i j → f i * f j = f j * f i) :
    ∀ r ∈ dodRels, FreeGroup.lift f r = 1 := by
  rintro r (⟨i, rfl⟩ | ⟨i, j, hadj, rfl⟩)
  · rw [map_mul, FreeGroup.lift_apply_of, hsq i]
  · simp only [map_mul, FreeGroup.lift_apply_of]
    calc f i * f j * (f i * f j) = f j * f i * (f i * f j) := by rw [hcomm i j hadj]
      _ = f j * (f i * f i) * f j := by group
      _ = f j * f j := by rw [hsq i, mul_one]
      _ = 1 := hsq j

private def wLift {H : Type*} [Group H] (f : Fin 12 → H)
    (hsq : ∀ i, f i * f i = 1)
    (hcomm : ∀ i j, dodAdj i j → f i * f j = f j * f i) : Wabs →* H :=
  PresentedGroup.toGroup (wLift_rel f hsq hcomm)

private lemma wLift_wGen {H : Type*} [Group H] (f : Fin 12 → H)
    (hsq : ∀ i, f i * f i = 1)
    (hcomm : ∀ i j, dodAdj i j → f i * f j = f j * f i) (i : Fin 12) :
    wLift f hsq hcomm (wGen i) = f i :=
  PresentedGroup.toGroup.of (wLift_rel f hsq hcomm)

private noncomputable def minkReflEquiv (i : Fin 12) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofInvolutive (minkRefl i) (minkRefl_invol i)

/-- Geometric representation of `Wabs` on Minkowski `ℝ^{1,3}`. -/
noncomputable def geomRep : Wabs →* ((Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) :=
  wLift minkReflEquiv
    (fun i => LinearEquiv.ext (minkRefl_invol i))
    (fun _ _ h => LinearEquiv.ext (minkRefl_comm h))

private lemma geomRep_wGen (i : Fin 12) (x : Fin 4 → ℝ) :
    geomRep (wGen i) x = minkRefl i x := by
  rw [geomRep, wLift_wGen]; rfl

private lemma exists_word (w : Wabs) : ∃ L : List (Fin 12), (L.map wGen).prod = w := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨[], rfl⟩
  | of i => exact ⟨[i], by simp; rfl⟩
  | inv_of i =>
    refine ⟨[i], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact (wGen_inv i).symm
  | mul a b iha ihb =>
    obtain ⟨La, hLa⟩ := iha
    obtain ⟨Lb, hLb⟩ := ihb
    exact ⟨La ++ Lb, by rw [List.map_append, List.prod_append, hLa, hLb]; rfl⟩

private lemma geomRep_mink (w : Wabs) (x y : Fin 4 → ℝ) :
    mink (geomRep w x) (geomRep w y) = mink x y := by
  obtain ⟨L, rfl⟩ := exists_word w
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply, geomRep_wGen]
    rw [minkRefl_mink, ih]

private lemma geomRep_pos_zero (w : Wabs) {x : Fin 4 → ℝ}
    (hx : mink x x = -1) (hx0 : 0 < x 0) : 0 < (geomRep w x) 0 := by
  obtain ⟨L, rfl⟩ := exists_word w
  induction L with
  | nil => simpa using hx0
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply, geomRep_wGen]
    exact minkRefl_pos_zero i (by rw [geomRep_mink]; exact hx) ih

/-- Tits root space reflection associated to generator `i`. -/
noncomputable def titsGen (i : Fin 12) : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) where
  toFun α := α - (∑ k : Fin 12, α k * mink (dodVec k) (dodVec i)) • Pi.single i (1 : ℝ)
  map_add' α β := by
    have hs : (∑ k : Fin 12, (α k + β k) * mink (dodVec k) (dodVec i)) =
        (∑ k, α k * mink (dodVec k) (dodVec i)) + (∑ k, β k * mink (dodVec k) (dodVec i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _
    ext r; simp [hs]; ring
  map_smul' c α := by
    have hs : (∑ k : Fin 12, (c * α k) * mink (dodVec k) (dodVec i)) =
        c * ∑ k, α k * mink (dodVec k) (dodVec i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    ext r; dsimp; rw [hs]; ring

private def rBasis (i : Fin 12) : Fin 12 → ℝ := Pi.single i 1

private lemma titsGen_rBasis (i j : Fin 12) :
    titsGen i (rBasis j) = rBasis j - mink (dodVec j) (dodVec i) • rBasis i := by
  have hs : (∑ k : Fin 12, rBasis j k * mink (dodVec k) (dodVec i)) =
      mink (dodVec j) (dodVec i) := by
    rw [Finset.sum_eq_single j]
    · simp [rBasis]
    · intro k _ hkj; simp [rBasis, Pi.single_eq_of_ne hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  ext r; dsimp [titsGen]; rw [hs]; rfl

private lemma titsGen_self (i : Fin 12) : titsGen i (rBasis i) = -rBasis i := by
  rw [titsGen_rBasis, mink_dodVec_self]; ext r; simp; ring

private lemma titsGen_of_adj {i j : Fin 12} (h : dodAdj j i) :
    titsGen i (rBasis j) = rBasis j := by
  rw [titsGen_rBasis, show mink (dodVec j) (dodVec i) = 0 from h, zero_smul, sub_zero]

private lemma titsGen_comm {i j : Fin 12} (h : dodAdj i j) (α : Fin 12 → ℝ) :
    titsGen i (titsGen j α) = titsGen j (titsGen i α) := by
  have hij : mink (dodVec i) (dodVec j) = 0 := h
  have hji : mink (dodVec j) (dodVec i) = 0 := dodAdj_symm h
  have hsub : ∀ a b : Fin 12, mink (dodVec b) (dodVec a) = 0 →
      (∑ k : Fin 12, (titsGen b α) k * mink (dodVec k) (dodVec a)) =
        ∑ k : Fin 12, α k * mink (dodVec k) (dodVec a) := fun a b hba => by
    have hpt : ∀ k : Fin 12, (titsGen b α) k * mink (dodVec k) (dodVec a) =
        α k * mink (dodVec k) (dodVec a) -
        (∑ r, α r * mink (dodVec r) (dodVec b)) *
          (Pi.single b (1 : ℝ) : Fin 12 → ℝ) k * mink (dodVec k) (dodVec a) := fun k => by
      dsimp [titsGen]; ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hz : (∑ k : Fin 12, (∑ r, α r * mink (dodVec r) (dodVec b)) *
        (Pi.single b (1 : ℝ) : Fin 12 → ℝ) k * mink (dodVec k) (dodVec a)) = 0 := by
      rw [Finset.sum_eq_single b]
      · simp [hba]
      · intro k _ hkb; simp [Pi.single_eq_of_ne hkb]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    rw [hz, sub_zero]
  ext r
  have hL : (titsGen i (titsGen j α)) r = (titsGen j α) r -
      (∑ k, α k * mink (dodVec k) (dodVec i)) * (Pi.single i (1 : ℝ) : Fin 12 → ℝ) r := by
    change (titsGen j α) r -
      (∑ k, (titsGen j α) k * mink (dodVec k) (dodVec i)) * _ = _
    rw [hsub i j hji]
  have hR : (titsGen j (titsGen i α)) r = (titsGen i α) r -
      (∑ k, α k * mink (dodVec k) (dodVec j)) * (Pi.single j (1 : ℝ) : Fin 12 → ℝ) r := by
    change (titsGen i α) r -
      (∑ k, (titsGen i α) k * mink (dodVec k) (dodVec j)) * _ = _
    rw [hsub j i hij]
  rw [hL, hR]; dsimp [titsGen]; ring

private noncomputable def titsList : List (Fin 12) → ((Fin 12 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ))
  | [] => LinearMap.id
  | m :: L => (titsList L).comp (titsGen m)

private lemma titsList_append (A B : List (Fin 12)) (α : Fin 12 → ℝ) :
    titsList (A ++ B) α = titsList B (titsList A α) := by
  induction A generalizing α with
  | nil => rfl
  | cons m A ih => exact ih (titsGen m α)

private noncomputable def rootEval (α : Fin 12 → ℝ) : Fin 4 → ℝ :=
  ∑ k : Fin 12, α k • dodVec k

private lemma rootEval_titsGen (i : Fin 12) (α : Fin 12 → ℝ) :
    rootEval (titsGen i α) = minkRefl i (rootEval α) := by
  dsimp [rootEval, titsGen, minkRefl]
  have hm : mink (∑ k : Fin 12, α k • dodVec k) (dodVec i) =
      ∑ k : Fin 12, α k * mink (dodVec k) (dodVec i) := by
    rw [mink_comm, mink_sum_right]
    exact Finset.sum_congr rfl fun k _ => by rw [mink_smul_right, mink_comm]
  rw [hm]
  simp only [sub_smul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma rootEval_titsList (L : List (Fin 12)) (α : Fin 12 → ℝ) :
    rootEval (titsList L α) = geomRep (L.reverse.map wGen).prod (rootEval α) := by
  induction L generalizing α with
  | nil => simp [titsList]
  | cons m L ih =>
    simp only [titsList, LinearMap.comp_apply, ih, rootEval_titsGen, List.reverse_cons,
      List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, LinearEquiv.mul_apply, geomRep_wGen]

/-- M-reduction predicates for right-angled Coxeter words. -/
private def wCancels (i : Fin 12) : List (Fin 12) → Prop
  | [] => False
  | j :: L => i = j ∨ (dodAdj i j ∧ wCancels i L)

private def IsMRed : List (Fin 12) → Prop
  | [] => True
  | j :: L => ¬ wCancels j L ∧ IsMRed L

private noncomputable def rInsert (i : Fin 12) : List (Fin 12) → List (Fin 12)
  | [] => [i]
  | j :: L =>
    by classical exact
      if i = j then L
      else if dodAdj i j then j :: rInsert i L
      else i :: j :: L

private lemma rInsert_prod (i : Fin 12) (L : List (Fin 12)) :
    ((rInsert i L).map wGen).prod = wGen i * (L.map wGen).prod := by
  classical
  induction L with
  | nil => simp [rInsert]
  | cons j L ih =>
    simp only [rInsert]
    split_ifs with hij hadj
    · subst hij; simp [← mul_assoc, wGen_mul_self]
    · simp only [List.map_cons, List.prod_cons, ih, ← mul_assoc, wGen_comm hadj]
    · simp

private lemma wCancels_rInsert {k i : Fin 12} (hkadj : dodAdj k i) (L : List (Fin 12))
    (hc : wCancels k (rInsert i L)) : wCancels k L := by
  classical
  have hki : k ≠ i := dodAdj_ne hkadj
  induction L with
  | nil =>
    have : k = i := by simpa [rInsert, wCancels] using hc
    exact False.elim (hki this)
  | cons j L ih =>
    simp only [rInsert] at hc
    split_ifs at hc with hij hadj
    · subst hij; exact Or.inr ⟨hkadj, hc⟩
    · rcases hc with rfl | ⟨hkj, hc'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hkj, ih hc'⟩
    · rcases hc with rfl | ⟨_, hc'⟩
      · exact False.elim (hki rfl)
      · exact hc'

private lemma isMRed_rInsert (i : Fin 12) : ∀ L : List (Fin 12), IsMRed L → IsMRed (rInsert i L)
  | [], _ => ⟨by simp [wCancels], trivial⟩
  | j :: L, ⟨hnj, hL⟩ => by
    classical
    simp only [rInsert]
    split_ifs with hij hadj
    · exact hL
    · exact ⟨fun hcj => hnj (wCancels_rInsert (dodAdj_symm hadj) L hcj), isMRed_rInsert i L hL⟩
    · refine ⟨fun hci => ?_, hnj, hL⟩
      rcases hci with rfl | ⟨h1, _⟩
      · exact hij rfl
      · exact hadj h1

private lemma exists_mRed_word (w : Wabs) :
    ∃ L : List (Fin 12), IsMRed L ∧ (L.map wGen).prod = w := by
  obtain ⟨L₀, rfl⟩ := exists_word w
  induction L₀ with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons i L₀ ih =>
    obtain ⟨L, hred, hprod⟩ := ih
    exact ⟨rInsert i L, isMRed_rInsert i L hred, by rw [rInsert_prod, hprod]; rfl⟩

private lemma wCancels_iff (i : Fin 12) (L : List (Fin 12)) :
    wCancels i L ↔ ∃ pre suf : List (Fin 12), L = pre ++ i :: suf ∧ ∀ a ∈ pre, dodAdj i a := by
  induction L with
  | nil => simp [wCancels]
  | cons j L ih =>
    simp only [wCancels, ih]
    constructor
    · rintro (rfl | ⟨hadj, pre, suf, rfl, hpre⟩)
      · exact ⟨[], L, rfl, by simp⟩
      · exact ⟨j :: pre, suf, rfl, fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hadj
          · exact hpre a ha'⟩
    · rintro ⟨pre, suf, heq, hpre⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        exact Or.inl heq.1.symm
      | cons a pre =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hja, hL'⟩
        subst hja; subst hL'
        exact Or.inr ⟨hpre j (by simp), pre, suf, rfl, fun b hb => hpre b (by simp [hb])⟩

private lemma wCancels_append (i : Fin 12) (A B : List (Fin 12)) :
    wCancels i (A ++ B) ↔ wCancels i A ∨ ((∀ a ∈ A, dodAdj i a) ∧ wCancels i B) := by
  induction A with
  | nil => simp [wCancels]
  | cons a A ih =>
    simp only [List.cons_append, wCancels, ih, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma isMRed_parts (j : Fin 12) (pre suf : List (Fin 12))
    (hred : IsMRed (pre ++ j :: suf)) (hpre : ∀ a ∈ pre, dodAdj j a) :
    IsMRed pre ∧ IsMRed suf ∧ ¬ wCancels j suf ∧ IsMRed (pre ++ suf) := by
  induction pre with
  | nil =>
    rcases hred with ⟨hnj, hsuf⟩
    exact ⟨trivial, hsuf, hnj, hsuf⟩
  | cons a pre ih =>
    rcases hred with ⟨hna, hrest⟩
    have haj : dodAdj a j := dodAdj_symm (hpre a (by simp))
    obtain ⟨hp, hs, hnj, hps⟩ := ih hrest (fun b hb => hpre b (by simp [hb]))
    refine ⟨⟨fun hc => hna ((wCancels_append a pre _).mpr (Or.inl hc)), hp⟩,
      hs, hnj, ⟨fun hc => hna ?_, hps⟩⟩
    rcases (wCancels_append a pre suf).mp hc with h1 | ⟨hall, h2⟩
    · exact (wCancels_append a pre (j :: suf)).mpr (Or.inl h1)
    · exact (wCancels_append a pre (j :: suf)).mpr (Or.inr ⟨hall, Or.inr ⟨haj, h2⟩⟩)

private lemma titsList_of_all_adj {j : Fin 12} {pre : List (Fin 12)}
    (hpre : ∀ a ∈ pre, dodAdj j a) :
    titsList pre (rBasis j) = rBasis j ∧
      (∀ α, titsList pre (titsGen j α) = titsGen j (titsList pre α)) ∧
      (∀ m, m ≠ j → (titsList pre (rBasis m)) j = 0) := by
  induction pre with
  | nil =>
    refine ⟨rfl, fun _ => rfl, fun m hmj => ?_⟩
    simp [titsList, rBasis, Pi.single_eq_of_ne hmj.symm]
  | cons a pre ih =>
    have hja : dodAdj j a := hpre a (by simp)
    obtain ⟨h1, h2, h3⟩ := ih (fun b hb => hpre b (by simp [hb]))
    refine ⟨?_, fun α => ?_, fun m hmj => ?_⟩
    · simp only [titsList, LinearMap.comp_apply, titsGen_of_adj hja, h1]
    · rw [titsList, LinearMap.comp_apply, titsGen_comm (dodAdj_symm hja), h2]; rfl
    · rw [titsList, LinearMap.comp_apply, titsGen_rBasis, map_sub, map_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        h3 m hmj, h3 a (dodAdj_ne hja).symm, mul_zero, sub_zero]

private lemma titsList_offdiag_eq_zero {m : Fin 12} (L : List (Fin 12))
    (hnot : ∀ d ∈ L, d ≠ m) (b : Fin 12) (hbm : b ≠ m) :
    (titsList L (rBasis b)) m = 0 := by
  induction L generalizing b with
  | nil => simp [titsList, rBasis, Pi.single_eq_of_ne hbm.symm]
  | cons d L ih =>
    have hrest : ∀ e ∈ L, e ≠ m := fun e he => hnot e (by simp [he])
    rw [titsList, LinearMap.comp_apply, titsGen_rBasis, map_sub, map_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ih hrest b hbm, ih hrest d (hnot d (by simp)), mul_zero, sub_zero]

private lemma titsList_diag_eq_one {m : Fin 12} {pre : List (Fin 12)}
    (hnot : ∀ a ∈ pre, a ≠ m) : (titsList pre (rBasis m)) m = 1 := by
  induction pre with
  | nil => simp [titsList, rBasis]
  | cons a pre ih =>
    have ham : a ≠ m := hnot a (by simp)
    have hrest : ∀ c ∈ pre, c ≠ m := fun c hc => hnot c (by simp [hc])
    rw [titsList, LinearMap.comp_apply, titsGen_rBasis, map_sub, map_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ih hrest,
      titsList_offdiag_eq_zero pre hrest a ham, mul_zero, sub_zero]

private lemma mRed_root_pos_main :
    ∀ n : ℕ,
      (∀ (L : List (Fin 12)), L.length = n → IsMRed L →
        ∀ j : Fin 12, ¬ wCancels j L →
          (∀ k, 0 ≤ (titsList L (rBasis j)) k) ∧ 1 ≤ ∑ k, (titsList L (rBasis j)) k) ∧
      (∀ (L pre suf : List (Fin 12)) (m j : Fin 12),
        L.length = n → IsMRed L → L = pre ++ j :: suf → (∀ a ∈ pre, dodAdj j a) →
        ¬ wCancels m L → m ≠ j → ¬ dodAdj m j →
          ∀ k, (titsList suf (rBasis j)) k ≤ (titsList L (rBasis m)) k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine ⟨?_, ?_⟩
    · intro L hlen hred j hnj
      cases L with
      | nil =>
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hkj : k = j
          · subst hkj; simp [titsList, rBasis]
          · simp [titsList, rBasis, Pi.single_eq_of_ne hkj]
        · simp [titsList, rBasis]
      | cons m L' =>
        have hlen' : L'.length < n := by simp at hlen; omega
        rcases hred with ⟨hnm, hred'⟩
        have hjm : j ≠ m := fun h => hnj (Or.inl h)
        by_cases hadj : dodAdj j m
        · have hnj' : ¬ wCancels j L' := fun h => hnj (Or.inr ⟨hadj, h⟩)
          simp only [titsList, LinearMap.comp_apply, titsGen_of_adj hadj]
          exact (ih L'.length hlen').1 L' rfl hred' j hnj'
        · set c := -mink (dodVec j) (dodVec m)
          have hc : 2 ≤ c := by linarith [mink_dodVec_le_neg_two hjm hadj]
          have hstep : titsList (m :: L') (rBasis j) =
              titsList L' (rBasis j) + c • titsList L' (rBasis m) := by
            rw [titsList, LinearMap.comp_apply, titsGen_rBasis, map_sub, map_smul]
            dsimp [c]; rw [neg_smul, sub_eq_add_neg]
          rw [hstep]
          have hm_ih := (ih L'.length hlen').1 L' rfl hred' m hnm
          by_cases hcj : wCancels j L'
          · obtain ⟨pre, suf, hL', hpre⟩ := (wCancels_iff j L').mp hcj
            obtain ⟨_, hsuf, hnjs, _⟩ := isMRed_parts j pre suf (hL' ▸ hred') hpre
            have hsuf_lt : suf.length < n := by
              have := congr_arg List.length hL'; simp at this hlen; omega
            have hs_ih := (ih suf.length hsuf_lt).1 suf rfl hsuf j hnjs
            have hcmp := (ih L'.length hlen').2 L' pre suf m j rfl hred' hL' hpre
              hnm hjm.symm (fun h => hadj (dodAdj_symm h))
            have hneg : titsList L' (rBasis j) = -titsList suf (rBasis j) := by
              rw [hL', titsList_append, (titsList_of_all_adj hpre).1]
              simp only [titsList, LinearMap.comp_apply, titsGen_self, map_neg]
            rw [hneg]
            have hpt : ∀ k, (titsList suf (rBasis j)) k ≤
                (-titsList suf (rBasis j) + c • titsList L' (rBasis m)) k := fun k => by
              simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
              nlinarith [hs_ih.1 k, hcmp k, hc]
            refine ⟨fun k => le_trans (hs_ih.1 k) (hpt k),
              le_trans hs_ih.2 (Finset.sum_le_sum fun k _ => hpt k)⟩
          · have hj_ih := (ih L'.length hlen').1 L' rfl hred' j hcj
            have hpt : ∀ k, (titsList L' (rBasis j)) k ≤
                (titsList L' (rBasis j) + c • titsList L' (rBasis m)) k := fun k => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              nlinarith [hm_ih.1 k, hc]
            refine ⟨fun k => le_trans (hj_ih.1 k) (hpt k),
              le_trans hj_ih.2 (Finset.sum_le_sum fun k _ => hpt k)⟩
    · intro L pre suf m j hlen hred hL hpre hnm hmj hnadj k
      obtain ⟨hred_pre, hred_suf, hnjs, hred_ps⟩ := isMRed_parts j pre suf (hL ▸ hred) hpre
      have hlenL : pre.length + (suf.length + 1) = n := by
        rw [← hlen, hL]; simp
      have hpre_lt : pre.length < n := by omega
      have hsuf_lt : suf.length < n := by omega
      have hps_lt : (pre ++ suf).length < n := by simp; omega
      have hnm_pre : ¬ wCancels m pre :=
        fun hc => hnm (hL ▸ (wCancels_append m pre _).mpr (Or.inl hc))
      set γ := titsList pre (rBasis m)
      have hγ_nn : ∀ r, 0 ≤ γ r := (ih pre.length hpre_lt).1 pre rfl hred_pre m hnm_pre |>.1
      obtain ⟨_, hcomm_pre, hzero_j⟩ := titsList_of_all_adj hpre
      have hγj : γ j = 0 := hzero_j m hmj
      have hγm : γ m = 1 := by
        refine titsList_diag_eq_one fun a ha => ?_
        intro ham; subst ham
        exact hnadj (dodAdj_symm (hpre a ha))
      set C := ∑ r : Fin 12, γ r * (-mink (dodVec r) (dodVec j))
      have hC_ge : 2 ≤ C := by
        have hterm : ∀ r ∈ (Finset.univ : Finset (Fin 12)),
            0 ≤ γ r * (-mink (dodVec r) (dodVec j)) := by
          intro r _
          by_cases hrj : r = j
          · subst hrj; simp [hγj]
          · by_cases hra : dodAdj r j
            · have hz : mink (dodVec r) (dodVec j) = 0 := hra; simp [hz]
            · exact mul_nonneg (hγ_nn r) (by linarith [mink_dodVec_le_neg_two hrj hra])
        have hle : γ m * (-mink (dodVec m) (dodVec j)) ≤ C :=
          Finset.single_le_sum hterm (Finset.mem_univ m)
        rw [hγm, one_mul] at hle
        linarith [mink_dodVec_le_neg_two hmj hnadj]
      have htj : titsGen j γ = γ + C • rBasis j := by
        ext r; simp [titsGen, rBasis, C, sub_eq_add_neg]
      have hdecomp : titsList L (rBasis m) =
          titsList (pre ++ suf) (rBasis m) + C • titsList suf (rBasis j) := by
        rw [hL, titsList_append, titsList, LinearMap.comp_apply, htj, map_add, map_smul,
          titsList_append]
      have hs_nn : 0 ≤ (titsList suf (rBasis j)) k :=
        ((ih suf.length hsuf_lt).1 suf rfl hred_suf j hnjs).1 k
      rw [hdecomp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hcm : wCancels m (pre ++ suf)
      · rcases (wCancels_append m pre suf).mp hcm with hc1 | ⟨hpre_m, hc2⟩
        · exact False.elim (hnm_pre hc1)
        · obtain ⟨q, suf', hsuf_eq, hq⟩ := (wCancels_iff m suf).mp hc2
          have hps_val : titsList (pre ++ suf) (rBasis m) = -titsList suf' (rBasis m) := by
            rw [titsList_append, (titsList_of_all_adj hpre_m).1, hsuf_eq, titsList_append,
              (titsList_of_all_adj hq).1]
            simp only [titsList, LinearMap.comp_apply, titsGen_self, map_neg]
          have hcmp := (ih suf.length hsuf_lt).2 suf q suf' j m rfl hred_suf hsuf_eq hq
            hnjs hmj.symm (fun h => hnadj (dodAdj_symm h)) k
          rw [hps_val, Pi.neg_apply]
          nlinarith
      · have hps_nn : 0 ≤ (titsList (pre ++ suf) (rBasis m)) k :=
          ((ih (pre ++ suf).length hps_lt).1 (pre ++ suf) rfl hred_ps m hcm).1 k
        nlinarith

private lemma mRed_pos_and_growth (L : List (Fin 12)) (hred : IsMRed L) :
    1 + (L.length : ℝ) * phi ≤ (geomRep (L.map wGen).prod baseX) 0 ∧
      (∀ j L', L = j :: L' → 0 < mink (geomRep (L.map wGen).prod baseX) (dodVec j)) := by
  induction L with
  | nil => simp [baseX]
  | cons j L' ih =>
    rcases hred with ⟨hnj, hred'⟩
    have hpos := (mRed_root_pos_main L'.length).1 L' rfl hred' j hnj
    have hkey : mink (geomRep (L'.map wGen).prod baseX) (dodVec j) =
        -cPhi * ∑ k : Fin 12, (titsList L' (rBasis j)) k := by
      let u := (L'.map wGen).prod
      have hu_inv : u⁻¹ = (L'.reverse.map wGen).prod := by
        have hgen : ∀ M : List (Fin 12), ((M.map wGen).prod)⁻¹ = (M.reverse.map wGen).prod := by
          intro M; induction M with
          | nil => simp
          | cons a M ihM =>
            rw [List.map_cons, List.prod_cons, _root_.mul_inv_rev, ihM, wGen_inv,
              List.reverse_cons, List.map_append, List.prod_append]
            simp
        exact hgen L'
      have h1 : mink (geomRep u baseX) (dodVec j) = mink baseX (geomRep u⁻¹ (dodVec j)) := by
        have h := geomRep_mink u⁻¹ (geomRep u baseX) (dodVec j)
        have hc : geomRep u⁻¹ (geomRep u baseX) = baseX := by
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rw [hc] at h; exact h.symm
      have hrj : rootEval (rBasis j) = dodVec j := by
        dsimp [rootEval, rBasis]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [h1, hu_inv, ← hrj, ← rootEval_titsList]
      dsimp [rootEval]
      rw [mink_sum_right]
      have hterm : ∀ k : Fin 12,
          mink baseX ((titsList L' (rBasis j)) k • dodVec k) =
            -cPhi * (titsList L' (rBasis j)) k := fun k => by
        rw [mink_smul_right]; simp [baseX, mink, dodVec_zero_coord]; ring
      simp_rw [hterm, ← Finset.mul_sum]
    have hmpos : 0 < mink (geomRep ((j :: L').map wGen).prod baseX) (dodVec j) := by
      simp only [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply, geomRep_wGen]
      dsimp [minkRefl]
      rw [mink_sub_left, mink_smul_left, mink_dodVec_self, hkey]
      have : 0 < cPhi * ∑ k, (titsList L' (rBasis j)) k :=
        mul_pos cPhi_pos (lt_of_lt_of_le zero_lt_one hpos.2)
      linarith
    refine ⟨?_, fun j' L'' heq => by cases heq; exact hmpos⟩
    simp only [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply, geomRep_wGen,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    dsimp [minkRefl]
    simp only [dodVec_zero_coord, hkey]
    have hih := (ih hred').1
    have hcsq : cPhi * cPhi = phi := by simpa [sq] using cPhi_sq
    nlinarith [hpos.2, phi_pos, hcsq]

private lemma geomRep_not_mem_dodIntP {w : Wabs} (hw : w ≠ 1) :
    geomRep w baseX ∉ dodIntP := by
  obtain ⟨L, hred, rfl⟩ := exists_mRed_word w
  cases L with
  | nil => exact False.elim (hw rfl)
  | cons j L' =>
    have hpos := (mRed_pos_and_growth (j :: L') hred).2 j L' rfl
    intro hmem
    linarith [hmem j]

private lemma geomRep_injective : Function.Injective geomRep := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro w hw
  by_contra hne
  have h1 : geomRep w baseX = baseX := by
    rw [show geomRep w = 1 from hw]; rfl
  exact geomRep_not_mem_dodIntP hne (h1.symm ▸ baseX_mem_dodIntP)

private lemma finite_orbit_sublevel (R : ℝ) :
    ({w : Wabs | (geomRep w baseX) 0 ≤ R}).Finite := by
  let N : ℕ := Nat.floor (max R 0)
  let words : (Σ m : Fin (N + 1), Fin m.1 → Fin 12) → Wabs :=
    fun p => ((List.ofFn p.2).map wGen).prod
  refine (Set.finite_range words).subset ?_
  intro w hw
  have hw' : (geomRep w baseX) 0 ≤ R := hw
  obtain ⟨L, hred, rfl⟩ := exists_mRed_word w
  have hg := (mRed_pos_and_growth L hred).1
  have hlen_le : L.length ≤ N := by
    have h1 : (L.length : ℝ) ≤ max R 0 := by
      have : (L.length : ℝ) ≤ R := by nlinarith [phi_bounds.1]
      exact le_trans this (le_max_left _ _)
    exact Nat.le_floor h1
  refine ⟨⟨⟨L.length, Nat.lt_succ_of_le hlen_le⟩, L.get⟩, ?_⟩
  show ((List.ofFn L.get).map wGen).prod = (L.map wGen).prod
  rw [List.ofFn_get]

/-- The `Wabs`-translates of the compact dodecahedron `dodP` tile `H³`. -/
private lemma exists_wabs_mem_dodP {X : Fin 4 → ℝ} (hX : mink X X = -1) (hX0 : 0 < X 0) :
    ∃ w : Wabs, geomRep w⁻¹ X ∈ dodP := by
  have hdiff_pos : 0 < X 0 - Real.sqrt (X 0 ^ 2 - 1) :=
    sub_pos.mpr (sqrt_sq_sub_one_lt hX hX0)
  let R : ℝ := X 0 / (X 0 - Real.sqrt (X 0 ^ 2 - 1))
  let S : Set Wabs := {w : Wabs | -mink X (geomRep w baseX) ≤ X 0}
  have hS_fin : S.Finite := by
    refine (finite_orbit_sublevel R).subset fun w hw => ?_
    have hw' : -mink X (geomRep w baseX) ≤ X 0 := hw
    show (geomRep w baseX) 0 ≤ R
    have hYw : mink (geomRep w baseX) (geomRep w baseX) = -1 := by
      rw [geomRep_mink]; exact baseX_mem_dodP.1
    have hY0 : 0 < (geomRep w baseX) 0 :=
      geomRep_pos_zero w baseX_mem_dodP.1 baseX_mem_dodP.2.1
    have hlb := mink_neg_of_hyperboloid hX hYw hY0
    rw [le_div_iff₀ hdiff_pos]
    nlinarith
  have h1S : (1 : Wabs) ∈ S := by
    show -mink X (geomRep 1 baseX) ≤ X 0
    simp [baseX, mink]
  obtain ⟨w₀, hw₀S, hw₀_min⟩ :=
    Finset.exists_min_image hS_fin.toFinset (fun w => -mink X (geomRep w baseX))
      ⟨1, hS_fin.mem_toFinset.mpr h1S⟩
  rw [hS_fin.mem_toFinset] at hw₀S
  refine ⟨w₀, ?_⟩
  let Z := geomRep w₀⁻¹ X
  have hZ : mink Z Z = -1 := by rw [geomRep_mink]; exact hX
  have hZ0 : 0 < Z 0 := geomRep_pos_zero w₀⁻¹ hX hX0
  refine ⟨hZ, hZ0, fun i => ?_⟩
  by_contra hgt; push Not at hgt
  have hid : -mink X (geomRep (w₀ * wGen i) baseX) =
      -mink X (geomRep w₀ baseX) - cPhi * mink Z (dodVec i) := by
    have h1 : mink X (geomRep (w₀ * wGen i) baseX) = mink Z (minkRefl i baseX) := by
      have h := geomRep_mink w₀⁻¹ X (geomRep (w₀ * wGen i) baseX)
      have hcancel : geomRep w₀⁻¹ (geomRep (w₀ * wGen i) baseX) = minkRefl i baseX := by
        rw [← LinearEquiv.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul, geomRep_wGen]
      rw [hcancel] at h
      exact h.symm
    have h2 : mink X (geomRep w₀ baseX) = mink Z baseX := by
      have h := geomRep_mink w₀⁻¹ X (geomRep w₀ baseX)
      have hcancel : geomRep w₀⁻¹ (geomRep w₀ baseX) = baseX := by
        rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hcancel] at h
      exact h.symm
    have hmb : mink baseX (dodVec i) = -cPhi := by simp [baseX, mink, dodVec_zero_coord]
    rw [h1, h2]
    dsimp [minkRefl]
    rw [hmb, mink_sub_right, mink_smul_right]
    ring
  have hstrict : -mink X (geomRep (w₀ * wGen i) baseX) < -mink X (geomRep w₀ baseX) := by
    linarith [mul_pos cPhi_pos hgt]
  have hmem : w₀ * wGen i ∈ S := le_trans hstrict.le hw₀S
  exact not_lt.mpr (hw₀_min _ (hS_fin.mem_toFinset.mpr hmem)) hstrict

/-! ### Part 3C: Surjection of the index-4 subgroup onto `ℤ` via `D_∞` -/

/-- Orientation parity homomorphism `Wabs →* Equiv.Perm Bool`. -/
def sgnHom : Wabs →* Equiv.Perm Bool :=
  wLift (fun _ => Equiv.swap true false)
    (fun _ => by ext b; cases b <;> rfl)
    (fun _ _ _ => rfl)

private def reflZero : Equiv.Perm ℤ where
  toFun m := -m
  invFun m := -m
  left_inv m := neg_neg m
  right_inv m := neg_neg m

private def reflOne : Equiv.Perm ℤ where
  toFun m := 1 - m
  invFun m := 1 - m
  left_inv m := by ring
  right_inv m := by ring

private def dihGen (i : Fin 12) : Equiv.Perm ℤ :=
  if i = 0 then reflZero else if i = 1 then reflOne else Equiv.refl ℤ

/-- Infinite dihedral quotient `Wabs →* Equiv.Perm ℤ` generated by the two non-adjacent
faces `0` and `1`. -/
def dihHom : Wabs →* Equiv.Perm ℤ :=
  wLift dihGen
    (fun i => by
      dsimp [dihGen]
      split_ifs <;> (ext m; simp [reflZero, reflOne]))
    (fun i j hadj => by
      have hid : Equiv.refl ℤ = (1 : Equiv.Perm ℤ) := rfl
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j ≠ 0 := (dodAdj_ne hadj).symm
        have hj1 : j ≠ 1 := fun h => not_dodAdj_01 (h ▸ hadj)
        simp [dihGen, hj0, hj1, hid]
      · by_cases hi1 : i = 1
        · subst hi1
          have hj1 : j ≠ 1 := (dodAdj_ne hadj).symm
          have hj0 : j ≠ 0 := fun h => not_dodAdj_01 (dodAdj_symm (h ▸ hadj))
          simp [dihGen, hj0, hj1, hid]
        · simp [dihGen, hi0, hi1, hid])

/-- Every element in the image of `dihHom` is an affine isometry `m ↦ ±m + k` of `ℤ`. -/
private lemma dihHom_affine (w : Wabs) :
    (∀ m : ℤ, dihHom w m = m + dihHom w 0) ∨ (∀ m : ℤ, dihHom w m = dihHom w 0 - m) := by
  obtain ⟨L, rfl⟩ := exists_word w
  induction L with
  | nil => left; intro m; simp
  | cons i L ih =>
    have hstep : ∀ g : Equiv.Perm ℤ,
        ((∀ m, g m = m + g 0) ∨ (∀ m, g m = g 0 - m)) →
        (∀ m, (dihGen i * g) m = m + (dihGen i * g) 0) ∨
          (∀ m, (dihGen i * g) m = (dihGen i * g) 0 - m) := by
      intro g hg
      dsimp [dihGen]
      split_ifs with h0 h1
      · rcases hg with h | h
        · right; intro m; simp [reflZero, h m]; ring
        · left; intro m; simp [reflZero, h m]; ring
      · rcases hg with h | h
        · right; intro m; simp [reflOne, h m]; ring
        · left; intro m; simp [reflOne, h m]; ring
      · exact hg
    simpa [dihHom, wLift_wGen] using hstep (dihHom (L.map wGen).prod) ih

/-- Slope homomorphism `Wabs →* Equiv.Perm Bool` tracking whether `dihHom w` is a translation
(`true ↦ true`) or a reflection (`true ↦ false`). -/
def dihSlope : Wabs →* Equiv.Perm Bool :=
  wLift (fun i => if i = 0 ∨ i = 1 then Equiv.swap true false else Equiv.refl Bool)
    (fun i => by split_ifs <;> (ext b; cases b <;> rfl))
    (fun _ _ _ => by split_ifs <;> (ext b; cases b <;> rfl))

private lemma dihSlope_true_iff (w : Wabs) :
    dihSlope w true = true ↔ ∀ m : ℤ, dihHom w m = m + dihHom w 0 := by
  obtain ⟨L, rfl⟩ := exists_word w
  induction L with
  | nil => simp
  | cons i L ih =>
    have hds : ∀ i : Fin 12, dihSlope (wGen i) =
        if i = 0 ∨ i = 1 then Equiv.swap true false else Equiv.refl Bool := fun i =>
      wLift_wGen _ _ _ i
    have hdh : ∀ i : Fin 12, dihHom (wGen i) = dihGen i := fun i => wLift_wGen _ _ _ i
    simp only [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, hds, hdh]
    set u := (L.map wGen).prod
    rcases dihHom_affine u with htr | href
    · have hst : dihSlope u true = true := ih.mpr htr
      rw [hst]
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨fun h => by simp at h, fun hall => ?_⟩
        have h1 := hall 1; simp only [dihGen, ↓reduceIte, reflZero, Equiv.coe_fn_mk, htr 1] at h1
        omega
      · by_cases hi1 : i = 1
        · subst hi1
          refine ⟨fun h => by simp at h, fun hall => ?_⟩
          have h1 := hall 1
          simp only [dihGen, hi0, ↓reduceIte, reflOne, Equiv.coe_fn_mk, htr 1] at h1; omega
        · simp only [hi0, hi1, or_self, ↓reduceIte, Equiv.refl_apply, true_iff, dihGen]
          exact htr
    · have hsf : dihSlope u true = false := by
        cases hs : dihSlope u true
        · rfl
        · have htr := ih.mp hs
          have h1 : 1 + dihHom u 0 = dihHom u 0 - 1 := by rw [← htr 1, href 1]
          omega
      rw [hsf]
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨fun _ m => ?_, fun _ => by simp⟩
        simp only [dihGen, ↓reduceIte, reflZero, Equiv.coe_fn_mk, href m]; ring
      · by_cases hi1 : i = 1
        · subst hi1
          refine ⟨fun _ m => ?_, fun _ => by simp⟩
          simp only [dihGen, hi0, ↓reduceIte, reflOne, Equiv.coe_fn_mk, href m]; ring
        · refine ⟨fun h => by simp [hi0, hi1] at h, fun hall => ?_⟩
          have h1 := hall 1
          simp only [dihGen, hi0, hi1, ↓reduceIte, Equiv.refl_apply, href 1] at h1; omega

/-- Index-2 translation subgroup of `Wabs` (and index-4 orientation-preserving subgroup). -/
def wTransSub : Subgroup Wabs where
  carrier := {w | dihSlope w true = true}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (dihSlope (a * b)) true = true
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change (dihSlope a⁻¹) true = true
    rw [map_inv]
    simpa [Equiv.Perm.inv_def] using (congr_arg (dihSlope a).symm ha).symm

def wTransHom : wTransSub →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (dihHom w.1 0)
  map_one' := rfl
  map_mul' a b := by
    have ha := (dihSlope_true_iff a.1).mp a.2
    change Multiplicative.ofAdd (dihHom (a.1 * b.1) 0) = _
    rw [map_mul, Equiv.Perm.mul_apply, ha (dihHom b.1 0), ← ofAdd_add, add_comm]

private lemma wTrans_gen_mem : wGen 1 * wGen 0 ∈ wTransSub := by
  change (dihSlope (wGen 1 * wGen 0)) true = true
  rw [map_mul, Equiv.Perm.mul_apply, dihSlope, wLift_wGen, wLift_wGen]
  simp

private lemma wTrans_gen_val :
    Multiplicative.toAdd (wTransHom ⟨wGen 1 * wGen 0, wTrans_gen_mem⟩) = 1 := by
  change (dihHom (wGen 1 * wGen 0)) 0 = 1
  rw [map_mul, Equiv.Perm.mul_apply, dihHom, wLift_wGen, wLift_wGen]
  simp [dihGen, reflZero, reflOne]

/-! ### Part 3D: Hermitian Pin double-cover lift to `SL(2, ℂ)` -/

/-- Identification of Minkowski `ℝ^{1,3}` with `2 × 2` complex Hermitian matrices. -/
noncomputable def herm (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x 0 : ℂ) + (x 3 : ℂ), (x 1 : ℂ) + (x 2 : ℂ) * I;
     (x 1 : ℂ) - (x 2 : ℂ) * I, (x 0 : ℂ) - (x 3 : ℂ)]

/-- Left-inverse projection from `2 × 2` complex matrices to `ℝ⁴`. -/
noncomputable def unherm (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(M 0 0 + M 1 1).re / 2,
    (M 0 1 + M 1 0).re / 2,
    (M 0 1 - M 1 0).im / 2,
    (M 0 0 - M 1 1).re / 2]

private lemma unherm_herm (x : Fin 4 → ℝ) : unherm (herm x) = x := by
  ext k; fin_cases k <;> simp [unherm, herm]

private lemma herm_unherm {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.conjTranspose = M) :
    herm (unherm M) = M := by
  have h00 : (M 0 0).im = 0 := by
    have := congr_arg Complex.im (congr_fun (congr_fun hM 0) 0)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h11 : (M 1 1).im = 0 := by
    have := congr_arg Complex.im (congr_fun (congr_fun hM 1) 1)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h10_re : (M 1 0).re = (M 0 1).re := by
    have := congr_arg Complex.re (congr_fun (congr_fun hM 0) 1)
    simpa [Matrix.conjTranspose_apply] using this
  have h10_im : (M 1 0).im = -(M 0 1).im := by
    have := congr_arg Complex.im (congr_fun (congr_fun hM 0) 1)
    simp [Matrix.conjTranspose_apply] at this; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [herm, unherm, h00, h11, h10_re, h10_im] <;> ring

private lemma conjTranspose_herm (x : Fin 4 → ℝ) : (herm x).conjTranspose = herm x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [herm, Matrix.conjTranspose_apply]

/-- Extended group `SL(2, ℂ) ⋊ ℤ/2` capturing both orientation-preserving and
orientation-reversing isometries of `H³`. -/
structure SL2Ext : Type where
  mat : SL2C
  rev : Bool

private noncomputable def sl2Conj (A : SL2C) : SL2C :=
  ⟨A.1.map (starRingEnd ℂ), by
    rw [Matrix.det_fin_two]
    have h := congr_arg (starRingEnd ℂ) A.2
    rw [Matrix.det_fin_two] at h
    simpa using h⟩

private lemma sl2Conj_one : sl2Conj 1 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Conj]

private lemma sl2Conj_mul (A B : SL2C) : sl2Conj (A * B) = sl2Conj A * sl2Conj B := by
  apply Subtype.ext; ext i j
  change (starRingEnd ℂ) ((A.1 * B.1) i j) = ((sl2Conj A).1 * (sl2Conj B).1) i j
  simp [sl2Conj, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2Conj_invol (A : SL2C) : sl2Conj (sl2Conj A) = A := by
  apply Subtype.ext; ext i j; simp [sl2Conj]

private noncomputable def sl2ExtMul (g h : SL2Ext) : SL2Ext :=
  ⟨g.mat * (if g.rev then sl2Conj h.mat else h.mat), xor g.rev h.rev⟩

private noncomputable def sl2ExtInv (g : SL2Ext) : SL2Ext :=
  ⟨if g.rev then sl2Conj g.mat⁻¹ else g.mat⁻¹, g.rev⟩

noncomputable instance : Group SL2Ext where
  one := ⟨1, false⟩
  mul := sl2ExtMul
  inv := sl2ExtInv
  one_mul g := by rcases g with ⟨A, b⟩; show sl2ExtMul ⟨1, false⟩ ⟨A, b⟩ = ⟨A, b⟩; simp [sl2ExtMul]
  mul_one g := by
    rcases g with ⟨A, false | true⟩ <;>
      (show sl2ExtMul _ ⟨1, false⟩ = _; simp [sl2ExtMul, sl2Conj_one])
  mul_assoc a b c := by
    rcases a with ⟨A, false | true⟩ <;> rcases b with ⟨B, false | true⟩ <;>
      rcases c with ⟨C, false | true⟩ <;>
      (show sl2ExtMul (sl2ExtMul _ _) _ = sl2ExtMul _ (sl2ExtMul _ _);
       simp [sl2ExtMul, sl2Conj_mul, sl2Conj_invol, mul_assoc])
  inv_mul_cancel g := by
    rcases g with ⟨A, false | true⟩
    · show SL2Ext.mk (A⁻¹ * A) false = ⟨1, false⟩; simp
    · show SL2Ext.mk (sl2Conj A⁻¹ * sl2Conj A) false = ⟨1, false⟩
      rw [← sl2Conj_mul, inv_mul_cancel, sl2Conj_one]

private noncomputable def extMatAct (g : SL2Ext) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  g.mat.1 * (if g.rev then M.map (starRingEnd ℂ) else M) * g.mat.1.conjTranspose

private lemma extMatAct_herm_selfAdj (g : SL2Ext) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.conjTranspose = M) : (extMatAct g M).conjTranspose = extMatAct g M := by
  have hMc : (M.map (starRingEnd ℂ)).conjTranspose = M.map (starRingEnd ℂ) := by
    ext i j
    have hji : star (M i j) = M j i := congr_fun (congr_fun hM j) i
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def] at hji ⊢
    rw [starRingEnd_self_apply, ← hji]
  rcases g with ⟨A, false | true⟩ <;>
    simp [extMatAct, Matrix.conjTranspose_mul, Matrix.mul_assoc, hM, hMc]

private lemma extMatAct_mul (g h : SL2Ext) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    extMatAct (g * h) M = extMatAct g (extMatAct h M) := by
  have hmap_mul : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ,
      (P * Q).map (starRingEnd ℂ) = P.map (starRingEnd ℂ) * Q.map (starRingEnd ℂ) := by
    intro P Q; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmap_ct : ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      P.conjTranspose.map (starRingEnd ℂ) = (P.map (starRingEnd ℂ)).conjTranspose := by
    intro P; ext i j; simp [Matrix.conjTranspose_apply]
  have hmap_inv : ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      (P.map (starRingEnd ℂ)).map (starRingEnd ℂ) = P := by
    intro P; ext i j; simp
  change extMatAct (sl2ExtMul g h) M = extMatAct g (extMatAct h M)
  rcases g with ⟨A, false | true⟩ <;> rcases h with ⟨B, false | true⟩
  · simp [sl2ExtMul, extMatAct, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp [sl2ExtMul, extMatAct, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · change (A.1 * (sl2Conj B).1) * M.map (starRingEnd ℂ) * (A.1 * (sl2Conj B).1).conjTranspose = _
    simp [extMatAct, sl2Conj, hmap_mul, hmap_ct, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · change (A.1 * (sl2Conj B).1) * M * (A.1 * (sl2Conj B).1).conjTranspose = _
    simp [extMatAct, sl2Conj, hmap_mul, hmap_ct, hmap_inv, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]

private noncomputable def extLin (g : SL2Ext) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := unherm (extMatAct g (herm x))
  map_add' x y := by
    have hh : herm (x + y) = herm x + herm y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [herm] <;> ring
    have he : extMatAct g (herm x + herm y) = extMatAct g (herm x) + extMatAct g (herm y) := by
      rcases g with ⟨A, false | true⟩
      · simp [extMatAct, Matrix.mul_add, Matrix.add_mul]
      · have hm : (herm x + herm y).map (starRingEnd ℂ) =
            (herm x).map (starRingEnd ℂ) + (herm y).map (starRingEnd ℂ) := by
          ext i j; simp
        simp [extMatAct, hm, Matrix.mul_add, Matrix.add_mul]
    rw [hh, he]
    ext k; fin_cases k <;> simp [unherm] <;> ring
  map_smul' c x := by
    have hh : herm (c • x) = (c : ℂ) • herm x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [herm] <;> ring
    have he : extMatAct g ((c : ℂ) • herm x) = (c : ℂ) • extMatAct g (herm x) := by
      rcases g with ⟨A, false | true⟩
      · show A.1 * ((c : ℂ) • herm x) * A.1.conjTranspose =
          (c : ℂ) • (A.1 * herm x * A.1.conjTranspose)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      · have hm : ((c : ℂ) • herm x).map (starRingEnd ℂ) =
            (c : ℂ) • (herm x).map (starRingEnd ℂ) := by ext i j; simp
        show A.1 * ((c : ℂ) • herm x).map (starRingEnd ℂ) * A.1.conjTranspose =
          (c : ℂ) • (A.1 * (herm x).map (starRingEnd ℂ) * A.1.conjTranspose)
        rw [hm, Matrix.mul_smul, Matrix.smul_mul]
    rw [hh, he]
    ext k; fin_cases k <;> simp [unherm] <;> ring

private lemma herm_extLin (g : SL2Ext) (x : Fin 4 → ℝ) :
    herm (extLin g x) = extMatAct g (herm x) :=
  herm_unherm (extMatAct_herm_selfAdj g (herm x) (conjTranspose_herm x))

/-- Homomorphism `SL2Ext →* GL₄(ℝ)` implementing the Pin double cover of `O⁺(1, 3)`. -/
noncomputable def extAct : SL2Ext →* ((Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) where
  toFun g :=
    { extLin g with
      invFun := extLin g⁻¹
      left_inv := fun x => by
        dsimp [extLin]
        rw [herm_unherm (extMatAct_herm_selfAdj g _ (conjTranspose_herm x)),
          ← extMatAct_mul, inv_mul_cancel]
        change unherm (1 * herm x * (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) = x
        simp [unherm_herm]
      right_inv := fun x => by
        dsimp [extLin]
        rw [herm_unherm (extMatAct_herm_selfAdj g⁻¹ _ (conjTranspose_herm x)),
          ← extMatAct_mul, mul_inv_cancel]
        change unherm (1 * herm x * (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) = x
        simp [unherm_herm] }
  map_one' := LinearEquiv.ext fun x => by
    change unherm (1 * herm x * (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) = x
    simp [unherm_herm]
  map_mul' g h := LinearEquiv.ext fun x => by
    change unherm (extMatAct (g * h) (herm x)) = unherm (extMatAct g (herm (extLin h x)))
    rw [herm_extLin, extMatAct_mul]

/-- Kernel of `extAct` on the `SL(2, ℂ)` factor is `{±1}`. -/
private def sl2NegOne : SL2C :=
  ⟨-1, by simp [Matrix.det_fin_two]⟩

private lemma extAct_trivial_iff (A : SL2C) :
    extAct ⟨A, false⟩ = 1 ↔ A = 1 ∨ A = sl2NegOne := by
  constructor
  · intro h
    have hM : ∀ x : Fin 4 → ℝ, A.1 * herm x * A.1.conjTranspose = herm x := fun x => by
      have hx : extLin ⟨A, false⟩ x = x := LinearEquiv.congr_fun h x
      have hh := herm_extLin ⟨A, false⟩ x
      rw [hx] at hh; exact hh.symm
    set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
    have h1 := hM ![1, 0, 0, 1]
    have h1_mat : herm ![1, 0, 0, 1] = !![(2 : ℂ), 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [herm]
      norm_num
    rw [h1_mat] at h1
    have hc0 : c = 0 := by
      have hre := congr_arg Complex.re (congr_fun (congr_fun h1 1) 1)
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at hre
      have hci : c.re = 0 ∧ c.im = 0 := by
        constructor <;> nlinarith [sq_nonneg c.re, sq_nonneg c.im]
      exact Complex.ext hci.1 hci.2
    have ha_norm : a * (starRingEnd ℂ) a = 1 := by
      have h00 := congr_fun (congr_fun h1 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, mul_zero, add_zero, zero_mul, Complex.star_def] at h00
      change a * 2 * (starRingEnd ℂ) a = 2 at h00
      linear_combination h00 / 2
    have h2 := hM ![1, 0, 0, -1]
    have h2_mat : herm ![1, 0, 0, -1] = !![(0 : ℂ), 0; 0, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [herm]
      norm_num
    rw [h2_mat] at h2
    have hb0 : b = 0 := by
      have hre := congr_arg Complex.re (congr_fun (congr_fun h2 0) 0)
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at hre
      have hbi : b.re = 0 ∧ b.im = 0 := by
        constructor <;> nlinarith [sq_nonneg b.re, sq_nonneg b.im]
      exact Complex.ext hbi.1 hbi.2
    have hdet : a * d = 1 := by
      have hd := A.2; rw [Matrix.det_fin_two] at hd
      change a * d - b * c = 1 at hd
      rw [hb0, hc0, mul_zero, sub_zero] at hd; exact hd
    have hda : (starRingEnd ℂ) a = d := by
      have : a ≠ 0 := left_ne_zero_of_mul_eq_one hdet
      exact mul_left_cancel₀ this (ha_norm.trans hdet.symm)
    have h3 := hM ![0, 1, 0, 0]
    have h3_mat : herm ![0, 1, 0, 0] = !![(0 : ℂ), 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [herm]
    rw [h3_mat] at h3
    have hasq : a * a = 1 := by
      have h01 := congr_fun (congr_fun h3 0) 1
      have hcd : (starRingEnd ℂ) d = a := by rw [← hda, starRingEnd_self_apply]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, Complex.star_def] at h01
      change (a * 0 + b * 1) * (starRingEnd ℂ) c + (a * 1 + b * 0) * (starRingEnd ℂ) d = 1 at h01
      rw [hb0, hc0, hcd] at h01
      linear_combination h01
    have ha_pm : a = 1 ∨ a = -1 := mul_self_eq_one_iff.mp hasq
    rcases ha_pm with ha1 | ham1
    · left
      have hd1 : d = 1 := by rw [ha1, one_mul] at hdet; exact hdet
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
      · exact ha1
      · exact hb0
      · exact hc0
      · exact hd1
    · right
      have hdm1 : d = -1 := by rw [ham1] at hdet; linear_combination -hdet
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
      · exact ham1
      · simpa [sl2NegOne] using hb0
      · simpa [sl2NegOne] using hc0
      · exact hdm1
  · rintro (rfl | rfl)
    · exact map_one extAct
    · apply LinearEquiv.ext; intro x
      change unherm ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * herm x *
        (-1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) = x
      simp [unherm_herm]

/-- Explicit lift of the `i`-th dodecahedron face reflection to `SL2Ext`. -/
private noncomputable def sympJ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private noncomputable def pinMat (i : Fin 12) : SL2C :=
  ⟨(I / (Real.sqrt 2 : ℂ)) • (herm (dodVec i) * sympJ), by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hdetV : (herm (dodVec i)).det = -2 := by
      have hm := mink_dodVec_self i
      rw [Matrix.det_fin_two]
      dsimp [herm, mink] at hm ⊢
      have hre : -(dodVec i 0 : ℂ) * dodVec i 0 + dodVec i 1 * dodVec i 1 +
          dodVec i 2 * dodVec i 2 + dodVec i 3 * dodVec i 3 = 2 := by exact_mod_cast hm
      have hI : I ^ 2 = -1 := I_sq
      linear_combination -hre + (dodVec i 2 : ℂ) ^ 2 * hI
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hdetV,
      show sympJ.det = 1 by simp [sympJ, Matrix.det_fin_two]]
    rw [div_pow, I_sq, h2]
    norm_num⟩

noncomputable def pinGen (i : Fin 12) : SL2Ext := ⟨pinMat i, true⟩

private lemma extAct_pinGen (i : Fin 12) : extAct (pinGen i) = minkReflEquiv i := by
  apply LinearEquiv.ext; intro x
  suffices h : extMatAct (pinGen i) (herm x) = herm (minkRefl i x) by
    change unherm (extMatAct (pinGen i) (herm x)) = minkRefl i x
    rw [h, unherm_herm]
  dsimp [extMatAct, pinGen, pinMat]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    conjTranspose_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsc : star (I / (Real.sqrt 2 : ℂ)) * (I / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    simp only [star_div₀, Complex.star_def, conj_I, conj_ofReal, div_mul_div_comm,
      neg_mul, I_mul_I, neg_neg, h2]
  rw [hsc]
  set v := dodVec i
  have hconj_x : (herm x).map (starRingEnd ℂ) =
      !![(x 0 : ℂ) + x 3, (x 1 : ℂ) - x 2 * I;
         (x 1 : ℂ) + x 2 * I, (x 0 : ℂ) - x 3] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [herm, sub_eq_add_neg]
  have hctJ : sympJ.conjTranspose = !![0, -1; 1, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [sympJ, Matrix.conjTranspose_apply]
  have hprod : herm v * sympJ *
      !![(x 0 : ℂ) + x 3, (x 1 : ℂ) - x 2 * I;
         (x 1 : ℂ) + x 2 * I, (x 0 : ℂ) - x 3] *
      (!![(0 : ℂ), -1; 1, 0] * herm v) =
      !![(-(v 0 + v 3) * (x 1 + x 2 * I) + (v 1 + v 2 * I) * (x 0 + x 3)) * (v 1 - v 2 * I) +
           (-(v 0 + v 3) * (x 0 - x 3) + (v 1 + v 2 * I) * (x 1 - x 2 * I)) * (-(v 0 + v 3)),
         (-(v 0 + v 3) * (x 1 + x 2 * I) + (v 1 + v 2 * I) * (x 0 + x 3)) * (v 0 - v 3) +
           (-(v 0 + v 3) * (x 0 - x 3) + (v 1 + v 2 * I) * (x 1 - x 2 * I)) * (-(v 1 + v 2 * I));
         (-(v 1 - v 2 * I) * (x 1 + x 2 * I) + (v 0 - v 3) * (x 0 + x 3)) * (v 1 - v 2 * I) +
           (-(v 1 - v 2 * I) * (x 0 - x 3) + (v 0 - v 3) * (x 1 - x 2 * I)) * (-(v 0 + v 3)),
         (-(v 1 - v 2 * I) * (x 1 + x 2 * I) + (v 0 - v 3) * (x 0 + x 3)) * (v 0 - v 3) +
           (-(v 1 - v 2 * I) * (x 0 - x 3) +
             (v 0 - v 3) * (x 1 - x 2 * I)) * (-(v 1 + v 2 * I))] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [herm, sympJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hconj_x, hctJ, hprod]
  have hrefl : ∀ k : Fin 4,
      (minkRefl i x) k = x k - (-x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + x 3 * v 3) * v k :=
    fun _ => rfl
  have hvr : -v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 = 2 := mink_dodVec_self i
  ext a b; fin_cases a <;> fin_cases b
  · show (1 / 2 : ℂ) *
      ((-(v 0 + v 3) * (x 1 + x 2 * I) + (v 1 + v 2 * I) * (x 0 + x 3)) * (v 1 - v 2 * I) +
       (-(v 0 + v 3) * (x 0 - x 3) + (v 1 + v 2 * I) * (x 1 - x 2 * I)) * (-(v 0 + v 3))) =
      ((minkRefl i x 0 : ℂ) + minkRefl i x 3)
    rw [hrefl 0, hrefl 3]
    apply Complex.ext <;> simp
    · linear_combination (x 0 + x 3) * (hvr / 2)
    · ring
  · show (1 / 2 : ℂ) *
      ((-(v 0 + v 3) * (x 1 + x 2 * I) + (v 1 + v 2 * I) * (x 0 + x 3)) * (v 0 - v 3) +
       (-(v 0 + v 3) * (x 0 - x 3) + (v 1 + v 2 * I) * (x 1 - x 2 * I)) * (-(v 1 + v 2 * I))) =
      ((minkRefl i x 1 : ℂ) + minkRefl i x 2 * I)
    rw [hrefl 1, hrefl 2]
    apply Complex.ext <;> simp
    · linear_combination x 1 * (hvr / 2)
    · linear_combination x 2 * (hvr / 2)
  · show (1 / 2 : ℂ) *
      ((-(v 1 - v 2 * I) * (x 1 + x 2 * I) + (v 0 - v 3) * (x 0 + x 3)) * (v 1 - v 2 * I) +
       (-(v 1 - v 2 * I) * (x 0 - x 3) + (v 0 - v 3) * (x 1 - x 2 * I)) * (-(v 0 + v 3))) =
      ((minkRefl i x 1 : ℂ) - minkRefl i x 2 * I)
    rw [hrefl 1, hrefl 2]
    apply Complex.ext <;> simp
    · linear_combination x 1 * (hvr / 2)
    · linear_combination -x 2 * (hvr / 2)
  · show (1 / 2 : ℂ) *
      ((-(v 1 - v 2 * I) * (x 1 + x 2 * I) + (v 0 - v 3) * (x 0 + x 3)) * (v 0 - v 3) +
       (-(v 1 - v 2 * I) * (x 0 - x 3) + (v 0 - v 3) * (x 1 - x 2 * I)) * (-(v 1 + v 2 * I))) =
      ((minkRefl i x 0 : ℂ) - minkRefl i x 3)
    rw [hrefl 0, hrefl 3]
    apply Complex.ext <;> simp
    · linear_combination (x 0 - x 3) * (hvr / 2)
    · ring

/-- Finitely generated Pin lift `wPinSub ≤ SL2Ext` of the full Coxeter group `Wabs`. -/
noncomputable def wPinGens : Set SL2Ext :=
  (Set.range pinGen) ∪ {⟨sl2NegOne, false⟩}

noncomputable def wPinSub : Subgroup SL2Ext := Subgroup.closure wPinGens

private lemma sgnHom_cases (u : Wabs) :
    sgnHom u = Equiv.refl Bool ∨ sgnHom u = Equiv.swap true false := by
  obtain ⟨L, rfl⟩ := exists_word u
  induction L with
  | nil => exact Or.inl rfl
  | cons i L ih =>
    have hs : sgnHom (wGen i) = Equiv.swap true false := wLift_wGen _ _ _ i
    simp only [List.map_cons, List.prod_cons, map_mul, hs]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr rfl
    · left; ext x; cases x <;> rfl

private lemma wPinSub_maps_to_geom {g : SL2Ext} (hg : g ∈ wPinSub) :
    ∃ w : Wabs, extAct g = geomRep w ∧ g.rev = !(sgnHom w true) := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ (⟨i, rfl⟩ | rfl)
    · refine ⟨wGen i, ?_, ?_⟩
      · rw [extAct_pinGen]; rfl
      · have hs : sgnHom (wGen i) = Equiv.swap true false := wLift_wGen _ _ _ i
        simp [pinGen, hs]
    · exact ⟨1, by rw [(extAct_trivial_iff sl2NegOne).mpr (Or.inr rfl), map_one], rfl⟩
  · exact ⟨1, by simp, rfl⟩
  · rintro a b _ _ ⟨wa, hwa, hra⟩ ⟨wb, hwb, hrb⟩
    refine ⟨wa * wb, by rw [map_mul, map_mul, hwa, hwb], ?_⟩
    change xor a.rev b.rev = !((sgnHom (wa * wb)) true)
    rw [map_mul, Equiv.Perm.mul_apply, hra, hrb]
    rcases sgnHom_cases wa with ha | ha <;> rcases sgnHom_cases wb with hb | hb <;> simp [ha, hb]
  · rintro a _ ⟨wa, hwa, hra⟩
    refine ⟨wa⁻¹, by rw [map_inv, map_inv, hwa], ?_⟩
    change a.rev = !((sgnHom wa⁻¹) true)
    rw [map_inv, hra]
    rcases sgnHom_cases wa with h | h <;> simp [h]

private lemma wPinSub_surj (w : Wabs) : ∃ g ∈ wPinSub, extAct g = geomRep w := by
  obtain ⟨L, rfl⟩ := exists_word w
  refine ⟨(L.map pinGen).prod, Subgroup.list_prod_mem _ fun g hg => ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  · induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, extAct_pinGen, ih]
      rfl

/-- Natural homomorphism `projW : wPinSub →* Wabs` with kernel `{±1}`. -/
noncomputable def projW : wPinSub →* Wabs where
  toFun g := Classical.choose (wPinSub_maps_to_geom g.2)
  map_one' := geomRep_injective (by
    have h := (Classical.choose_spec (wPinSub_maps_to_geom (one_mem wPinSub))).1
    simpa using h.symm)
  map_mul' a b := geomRep_injective (by
    have ha := (Classical.choose_spec (wPinSub_maps_to_geom a.2)).1
    have hb := (Classical.choose_spec (wPinSub_maps_to_geom b.2)).1
    have hab := (Classical.choose_spec (wPinSub_maps_to_geom (mul_mem a.2 b.2))).1
    rw [map_mul, ← ha, ← hb, ← hab, map_mul])

private lemma geomRep_projW (g : wPinSub) : geomRep (projW g) = extAct g.1 :=
  (Classical.choose_spec (wPinSub_maps_to_geom g.2)).1.symm

private lemma rev_projW (g : wPinSub) : g.1.rev = !(sgnHom (projW g) true) :=
  (Classical.choose_spec (wPinSub_maps_to_geom g.2)).2

/-- Embedding homomorphism `sl2ToExt : SL2C →* SL2Ext` sending `A ↦ ⟨A, false⟩`. -/
noncomputable def sl2ToExt : SL2C →* SL2Ext where
  toFun A := ⟨A, false⟩
  map_one' := rfl
  map_mul' A B := by
    show SL2Ext.mk (A * B) false = sl2ExtMul ⟨A, false⟩ ⟨B, false⟩; simp [sl2ExtMul]

/-- Index-4 subgroup `gammaPin ≤ wPinSub` lying inside `SL(2, ℂ) × {false}` and mapping
into `wTransSub`. -/
noncomputable def gammaPin : Subgroup wPinSub where
  carrier := {g | g.1.rev = false ∧ projW g ∈ wTransSub}
  one_mem' := ⟨rfl, by show projW 1 ∈ wTransSub; rw [map_one]; exact one_mem wTransSub⟩
  mul_mem' {a b} ha hb :=
    ⟨by change xor a.1.rev b.1.rev = false; rw [ha.1, hb.1]; rfl,
     by change projW (a * b) ∈ wTransSub; rw [map_mul]; exact mul_mem ha.2 hb.2⟩
  inv_mem' {a} ha :=
    ⟨ha.1, by change projW a⁻¹ ∈ wTransSub; rw [map_inv]; exact inv_mem ha.2⟩

/-- Our cocompact lattice `gammaLattice ≤ SL(2, ℂ)` (pulled back from `gammaPin`). -/
noncomputable def gammaLattice : Subgroup SL2C :=
  (gammaPin.map wPinSub.subtype).comap sl2ToExt

private lemma mem_gammaLattice_iff (A : SL2C) :
    A ∈ gammaLattice ↔
      ∃ h : (⟨A, false⟩ : SL2Ext) ∈ wPinSub, (⟨⟨A, false⟩, h⟩ : wPinSub) ∈ gammaPin := by
  simp only [gammaLattice, Subgroup.mem_comap, Subgroup.mem_map, Subgroup.coe_subtype, sl2ToExt,
    MonoidHom.coe_mk, OneHom.coe_mk]
  refine ⟨fun ⟨g, hg, heq⟩ => ⟨heq.symm ▸ g.2, ?_⟩, fun ⟨h, hg⟩ => ⟨⟨⟨A, false⟩, h⟩, hg, rfl⟩⟩
  have hs : (⟨⟨A, false⟩, heq.symm ▸ g.2⟩ : wPinSub) = g := Subtype.ext heq.symm
  rwa [hs]

/-- Group isomorphism `gammaLattice ≃* gammaPin`. -/
noncomputable def gammaIso : gammaLattice ≃* gammaPin where
  toFun A :=
    let h := (mem_gammaLattice_iff A.1).mp A.2
    ⟨⟨⟨A.1, false⟩, h.choose⟩, h.choose_spec⟩
  invFun g := ⟨g.1.1.mat, (mem_gammaLattice_iff g.1.1.mat).mpr (by
    have heq : (⟨g.1.1.mat, false⟩ : SL2Ext) = g.1.1 := by
      rcases g with ⟨⟨⟨M, r⟩, hM⟩, hr, _⟩
      dsimp at hr ⊢; rw [hr]
    refine ⟨heq ▸ g.1.2, ?_⟩
    have hsub : (⟨⟨g.1.1.mat, false⟩, heq ▸ g.1.2⟩ : wPinSub) = g.1 := Subtype.ext heq
    rw [hsub]; exact g.2)⟩
  left_inv A := by apply Subtype.ext; rfl
  right_inv g := by
    apply Subtype.ext; apply Subtype.ext
    rcases g with ⟨⟨⟨M, r⟩, hM⟩, hr, _⟩
    dsimp at hr ⊢; rw [hr]
  map_mul' A B := by
    apply Subtype.ext; apply Subtype.ext
    show SL2Ext.mk (A.1 * B.1) false = sl2ExtMul ⟨A.1, false⟩ ⟨B.1, false⟩
    simp [sl2ExtMul]

/-- Surjective homomorphism `gammaPsi : gammaLattice →* Multiplicative ℤ`. -/
noncomputable def gammaPsi : gammaLattice →* Multiplicative ℤ where
  toFun A := wTransHom ⟨projW (gammaIso A).1, (gammaIso A).2.2⟩
  map_one' := by
    have h1 : (gammaIso 1).1 = 1 := congr_arg Subtype.val (map_one gammaIso)
    have hp1 : projW (gammaIso 1).1 = 1 := by rw [h1, map_one]
    have hs : (⟨projW (gammaIso 1).1, (gammaIso 1).2.2⟩ : wTransSub) = 1 := Subtype.ext hp1
    rw [hs, map_one]
  map_mul' A B := by
    have hm : (gammaIso (A * B)).1 = (gammaIso A).1 * (gammaIso B).1 :=
      congr_arg Subtype.val (map_mul gammaIso A B)
    rw [← map_mul wTransHom]
    congr 1; apply Subtype.ext
    change projW (gammaIso (A * B)).1 = projW (gammaIso A).1 * projW (gammaIso B).1
    rw [hm, map_mul]

private lemma exists_gammaPsi_eq_one :
    ∃ g₀ : gammaLattice, Multiplicative.toAdd (gammaPsi g₀) = 1 := by
  have hg1 : pinGen 1 ∈ wPinSub := Subgroup.subset_closure (Or.inl ⟨1, rfl⟩)
  have hg0 : pinGen 0 ∈ wPinSub := Subgroup.subset_closure (Or.inl ⟨0, rfl⟩)
  let p : wPinSub := ⟨pinGen 1, hg1⟩ * ⟨pinGen 0, hg0⟩
  have hpW : projW p = wGen 1 * wGen 0 := geomRep_injective (by
    rw [geomRep_projW]
    show extAct (pinGen 1 * pinGen 0) = geomRep (wGen 1 * wGen 0)
    rw [map_mul, map_mul, extAct_pinGen, extAct_pinGen]; rfl)
  have hpg : p ∈ gammaPin := ⟨rfl, by show projW p ∈ wTransSub; rw [hpW]; exact wTrans_gen_mem⟩
  let g₀ : gammaLattice := gammaIso.symm ⟨p, hpg⟩
  refine ⟨g₀, ?_⟩
  change Multiplicative.toAdd (wTransHom ⟨projW (gammaIso g₀).1, (gammaIso g₀).2.2⟩) = 1
  have heq : (gammaIso g₀).1 = p := congr_arg Subtype.val (gammaIso.apply_symm_apply ⟨p, hpg⟩)
  have hsub : (⟨projW (gammaIso g₀).1, (gammaIso g₀).2.2⟩ : wTransSub) =
      ⟨wGen 1 * wGen 0, wTrans_gen_mem⟩ :=
    Subtype.ext (by show projW (gammaIso g₀).1 = _; rw [heq, hpW])
  rw [hsub]
  exact wTrans_gen_val

/-! ### Part 3E: Finite generation (Schreier's lemma), discreteness, and cocompactness -/

/-- Explicit 4-element right transversal of `gammaPin` in `wPinSub`. -/
private noncomputable def pinTrans (k : Fin 4) : wPinSub :=
  have h0 : pinGen 0 ∈ wPinSub := Subgroup.subset_closure (Or.inl ⟨0, rfl⟩)
  have h2 : pinGen 2 ∈ wPinSub := Subgroup.subset_closure (Or.inl ⟨2, rfl⟩)
  match k with
  | 0 => 1
  | 1 => ⟨pinGen 2, h2⟩
  | 2 => ⟨pinGen 0, h0⟩
  | 3 => ⟨pinGen 0, h0⟩ * ⟨pinGen 2, h2⟩

private noncomputable def pinCosetIdx (g : wPinSub) : Fin 4 :=
  match g.1.rev, dihSlope (projW g) true with
  | false, true => 0
  | true, true => 1
  | true, false => 2
  | false, false => 3

private lemma projW_pinGen (i : Fin 12) (hi : pinGen i ∈ wPinSub) :
    projW ⟨pinGen i, hi⟩ = wGen i :=
  geomRep_injective (by rw [geomRep_projW, extAct_pinGen]; rfl)

private lemma mul_inv_pinTrans_mem (g : wPinSub) :
    g * (pinTrans (pinCosetIdx g))⁻¹ ∈ gammaPin := by
  have hsw : ∀ u : Wabs,
      dihSlope u = Equiv.refl Bool ∨ dihSlope u = Equiv.swap true false := by
    intro u; obtain ⟨L, rfl⟩ := exists_word u
    induction L with
    | nil => exact Or.inl rfl
    | cons i L ih =>
      have hds : dihSlope (wGen i) =
          if i = 0 ∨ i = 1 then Equiv.swap true false else Equiv.refl Bool :=
        wLift_wGen _ _ _ i
      simp only [List.map_cons, List.prod_cons, map_mul, hds]
      rcases ih with h | h <;> rw [h] <;> split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
      · left; ext b; cases b <;> rfl
      · exact Or.inr rfl
  have hr2 : dihSlope (wGen 2) = Equiv.refl Bool := by
    rw [dihSlope, wLift_wGen]; simp
  have hr0 : dihSlope (wGen 0) = Equiv.swap true false := by
    rw [dihSlope, wLift_wGen]; simp
  have hpt_rev : ∀ k : Fin 4, (pinTrans k)⁻¹.1.rev = (pinTrans k).1.rev := fun _ => rfl
  have hsl_eq : ∀ k : Fin 4,
      (dihSlope (projW (g * (pinTrans k)⁻¹))) true =
        (dihSlope (projW g)) ((dihSlope (projW (pinTrans k)))⁻¹ true) := fun k => by
    rw [map_mul, map_inv, map_mul, map_inv, Equiv.Perm.mul_apply]
  have hpt1 : dihSlope (projW (pinTrans 1)) = Equiv.refl Bool := by
    have h : projW (pinTrans 1) = wGen 2 := projW_pinGen 2 _
    rw [h, hr2]
  have hpt2 : dihSlope (projW (pinTrans 2)) = Equiv.swap true false := by
    have h : projW (pinTrans 2) = wGen 0 := projW_pinGen 0 _
    rw [h, hr0]
  have hpt3 : dihSlope (projW (pinTrans 3)) = Equiv.swap true false := by
    have heq : pinTrans 3 = pinTrans 2 * pinTrans 1 := rfl
    rw [heq, map_mul, map_mul, hpt2, hpt1]; rfl
  rcases hsw (projW g) with hs | hs <;> cases hrev : g.1.rev
  · have hidx : pinCosetIdx g = 0 := by simp [pinCosetIdx, hrev, hs]
    rw [hidx]
    exact ⟨by change xor g.1.rev false = false; simp [hrev],
      by change (dihSlope (projW (g * (pinTrans 0)⁻¹))) true = true;
         rw [hsl_eq]; simp [pinTrans, hs]⟩
  · have hidx : pinCosetIdx g = 1 := by simp [pinCosetIdx, hrev, hs]
    rw [hidx]
    exact ⟨by change xor g.1.rev true = false; simp [hrev],
      by change (dihSlope (projW (g * (pinTrans 1)⁻¹))) true = true;
         rw [hsl_eq, hpt1, hs]; rfl⟩
  · have hidx : pinCosetIdx g = 3 := by simp [pinCosetIdx, hrev, hs]
    rw [hidx]
    exact ⟨by change xor g.1.rev false = false; simp [hrev],
      by change (dihSlope (projW (g * (pinTrans 3)⁻¹))) true = true;
         rw [hsl_eq, hpt3, hs]; rfl⟩
  · have hidx : pinCosetIdx g = 2 := by simp [pinCosetIdx, hrev, hs]
    rw [hidx]
    exact ⟨by change xor g.1.rev true = false; simp [hrev],
      by change (dihSlope (projW (g * (pinTrans 2)⁻¹))) true = true;
         rw [hsl_eq, hpt2, hs]; rfl⟩

private lemma pinCosetIdx_gamma_mul {h : wPinSub} (hh : h ∈ gammaPin) (g : wPinSub) :
    pinCosetIdx (h * g) = pinCosetIdx g := by
  have hrev : (h * g).1.rev = g.1.rev := by
    change xor h.1.rev g.1.rev = g.1.rev; rw [hh.1]; simp
  have hsl : dihSlope (projW (h * g)) true = dihSlope (projW g) true := by
    rw [map_mul, map_mul, Equiv.Perm.mul_apply]
    have hht : dihSlope (projW h) true = true := hh.2
    have hhf : dihSlope (projW h) false = false := by
      cases hf : dihSlope (projW h) false
      · rfl
      · exact False.elim (Bool.false_ne_true ((dihSlope (projW h)).injective (hf.trans hht.symm)))
    cases hd : dihSlope (projW g) true
    · exact hhf
    · exact hht
  simp only [pinCosetIdx, hrev, hsl]

/-- Finite generation of `gammaLattice` via Schreier's lemma on the 4-element transversal. -/
private lemma fg_gammaLattice : Group.FG gammaLattice := by
  let gPin : Fin 12 → wPinSub := fun i =>
    ⟨pinGen i, Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)⟩
  let gNeg : wPinSub := ⟨⟨sl2NegOne, false⟩, Subgroup.subset_closure (Or.inr rfl)⟩
  let symList : Fin 26 → wPinSub := fun idx =>
    if h : idx.1 < 12 then gPin ⟨idx.1, h⟩
    else if h2 : idx.1 < 24 then (gPin ⟨idx.1 - 12, by omega⟩)⁻¹
    else if idx.1 = 24 then gNeg else gNeg⁻¹
  let symGens : Set wPinSub := Set.range symList
  let schMap : Fin 4 × Fin 26 → gammaPin := fun p =>
    let u := pinTrans p.1 * symList p.2
    ⟨u * (pinTrans (pinCosetIdx u))⁻¹, mul_inv_pinTrans_mem u⟩
  let schSet : Set gammaPin := Set.range schMap
  let K : Subgroup gammaPin := Subgroup.closure schSet
  have hstep : ∀ (g : wPinSub) (j : Fin 26),
      (⟨g * (pinTrans (pinCosetIdx g))⁻¹, mul_inv_pinTrans_mem g⟩ : gammaPin) ∈ K →
      (⟨(g * symList j) * (pinTrans (pinCosetIdx (g * symList j)))⁻¹,
        mul_inv_pinTrans_mem (g * symList j)⟩ : gammaPin) ∈ K := by
    intro g j hg
    let k := pinCosetIdx g
    let s := symList j
    let h : wPinSub := g * (pinTrans k)⁻¹
    have hh : h ∈ gammaPin := mul_inv_pinTrans_mem g
    have hgs : g * s = h * (pinTrans k * s) := by simp [h, mul_assoc]
    have hidx : pinCosetIdx (g * s) = pinCosetIdx (pinTrans k * s) := by
      rw [hgs]; exact pinCosetIdx_gamma_mul hh (pinTrans k * s)
    have hsc : schMap (k, j) ∈ K := Subgroup.subset_closure ⟨(k, j), rfl⟩
    have hprod : (⟨(g * s) * (pinTrans (pinCosetIdx (g * s)))⁻¹,
        mul_inv_pinTrans_mem (g * s)⟩ : gammaPin) = ⟨h, hh⟩ * schMap (k, j) := by
      apply Subtype.ext
      change g * s * (pinTrans (pinCosetIdx (g * s)))⁻¹ =
        h * (pinTrans k * s * (pinTrans (pinCosetIdx (pinTrans k * s)))⁻¹)
      rw [hidx]; simp [h, mul_assoc]
    rw [hprod]
    exact K.mul_mem hg hsc
  have hsym_word : ∀ g : wPinSub, ∃ L : List (Fin 26), (L.map symList).prod = g := by
    rintro ⟨x, hx⟩
    suffices ∀ y (hy : y ∈ wPinSub),
        ∃ L : List (Fin 26), (L.map symList).prod = (⟨y, hy⟩ : wPinSub) from this x hx
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | rfl
      · refine ⟨[⟨i.1, by omega⟩], ?_⟩
        simp [symList, i.2, gPin]
      · refine ⟨[⟨24, by omega⟩], ?_⟩
        simp [symList, gNeg]
    | one => exact ⟨[], rfl⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨La, hLa⟩ := iha; obtain ⟨Lb, hLb⟩ := ihb
      exact ⟨La ++ Lb, by rw [List.map_append, List.prod_append, hLa, hLb]; rfl⟩
    | inv a _ iha =>
      obtain ⟨La, hLa⟩ := iha
      have hinv_idx : ∀ j : Fin 26, ∃ j' : Fin 26, symList j' = (symList j)⁻¹ := fun j => by
        by_cases h1 : j.1 < 12
        · refine ⟨⟨j.1 + 12, by omega⟩, ?_⟩
          have hn : ¬ j.1 + 12 < 12 := by omega
          have h2 : j.1 + 12 < 24 := by omega
          simp [symList, h1, hn, h2]
        · by_cases h2 : j.1 < 24
          · refine ⟨⟨j.1 - 12, by omega⟩, ?_⟩
            have hl : j.1 - 12 < 12 := by omega
            simp [symList, h1, h2, hl]
          · by_cases h3 : j.1 = 24
            · exact ⟨⟨25, by omega⟩, by simp [symList, h3]⟩
            · have h4 : j.1 = 25 := by omega
              exact ⟨⟨24, by omega⟩, by simp [symList, h4]⟩
      choose invF hinvF using hinv_idx
      refine ⟨La.reverse.map invF, ?_⟩
      have hgen : ∀ M : List (Fin 26),
          ((M.reverse.map invF).map symList).prod = ((M.map symList).prod)⁻¹ := by
        intro M; induction M with
        | nil => simp
        | cons j M ihL =>
          rw [List.map_cons, List.prod_cons, _root_.mul_inv_rev, ← ihL,
            List.reverse_cons, List.map_append, List.map_append, List.prod_append]
          simp [hinvF]
      rw [hgen, hLa]; rfl
  have hall : ∀ g : wPinSub,
      (⟨g * (pinTrans (pinCosetIdx g))⁻¹, mul_inv_pinTrans_mem g⟩ : gammaPin) ∈ K := by
    intro g
    obtain ⟨L, rfl⟩ := hsym_word g
    have hrev : ∀ M : List (Fin 26),
        (⟨(M.reverse.map symList).prod * (pinTrans (pinCosetIdx (M.reverse.map symList).prod))⁻¹,
          mul_inv_pinTrans_mem _⟩ : gammaPin) ∈ K := by
      intro M; induction M with
      | nil =>
        have h0 : pinCosetIdx 1 = 0 := by
          have hr : (1 : wPinSub).1.rev = false := rfl
          have hs : dihSlope (projW (1 : wPinSub)) true = true := by simp
          simp only [pinCosetIdx, hr, hs]
        have h1 : (⟨(1 : wPinSub) * (pinTrans (pinCosetIdx 1))⁻¹,
            mul_inv_pinTrans_mem 1⟩ : gammaPin) = 1 := by
          apply Subtype.ext; simp [h0, pinTrans]
        simp only [List.reverse_nil, List.map_nil, List.prod_nil]
        rw [h1]; exact K.one_mem
      | cons j M ihM =>
        have hprod : ((j :: M).reverse.map symList).prod =
            (M.reverse.map symList).prod * symList j := by simp [List.reverse_cons]
        simpa [hprod] using hstep (M.reverse.map symList).prod j ihM
    simpa using hrev L.reverse
  have hsch_top : K = ⊤ := eq_top_iff.mpr fun x _ => by
    have hx := hall x.1
    have hidx0 : pinCosetIdx x.1 = 0 := by
      have h := pinCosetIdx_gamma_mul x.2 1
      rw [mul_one] at h
      have hr : (1 : wPinSub).1.rev = false := rfl
      simpa [pinCosetIdx, hr] using h
    have heq : (⟨x.1 * (pinTrans (pinCosetIdx x.1))⁻¹, mul_inv_pinTrans_mem x.1⟩ : gammaPin) =
        x := by apply Subtype.ext; simp [hidx0, pinTrans]
    rwa [heq] at hx
  refine Group.fg_iff.mpr ⟨gammaIso.symm '' schSet, eq_top_iff.mpr fun a _ => ?_,
    (Set.finite_range schMap).image _⟩
  have hmem : gammaIso a ∈ Subgroup.closure schSet := by
    change gammaIso a ∈ K; rw [hsch_top]; trivial
  have hback : gammaIso.symm (gammaIso a) ∈ Subgroup.closure (gammaIso.symm '' schSet) :=
    Subgroup.closure_induction (fun s hs => Subgroup.subset_closure ⟨s, hs, rfl⟩)
      (by rw [map_one]; exact one_mem _)
      (fun x y _ _ hx hy => by rw [map_mul]; exact mul_mem hx hy)
      (fun x _ hx => by rw [map_inv]; exact inv_mem hx) hmem
  simpa using hback

/-- Continuity of the `SL(2, ℂ)` orbit map `A ↦ extAct ⟨A, false⟩ baseX`. -/
private lemma continuous_sl2_orbit :
    Continuous (fun A : SL2C => extAct ⟨A, false⟩ baseX) := by
  have he : ∀ i j : Fin 2, Continuous (fun A : SL2C => A.1 i j) := fun i j => by
    have h1 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i) := continuous_apply i
    have h2 : Continuous (fun r : Fin 2 → ℂ => r j) := continuous_apply j
    exact h2.comp (h1.comp continuous_subtype_val)
  have hmat : ∀ i j : Fin 2,
      Continuous (fun A : SL2C => (A.1 * herm baseX * A.1.conjTranspose) i j) := by
    intro i j
    have heq : (fun A : SL2C => (A.1 * herm baseX * A.1.conjTranspose) i j) =
        fun A => ∑ p : Fin 2, (∑ q : Fin 2, A.1 i q * herm baseX q p) *
          (starRingEnd ℂ) (A.1 j p) := by
      ext A; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]
    refine continuous_finsetSum _ fun p _ => Continuous.mul
      (continuous_finsetSum _ fun q _ => (he i q).mul continuous_const)
      (Complex.continuous_conj.comp (he j p))
  change Continuous (fun A : SL2C => unherm (A.1 * herm baseX * A.1.conjTranspose))
  refine continuous_pi fun k => ?_
  fin_cases k <;> dsimp [unherm]
  · exact (Complex.continuous_re.comp ((hmat 0 0).add (hmat 1 1))).div_const 2
  · exact (Complex.continuous_re.comp ((hmat 0 1).add (hmat 1 0))).div_const 2
  · exact (Complex.continuous_im.comp ((hmat 0 1).sub (hmat 1 0))).div_const 2
  · exact (Complex.continuous_re.comp ((hmat 0 0).sub (hmat 1 1))).div_const 2

private lemma sl2_orbit_zero (A : SL2C) :
    (extAct ⟨A, false⟩ baseX) 0 =
      (Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1) +
       Complex.normSq (A.1 1 0) + Complex.normSq (A.1 1 1)) / 2 := by
  have hb : herm baseX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [herm, baseX]
  change unherm (A.1 * herm baseX * A.1.conjTranspose) 0 = _
  rw [hb, Matrix.mul_one]
  simp [unherm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.normSq_apply]
  ring

private lemma sl2_orbit_mem_hyp (A : SL2C) :
    mink (extAct ⟨A, false⟩ baseX) (extAct ⟨A, false⟩ baseX) = -1 ∧
      0 < (extAct ⟨A, false⟩ baseX) 0 := by
  have hdet_herm : ∀ x : Fin 4 → ℝ, (herm x).det = -(mink x x : ℂ) := fun x => by
    rw [Matrix.det_fin_two]
    dsimp [herm, mink]
    have hI : I ^ 2 = -1 := I_sq
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (x 2 : ℂ) ^ 2 * hI
  have h1 : mink (extAct ⟨A, false⟩ baseX) (extAct ⟨A, false⟩ baseX) = -1 := by
    have hh := herm_extLin ⟨A, false⟩ baseX
    have hd := congr_arg Matrix.det hh
    dsimp [extMatAct] at hd
    rw [hdet_herm, Matrix.det_mul, Matrix.det_mul, A.2, Matrix.det_conjTranspose, A.2,
      star_one, one_mul, mul_one, hdet_herm, baseX_mem_dodP.1] at hd
    have hce : -(mink (extAct ⟨A, false⟩ baseX) (extAct ⟨A, false⟩ baseX) : ℂ) = (1 : ℂ) := by
      change -(mink (extLin ⟨A, false⟩ baseX) (extLin ⟨A, false⟩ baseX) : ℂ) = 1
      simpa using hd
    have hr : -mink (extAct ⟨A, false⟩ baseX) (extAct ⟨A, false⟩ baseX) = 1 := by
      exact_mod_cast hce
    linarith
  refine ⟨h1, ?_⟩
  rw [sl2_orbit_zero]
  have hnn : ∀ i j, 0 ≤ Complex.normSq (A.1 i j) := fun i j => Complex.normSq_nonneg _
  have hnot0 : ¬ (A.1 0 0 = 0 ∧ A.1 0 1 = 0) := by
    rintro ⟨ha, hb⟩
    have hd := A.2; rw [Matrix.det_fin_two, ha, hb] at hd; norm_num at hd
  by_cases ha : A.1 0 0 ≠ 0
  · have := Complex.normSq_pos.mpr ha; linarith [hnn 0 1, hnn 1 0, hnn 1 1]
  · push Not at ha
    have hb : A.1 0 1 ≠ 0 := fun hb => hnot0 ⟨ha, hb⟩
    have := Complex.normSq_pos.mpr hb; linarith [hnn 0 0, hnn 1 0, hnn 1 1]

/-- Discreteness of `gammaLattice` in `SL(2, ℂ)`. -/
private lemma discreteTopology_gammaLattice : DiscreteTopology gammaLattice := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  have he00 : Continuous (fun A : SL2C => (A.1 0 0).re) := by
    have h1 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0) := continuous_apply 0
    have h2 : Continuous (fun r : Fin 2 → ℂ => r 0) := continuous_apply 0
    exact Complex.continuous_re.comp (h2.comp (h1.comp continuous_subtype_val))
  let U : Set SL2C :=
    {A | extAct ⟨A, false⟩ baseX ∈ dodIntP} ∩ {A | 0 < (A.1 0 0).re}
  have hU_open : IsOpen U :=
    (isOpen_dodIntP.preimage continuous_sl2_orbit).inter
      (isOpen_lt continuous_const he00)
  have hsub : ((↑) : gammaLattice → SL2C) ⁻¹' U = {(1 : gammaLattice)} := by
    ext x
    constructor
    · rintro ⟨hint, hre⟩
      obtain ⟨hpin, _⟩ := (mem_gammaLattice_iff x.1).mp x.2
      let gp : wPinSub := ⟨⟨x.1, false⟩, hpin⟩
      have hw1 : projW gp = 1 := by
        by_contra hne
        have heq : geomRep (projW gp) baseX = extAct ⟨x.1, false⟩ baseX := by
          rw [geomRep_projW]
        exact geomRep_not_mem_dodIntP hne (heq ▸ hint)
      have hact1 : extAct ⟨x.1, false⟩ = 1 := by
        change extAct gp.1 = 1
        rw [← geomRep_projW, hw1, map_one]
      rcases (extAct_trivial_iff x.1).mp hact1 with hx1 | hxm1
      · exact Subtype.ext hx1
      · rw [hxm1] at hre
        change (0 : ℝ) < ((-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re at hre
        norm_num at hre
    · intro hx1
      rw [mem_singleton_iff.mp hx1]
      refine ⟨?_, by show (0 : ℝ) < ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re; simp⟩
      show extAct ⟨(1 : SL2C), false⟩ baseX ∈ dodIntP
      have h1 : extAct ⟨(1 : SL2C), false⟩ baseX = baseX := by
        change extAct (1 : SL2Ext) baseX = baseX; simp
      rw [h1]; exact baseX_mem_dodIntP
  rw [← hsub]
  exact hU_open.preimage continuous_subtype_val

private lemma continuous_lin_fin4 (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) : Continuous L := by
  have heq : (L : (Fin 4 → ℝ) → (Fin 4 → ℝ)) =
      fun x => ∑ k : Fin 4, x k • L (Pi.single k 1) := by
    ext x r
    have hx : x = ∑ k : Fin 4, x k • Pi.single k (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp
  rw [heq]
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const

/-- Cocompactness of `gammaLattice` in `SL(2, ℂ)`. -/
private lemma compactSpace_quotient_gammaLattice : CompactSpace (SL2C ⧸ gammaLattice) := by
  let Kdom : Set (Fin 4 → ℝ) :=
    ⋃ k : Fin 4, (geomRep (projW (pinTrans k))) '' dodP
  have hKdom_compact : IsCompact Kdom :=
    isCompact_iUnion fun k => isCompact_dodP.image
      (continuous_lin_fin4 (geomRep (projW (pinTrans k))).toLinearMap)
  let Ksl : Set SL2C := {B : SL2C | extAct ⟨B, false⟩ baseX ∈ Kdom}
  have hKsl_compact : IsCompact Ksl := by
    have hclosed_Ksl : IsClosed Ksl := hKdom_compact.isClosed.preimage continuous_sl2_orbit
    obtain ⟨M, hM⟩ := hKdom_compact.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
    let R : ℝ := Real.sqrt (2 * max M 1)
    let box : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
      Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
        Metric.closedBall (0 : ℂ) R
    have hbox_compact : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) R
    have hdet_cont : Continuous (fun P : Matrix (Fin 2) (Fin 2) ℂ => P.det) := by
      have he : ∀ i j : Fin 2, Continuous (fun P : Matrix (Fin 2) (Fin 2) ℂ => P i j) :=
        fun i j => (continuous_apply j).comp (continuous_apply i)
      have heq : (fun P : Matrix (Fin 2) (Fin 2) ℂ => P.det) =
          fun P => P 0 0 * P 1 1 - P 0 1 * P 1 0 := by ext P; exact Matrix.det_fin_two P
      rw [heq]
      exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
    have hdet_closed : IsClosed {P : Matrix (Fin 2) (Fin 2) ℂ | P.det = 1} :=
      isClosed_eq hdet_cont continuous_const
    have hKmat_compact : IsCompact (box ∩ {P : Matrix (Fin 2) (Fin 2) ℂ | P.det = 1}) :=
      hbox_compact.inter_right hdet_closed
    have hemb : Topology.IsClosedEmbedding (Subtype.val : SL2C → Matrix (Fin 2) (Fin 2) ℂ) :=
      { toIsEmbedding := Topology.IsEmbedding.subtypeVal
        isClosed_range := by
          have hr : Set.range (Subtype.val : SL2C → Matrix (Fin 2) (Fin 2) ℂ) =
              {P : Matrix (Fin 2) (Fin 2) ℂ | P.det = 1} := by
            ext P; exact ⟨fun ⟨B, hB⟩ => hB ▸ B.2, fun hP => ⟨⟨P, hP⟩, rfl⟩⟩
          exact hr.symm ▸ hdet_closed }
    have hsub_box : ∀ B : SL2C, B ∈ Ksl → B.1 ∈ box ∩ {P | P.det = 1} := fun B hB => by
      refine ⟨fun i _ j _ => ?_, B.2⟩
      have hxB : extAct ⟨B, false⟩ baseX ∈ Metric.closedBall (0 : Fin 4 → ℝ) M := hM hB
      rw [Metric.mem_closedBall, dist_zero_right] at hxB
      have h0_le : (extAct ⟨B, false⟩ baseX) 0 ≤ max M 1 := by
        have h1 : |(extAct ⟨B, false⟩ baseX) 0| ≤ ‖extAct ⟨B, false⟩ baseX‖ :=
          norm_le_pi_norm (extAct ⟨B, false⟩ baseX) 0
        exact le_trans (le_trans (le_abs_self _) (le_trans h1 hxB)) (le_max_left _ _)
      rw [sl2_orbit_zero B] at h0_le
      have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
      have hR_sq : R ^ 2 = 2 * max M 1 := Real.sq_sqrt (by positivity)
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnsq : Complex.normSq (B.1 i j) ≤ R ^ 2 := by
        have h00 := Complex.normSq_nonneg (B.1 0 0)
        have h01 := Complex.normSq_nonneg (B.1 0 1)
        have h10 := Complex.normSq_nonneg (B.1 1 0)
        have h11 := Complex.normSq_nonneg (B.1 1 1)
        rw [hR_sq]
        fin_cases i <;> fin_cases j
        · show Complex.normSq (B.1 0 0) ≤ _; linarith
        · show Complex.normSq (B.1 0 1) ≤ _; linarith
        · show Complex.normSq (B.1 1 0) ≤ _; linarith
        · show Complex.normSq (B.1 1 1) ≤ _; linarith
      rw [Complex.normSq_eq_norm_sq] at hnsq
      nlinarith [norm_nonneg (B.1 i j)]
    exact (hemb.isCompact_preimage hKmat_compact).of_isClosed_subset hclosed_Ksl hsub_box
  let qmap : SL2C → SL2C ⧸ gammaLattice := fun B => QuotientGroup.mk B⁻¹
  have hq_cont : Continuous qmap := continuous_quot_mk.comp continuous_inv
  have hsurj : qmap '' Ksl = Set.univ := by
    rw [eq_univ_iff_forall]
    intro q
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q
    have hhyp := sl2_orbit_mem_hyp A⁻¹
    obtain ⟨w, hwP⟩ := exists_wabs_mem_dodP hhyp.1 hhyp.2
    obtain ⟨graw, hgraw, hact_g⟩ := wPinSub_surj w
    let g : wPinSub := ⟨graw, hgraw⟩
    have hproj_g : projW g = w := geomRep_injective (by rw [geomRep_projW, hact_g])
    let k := pinCosetIdx g
    let γ : gammaPin := ⟨g * (pinTrans k)⁻¹, mul_inv_pinTrans_mem g⟩
    let C : gammaLattice := gammaIso.symm γ
    have hC_pin : (gammaIso C).1 = γ.1 :=
      congr_arg Subtype.val (gammaIso.apply_symm_apply γ)
    let B : SL2C := C.1⁻¹ * A⁻¹
    refine ⟨B, ?_, ?_⟩
    · show extAct ⟨B, false⟩ baseX ∈ Kdom
      refine mem_iUnion.mpr ⟨k, geomRep w⁻¹ (extAct ⟨A⁻¹, false⟩ baseX), hwP, ?_⟩
      have hC_act : extAct ⟨C.1⁻¹, false⟩ = geomRep (projW γ.1)⁻¹ := by
        rw [map_inv, geomRep_projW, ← hC_pin, ← map_inv]; rfl
      have hB_eq : (⟨B, false⟩ : SL2Ext) = ⟨C.1⁻¹, false⟩ * ⟨A⁻¹, false⟩ := rfl
      rw [hB_eq, map_mul, LinearEquiv.mul_apply, hC_act, ← LinearEquiv.mul_apply, ← map_mul]
      congr 2
      show projW (pinTrans k) * w⁻¹ = (projW (g * (pinTrans k)⁻¹))⁻¹
      rw [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, hproj_g]
    · show QuotientGroup.mk B⁻¹ = (QuotientGroup.mk A : SL2C ⧸ gammaLattice)
      have hBinv : B⁻¹ = A * C.1 := by simp [B]
      rw [hBinv, QuotientGroup.eq]
      simp [mul_assoc]
  exact ⟨hsurj ▸ hKsl_compact.image hq_cont⟩

/-- Master lattice theorem: `SL(2, ℂ)` admits a finitely generated cocompact lattice
surjecting onto `ℤ`. -/
theorem exists_cocompact_lattice_surj_int :
    ∃ (Γ : Subgroup SL2C),
      DiscreteTopology Γ ∧ CompactSpace (SL2C ⧸ Γ) ∧ Group.FG Γ ∧
      ∃ (ψ : Γ →* Multiplicative ℤ) (g₀ : Γ), Multiplicative.toAdd (ψ g₀) = 1 :=
  ⟨gammaLattice, discreteTopology_gammaLattice, compactSpace_quotient_gammaLattice,
    fg_gammaLattice, gammaPsi, exists_gammaPsi_eq_one⟩

end HyperbolicLattice

end Mo442466

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442466.main) := by
  obtain ⟨Γ, hdisc, hcomp, hfg, ψ, g₀, hg₀⟩ := Mo442466.exists_cocompact_lattice_surj_int
  have hsuff : ¬ ∃ B : ℕ,
      ∀ (M : Rep.{0, 0, 0} ℤ Γ),
        AddGroup.FG M.V → OMA.S_mo_442466.minAbelianGen M.V = 2 →
          OMA.S_mo_442466.h1TorsionOrder M ≤ B := by
    rintro ⟨B, hB⟩
    obtain ⟨hfgM, hgenM, hcard⟩ :=
      Mo442466.shearRep_h1_torsion_ge hfg ψ g₀ hg₀ (Nat.succ_pos B)
    have hle : OMA.S_mo_442466.h1TorsionOrder (Mo442466.shearRep ψ (B + 1)) ≤ B :=
      hB (Mo442466.shearRep ψ (B + 1)) hfgM hgenM
    exact Nat.not_succ_le_self B (le_trans hcard hle)
  haveI : ConnectedSpace Mo442466.SL2C := Mo442466.connectedSpace_SL2C
  have hlat : OMA.S_mo_442466.IsCocompactLattice Γ := ⟨hdisc, hcomp⟩
  rintro (⟨B, hB⟩ | h2)
  · exact hsuff ⟨B 3 2, fun M hfgM hgenM =>
      hgenM ▸ hB 3 Mo442466.SL2C Mo442466.isSemisimple_SL2C Γ hlat M hfgM⟩
  · exact hsuff (h2 3 Mo442466.SL2C Mo442466.isSemisimple_SL2C Γ hlat 2)
