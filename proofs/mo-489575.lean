import OMAStatements.S_mo_489575
import Mathlib

-- Problem: mo-489575
-- Upstream: https://mathoverflow.net/questions/489575
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_489575

open OMA.S_mo_489575

section General

variable {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable (L : LeibnizAlgebroid R A M)

def IsBracketIdeal (I : Submodule A M) : Prop :=
  (∀ x : M, L.bracket x x ∈ I) ∧
  (∀ u ∈ I, ∀ y : M, L.bracket u y ∈ I) ∧
  (∀ y : M, ∀ u ∈ I, L.bracket y u ∈ I)

theorem kernel_le {I : Submodule A M} (h : IsBracketIdeal L I) :
    leibnizKernel L ≤ I :=
  sInf_le (show I ∈ {J | IsBracketIdeal L J} from h)

theorem kernel_ideal : IsBracketIdeal L (leibnizKernel L) := by
  constructor
  · intro x
    exact Submodule.mem_sInf.mpr fun I hI => hI.1 x
  constructor
  · intro u hu y
    exact Submodule.mem_sInf.mpr fun I hI => hI.2.1 u (kernel_le L hI hu) y
  · intro y u hu
    exact Submodule.mem_sInf.mpr fun I hI => hI.2.2 y u (kernel_le L hI hu)

theorem anchor_zero (u : M) (hu : u ∈ leibnizKernel L) : L.anchor u = 0 := by
  suffices h : IsBracketIdeal L (LinearMap.ker L.anchor) from kernel_le L h hu
  constructor
  · intro x
    apply LinearMap.mem_ker.mpr
    ext a
    simp [L.anchor_bracket]
  constructor
  · intro u hu y
    apply LinearMap.mem_ker.mpr
    ext a
    simp [L.anchor_bracket, LinearMap.mem_ker.mp hu]
  · intro y u hu
    apply LinearMap.mem_ker.mpr
    ext a
    simp [L.anchor_bracket, LinearMap.mem_ker.mp hu]

abbrev QuotientModule := M ⧸ leibnizKernel L

def quotientBracket : QuotientModule L →ₗ[R] QuotientModule L →ₗ[R] QuotientModule L := by
  let I := leibnizKernel L
  let proj := I.mkQ.restrictScalars R
  let f : M →ₗ[R] M →ₗ[R] QuotientModule L :=
    LinearMap.mk₂' R R (fun x y => proj (L.bracket x y))
      (by intros; simp only [map_add, LinearMap.add_apply])
      (by intros; simp only [map_smul, LinearMap.smul_apply])
      (by intros; simp only [map_add])
      (by intros; simp only [map_smul])
  refine f.liftQ₂ (I.restrictScalars R) (I.restrictScalars R) ?_ ?_
  · intro u hu
    apply LinearMap.mem_ker.mpr
    ext y
    exact (Submodule.Quotient.mk_eq_zero I).mpr ((kernel_ideal L).2.1 u hu y)
  · intro u hu
    apply LinearMap.mem_ker.mpr
    ext y
    exact (Submodule.Quotient.mk_eq_zero I).mpr ((kernel_ideal L).2.2 y u hu)

theorem quotientBracket_mk (x y : M) :
    quotientBracket L ((leibnizKernel L).mkQ x) ((leibnizKernel L).mkQ y) =
      (leibnizKernel L).mkQ (L.bracket x y) :=
  rfl

def quotientAnchor : QuotientModule L →ₗ[A] (A →ₗ[R] A) :=
  (leibnizKernel L).liftQ L.anchor (anchor_zero L)

theorem quotientAnchor_mk (x : M) :
    quotientAnchor L ((leibnizKernel L).mkQ x) = L.anchor x :=
  rfl

def quotientLie : LieAlgebroid R A (QuotientModule L) where
  bracket := quotientBracket L
  leibniz := by
    intro x y z
    obtain ⟨x, rfl⟩ := (leibnizKernel L).mkQ_surjective x
    obtain ⟨y, rfl⟩ := (leibnizKernel L).mkQ_surjective y
    obtain ⟨z, rfl⟩ := (leibnizKernel L).mkQ_surjective z
    simp only [quotientBracket_mk, ← map_add]
    exact congrArg (leibnizKernel L).mkQ (L.leibniz x y z)
  anchor := quotientAnchor L
  anchor_deriv := by
    intro x a b
    obtain ⟨x, rfl⟩ := (leibnizKernel L).mkQ_surjective x
    simpa only [quotientAnchor_mk] using L.anchor_deriv x a b
  anchor_bracket := by
    intro x y a
    obtain ⟨x, rfl⟩ := (leibnizKernel L).mkQ_surjective x
    obtain ⟨y, rfl⟩ := (leibnizKernel L).mkQ_surjective y
    simpa only [quotientBracket_mk, quotientAnchor_mk] using L.anchor_bracket x y a
  bracket_smul_right := by
    intro x y a
    obtain ⟨x, rfl⟩ := (leibnizKernel L).mkQ_surjective x
    obtain ⟨y, rfl⟩ := (leibnizKernel L).mkQ_surjective y
    rw [← map_smul, quotientBracket_mk, quotientBracket_mk, quotientAnchor_mk,
      L.bracket_smul_right, map_add, map_smul, map_smul]
  alt := by
    intro x
    obtain ⟨x, rfl⟩ := (leibnizKernel L).mkQ_surjective x
    rw [quotientBracket_mk]
    exact (Submodule.Quotient.mk_eq_zero (leibnizKernel L)).mpr ((kernel_ideal L).1 x)

def quotientHom : LeibnizAlgebroidHom L (quotientLie L).toLeibnizAlgebroid where
  toLinearMap := (leibnizKernel L).mkQ
  map_bracket x y := (quotientBracket_mk L x y).symm
  map_anchor := quotientAnchor_mk L

theorem quotient_universal
    {N : Type} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (T : LieAlgebroid R A N) (φ : LeibnizAlgebroidHom L T.toLeibnizAlgebroid) :
    ∃! ψ : LeibnizAlgebroidHom (quotientLie L).toLeibnizAlgebroid T.toLeibnizAlgebroid,
      ∀ x : M, ψ.toLinearMap ((quotientHom L).toLinearMap x) = φ.toLinearMap x := by
  have h : leibnizKernel L ≤ LinearMap.ker φ.toLinearMap := by
    apply kernel_le L
    constructor
    · intro x
      exact LinearMap.mem_ker.mpr ((φ.map_bracket x x).trans (T.alt _))
    constructor
    · intro u hu y
      apply LinearMap.mem_ker.mpr
      simpa only [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply] using φ.map_bracket u y
    · intro y u hu
      apply LinearMap.mem_ker.mpr
      simpa only [LinearMap.mem_ker.mp hu, map_zero] using φ.map_bracket y u
  let f := (leibnizKernel L).liftQ φ.toLinearMap h
  have f_mk (x : M) : f ((leibnizKernel L).mkQ x) = φ.toLinearMap x := rfl
  let ψ : LeibnizAlgebroidHom (quotientLie L).toLeibnizAlgebroid T.toLeibnizAlgebroid :=
    { toLinearMap := f
      map_bracket := by
        intro x y
        obtain ⟨x, rfl⟩ := (leibnizKernel L).mkQ_surjective x
        obtain ⟨y, rfl⟩ := (leibnizKernel L).mkQ_surjective y
        change f (quotientBracket L _ _) = T.bracket (f _) (f _)
        simpa only [quotientBracket_mk, f_mk] using φ.map_bracket x y
      map_anchor := by
        intro x
        obtain ⟨x, rfl⟩ := (leibnizKernel L).mkQ_surjective x
        exact φ.map_anchor x }
  refine ⟨ψ, f_mk, ?_⟩
  intro χ hχ
  have hom_ext (f g : LeibnizAlgebroidHom (quotientLie L).toLeibnizAlgebroid
      T.toLeibnizAlgebroid) (hfg : f.toLinearMap = g.toLinearMap) : f = g := by
    cases f
    cases g
    cases hfg
    rfl
  apply hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (leibnizKernel L).mkQ_surjective x
  exact hχ x

theorem alternating_identities (T : LieAlgebroid R A M) :
    leibnizKernel T.toLeibnizAlgebroid = ⊥ ∧
      (∀ x y : M, T.bracket x y = -T.bracket y x) ∧
      (∀ (a : A) (x y : M),
        T.bracket (a • x) y = a • T.bracket x y - (T.anchor y a) • x) := by
  have skew (x y : M) : T.bracket x y = -T.bracket y x := by
    have h := T.alt (x + y)
    simp only [map_add, LinearMap.add_apply, T.alt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  refine ⟨le_antisymm (kernel_le T.toLeibnizAlgebroid ?_) bot_le, skew, ?_⟩
  · constructor
    · intro x
      simpa only [Submodule.mem_bot] using T.alt x
    constructor
    · intro u hu y
      rw [(show u = 0 by simpa only [Submodule.mem_bot] using hu), map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · intro y u hu
      rw [(show u = 0 by simpa only [Submodule.mem_bot] using hu), map_zero]
      exact Submodule.zero_mem _
  · intro a x y
    rw [skew (a • x) y, T.bracket_smul_right, skew y x, smul_neg]
    abel

end General

section ClassicalCase

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable (L : LeibnizAlgebroid R R M)

theorem square_left_zero (x y : M) : L.bracket (L.bracket x x) y = 0 := by
  exact add_right_cancel ((L.leibniz x x y).symm.trans (zero_add _).symm)

theorem classical_kernel :
    leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) ∧
    ∀ u ∈ leibnizKernel L, ∀ y : M, L.bracket u y = 0 := by
  let S := Submodule.span R (Set.range fun x : M => L.bracket x x)
  have square_mem (x : M) : L.bracket x x ∈ S := Submodule.subset_span ⟨x, rfl⟩
  have left_zero : S ≤ LinearMap.ker L.bracket := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => square_left_zero L x y)
  have hS : leibnizKernel L ≤ S := by
    apply kernel_le L
    refine ⟨square_mem, ?_, ?_⟩
    · intro u hu y
      rw [LinearMap.mem_ker.mp (left_zero hu), LinearMap.zero_apply]
      exact S.zero_mem
    · intro y
      suffices h : S ≤ S.comap (L.bracket y) from fun u hu => h hu
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      change L.bracket y (L.bracket x x) ∈ S
      rw [L.leibniz]
      have h := S.sub_mem (S.sub_mem (square_mem (L.bracket y x + x))
        (square_mem (L.bracket y x))) (square_mem x)
      simp only [map_add, LinearMap.add_apply] at h
      convert h using 1
      abel
  refine ⟨le_antisymm hS (Submodule.span_le.mpr ?_), ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (kernel_ideal L).1 x
  · intro u hu y
    rw [LinearMap.mem_ker.mp (left_zero (hS hu)), LinearMap.zero_apply]

end ClassicalCase

abbrev Base := ℤ × ℤ
abbrev Witness := Base × Base

/- The first pair records the two dilation coordinates, and the second pair records
   the two translation coordinates. The left input acts through the sum of its
   two copies of the affine Lie algebra. -/
def witnessBracket (x y : Witness) : Witness :=
  (0, ((x.1.1 + x.1.2) * y.2.1 - (x.2.1 + x.2.2) * y.1.1,
       (x.1.1 + x.1.2) * y.2.2 - (x.2.1 + x.2.2) * y.1.2))

def witnessBracketLinear : Witness →ₗ[ℤ] Witness →ₗ[ℤ] Witness :=
  LinearMap.mk₂' ℤ ℤ witnessBracket
    (by intros; ext <;> simp [witnessBracket] <;> ring)
    (by intros; ext <;> simp [witnessBracket, zsmul_eq_mul] <;> ring)
    (by intros; ext <;> simp [witnessBracket] <;> ring)
    (by intros; ext <;> simp [witnessBracket, zsmul_eq_mul] <;> ring)

def witnessAlgebroid : LeibnizAlgebroid ℤ Base Witness where
  bracket := witnessBracketLinear
  leibniz := by
    intro x y z
    change witnessBracket x (witnessBracket y z) =
      witnessBracket (witnessBracket x y) z + witnessBracket y (witnessBracket x z)
    ext <;> simp [witnessBracket] <;> ring
  anchor := 0
  anchor_deriv := by intros; simp
  anchor_bracket := by intros; simp
  bracket_smul_right := by
    intro x y a
    change witnessBracket x (a • y) = a • witnessBracket x y + ((0 : Base) • y)
    ext <;> simp [witnessBracket, Prod.smul_def, smul_eq_mul] <;> ring

def sumSecond : Witness →ₗ[ℤ] ℤ where
  toFun x := x.2.1 + x.2.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [zsmul_eq_mul]; ring

theorem obstruction :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module Base M)
        (L : LeibnizAlgebroid ℤ Base M) (x y : M) (a : Base),
      a • L.bracket x x ∉ Submodule.span ℤ (Set.range fun u : M => L.bracket u u) ∧
      L.bracket (a • L.bracket x x) y ≠ 0 := by
  refine ⟨Witness, inferInstance, inferInstance, witnessAlgebroid,
    ((1, 0), (0, 1)), ((1, 0), (0, 0)), (1, 0), ?_, ?_⟩
  · have h : Submodule.span ℤ (Set.range fun u : Witness => witnessAlgebroid.bracket u u) ≤
        LinearMap.ker sumSecond := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, rfl⟩
      apply LinearMap.mem_ker.mpr
      change (witnessBracket u u).2.1 + (witnessBracket u u).2.2 = 0
      simp only [witnessBracket]
      ring
    intro hm
    have hz := LinearMap.mem_ker.mp (h hm)
    change (-1 : ℤ) = 0 at hz
    exact Int.negSucc_ne_zero 0 hz
  · intro h
    have hz := congrArg (fun w : Witness => w.2.1) h
    change (1 : ℤ) = 0 at hz
    exact one_ne_zero hz

end OMA.Aux_mo_489575

open OMA.Aux_mo_489575 in
theorem OMA.solution : type_of% @OMA.S_mo_489575.main := by
  refine ⟨?_, ?_, ?_, ?_, obstruction⟩
  · intro R A M _ _ _ _ _ _ _ L
    exact ⟨QuotientModule L, inferInstance, inferInstance, inferInstance, inferInstance,
      quotientLie L, quotientHom L, (OMA.S_mo_489575.leibnizKernel L).mkQ_surjective,
      (OMA.S_mo_489575.leibnizKernel L).ker_mkQ, fun _ _ _ _ _ => quotient_universal L⟩
  · intro R A M _ _ _ _ _ _ _ L
    exact anchor_zero L
  · intro R A M _ _ _ _ _ _ _ T
    exact alternating_identities T
  · intro R M _ _ _ L
    exact classical_kernel L
