import OMAStatements.S_mse_2994725
import Mathlib

/-!
Kernel inclusions in the category of groups are exactly the inclusions of kernels of
homomorphisms: a limit kernel fork receives the subgroup `ker q`, so `ker q ≤ range i`, and
conversely the inclusion of `ker φ` is a limit kernel fork.

Solvable: an extension with solvable kernel and commutative quotient is solvable, and a zero
object is a trivial group. Conversely induct on the length of the derived series, using the
extension of the abelianization by the commutator subgroup.

Virtually solvable: a quotient with finitely many maps from the free group on one generator is
finite, so the kernel has finite index and is solvable. Conversely pass to the normal core of a
solvable subgroup of finite index.
-/

open CategoryTheory CategoryTheory.Limits in
open OMA.S_mse_2994725 in
theorem OMA.solution : type_of% @OMA.S_mse_2994725.main := by
  intro X
  -- the kernel of a homomorphism is a categorical kernel
  have hkerincl : ∀ (A B : type_of% X) (φ : A →* B),
      IsKernelInclusion (GrpCat.ofHom φ.ker.subtype) (GrpCat.ofHom φ) := by
    intro A B φ
    have w : GrpCat.ofHom φ.ker.subtype ≫ GrpCat.ofHom φ = 0 :=
      GrpCat.ext fun y => MonoidHom.mem_ker.1 y.2
    unfold OMA.S_mse_2994725.IsKernelInclusion
    refine ⟨w, ⟨KernelFork.IsLimit.ofι _ w
      (fun g' hg' => GrpCat.ofHom (g'.hom.codRestrict φ.ker (fun y =>
        MonoidHom.mem_ker.2 (congrArg (fun m : _ ⟶ GrpCat.of B => m.hom y) hg'))))
      (fun _ _ => GrpCat.ext fun _ => rfl)
      (fun _ _ _ hm => GrpCat.ext fun y => Subtype.ext
        (congrArg (fun k : _ ⟶ GrpCat.of A => k.hom y) hm))⟩⟩
  -- a categorical kernel contains the kernel of the homomorphism
  have hkr : ∀ (K Z Q : type_of% X) (i : K ⟶ Z) (q : Z ⟶ Q),
      IsKernelInclusion i q → q.hom.ker ≤ i.hom.range := by
    intro K Z Q i q hk x hx
    obtain ⟨w, ⟨hl⟩⟩ := hk
    have hj : (GrpCat.ofHom q.hom.ker.subtype : GrpCat.of q.hom.ker ⟶ Z) ≫ q = 0 :=
      GrpCat.ext fun y => MonoidHom.mem_ker.1 y.2
    obtain ⟨l, hl'⟩ := KernelFork.IsLimit.lift' hl
      (GrpCat.ofHom q.hom.ker.subtype : GrpCat.of q.hom.ker ⟶ Z) hj
    exact MonoidHom.mem_range.2 ⟨l.hom (⟨x, hx⟩ : q.hom.ker),
      congrArg (fun m : GrpCat.of q.hom.ker ⟶ Z => m.hom (⟨x, hx⟩ : q.hom.ker)) hl'⟩
  -- categorically solvable implies solvable
  have dir1 : ∀ Y : type_of% X, CategoricalSolvable AbelianQuotient Y → Group.IsSolvable Y := by
    intro Y hY
    induction hY with
    | @zero Z hz =>
      have hid : 𝟙 Z = 0 := hz.eq_of_src _ _
      have hs : Subsingleton Z :=
        ⟨fun a b => (congrArg (fun m : Z ⟶ Z => m.hom a) hid).trans
          (congrArg (fun m : Z ⟶ Z => m.hom b) hid).symm⟩
      exact inferInstance
    | @extension K Z Q i q hker _ hQ _ ih =>
      obtain ⟨C, ⟨e⟩⟩ := hQ
      have hC : Group.IsSolvable ((forget₂ CommGrpCat GrpCat).obj C) :=
        Group.isSolvable_of_comm fun a b => mul_comm (G := C) a b
      have hinj : Function.Injective e.inv.hom :=
        Function.LeftInverse.injective (g := e.hom.hom) (fun s => GrpCat.hom_inv_apply e s)
      have hQs : Group.IsSolvable Q := Group.isSolvable_of_isSolvable_injective hinj
      exact Group.isSolvable_of_ker_le_range i.hom q.hom (hkr K Z Q i q hker)
  -- the derived series of a subgroup of the commutator subgroup
  have hsub : ∀ (A : type_of% X) (K : Subgroup A), K ≤ commutator A →
      ∀ m : ℕ, (derivedSeries K m).map K.subtype ≤ derivedSeries A (m + 1) := by
    intro A K hK m
    induction m with
    | zero =>
      intro x hx
      obtain ⟨y, -, rfl⟩ := Subgroup.mem_map.1 hx
      exact hK y.2
    | succ m ih =>
      change (⁅derivedSeries K m, derivedSeries K m⁆).map K.subtype ≤
        ⁅derivedSeries A (m + 1), derivedSeries A (m + 1)⁆
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih ih
  -- solvable implies categorically solvable, by induction on the derived length
  have dir2 : ∀ (n : ℕ) (A : type_of% X), derivedSeries A n = ⊥ →
      CategoricalSolvable AbelianQuotient A := by
    intro n
    induction n with
    | zero =>
      intro A hA
      have h1 : ∀ a : A, a = 1 := by
        intro a
        have ha : a ∈ derivedSeries A 0 := Subgroup.mem_top a
        rw [hA] at ha
        exact Subgroup.mem_bot.1 ha
      have hs : Subsingleton A := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
      exact CategoricalSolvable.zero (GrpCat.isZero_of_subsingleton A)
    | succ n ih =>
      intro A hA
      obtain ⟨φ, hφs, hφk⟩ : ∃ φ : A →* Abelianization A,
          Function.Surjective φ ∧ φ.ker = commutator A :=
        ⟨Abelianization.of, QuotientGroup.mk_surjective, Abelianization.ker_of A⟩
      have hKs : derivedSeries φ.ker n = ⊥ := by
        have h1 := hsub A φ.ker (le_of_eq hφk) n
        rw [hA, le_bot_iff] at h1
        exact (Subgroup.map_eq_bot_iff_of_injective _ φ.ker.subtype_injective).1 h1
      have hab : AbelianQuotient (GrpCat.of (Abelianization A)) :=
        Exists.intro (CommGrpCat.of (Abelianization A)) ⟨Iso.refl _⟩
      exact CategoricalSolvable.extension (GrpCat.ofHom φ.ker.subtype) (GrpCat.ofHom φ)
        (hkerincl A (GrpCat.of (Abelianization A)) φ)
        ((GrpCat.epi_iff_surjective _).2 hφs) hab (ih (GrpCat.of φ.ker) hKs)
  have dir2' : ∀ A : type_of% X, Group.IsSolvable A → CategoricalSolvable AbelianQuotient A := by
    intro A hA
    obtain ⟨n, hn⟩ := hA.solvable
    exact dir2 n A hn
  -- virtually solvable, forward direction
  have fwd : (∃ (K Q : type_of% X) (i : K ⟶ X) (q : X ⟶ Q),
      IsKernelInclusion i q ∧ Epi q ∧ Finite (GroupProbe ⟶ Q) ∧
        CategoricalSolvable AbelianQuotient K) →
      ∃ H : Subgroup X, H.FiniteIndex ∧ Group.IsSolvable H := by
    rintro ⟨K, Q, i, q, hker, -, hfin, hK⟩
    have hKs : Group.IsSolvable K := dir1 K hK
    have hQfin : Finite Q := by
      refine Finite.of_injective (fun g : Q =>
        (GrpCat.ofHom (FreeGroup.lift fun _ : PUnit => g) : GroupProbe ⟶ Q)) ?_
      intro g g' hgg
      have h : FreeGroup.lift (fun _ : PUnit => g) (FreeGroup.of PUnit.unit) =
          FreeGroup.lift (fun _ : PUnit => g') (FreeGroup.of PUnit.unit) :=
        congrArg (fun m : GroupProbe ⟶ Q => m.hom (FreeGroup.of PUnit.unit)) hgg
      exact (FreeGroup.lift_apply_of (f := fun _ : PUnit => g) (x := PUnit.unit)).symm.trans
        (h.trans FreeGroup.lift_apply_of)
    have hfi : q.hom.ker.FiniteIndex := inferInstance
    have hrs : Group.IsSolvable i.hom.range :=
      Group.isSolvable_of_surjective (f := i.hom.rangeRestrict) i.hom.rangeRestrict_surjective
    have hks : Group.IsSolvable q.hom.ker :=
      Group.isSolvable_of_isSolvable_injective
        (Subgroup.inclusion_injective (hkr K X Q i q hker))
    exact ⟨q.hom.ker, hfi, hks⟩
  -- virtually solvable, backward direction
  have bwd : (∃ H : Subgroup X, H.FiniteIndex ∧ Group.IsSolvable H) →
      ∃ (K Q : type_of% X) (i : K ⟶ X) (q : X ⟶ Q),
      IsKernelInclusion i q ∧ Epi q ∧ Finite (GroupProbe ⟶ Q) ∧
        CategoricalSolvable AbelianQuotient K := by
    rintro ⟨H, hH, hHs⟩
    obtain ⟨φ, hφs, hφk⟩ : ∃ φ : X →* X ⧸ H.normalCore,
        Function.Surjective φ ∧ φ.ker = H.normalCore :=
      ⟨QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _⟩
    have hle : φ.ker ≤ H := (le_of_eq hφk).trans H.normalCore_le
    have hks : Group.IsSolvable φ.ker :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
    have hQf : Finite (GroupProbe ⟶ GrpCat.of (X ⧸ H.normalCore)) :=
      Finite.of_injective
        (fun m : GroupProbe ⟶ GrpCat.of (X ⧸ H.normalCore) => m.hom (FreeGroup.of PUnit.unit))
        (fun m m' h => GrpCat.hom_ext (FreeGroup.ext_hom _ _ (fun _ => h)))
    exact ⟨GrpCat.of φ.ker, GrpCat.of (X ⧸ H.normalCore), GrpCat.ofHom φ.ker.subtype,
      GrpCat.ofHom φ, hkerincl X (GrpCat.of (X ⧸ H.normalCore)) φ,
      (GrpCat.epi_iff_surjective _).2 hφs, hQf, dir2' (GrpCat.of φ.ker) hks⟩
  exact ⟨⟨dir1 X, dir2' X⟩, ⟨fwd, bwd⟩⟩
