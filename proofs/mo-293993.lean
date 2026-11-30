import OMAStatements.S_mo_293993

namespace LengthAux

open scoped Pointwise TensorProduct
open Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma length_quot_eq_add (A B : Submodule R M) (h : A ≤ B) :
    Module.length R (M ⧸ A) =
      Module.length R (B ⧸ A.comap B.subtype) + Module.length R (M ⧸ B) := by
  let f := A.mkQ.comp B.subtype
  have hker : LinearMap.ker f = A.comap B.subtype := by simp [f, LinearMap.ker_comp]
  have hrange : LinearMap.range f = B.map A.mkQ := by
    simp [f, LinearMap.range_comp, range_subtype]
  let e : (B ⧸ A.comap B.subtype) ≃ₗ[R] (B.map A.mkQ : Submodule R (M ⧸ A)) :=
    (quotEquivOfEq _ _ hker.symm).trans
      (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
  let C := B.map A.mkQ
  have he := (quotientQuotientEquivQuotient A B h).length_eq
  rw [e.length_eq, ← he]
  exact Module.length_eq_add_of_exact C.subtype C.mkQ C.subtype_injective
    C.mkQ_surjective (LinearMap.exact_subtype_mkQ C)

lemma length_finite_torsion [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Module.Finite R M] (ht : Module.IsTorsion R M) :
    Module.length R M ≠ ⊤ := by
  obtain ⟨d, ha, hd⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  have ht' : Module.IsTorsionBy R M d :=
    fun x => Module.isTorsionBySet_annihilator_top R M (x := x) (a := ⟨d, ha⟩)
  let A := Ideal.span ({d} : Set R)
  have hA' : Module.IsTorsionBySet R M A :=
    (Module.isTorsionBySet_span_singleton_iff (R := R) (M := M) d).mpr ht'
  let : Module (R ⧸ A) M := hA'.module
  let : IsScalarTower R (R ⧸ A) M := hA'.isScalarTower
  let : Module.Finite (R ⧸ A) M := Module.Finite.of_restrictScalars_finite R _ M
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (R ⧸ A) M
  have hA : IsFiniteLength R (R ⧸ A) := isFiniteLength_quotient_span_singleton R hd
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hA
  have : IsArtinian R M := isArtinian_of_surjective _ (f.restrictScalars R) hf
  exact Module.length_ne_top

lemma scalar_comap (a : R) (F : Submodule R M) :
    (a • F).comap F.subtype = a • (⊤ : Submodule R F) := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨⟨y, hy⟩, mem_top, Subtype.ext hxy⟩
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, y.prop, rfl⟩

/-- Compare the two length decompositions of the quotient by aF. -/
lemma length_mod_scalar_eq [IsDomain R] [Module.IsTorsionFree R M]
    (a : R) (ha : a ≠ 0) (F : Submodule R M)
    (hF : Module.length R (M ⧸ F) ≠ ⊤) :
    Module.length R (M ⧸ (a • (⊤ : Submodule R M))) =
      Module.length R (F ⧸ (a • (⊤ : Submodule R F))) := by
  let A := a • F
  let B := a • (⊤ : Submodule R M)
  have hAF : A ≤ F := by
    rintro _ ⟨x, hx, rfl⟩
    exact F.smul_mem a hx
  have hAB : A ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, mem_top, rfl⟩
  let f : M →ₗ[R] M := a • LinearMap.id
  have hf : Function.Injective f := smul_right_injective M ha
  let e : M ≃ₗ[R] B := (LinearEquiv.ofTop _ rfl).symm.trans
    (Submodule.equivMapOfInjective f hf ⊤)
  have hmap : F.map (e : M →ₗ[R] B) = A.comap B.subtype := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, Subtype.ext hxy⟩
  have eq₁ := length_quot_eq_add A F hAF
  have eq₂ := length_quot_eq_add A B hAB
  rw [scalar_comap a F] at eq₁
  rw [← (Submodule.Quotient.equiv F _ e hmap).length_eq] at eq₂
  apply ENat.add_left_injective_of_ne_top hF
  change Module.length R (M ⧸ B) + Module.length R (M ⧸ F) =
    Module.length R (F ⧸ (a • (⊤ : Submodule R F))) + Module.length R (M ⧸ F)
  rw [add_comm (Module.length R (M ⧸ B)), ← eq₂, eq₁]

lemma span_scalar_top (a : R) :
    (a • (⊤ : Submodule R R)) = (Ideal.span ({a} : Set R) : Submodule R R) := by
  ext x
  change (∃ y : R, y ∈ (⊤ : Submodule R R) ∧ a * y = x) ↔ x ∈ Ideal.span ({a} : Set R)
  rw [Ideal.mem_span_singleton]
  simp [dvd_def, eq_comm]

lemma length_mod_scalar_of_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι R M) (a : R) :
    Module.length R (M ⧸ (a • (⊤ : Submodule R M))) =
      (Fintype.card ι : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
  classical
  let P : Submodule R (ι → R) :=
    Submodule.pi Set.univ fun _ => (Ideal.span ({a} : Set R) : Submodule R R)
  have hmap : (a • (⊤ : Submodule R M)).map (b.equivFun : M →ₗ[R] (ι → R)) = P := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      intro i _
      change b.equivFun (a • x) i ∈ (Ideal.span ({a} : Set R) : Submodule R R)
      rw [map_smul, ← span_scalar_top]
      exact ⟨b.equivFun x i, mem_top, rfl⟩
    · intro hv
      have h i : ∃ y : R, a * y = v i := by
        have hi := hv i (Set.mem_univ i)
        rw [← span_scalar_top] at hi
        obtain ⟨y, _, hy⟩ := hi
        exact ⟨y, hy⟩
      choose w hw using h
      refine ⟨a • b.equivFun.symm w, ⟨b.equivFun.symm w, mem_top, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, map_smul, LinearEquiv.apply_symm_apply]
      exact funext hw
  rw [(Submodule.Quotient.equiv _ P b.equivFun hmap).length_eq,
    (Submodule.quotientPi (fun _ : ι => (Ideal.span ({a} : Set R) : Submodule R R))).length_eq]
  simp [Module.length_pi_of_fintype, nsmul_eq_mul]

lemma length_mod_scalar_finite [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Module.IsTorsionFree R M] [Module.Finite R M] (a : R) (ha : a ≠ 0) :
    Module.length R (M ⧸ (a • (⊤ : Submodule R M))) =
      (Module.finrank R M : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
  classical
  obtain ⟨s, hs, hi⟩ := exists_set_linearIndependent_of_isDomain R M
  let F : Submodule R M := span R (Set.range (Subtype.val : s → M))
  let b : Module.Basis s R F := Module.Basis.span hi
  have hr : Module.rank R F = Module.rank R M := b.mk_eq_rank''.symm.trans hs
  have hz : Module.rank R (M ⧸ F) = 0 := by
    have h := rank_quotient_add_rank_of_isDomain F
    rw [hr] at h
    apply (Cardinal.add_right_inj_of_lt_aleph0 (Module.rank_lt_aleph0 R M)).mp
    simpa using h
  let : Finite s := Cardinal.lt_aleph0_iff_finite.mp (hs.symm ▸ Module.rank_lt_aleph0 R M)
  let := Fintype.ofFinite s
  rw [length_mod_scalar_eq a ha F (length_finite_torsion (Module.rank_eq_zero_iff_isTorsion.mp hz)),
    length_mod_scalar_of_basis b a, ← Module.finrank_eq_card_basis b]
  rw [Module.finrank, hr]
  rfl

lemma length_mod_scalar_general [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Module.IsTorsionFree R M]
    (a : R) (ha : a ≠ 0) (hfin : Module.rank R M < Cardinal.aleph0) :
    Module.length R (M ⧸ (a • (⊤ : Submodule R M))) ≤
      (Module.finrank R M : ℕ∞) * Module.length R (R ⧸ Ideal.span ({a} : Set R)) := by
  classical
  let A := a • (⊤ : Submodule R M)
  let Y := M ⧸ A
  rw [Module.length_eq_height]
  apply Order.height_le_iff.mpr
  intro p _
  -- One lift for each strict step suffices to retain the whole chain.
  have hw (i : Fin p.length) : ∃ x : M, A.mkQ x ∈ p i.succ ∧ A.mkQ x ∉ p i.castSucc := by
    have hne : ¬ p i.succ ≤ p i.castSucc := (p.step i).not_ge
    obtain ⟨y, hy₁, hy₂⟩ := SetLike.not_le_iff_exists.mp hne
    obtain ⟨x, rfl⟩ := A.mkQ_surjective y
    exact ⟨x, hy₁, hy₂⟩
  choose w hw using hw
  let N := span R (Set.range w)
  have : Module.Finite R N := Module.Finite.span_of_finite R (Set.finite_range w)
  let B := a • (⊤ : Submodule R N)
  let f : (N ⧸ B) →ₗ[R] Y := B.mapQ A N.subtype (by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨(x : M), mem_top, rfl⟩)
  have hs (i : Fin p.length) : (p i.castSucc).comap f < (p i.succ).comap f := by
    refine lt_of_le_not_ge (comap_mono (p.step i).le) ?_
    intro h
    let z : N := ⟨w i, subset_span (Set.mem_range_self i)⟩
    exact (hw i).2 (h (show B.mkQ z ∈ (p i.succ).comap f from (hw i).1))
  let q : LTSeries (Submodule R (N ⧸ B)) :=
    { length := p.length
      toFun := fun i => (p i).comap f
      step := hs }
  have hq : (p.length : ℕ∞) ≤ Module.length R (N ⧸ B) := by
    rw [Module.length_eq_height]
    exact Order.length_le_height (p := q) le_top
  refine hq.trans ?_
  rw [length_mod_scalar_finite a ha]
  gcongr
  exact Module.finrank_le_finrank_of_rank_le_rank (by simpa using Submodule.rank_le N) hfin

end LengthAux

open LengthAux in
open scoped TensorProduct Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_293993.main := by
  intro R M _ _ _ _ _ _ _ hdim a ha
  let : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simp [hdim])
  have hloc := IsLocalizedModule.lift_rank_eq (nonZeroDivisors R)
    (TensorProduct.mk R (FractionRing R) M 1) le_rfl
  rw [← IsFractionRing.rank_right_eq R (FractionRing R)] at hloc
  have hfin : Module.rank R M < Cardinal.aleph0 := by
    have h := Module.rank_lt_aleph0 (FractionRing R) (FractionRing R ⊗[R] M)
    have hl := Cardinal.lift_lt_aleph0.mpr h
    rw [hloc] at hl
    exact Cardinal.lift_lt_aleph0.mp hl
  have hf : Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) = Module.finrank R M := by
    simpa [Module.finrank] using congrArg Cardinal.toNat hloc
  rw [hf]
  exact length_mod_scalar_general a ha hfin
