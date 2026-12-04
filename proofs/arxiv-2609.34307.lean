import OMAStatements.S_arxiv_2609_34307
namespace OMA.X_arxiv_2609_34307
open OMA.S_arxiv_2609_34307

theorem descend {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [Module (MonoidAlgebra ℂ G) V] [IsScalarTower ℂ (MonoidAlgebra ℂ G) V]
    (H : Subgroup G) (χ : H →* ℂˣ) (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ (g : H) (v : V), f (MonoidAlgebra.single (g : G) (1 : ℂ) • v) = (χ g : ℂ) * f v)
    (P Q : Submodule (MonoidAlgebra ℂ G) V)
    (hP : ∀ x ∈ P, f x = 0) (y : V) (hyQ : y ∈ Q) (hy : f y ≠ 0) :
    HasPeriod (V := Q ⧸ P.comap Q.subtype) H χ := by
  let f' : Q →ₗ[ℂ] ℂ :=
    { toFun := fun x => f x.1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let W := P.comap Q.subtype
  have hker : W.restrictScalars ℂ ≤ LinearMap.ker f' := by
    intro x hx
    simp only [Submodule.restrictScalars_mem, W, Submodule.mem_comap, Submodule.subtype_apply] at hx
    simp only [LinearMap.mem_ker]
    exact hP _ hx
  let fbar : (Q ⧸ W) →ₗ[ℂ] ℂ :=
    ((W.restrictScalars ℂ).liftQ f' hker).comp
      (Submodule.Quotient.restrictScalarsEquiv ℂ W).symm.toLinearMap
  have hfbar : ∀ x : Q, fbar (Submodule.Quotient.mk x) = f x.1 := by
    intro x
    simp only [fbar, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
    rfl
  refine ⟨fbar, ?_, ?_⟩
  · intro h0
    have := hfbar ⟨y, hyQ⟩
    rw [h0] at this
    exact hy this.symm
  · intro g q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
    rw [← Submodule.Quotient.mk_smul, hfbar, hfbar, Submodule.coe_smul]
    exact hf g x.1

end OMA.X_arxiv_2609_34307

open OMA.X_arxiv_2609_34307 OMA.S_arxiv_2609_34307 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  intro G V _ _ _ _ _ H χ hfl hper
  obtain ⟨s, hs0, hs1⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfl
  refine ⟨s, hs0, hs1, ?_⟩
  obtain ⟨f, hf0, hf⟩ := hper
  let Pv : Fin (s.length + 1) → Prop := fun k => ∀ x ∈ s k, f x = 0
  have hP0 : Pv 0 := by
    intro x hx
    have : x ∈ s.head := hx
    rw [hs0, Submodule.mem_bot] at this
    rw [this, map_zero]
  have hPl : ¬ Pv (Fin.last s.length) := by
    intro h
    apply hf0
    ext x
    have : x ∈ s.last := by rw [hs1]; exact Submodule.mem_top
    exact h x this
  have hex : ∃ i : Fin s.length, Pv i.castSucc ∧ ¬ Pv i.succ := by
    by_contra hcon
    push Not at hcon
    apply hPl
    induction (Fin.last s.length) using Fin.induction with
    | zero => exact hP0
    | succ i ih => exact hcon i ih
  obtain ⟨i, hi, hni⟩ := hex
  refine ⟨i, ?_⟩
  simp only [Pv, not_forall] at hni
  obtain ⟨y, hyQ, hy⟩ := hni
  exact descend H χ f hf _ _ hi y hyQ hy
