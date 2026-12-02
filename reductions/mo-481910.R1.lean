import OMAStatements.S_mo_481910

namespace OMA.R_mo_481910_R1
open Module Set OMA.S_mo_481910

/-- On a normalizer-stable irreducible open of frames the fiber has constant
dimension and contains no regular line. Its containment in each fixed root
hyperplane is closed there. The finite collection consists of ambient
extensions of the roots on T. -/
def H1 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] (U : Submodule ℂ L),
    finrank ℂ U + LieAlgebra.rank ℂ L ≤ finrank ℂ L →
    ∃ (T : LieSubalgebra ℂ L) (_ : T.IsCartanSubalgebra)
      (O : Set (adjGroup L)) (roots : Finset (L →ₗ[ℂ] ℂ)),
      ∃ _ : TopologicalSpace O, Nonempty O ∧ IrreducibleSpace O ∧
      (∀ (g : adjGroup L), g ∈ O → ∀ w : adjGroup L,
        (∀ x : L, x ∈ T ↔ (w : L ≃ₗ[ℂ] L) x ∈ T) → g * w ∈ O) ∧
      (∀ a ∈ roots, ∃ x ∈ T, a x ≠ 0) ∧
      (∀ (p : O) (x : L), x ∈ fiber U T p.val.val → ∃ a ∈ roots, a x = 0) ∧
      (∀ a ∈ roots, IsClosed {p : O | fiber U T p.val.val ≤ LinearMap.ker a})

/-- Standard Cartan facts and the essentiality of every nonzero covector
orbit under the Weyl group, stated using representatives in the normalizer. -/
def H2 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] (T : LieSubalgebra ℂ L), T.IsCartanSubalgebra →
    finrank ℂ T.toSubmodule = LieAlgebra.rank ℂ L ∧
    (∀ g : adjGroup L, ∃ C : LieSubalgebra ℂ L, C.IsCartanSubalgebra ∧
      C.toSubmodule = T.toSubmodule.map g.val.toLinearMap) ∧
    (∀ (a : L →ₗ[ℂ] ℂ), (∃ x ∈ T, a x ≠ 0) → ∀ x ∈ T, x ≠ 0 →
      ∃ w : adjGroup L, (∀ y : L, y ∈ T ↔ w.val y ∈ T) ∧ a (w.val x) ≠ 0)

theorem one_hyperplane {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (R : Finset (V →ₗ[ℂ] ℂ))
    (cover : ∀ x ∈ S, ∃ a ∈ R, a x = 0) : ∃ a ∈ R, S ≤ LinearMap.ker a := by
  classical
  let P (a : R) : Submodule ℂ S := (LinearMap.ker a.val).comap S.subtype
  have hc : (⋃ a : R, (P a : Set S)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨a, ha, hx⟩ := cover x x.2
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hx⟩
  obtain ⟨a,ha⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
  refine ⟨a.val,a.2,fun x hx => ?_⟩
  have hmem : (⟨x,hx⟩ : S) ∈ P a := by rw [ha]; trivial
  exact hmem

theorem same_hyperplane {P A : Type} [TopologicalSpace P] [IrreducibleSpace P]
    (R : Finset A) (Z : A → Set P) (closed : ∀ a ∈ R, IsClosed (Z a))
    (cover : ∀ p, ∃ a ∈ R, p ∈ Z a) : ∃ a ∈ R, ∀ p, p ∈ Z a := by
  classical
  have h := isIrreducible_iff_sUnion_isClosed.mp (IrreducibleSpace.isIrreducible_univ (X := P))
  obtain ⟨s, hs, hu⟩ := h (R.image Z) (by
    rintro s hs; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs; exact closed a ha) (by
    intro p _; obtain ⟨a,ha,hp⟩ := cover p
    exact mem_sUnion.mpr ⟨Z a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hp⟩)
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨a,ha,fun p => hu (mem_univ p)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_481910.main := by
  intro chart weyl L _ _ _ _ U
  constructor
  · rintro ⟨T,hT,h⟩
    rw [← (weyl L T hT).1]
    exact Submodule.finrank_add_finrank_le_of_disjoint h
  · intro hdim
    obtain ⟨T,hT,O,R,topo,pt,irred,stable,proper,cover,closed⟩ := chart L U hdim
    letI : TopologicalSpace O := topo
    have : IrreducibleSpace O := irred
    let Z (a : L →ₗ[ℂ] ℂ) : Set O := {p | fiber U T p.val.val ≤ LinearMap.ker a}
    obtain ⟨a,ha,allp⟩ := same_hyperplane R Z closed
      (fun p => one_hyperplane _ R (cover p))
    obtain ⟨p⟩ := pt
    obtain ⟨C,hC,hmap⟩ := (weyl L T hT).2.1 p.val
    refine ⟨C,hC,Submodule.disjoint_def.mpr ?_⟩
    intro y hy hCy
    rw [hmap] at hCy
    obtain ⟨x,hx,rfl⟩ := hCy
    suffices x = 0 by simp [this]
    by_contra hn
    obtain ⟨w,hw,hnz⟩ := (weyl L T hT).2.2 a (proper a ha) x hx hn
    have hwi : ∀ z : L, z ∈ T ↔ (w⁻¹ : adjGroup L).val z ∈ T := by
      intro z
      simpa using (hw ((w⁻¹ : adjGroup L).val z)).symm
    let q : O := ⟨p.val * w⁻¹, stable p.val p.2 w⁻¹ hwi⟩
    have hfx : w.val x ∈ fiber U T q.val.val := by
      constructor
      · exact (hw x).mp hx
      · change (p.val.val (((w.val).symm) (w.val x))) ∈ U
        simpa using hy
    exact hnz ((allp q) hfx)
end OMA.R_mo_481910_R1
