import OMAStatements.S_mo_192033

/-!
A left coideal contains all left slices of every coproduct of its elements.
In finite-dimensional C*-algebras, a nonscalar unital star subalgebra
contains a nontrivial projection. Thus a single projection whose slices
generate the ambient star algebra rules out a proper left coideal containing it.
-/

open scoped TensorProduct

namespace OMA.R_mo_192033_R1

/-- The finite-dimensional spectral theorem supplies a nonzero projection
other than the unit in every nonscalar unital star subalgebra. -/
def H1 : Prop :=
  ∀ (A : Type) [NormedRing A] [StarRing A] [CStarRing A] [Algebra ℂ A] [StarModule ℂ A],
    Module.Finite ℂ A → (∀ (c : ℂ) (x : A), ‖c • x‖ = ‖c‖ * ‖x‖) →
    ∀ I : StarSubalgebra ℂ A, I ≠ ⊥ →
      ∃ p ∈ I, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1

/-- A noncocommutative finite-dimensional Hopf C*-algebra whose coproduct
slices generate the star algebra for each nontrivial projection. -/
def H2 : Prop :=
  ∃ (H : Type) (_ : NormedRing H) (_ : StarRing H) (_ : CStarRing H) (_ : HopfAlgebra ℂ H)
      (_ : StarModule ℂ H),
    Module.Finite ℂ H ∧
    (∀ (c : ℂ) (x : H), ‖c • x‖ = ‖c‖ * ‖x‖) ∧
    (∀ x : H, Coalgebra.comul (R := ℂ) (star x) = star (Coalgebra.comul (R := ℂ) x)) ∧
    (¬ Coalgebra.IsCocomm ℂ H) ∧
    ∀ p : H, IsStarProjection p → p ≠ 0 → p ≠ 1 →
      StarAlgebra.adjoin ℂ (Set.range fun f : H →ₗ[ℂ] ℂ =>
        TensorProduct.lid ℂ H (TensorProduct.map f (LinearMap.id : H →ₗ[ℂ] H)
          (Coalgebra.comul (R := ℂ) p))) = ⊤

private theorem slice_mem {H : Type} [Ring H] [StarRing H] [Algebra ℂ H] [StarModule ℂ H]
    (I : StarSubalgebra ℂ H) (f : H →ₗ[ℂ] ℂ) (z : H ⊗[ℂ] I) :
    TensorProduct.lid ℂ H (TensorProduct.map f (LinearMap.id : H →ₗ[ℂ] H)
      (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) I.subtype.toLinearMap z)) ∈ I := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.lid_tmul]
    change f x • (y : H) ∈ I
    exact I.smul_mem y.property (f x)
  | add x y hx hy =>
    simp only [map_add]
    exact I.toSubalgebra.add_mem hx hy

private theorem cocomm_of_group_algebra {H G : Type} [Ring H] [Bialgebra ℂ H] [Group G]
    (e : H ≃ₐc[ℂ] MonoidAlgebra ℂ G) : Coalgebra.IsCocomm ℂ H := by
  let g := e.toCoalgEquiv.toLinearEquiv
  let T := TensorProduct.congr g g
  have hmap (a : H) : T (Coalgebra.comul (R := ℂ) a) = Coalgebra.comul (R := ℂ) (e a) :=
    LinearMap.congr_fun e.toCoalgEquiv.map_comp_comul a
  constructor
  ext a
  change TensorProduct.comm ℂ H H (Coalgebra.comul a) = Coalgebra.comul a
  apply T.injective
  change TensorProduct.map g.toLinearMap g.toLinearMap (TensorProduct.comm ℂ H H (Coalgebra.comul a)) =
    T (Coalgebra.comul a)
  rw [TensorProduct.map_comm]
  change TensorProduct.comm ℂ _ _ (T (Coalgebra.comul a)) = T (Coalgebra.comul a)
  rw [hmap]
  exact Coalgebra.comm_comul ℂ (e a)

theorem main : H1 → H2 → type_of% @OMA.S_mo_192033.main := by
  intro h1 h2
  obtain ⟨H, _, _, _, _, _, hfin, hnorm, hstar, hnc, hgen⟩ := h2
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hfin, hnorm, hstar, ?_, ?_⟩
  · intro I hI
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · obtain ⟨p, hp, hproj, hp0, hp1⟩ := h1 H hfin hnorm I hbot
      obtain ⟨z, hz⟩ := hI p hp
      right
      apply top_unique
      rw [← hgen p hproj hp0 hp1]
      apply StarAlgebra.adjoin_le
      rintro _ ⟨f, rfl⟩
      rw [← hz]
      exact slice_mem I f z
  · rintro ⟨G, _, ⟨e⟩⟩
    exact hnc (cocomm_of_group_algebra e)

end OMA.R_mo_192033_R1
