import OMAStatements.S_mo_419729

open OMA.S_mo_419729

private noncomputable def evaluation {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (w : KaehlerDifferential k A) : Velocity (k := k) A where
  eval := fun _ _ _ D => D w
  naturality := by intros; rfl

private theorem represented {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (w : Velocity (k := k) A) {M : Type u} [AddCommGroup M] [Module A M]
    (D : KaehlerDifferential k A →ₗ[A] M) : w.eval M D = D (w.eval _ LinearMap.id) := by
  simpa using w.naturality _ M LinearMap.id D

private theorem reconstruct {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (w : Velocity (k := k) A) : evaluation (w.eval _ LinearMap.id) = w := by
  cases w with
  | mk ev hn =>
    unfold evaluation
    congr
    funext M inst₁ inst₂ D
    exact (hn _ M LinearMap.id D).symm

theorem OMA.solution : type_of% @OMA.S_mo_419729.main := by
  intro k _ F
  let forward (J : JetSplitting F) : Ehresmann F :=
    ⟨fun i a b => evaluation (J.val i a b), J.property⟩
  let backward (H : Ehresmann F) : JetSplitting F := by
    refine ⟨fun i a b => (H.val i a b).eval _ LinearMap.id, ?_⟩
    intro i j h a b
    convert H.property i j h a b using 1
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    letI : Algebra (R F i) (R F j) := (baseMap F h).toRingHom.toAlgebra
    letI : IsScalarTower k (R F i) (R F j) :=
      IsScalarTower.of_algebraMap_eq fun z => ((baseMap F h).commutes z).symm
    exact (represented (H.val i c b) (KaehlerDifferential.map k k (R F i) (R F j))).symm
  refine ⟨⟨forward, backward, fun J => Subtype.ext rfl, ?_⟩, ?_, ?_⟩
  · intro H
    apply Subtype.ext
    funext i a b
    exact reconstruct (H.val i a b)
  · intros
    rfl
  · intro J i f s a
    simp only [covariant, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_sub, Finset.smul_sum,
      smul_smul]
    abel
