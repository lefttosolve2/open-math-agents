import OMAStatements.S_mo_63910

namespace Mo63910Proof

private def dualFinEquiv (R : Type*) [CommRing R] (n : ℕ) :
    Module.Dual R (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun φ i := φ (Pi.single i 1)
  invFun v :=
    { toFun := fun w => ∑ i : Fin n, v i * w i
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    ext i
    simp [Pi.single_apply]
  right_inv v := by
    ext i
    simp [Pi.single_apply]

private lemma exists_surj_fin {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] :
    ∃ (n : ℕ) (p : (Fin n → R) →ₗ[R] N), Function.Surjective p := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := N)
  refine ⟨n, (Finsupp.linearCombination R s).comp
    (Finsupp.linearEquivFunOnFinite R R (Fin n)).symm.toLinearMap, ?_⟩
  intro x
  have hx : x ∈ LinearMap.range (Finsupp.linearCombination R s) := by
    rw [Finsupp.range_linearCombination, hs]
    exact Submodule.mem_top
  obtain ⟨v, rfl⟩ := hx
  exact ⟨Finsupp.linearEquivFunOnFinite R R (Fin n) v, by simp⟩

private lemma dual_finite {R N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Module.Finite R (Module.Dual R N) := by
  obtain ⟨n, p, hp⟩ := exists_surj_fin (R := R) (N := N)
  let j : Module.Dual R N →ₗ[R] (Fin n → R) := (dualFinEquiv R n).toLinearMap.comp p.dualMap
  have hj : Function.Injective j := by
    intro φ ψ h
    have h' : p.dualMap φ = p.dualMap ψ := (dualFinEquiv R n).injective h
    ext x
    obtain ⟨v, rfl⟩ := hp x
    exact LinearMap.congr_fun h' v
  have hfg : (LinearMap.range j).FG := IsNoetherian.noetherian (LinearMap.range j)
  have hfin_range : Module.Finite R (LinearMap.range j) := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.equiv (LinearEquiv.ofInjective j hj).symm

private lemma dual_projective {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] :
    Module.Projective R (Module.Dual R N) := by
  obtain ⟨n, p, hp⟩ := exists_surj_fin (R := R) (N := N)
  obtain ⟨q, hpq⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hproj_dual_fin : Module.Projective R (Module.Dual R (Fin n → R)) :=
    Module.Projective.of_split (dualFinEquiv R n).toLinearMap (dualFinEquiv R n).symm.toLinearMap
      (by ext φ; simp)
  have hsplit : q.dualMap.comp p.dualMap = LinearMap.id := by
    ext φ x
    change φ (p (q x)) = φ x
    have hqx : p (q x) = x := LinearMap.congr_fun hpq x
    rw [hqx]
  exact Module.Projective.of_split p.dualMap q.dualMap hsplit

end Mo63910Proof

theorem OMA.solution : type_of% @OMA.S_mo_63910.main := by
  intro R M _ _ _ _ _
  have : Module.Finite R (Module.Dual R M) := Mo63910Proof.dual_finite
  have : Module.Finite R (Module.Dual R (Module.Dual R M)) := Mo63910Proof.dual_finite
  constructor
  · intro h1
    have : Module.FinitePresentation R (Module.Dual R M) := Module.finitePresentation_of_finite R (Module.Dual R M)
    have : Module.Projective R (Module.Dual R M) := Module.Flat.projective_of_finitePresentation
    have : Module.Projective R (Module.Dual R (Module.Dual R M)) := Mo63910Proof.dual_projective
    exact Module.Flat.of_projective
  · intro h2
    have : Module.FinitePresentation R (Module.Dual R (Module.Dual R M)) :=
      Module.finitePresentation_of_finite R (Module.Dual R (Module.Dual R M))
    have : Module.Projective R (Module.Dual R (Module.Dual R M)) :=
      Module.Flat.projective_of_finitePresentation
    have : Module.Projective R (Module.Dual R (Module.Dual R (Module.Dual R M))) :=
      Mo63910Proof.dual_projective
    have hsplit : ((Module.Dual.eval R M).dualMap).comp (Module.Dual.eval R (Module.Dual R M)) =
        LinearMap.id := by
      ext f x
      rfl
    have : Module.Projective R (Module.Dual R M) :=
      Module.Projective.of_split (Module.Dual.eval R (Module.Dual R M))
        (Module.Dual.eval R M).dualMap hsplit
    exact Module.Flat.of_projective
