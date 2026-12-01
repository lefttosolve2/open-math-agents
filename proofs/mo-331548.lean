import OMAStatements.S_mo_331548

-- Problem: Finite dimensionality of fibers of etale ring map
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_331548.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open scoped TensorProduct

namespace MO331548

theorem finiteCover (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] :
    ∃ s : Finset B, Ideal.span (s : Set B) = ⊤ ∧
      ∀ g ∈ s, Algebra.IsStandardEtale A (Localization.Away g) := by
  classical
  let U : Set B := {g | Algebra.IsStandardEtale A (Localization.Away g)}
  have hU : Ideal.span U = ⊤ := by
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    let : Q.IsPrime := hQ.isPrime
    obtain ⟨g, hg, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
    exact hg (hle (Ideal.subset_span (show g ∈ U from hstd)))
  obtain ⟨s, hs, hspan⟩ := (Ideal.span_eq_top_iff_finite U).mp hU
  exact ⟨s, hspan, fun _ hg ↦ hs hg⟩

theorem fieldChart {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (P : StandardEtalePresentation K S) :
    Module.Finite K S ∧ Module.finrank K S ≤ P.f.natDegree := by
  let R := AdjoinRoot P.f
  let g : R := AdjoinRoot.mk P.f P.g
  let : Module.Finite K R := P.monic_f.finite_adjoinRoot
  let : IsArtinianRing R := IsArtinianRing.of_finite K R
  let e : S ≃ₐ[K] Localization.Away g := P.equivRing.trans P.P.equivAwayAdjoinRoot
  let h : R →ₗ[K] S :=
    e.symm.toLinearEquiv.toLinearMap.comp (IsScalarTower.toAlgHom K R (Localization.Away g)).toLinearMap
  have hh : Function.Surjective h := e.symm.surjective.comp
    (IsArtinianRing.localization_surjective (Submonoid.powers g) (Localization.Away g))
  refine ⟨Module.Finite.of_surjective h hh,
    (LinearMap.finrank_le_finrank_of_surjective hh).trans_eq ?_⟩
  exact (AdjoinRoot.powerBasis' P.monic_f).finrank

theorem chartBaseChange {A S K : Type*} [CommRing A] [CommRing S] [Field K]
    [Algebra A S] [Algebra A K] (P : StandardEtalePresentation A S) :
    Module.Finite K (K ⊗[A] S) ∧ Module.finrank K (K ⊗[A] S) ≤ P.f.natDegree := by
  let Q : StandardEtalePresentation K (K ⊗[A] S) := P.baseChange
  obtain ⟨h, hd⟩ := fieldChart Q
  exact ⟨h, hd.trans (show (P.f.map (algebraMap A K)).natDegree ≤ P.f.natDegree from
    Polynomial.natDegree_map_le)⟩

theorem coverFinrank {A B K I : Type*} [CommRing A] [CommRing B] [Field K]
    [Algebra A B] [Algebra A K] [Fintype I] (g : I → B)
    (hg : Ideal.span (Set.range g) = ⊤)
    [∀ i : I, Module.Finite K (K ⊗[A] Localization.Away (g i))] :
    Module.Finite K (K ⊗[A] B) ∧
      Module.finrank K (K ⊗[A] B) ≤ ∑ i, Module.finrank K (K ⊗[A] Localization.Away (g i)) := by
  classical
  let j : B →+* K ⊗[A] B := (Algebra.TensorProduct.includeRight (R := A) (A := K)).toRingHom
  have hj : Ideal.span (j '' Set.range g) = ⊤ := by
    rw [← Ideal.map_span, hg, Ideal.map_top]
  let e (i : I) := (IsLocalization.Away.tensorProductEquivTMulRight A K (g i)
    (Localization.Away (g i))).toLinearEquiv
  let d : (K ⊗[A] B) →ₗ[K] (∀ i, K ⊗[A] Localization.Away (g i)) :=
    LinearMap.pi fun i ↦ (e i).symm.toLinearMap.comp
      (IsScalarTower.toAlgHom K (K ⊗[A] B) (Localization.Away (j (g i)))).toLinearMap
  have hd : Function.Injective d := by
    intro x y he
    apply Localization.algebraMap_injective_of_span_eq_top _ hj
    funext a
    rcases a with ⟨_, _, ⟨i, rfl⟩, rfl⟩
    exact (e i).symm.injective (congrFun he i)
  let (i : I) : Module.Free K (K ⊗[A] Localization.Away (g i)) := by
    apply Module.Free.of_divisionRing
  exact ⟨Module.Finite.of_injective d hd,
    (LinearMap.finrank_le_finrank_of_injective hd).trans_eq (Module.finrank_pi_fintype K)⟩

theorem uniformBound (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] :
    ∃ N : ℕ, ∀ P : PrimeSpectrum A,
      Module.rank P.asIdeal.ResidueField (P.asIdeal.Fiber B) ≤ N := by
  classical
  obtain ⟨s, hs, hstd⟩ := finiteCover A B
  let T (i : s) : StandardEtalePresentation A (Localization.Away i.val) :=
    (hstd i.val i.property).nonempty_standardEtalePresentation.some
  refine ⟨∑ i : s, (T i).f.natDegree, ?_⟩
  intro P
  let K := P.asIdeal.ResidueField
  let (i : s) : Module.Finite K (K ⊗[A] Localization.Away i.val) :=
    (chartBaseChange (K := K) (T i)).1
  have hspan : Ideal.span (Set.range (fun i : s ↦ i.val)) = ⊤ := by
    have heq : Set.range (fun i : s ↦ i.val) = (s : Set B) := by
      ext g
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.property, fun h ↦ ⟨⟨g, h⟩, rfl⟩⟩
    rw [heq, hs]
  obtain ⟨hfinite, hd⟩ := coverFinrank (A := A) (K := K) (fun i : s ↦ i.val) hspan
  have hb : Module.finrank K (K ⊗[A] B) ≤ ∑ i : s, (T i).f.natDegree :=
    hd.trans (Finset.sum_le_sum fun i _ ↦ (chartBaseChange (K := K) (T i)).2)
  change Module.rank K (K ⊗[A] B) ≤ _
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hb

end MO331548

theorem OMA.solution : type_of% @OMA.S_mo_331548.main := by
  intro A B _ _ f hf
  let : Algebra A B := f.toAlgebra
  let : Algebra.Etale A B := hf.toAlgebra
  obtain ⟨N, hN⟩ := MO331548.uniformBound A B
  refine ⟨⟨N, ?_⟩, (ciSup_le' hN).trans_lt Cardinal.natCast_lt_aleph0⟩
  rintro _ ⟨P, rfl⟩
  exact hN P
