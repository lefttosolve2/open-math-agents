import OMAStatements.S_mo_60883
import Mathlib

-- Problem: mo-60883
-- Upstream: https://mathoverflow.net/questions/60883
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_60883.main := by
  intro d M N _ _ _ _ _ _ _ _ _ _ p f hf hloc
  have key : ∀ {R : Type} [CommRing R] (ev : R →+* ℂ) (a b : R), ev a = 0 → ev b = 0 →
      (((R × R) ⧸ Submodule.span R ({(-b, a)} : Set (R × R))) ≃ₗ[R] R) → False := by
    intro R _ ev a b ha hb e
    let φ : R × R →ₗ[R] R := e.toLinearMap.comp (Submodule.mkQ _)
    have hφ : ∀ u v : R, φ (u, v) = u * φ (1, 0) + v * φ (0, 1) := by
      intro u v
      have : ((u, v) : R × R) = u • ((1 : R), (0 : R)) + v • ((0 : R), (1 : R)) := by
        ext <;> simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨⟨s, t⟩, hst⟩ : ∃ w, φ w = 1 := by
      obtain ⟨q, hq⟩ := e.surjective 1
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨w, hq⟩
    have hker : φ (φ (0, 1), -φ (1, 0)) = 0 := by
      rw [hφ]; ring
    have hmem : ((φ (0, 1), -φ (1, 0)) : R × R) ∈ Submodule.span R ({(-b, a)} : Set (R × R)) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      apply e.injective
      simpa [φ] using hker
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 : c * -b = φ (0, 1) := congrArg Prod.fst hc
    have h2 : c * a = -φ (1, 0) := congrArg Prod.snd hc
    rw [hφ] at hst
    have h3 : φ (1, 0) = -(c * a) := by rw [h2]; ring
    rw [h3, ← h1] at hst
    have := congrArg ev hst
    simp [ha, hb] at this
  refine ⟨fun y => Submodule.span ℂ {OMA.S_mo_60883.centeredCoordinates p f y}, ?_, ?_⟩
  · intro x
    exact Submodule.subset_span rfl
  · intro x
    refine ⟨⊤, trivial, ⟨fun y => OMA.S_mo_60883.centeredCoordinates p f y.1.1,
      (OMA.S_mo_60883.smoothCenteredCoordinates p f hf).contMDiff.comp contMDiff_subtype_val⟩, ?_⟩
    intro y
    refine ⟨?_, rfl⟩
    intro h0
    obtain ⟨e⟩ := hloc y.1
    refine key (smoothSheafCommRing.eval (OMA.S_mo_60883.realModel d) (modelWithCornersSelf ℝ ℂ) M ℂ y.1.1) _ _ ?_ ?_ e
    · exact (smoothSheafCommRing.eval_germ _ _ _ _).trans (congrArg Prod.fst h0)
    · exact (smoothSheafCommRing.eval_germ _ _ _ _).trans (congrArg Prod.snd h0)
