import OMAStatements.S_mo_354088

namespace OMA.P_mo_354088

open scoped BigOperators NumberField

private noncomputable def evalBasis {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q]
    (d : ℕ) (v : Fin d → Q) : (Fin d → R) →ₗ[R] Q where
  toFun c := ∑ i : Fin d, c i • v i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

private lemma evalBasis_single {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q]
    (d : ℕ) (v : Fin d → Q) (i : Fin d) :
    evalBasis d v (Pi.single i (1 : R)) = v i := by
  simp [evalBasis, Pi.single_apply]

private lemma evalBasis_eq_self {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q]
    (d : ℕ) (φ : (Fin d → R) →ₗ[R] Q) (x : Fin d → R) :
    evalBasis d (fun i => φ (Pi.single i 1)) x = φ x := by
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : R) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [evalBasis, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]

private lemma surjective_evalBasis_iff {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q]
    (d : ℕ) (v : Fin d → Q) :
    Function.Surjective (evalBasis (R := R) d v) ↔ Submodule.span R (Set.range v) = ⊤ := by
  constructor
  · intro hsurj
    rw [eq_top_iff]
    rintro y _
    obtain ⟨c, rfl⟩ := hsurj y
    change ∑ i : Fin d, c i • v i ∈ Submodule.span R (Set.range v)
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem (Submodule.span R (Set.range v)) (c i)
        (Submodule.subset_span (Set.mem_range_self i))
  · intro hspan y
    have hy : y ∈ Submodule.span R (Set.range v) := by
      rw [hspan]
      trivial
    induction hy using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨i, rfl⟩
      exact ⟨Pi.single i 1, evalBasis_single d v i⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add _ _ _⟩
    | smul r _ _ ha =>
      obtain ⟨a, rfl⟩ := ha
      exact ⟨r • a, map_smul _ _ _⟩

private noncomputable def submoduleAutEquivGenTuples
    (R Q : Type) [CommRing R] [AddCommGroup Q] [Module R Q] (d : ℕ) :
    {N : Submodule R (Fin d → R) // Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)} × (Q ≃ₗ[R] Q) ≃
      {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} where
  toFun p :=
    let eN : ((Fin d → R) ⧸ p.1.1) ≃ₗ[R] Q := Classical.choice p.1.2
    let φ : (Fin d → R) →ₗ[R] Q := p.2.toLinearMap.comp (eN.toLinearMap.comp p.1.1.mkQ)
    let v : Fin d → Q := fun i => φ (Pi.single i 1)
    ⟨v, by
      rw [← surjective_evalBasis_iff (R := R)]
      have hφ_eq : evalBasis d v = φ := by
        apply LinearMap.ext
        intro x
        exact evalBasis_eq_self d φ x
      rw [hφ_eq]
      exact p.2.surjective.comp (eN.surjective.comp (Submodule.mkQ_surjective p.1.1))⟩
  invFun w :=
    let φ : (Fin d → R) →ₗ[R] Q := evalBasis d w.1
    have hsurj : Function.Surjective φ := (surjective_evalBasis_iff (R := R) d w.1).mpr w.2
    let N : Submodule R (Fin d → R) := LinearMap.ker φ
    let qφ : ((Fin d → R) ⧸ N) ≃ₗ[R] Q := φ.quotKerEquivOfSurjective hsurj
    have hN : Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q) := ⟨qφ⟩
    let eN : ((Fin d → R) ⧸ N) ≃ₗ[R] Q := Classical.choice hN
    ⟨⟨N, hN⟩, eN.symm.trans qφ⟩
  left_inv p := by
    rcases p with ⟨⟨N, hN⟩, ψ⟩
    let e₀ : ((Fin d → R) ⧸ N) ≃ₗ[R] Q := Classical.choice hN
    let φ₀ : (Fin d → R) →ₗ[R] Q := ψ.toLinearMap.comp (e₀.toLinearMap.comp N.mkQ)
    let v : Fin d → Q := fun i => φ₀ (Pi.single i 1)
    let φ : (Fin d → R) →ₗ[R] Q := evalBasis d v
    have hφ_eq : φ = φ₀ := by
      apply LinearMap.ext
      intro x
      exact evalBasis_eq_self d φ₀ x
    have hN_eq : LinearMap.ker φ = N := by
      rw [hφ_eq]
      ext x
      simp only [φ₀, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, ψ.map_eq_zero_iff, e₀.map_eq_zero_iff, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
    have hψ_aux : ∀ (M : Submodule R (Fin d → R)) (hM : M = N)
        (hM_ne : Nonempty (((Fin d → R) ⧸ M) ≃ₗ[R] Q))
        (q : ((Fin d → R) ⧸ M) ≃ₗ[R] Q),
        (∀ x, q (M.mkQ x) = φ₀ x) →
        (Classical.choice hM_ne).symm.trans q = ψ := by
      rintro M rfl hM_ne q hq
      apply LinearEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := (e₀.surjective.comp (Submodule.mkQ_surjective M)) y
      have heq : Classical.choice hM_ne = e₀ := rfl
      rw [heq, LinearEquiv.trans_apply, Function.comp_apply, e₀.symm_apply_apply]
      exact hq x
    refine Prod.ext (Subtype.ext hN_eq) (hψ_aux (LinearMap.ker φ) hN_eq _ _ fun x => ?_)
    exact (LinearMap.quotKerEquivOfSurjective_apply_mk φ _ x).trans (congrArg (· x) hφ_eq)
  right_inv w := by
    apply Subtype.ext
    ext i
    dsimp
    rw [LinearEquiv.symm_apply_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact evalBasis_single d w.1 i

/-- Count generating `d`-tuples of `Q = ∏ i, R / I i` by grouping them by kernel `N` (`R^d / N ≃ Q`)
and multiplying by `|Aut_R(Q)|`. -/
theorem solution_main : type_of% @OMA.S_mo_354088.main := by
  intro K _ _ d I _
  dsimp only
  let R := 𝓞 K
  let Q := (i : Fin d) → R ⧸ I i
  have hprod : Cardinal.mk
      ({N : Submodule R (Fin d → R) // Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)} × (Q ≃ₗ[R] Q)) =
      Cardinal.mk {N : Submodule R (Fin d → R) // Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)} *
        Cardinal.mk (Q ≃ₗ[R] Q) := by
    simp [Cardinal.mk_prod]
  exact hprod.symm.trans (Cardinal.mk_congr (submoduleAutEquivGenTuples R Q d))

end OMA.P_mo_354088

theorem OMA.solution : type_of% @OMA.S_mo_354088.main :=
  OMA.P_mo_354088.solution_main
