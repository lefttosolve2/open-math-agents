import OMAStatements.S_arxiv_2606_25641

open OMA.S_arxiv_2606_25641

private lemma primitiveFunctional {R : Type*} [CommRing R] {n : ℕ} {v : Fin n → R}
    (hv : Primitive v) : ∃ f : (Fin n → R) →ₗ[R] R, f v = 1 := by
  obtain ⟨i, u, hu⟩ := hv
  refine ⟨(↑(u⁻¹) : R) • LinearMap.proj i, ?_⟩
  change (↑(u⁻¹) : R) * v i = 1
  rw [← hu, Units.inv_mul]

private lemma primitiveOfFunctional {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    {v : Fin n → R} (f : (Fin n → R) →ₗ[R] R) (hf : f v = 1) : Primitive v := by
  classical
  change ∃ i, IsUnit (v i)
  by_contra! h
  have hSum : (∑ i : Fin n, v i * f (Pi.single i 1)) ∈ IsLocalRing.maximalIdeal R := by
    apply Submodule.sum_mem
    intro i _
    apply Ideal.mul_mem_right
    exact (IsLocalRing.mem_maximalIdeal (v i)).2 (h i)
  have hDecomp := congrArg f (pi_eq_sum_univ' v)
  simp only [map_sum, map_smul, smul_eq_mul, hf] at hDecomp
  rw [← hDecomp] at hSum
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hSum isUnit_one)

private lemma applyScalar {R : Type*} [CommRing R] {n : ℕ} {v : Fin n → R}
    {f : (Fin n → R) →ₗ[R] R} (hf : f v = 1) (r : R) : f (r • v) = r := by
  simp [hf]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨f, hf⟩ := primitiveFunctional hv
    let P := Submodule.span R {v}
    let e : R →ₗ[R] P := (LinearMap.id.smulRight ⟨v, Submodule.mem_span_singleton_self v⟩)
    have hLeft (r : R) : f (e r : Fin n → R) = r := applyScalar hf r
    have hRight (x : P) : e (f x) = x := by
      apply Subtype.ext
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
      change f (x : Fin n → R) • v = (x : Fin n → R)
      rw [← hr, applyScalar hf]
    exact ⟨⟨LinearEquiv.ofBijective e
      ⟨fun a b hab => by simpa only [hLeft] using congrArg (fun x : P => f x) hab,
        fun x => ⟨f x, hRight x⟩⟩⟩,
      _, LinearMap.isCompl_of_proj (f := e.comp f) hRight⟩
  · rintro P ⟨⟨e⟩, Q, hQ⟩
    let v : Fin n → R := e 1
    let f := e.symm.toLinearMap.comp (P.projectionOnto Q hQ)
    have hf : f v = 1 := by simp [v, f]
    refine ⟨v, primitiveOfFunctional f hf, ?_⟩
    apply le_antisymm
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (e 1).property
    · intro x hx
      refine Submodule.mem_span_singleton.mpr ⟨e.symm ⟨x, hx⟩, ?_⟩
      change (e.symm ⟨x, hx⟩) • ((e 1 : P) : Fin n → R) = x
      rw [← Submodule.coe_smul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  · intro v w hv hw
    obtain ⟨f, hf⟩ := primitiveFunctional hv
    obtain ⟨g, hg⟩ := primitiveFunctional hw
    constructor
    · intro heq
      have hwv : w ∈ Submodule.span R {v} := heq.symm ▸ Submodule.mem_span_singleton_self w
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hwv
      have hrUnit : IsUnit r := by
        have hMul : r * g v = 1 := by rw [← smul_eq_mul, ← map_smul, hr, hg]
        exact IsUnit.of_mul_eq_one (g v) hMul
      obtain ⟨u, hu⟩ := hrUnit
      refine ⟨u, by simpa only [hu] using hr, fun u' hu' => Units.ext ?_⟩
      rw [hu, ← applyScalar hf (u' : R), hu', ← hr, applyScalar hf]
    · rintro ⟨u, rfl, _⟩
      apply le_antisymm <;> apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      · exact Submodule.mem_span_singleton.mpr ⟨↑u⁻¹, by simp [smul_smul]⟩
      · exact Submodule.mem_span_singleton.mpr ⟨↑u, rfl⟩
