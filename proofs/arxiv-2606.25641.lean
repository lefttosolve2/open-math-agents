import OMAStatements.S_arxiv_2606_25641

open OMA.S_arxiv_2606_25641

namespace OMA.X_arxiv_2606_25641

variable {R : Type*} [CommRing R] {n : ℕ}

lemma exists_functional {v : Fin n → R} (hv : Primitive v) :
    ∃ f : (Fin n → R) →ₗ[R] R, f v = 1 := by
  obtain ⟨i, u, hu⟩ := hv
  refine ⟨(↑u⁻¹ : R) • LinearMap.proj i, ?_⟩
  change (↑u⁻¹ : R) * v i = 1
  rw [← hu, Units.inv_mul]

lemma primitive_of_functional [IsLocalRing R] {v : Fin n → R}
    (f : (Fin n → R) →ₗ[R] R) (hf : f v = 1) : Primitive v := by
  by_contra! h
  change ¬ ∃ i : Fin n, IsUnit (v i) at h
  push Not at h
  let m := IsLocalRing.maximalIdeal R
  have hm (i : Fin n) : v i ∈ m :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (h i))
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
    ext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply, Pi.smul_apply]
  have hsum : f v ∈ m := by
    rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact m.sum_mem fun i _ => Ideal.mul_mem_right _ _ (hm i)
  rw [hf] at hsum
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hsum isUnit_one)

lemma mul_smul_cancel {v : Fin n → R} (f : (Fin n → R) →ₗ[R] R) (hf : f v = 1) (x : R) :
    f (x • v) = x := by simp [map_smul, hf]

lemma line_of_primitive {v : Fin n → R} (hv : Primitive v) :
    ProjectiveLine (Submodule.span R {v}) := by
  obtain ⟨f, hf⟩ := exists_functional hv
  let g : R →ₗ[R] Fin n → R := LinearMap.toSpanSingleton R _ v
  have hg : Function.Injective g := by
    intro a b hab
    have h := congrArg f hab
    change f (a • v) = f (b • v) at h
    rwa [mul_smul_cancel f hf, mul_smul_cancel f hf] at h
  have he : LinearMap.range g = Submodule.span R {v} := LinearMap.range_toSpanSingleton v
  let e : R ≃ₗ[R] Submodule.span R {v} :=
    (LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ he)
  refine ⟨⟨e⟩, LinearMap.ker (e.toLinearMap ∘ₗ f), LinearMap.isCompl_of_proj ?_⟩
  intro x
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
  have hx : x = e r := Subtype.ext hr.symm
  rw [hx]
  change e (f (r • v)) = e r
  rw [mul_smul_cancel f hf]

lemma primitive_generator [IsLocalRing R] (P : Submodule R (Fin n → R)) (hP : ProjectiveLine P) :
    ∃ v, Primitive v ∧ Submodule.span R {v} = P := by
  obtain ⟨⟨e⟩, Q, hPQ⟩ := hP
  let v : Fin n → R := e 1
  let f : (Fin n → R) →ₗ[R] R := e.symm.toLinearMap ∘ₗ P.projectionOnto Q hPQ
  have hf : f v = 1 := by
    change e.symm (P.projectionOnto Q hPQ ↑(e 1)) = 1
    rw [Submodule.projectionOnto_apply_left hPQ, e.symm_apply_apply]
  refine ⟨v, primitive_of_functional f hf, le_antisymm ?_ ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (e 1).property
  · intro w hw
    obtain ⟨r, hr⟩ := e.surjective ⟨w, hw⟩
    refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
    change r • (↑(e 1) : Fin n → R) = w
    have ha : r • e 1 = ⟨w, hw⟩ := by
      rw [← e.map_smul, smul_eq_mul, mul_one, hr]
    exact congrArg Subtype.val ha

lemma unique_unit {v w : Fin n → R} (hv : Primitive v) :
    (Submodule.span R {v} = Submodule.span R {w} ↔ ∃! u : Rˣ, (u : R) • v = w) := by
  obtain ⟨f, hf⟩ := exists_functional hv
  constructor
  · intro h
    have hw : w ∈ Submodule.span R {v} := h.symm ▸ Submodule.mem_span_singleton_self w
    have hv' : v ∈ Submodule.span R {w} := h ▸ Submodule.mem_span_singleton_self v
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv'
    have hab : a * b = 1 := by
      have h' := congrArg f (hb : b • w = v)
      rw [← ha, smul_smul, mul_smul_cancel f hf, hf, mul_comm] at h'
      exact h'
    refine ⟨Units.mkOfMulEqOne a b hab, ha, fun u hu => ?_⟩
    apply Units.ext
    have h' := congrArg f (hu.trans ha.symm)
    simpa [mul_smul_cancel f hf] using h'
  · rintro ⟨u, hu, _⟩
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_span_singleton.mpr ⟨_, hu⟩))
    refine Submodule.mem_span_singleton.mpr ⟨(↑u⁻¹ : R), ?_⟩
    rw [← hu, smul_smul, Units.inv_mul, one_smul]

end OMA.X_arxiv_2606_25641

open OMA.X_arxiv_2606_25641

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  exact ⟨fun _ hv => line_of_primitive hv, primitive_generator, fun _ _ hv _ => unique_unit hv⟩
