import OMAStatements.S_mo_447936

open scoped ContDiff

namespace OMA.X_mo_447936

open OMA.S_mo_447936

abbrev E := EuclideanSpace ℝ (Fin 1)

abbrev U : Set E := Set.univ

noncomputable abbrev P : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

noncomputable def mk (g : E → ℝ) (hg : ContDiff ℝ ∞ g) : smoothFunctions U :=
  ⟨⟨fun x => g x.1, hg.continuous.comp continuous_subtype_val⟩, ⟨g, hg.contDiffOn, fun _ => rfl⟩⟩

lemma mk_apply (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (x : U) :
    ((mk g hg : smoothFunctions U) : C(U, ℝ)) x = g x.1 := rfl

lemma hP : ContDiff ℝ ∞ (fun x : E => P x) := P.contDiff

lemma hQ : ContDiff ℝ ∞ (fun x : E => P x ^ 2) := P.contDiff.pow 2

lemma hG (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ ∞ (fun x : E => P x / (P x ^ 2 + ε)) :=
  P.contDiff.div ((P.contDiff.pow 2).add contDiff_const) (fun x => by positivity)

lemma bound (t ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (h : ε < 4 * δ ^ 2) :
    |t - t ^ 2 * (t / (t ^ 2 + ε))| < δ := by
  have hpos : 0 < t ^ 2 + ε := by positivity
  have e : t - t ^ 2 * (t / (t ^ 2 + ε)) = ε * t / (t ^ 2 + ε) := by
    field_simp
    ring
  rw [e, abs_lt]
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith [sq_nonneg (2 * δ * t + ε), mul_pos hε hδ]
  · rw [div_lt_iff₀ hpos]
    nlinarith [sq_nonneg (2 * δ * t - ε), mul_pos hε hδ]

end OMA.X_mo_447936

open OMA.S_mo_447936 OMA.X_mo_447936 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447936.main) := by
  intro hmain
  set q : smoothFunctions U := mk _ hQ with hqdef
  set c : smoothFunctions U := mk _ hP with hcdef
  have hcl := hmain 1 U isOpen_univ (smoothFunctions U) (Or.inl rfl) {q}
    (by
      intro f hf
      rw [Finset.mem_singleton] at hf
      subst hf
      exact ⟨fun x => P x ^ 2, fun x _ => (P.analyticAt x).pow 2, fun _ => rfl⟩)
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  let F : ℕ → smoothFunctions U := fun k => q * mk _ (hG (ε k) (hε k))
  have hT : Filter.Tendsto F Filter.atTop (nhds c) := by
    rw [tendsto_subtype_rng, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K _
    apply TendstoUniformly.tendstoUniformlyOn
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < 4 * δ ^ 2 by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk x => ?_⟩
    have hk' : ε k < 4 * δ ^ 2 := by
      refine lt_of_le_of_lt ?_ hN
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hk 1
    have := bound (P x.1) (ε k) δ (hε k) hδ hk'
    rw [Real.dist_eq]
    simpa [F, q, c, mk_apply] using this
  have hmem : c ∈ ((Ideal.span (({q} : Finset (smoothFunctions U)) : Set (smoothFunctions U)) :
      Ideal (smoothFunctions U)) : Set (smoothFunctions U)) := by
    apply hcl.mem_of_tendsto hT
    refine Filter.Eventually.of_forall fun k => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  rw [Finset.coe_singleton, SetLike.mem_coe, Ideal.mem_span_singleton'] at hmem
  obtain ⟨h, hh⟩ := hmem
  let v : E := EuclideanSpace.single 0 1
  have hv : ∀ t : ℝ, P (t • v) = t := by intro t; simp [v]
  let φ : ℝ → ℝ := fun t => (h : C(U, ℝ)) ⟨t • v, trivial⟩
  have hφc : Continuous φ :=
    (h : C(U, ℝ)).continuous.comp (Continuous.subtype_mk (continuous_id.smul continuous_const) _)
  have key : ∀ t, φ t * t ^ 2 = t := by
    intro t
    have := congrArg (fun f : smoothFunctions U => (f : C(U, ℝ)) ⟨t • v, trivial⟩) hh
    simp only [Subalgebra.coe_mul, ContinuousMap.mul_apply, q, c, mk_apply, hv] at this
    simpa [φ] using this
  have t1 : Filter.Tendsto (fun t => φ t * t) (nhdsWithin 0 {0}ᶜ) (nhds (φ 0 * 0)) :=
    ((hφc.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 : Filter.Tendsto (fun t => φ t * t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    have h1 := key t
    have h3 : (φ t * t) * t = 1 * t := by rw [one_mul, mul_assoc, ← sq]; exact h1
    have h2 : φ t * t = 1 := mul_right_cancel₀ ht h3
    first | exact h2 | exact h2.symm
  have := tendsto_nhds_unique t1 t2
  simp at this
