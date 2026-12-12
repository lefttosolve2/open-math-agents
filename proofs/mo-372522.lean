import OMAStatements.S_mo_372522

/- Crux. For every type G with a group structure, all d n : ℕ,
every U : G →* Matrix (Fin d) (Fin d) ℂ, every X : Matrix (Idx d) (Idx d) ℂ,
and every i j : Fin n → Idx d, there exist
a b : (Fin n → Idx d × Idx d) → G → ℂ such that for every g h : G,
entry X i j (U (g * h)) = ∑ p, a p g * b p h. -/

noncomputable section
open MeasureTheory Module Matrix
open scoped Kronecker
open OMA.S_mo_372522

private theorem separatedEntry {G : Type} [Group G] {d n : ℕ}
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Idx d) (Idx d) ℂ)
    (i j : Fin n → Idx d) :
    ∃ a b : (Fin n → Idx d × Idx d) → G → ℂ,
      ∀ g h, entry X i j (U (g * h)) = ∑ p, a p g * b p h := by
  classical
  let K (g : G) : Matrix (Idx d) (Idx d) ℂ := U g ⊗ₖ (U g).map star
  let Y (h : G) := K h * X * (K h)ᴴ
  have hK (g h : G) : K (g * h) = K g * K h := by
    dsimp [K]
    rw [map_mul U, ← Matrix.mul_kronecker_mul]
    rw [Matrix.map_mul (f := starRingEnd ℂ)]
  have hstar (g : G) : (K g)ᴴ = (U g)ᴴ ⊗ₖ (U g)ᵀ := by
    dsimp [K]
    rw [Matrix.conjTranspose_kronecker]
    congr 1
    ext a b
    simp
  refine ⟨fun p g => ∏ k, K g (i k) (p k).2 * (K g)ᴴ (p k).1 (j k),
    fun p h => ∏ k, Y h (p k).2 (p k).1, ?_⟩
  intro g h
  have hmat : K (g * h) * X * (K (g * h))ᴴ = K g * Y h * (K g)ᴴ := by
    rw [hK, Matrix.conjTranspose_mul]
    simp only [Y, mul_assoc]
  unfold entry
  rw [← hstar, hmat]
  have hentry (k : Fin n) :
      (K g * Y h * (K g)ᴴ) (i k) (j k) =
        ∑ p : Idx d × Idx d,
          (K g (i k) p.2 * (K g)ᴴ p.1 (j k)) * Y h p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    ring
  simp_rw [hentry]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private theorem continuousEntry {G : Type} [Group G] [TopologicalSpace G] {d n : ℕ}
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (hU : Continuous U)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    Continuous (fun g => entry X i j (U g)) := by
  have hpi : Continuous (fun g : G => (U g : Fin d → Fin d → ℂ)) := hU
  have hc (a b : Fin d) : Continuous (fun g => U g a b) :=
    continuous_pi_iff.mp (continuous_pi_iff.mp hpi a) b
  unfold entry
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply]
  fun_prop

private theorem finiteSpace {G : Type} [Group G] {d n : ℕ}
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Idx d) (Idx d) ℂ)
    (i j : Fin n → Idx d) :
    Module.Finite ℂ (space (fun g => entry X i j (U g))) := by
  classical
  let f := fun g => entry X i j (U g)
  obtain ⟨a, b, hab⟩ := separatedEntry U X i j
  let V := Submodule.span ℂ (Set.range a)
  have hmem (h : G) : (fun g => f (g * h)) ∈ V := by
    have he : (fun g => f (g * h)) = ∑ p, b p h • a p := by
      funext g
      change entry X i j (U (g * h)) = _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hab]
      simp only [mul_comm]
    rw [he]
    exact V.sum_mem (fun p _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self p)))
  have hf : f ∈ V := by simpa only [mul_one] using hmem (1 : G)
  have hdiff : Submodule.span ℂ (Set.range (diffRow f)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    exact V.sub_mem (hmem h) hf
  let W := V ⊔ Submodule.span ℂ {(1 : G → ℂ)}
  have hW : W.FG :=
    (Submodule.fg_span (Set.finite_range a)).sup (Submodule.fg_span_singleton _)
  letI : Module.Finite ℂ W := Module.Finite.of_fg hW
  have hle : space f ≤ W := sup_le_sup_right hdiff _
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem finiteSubfamily {A M : Type} [AddCommGroup M] [Module ℂ M] (v : A → M)
    (hf : (Submodule.span ℂ (Set.range v)).FG) :
    ∃ (I : Type) (_ : Fintype I) (x : I → A),
      Submodule.span ℂ (Set.range (v ∘ x)) = Submodule.span ℂ (Set.range v) := by
  classical
  obtain ⟨s, hs, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  have hpre (x : ↥s) : ∃ a, v a = (x : M) := hs x.property
  choose a ha using hpre
  refine ⟨↥s, inferInstance, a, ?_⟩
  rw [heq]
  congr 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change v (a x) ∈ (s : Set M)
    rw [ha]
    exact x.property
  · intro hz
    exact ⟨⟨z, hz⟩, ha ⟨z, hz⟩⟩

private theorem pointSpan {G : Type} [Group G] (f : G → ℂ)
    [Module.Finite ℂ (space f)] :
    Submodule.span ℂ (Set.range (point f)) = ⊤ := by
  let D := Submodule.span ℂ (Set.range (point f))
  change D = ⊤
  have hbot : D.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have hvzero : v = 0 := by
      apply Subtype.ext
      funext g
      exact (Submodule.mem_dualCoannihilator v).mp hv (point f g)
        (Submodule.subset_span (Set.mem_range_self g))
    rw [hvzero]
    exact Submodule.zero_mem _
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D), hbot,
    Submodule.dualAnnihilator_bot]

private theorem hasGrid {G : Type} [Group G] (f : G → ℂ)
    [Module.Finite ℂ (space f)] :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : I → G) (h : J → G),
      grid f x h := by
  let D := Submodule.span ℂ (Set.range (diffRow f))
  have hle : D ≤ space f := le_sup_left
  letI : Module.Finite ℂ D :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hfg : D.FG := (Submodule.fg_top D).mp Module.Finite.fg_top
  obtain ⟨J, hJ, h, hh⟩ := finiteSubfamily (diffRow f) hfg
  have hp := pointSpan f
  have hfgPoint : (Submodule.span ℂ (Set.range (point f))).FG := by
    rw [hp]
    exact Module.Finite.fg_top
  obtain ⟨I, hI, x, hx⟩ := finiteSubfamily (point f) hfgPoint
  exact ⟨I, J, hI, hJ, x, h, hh, hx.trans hp⟩

private theorem continuousSpace {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {f : G → ℂ} (hf : Continuous f) (z : space f) :
    Continuous (z : G → ℂ) := by
  let C : Submodule ℂ (G → ℂ) :=
    { carrier := {q | Continuous q}
      zero_mem' := continuous_const
      add_mem' := fun ha hb => ha.add hb
      smul_mem' := fun _ _ hq => continuous_const.smul hq }
  have hC : space f ≤ C := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact (hf.comp (continuous_id.mul continuous_const)).sub hf
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact continuous_const
  exact hC z.property

private theorem existsWeights {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {f : G → ℂ} (hf : Continuous f) {I J : Type} [Fintype I]
    (x : I → G) (h : J → G) (hg : grid f x h) : ∃ w, weights f x h w := by
  classical
  have hint {q : G → ℂ} (hq : Continuous q) : Integrable q μ :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace q)
  -- Integrating after inversion gives a right-invariant functional from left Haar measure.
  let L : Dual ℂ (space f) :=
    { toFun := fun z => ∫ g, (z : G → ℂ) g⁻¹ ∂μ
      map_add' := fun y z => integral_add
        (hint ((continuousSpace hf y).comp continuous_inv))
        (hint ((continuousSpace hf z).comp continuous_inv))
      map_smul' := fun c z => integral_smul c (fun g => (z : G → ℂ) g⁻¹) }
  have hOne : Submodule.span ℂ {(1 : G → ℂ)} ≤ space f := le_sup_right
  have hDiff : Submodule.span ℂ (Set.range (diffRow f)) ≤ space f := le_sup_left
  let z₁ : space f := ⟨1, hOne (Submodule.subset_span (by simp))⟩
  let zDiff (t : G) : space f :=
    ⟨diffRow f t, hDiff (Submodule.subset_span (Set.mem_range_self t))⟩
  have hz₁ : L z₁ = 1 := by
    change (∫ _ : G, (1 : ℂ) ∂μ) = 1
    simp
  have hzDiff (t : G) : L (zDiff t) = 0 := by
    change (∫ g, f (g⁻¹ * t) - f g⁻¹ ∂μ) = 0
    have hA : Continuous (fun g : G => f (g⁻¹ * t)) :=
      hf.comp (continuous_inv.mul continuous_const)
    have hB : Continuous (fun g : G => f g⁻¹) := hf.comp continuous_inv
    have he : (∫ g, f (g⁻¹ * t) ∂μ) = ∫ g, f g⁻¹ ∂μ := by
      simpa only [_root_.mul_inv_rev, inv_inv] using
        (integral_mul_left_eq_self (μ := μ) (fun g : G => f g⁻¹) t⁻¹)
    rw [integral_sub (hint hA) (hint hB), he, sub_self]
  have hL : L ∈ Submodule.span ℂ (Set.range (point f ∘ x)) := by
    rw [hg.2]
    exact Submodule.mem_top
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hL
  have hwEval (z : space f) : ∑ a, w a * (z : G → ℂ) (x a) = L z := by
    have hz := congrArg (fun l : Dual ℂ (space f) => l z) hw
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Function.comp_apply,
      point, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply] using hz
  refine ⟨w, ?_, ?_⟩
  · simpa [z₁] using (hwEval z₁).trans hz₁
  · intro b
    exact (hwEval (zDiff (h b))).trans (hzDiff (h b))

private theorem quadrature {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {f : G → ℂ} (hf : Continuous f) {I J : Type} [Fintype I]
    (x : I → G) (h : J → G) (hg : grid f x h) (w : I → ℂ)
    (hw : weights f x h w) : (∫ g, f g ∂μ) = ∑ a, w a * f (x a) := by
  classical
  let L : (G → ℂ) →ₗ[ℂ] ℂ := ∑ a, w a • LinearMap.proj (x a)
  have hL (q : G → ℂ) : L q = ∑ a, w a * q (x a) := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hker : Submodule.span ℂ (Set.range (diffRow f)) ≤ L.ker := by
    rw [← hg.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change L (diffRow f (h b)) = 0
    rw [hL]
    exact hw.2 b
  have he (t : G) : ∑ a, w a * f (x a * t) = ∑ a, w a * f (x a) := by
    have ht : diffRow f t ∈ L.ker := hker (Submodule.subset_span (Set.mem_range_self t))
    rw [LinearMap.mem_ker, hL] at ht
    simpa only [diffRow, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using ht
  have hint (a : I) : Integrable (fun t => w a * f (x a * t)) μ := by
    have hc : Continuous (fun t => w a * f (x a * t)) :=
      continuous_const.mul (hf.comp (continuous_const.mul continuous_id))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : (∫ t, ∑ a, w a * f (x a * t) ∂μ) = ∫ t, f t ∂μ := by
    calc
      _ = ∑ a, ∫ t, w a * f (x a * t) ∂μ := integral_finsetSum _ (fun a _ => hint a)
      _ = ∑ a, w a * (∫ t, f t ∂μ) := by
        simp_rw [integral_const_mul, integral_mul_left_eq_self]
      _ = ∫ t, f t ∂μ := by rw [← Finset.sum_mul, hw.1, one_mul]
  simp_rw [he] at hi
  simpa using hi.symm

theorem OMA.solution : type_of% @OMA.S_mo_372522.main := by
  intro G _ _ _ _ _ _ _ μ _ _ d n U hU X i j
  dsimp only
  letI := finiteSpace U X i j
  refine ⟨hasGrid _, ?_⟩
  intro I J _ _ x h hg
  have hf := continuousEntry U hU X i j
  exact ⟨existsWeights μ hf x h hg, fun w hw => quadrature μ hf x h hg w hw⟩
