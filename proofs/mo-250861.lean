import OMAStatements.S_mo_250861

namespace OMA.S_mo_250861

open MeasureTheory Set Filter Module.End
open scoped InnerProductSpace Topology ContDiff Gradient

private theorem rayleigh_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) :
    T.rayleighQuotient x = form T x / ‖x‖ ^ 2 := by
  simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, form]

private theorem form_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {x : E} {μ : ℝ} (hx : T x = μ • x) :
    form T x = μ * ‖x‖ ^ 2 := by
  simp only [form, hx, real_inner_smul_left, real_inner_self_eq_norm_sq]

private theorem rayleigh_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (b : ℝ) {x : E} (hx : x ≠ 0) :
    (T + b • 1).rayleighQuotient x = T.rayleighQuotient x + b := by
  rw [T.rayleighQuotient_add, rayleigh_eq (b • 1)]
  have hin : (b • (1 : E →L[ℝ] E)) x = b • x := by simp
  rw [form_of_eigen hin]
  field_simp

private theorem top_eigen_of_positive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E}
    (hcompact : IsCompactOperator T) (hsym : T.IsSymmetric)
    (hpos : ∃ x, 0 < form T x) :
    ∃ μ > 0, HasEigenvalue (T : E →ₗ[ℝ] E) μ ∧ ∀ x, form T x ≤ μ * ‖x‖ ^ 2 := by
  obtain ⟨y, hy⟩ := hpos
  have hy0 : y ≠ 0 := by rintro rfl; simp [form] at hy
  let _ : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  let b := ‖T‖
  let S : E →L[ℝ] E := T + b • 1
  have hS : S.IsSymmetric := by
    change (T + b • 1 : E →ₗ[ℝ] E).IsSymmetric
    exact hsym.add (LinearMap.IsSymmetric.id.smul (by simp))
  have hnon (x : E) : 0 ≤ S.rayleighQuotient x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [show S = T + b • 1 from rfl, rayleigh_shift T b hx]
    have h := (abs_le.mp (T.rayleighQuotient_le_norm x)).1
    linarith [show b = ‖T‖ from rfl]
  have hnorm : ‖S‖ = ⨆ x, S.rayleighQuotient x := by
    rw [S.norm_eq_iSup_rayleighQuotient hS]
    simp only [abs_of_nonneg (hnon _)]
  have hub (x : E) : S.rayleighQuotient x ≤ ‖S‖ :=
    (le_abs_self _).trans (S.rayleighQuotient_le_norm x)
  have hsp : ‖S‖ ∈ spectrum ℝ S := by
    by_contra hn
    have hr : algebraMap ℝ ℝ ‖S‖ ∈ resolventSet ℝ S := by
      simpa [spectrum] using hn
    obtain ⟨ε, hε, hh⟩ := S.rayleighQuotient_le_of_norm_mem_resolventSet hr
    have hh' := ciSup_le hh
    rw [← hnorm] at hh'
    linarith
  let μ := ‖S‖ - b
  have hy' : 0 < T.rayleighQuotient y := by
    rw [rayleigh_eq]
    exact div_pos hy (sq_pos_of_pos (norm_pos_iff.mpr hy0))
  have hμ : 0 < μ := by
    have h := hub y
    change (T + b • 1).rayleighQuotient y ≤ ‖S‖ at h
    rw [rayleigh_shift T b hy0] at h
    dsimp [μ]
    linarith
  have hμsp : μ ∈ spectrum ℝ T := by
    apply spectrum.add_mem_add_iff.mp
    have hEq : algebraMap ℝ (E →L[ℝ] E) b + T = S := by
      rw [Algebra.algebraMap_eq_smul_one, add_comm]
    rw [hEq]
    simpa [μ] using hsp
  refine ⟨μ, hμ, (hcompact.hasEigenvalue_iff_mem_spectrum hμ.ne').2 hμsp, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, form]
  have h := hub x
  change (T + b • 1).rayleighQuotient x ≤ ‖S‖ at h
  rw [rayleigh_shift T b hx] at h
  have hr : T.rayleighQuotient x ≤ μ := by dsimp [μ]; linarith
  rw [rayleigh_eq] at hr
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp hr

private theorem weak_partial_limit {Ω : Set Plane} {i : Fin 2} {u v w z : Density Ω}
    {p : ℕ → Test Ω} (hw : WeakPartial i v w)
    (hu : Tendsto (fun n => (p n).asDensity) atTop (𝓝 u))
    (hz : Tendsto (fun n => (p n).partialDensity i) atTop (𝓝 z)) :
    ⟪v, z⟫_ℝ = -⟪w, u⟫_ℝ := by
  have hleft : Tendsto (fun n => ⟪v, (p n).partialDensity i⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ) :=
    tendsto_const_nhds.inner hz
  have hright : Tendsto (fun n => -⟪w, (p n).asDensity⟫_ℝ) atTop (𝓝 (-⟪w, u⟫_ℝ)) :=
    (tendsto_const_nhds.inner hu).neg
  exact tendsto_nhds_unique (hleft.congr fun n => hw (p n)) hright

private theorem ground_energy {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) :
    ∃ κ > 0, IsGreatest (DirichletSpectrum Ω) (-κ) ∧
      ∃ u : Density Ω, u ≠ 0 ∧ ∃ v : Fin 2 → Density Ω,
        (∑ i, ‖v i‖ ^ 2) = κ * ‖u‖ ^ 2 ∧ (∑ i, form T (v i)) = ‖u‖ ^ 2 := by
  obtain ⟨κ, hκ, hDir, u, v, a, b, hu, ⟨p, hp, hpd⟩, hd, ha, hb⟩ := F.ground
  refine ⟨κ, hκ, hDir, u, hu, v, ?_, ?_⟩
  · have h (i : Fin 2) : ‖v i‖ ^ 2 = -⟪a i, u⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      exact weak_partial_limit (hd i).1 hp (hpd i)
    simp_rw [h, Finset.sum_neg_distrib, ← sum_inner, ha, real_inner_smul_left,
      real_inner_self_eq_norm_sq, neg_mul, neg_neg]
  · have h (i : Fin 2) : form T (v i) = -⟪b i, u⟫_ℝ :=
      weak_partial_limit (hd i).2 hp (hpd i)
    simp_rw [h, Finset.sum_neg_distrib, ← sum_inner, hb, inner_neg_left,
      real_inner_self_eq_norm_sq, neg_neg]

private theorem eigen_form_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {a b : ℝ} (ha : HasEigenvalue (T : E →ₗ[ℝ] E) a)
    (hb : ∀ x, form T x ≤ b * ‖x‖ ^ 2) : a ≤ b := by
  obtain ⟨x, hx, hx0⟩ := ha.exists_hasEigenvector
  rw [mem_eigenspace_iff] at hx
  have h := hb x
  rw [form_of_eigen hx] at h
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hx0))

private theorem nonlocal_eigen_of_potential {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) {a : ℝ} (ha : a ≠ 0)
    (he : HasEigenvalue (T : Density Ω →ₗ[ℝ] Density Ω) a) :
    -a⁻¹ ∈ NonlocalSpectrum Ω ν := by
  apply (F.green_repr _).2
  exact ⟨neg_ne_zero.mpr (inv_ne_zero ha), by simpa using he⟩

private theorem real_neg_inv_order {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    -a⁻¹ ≤ -b⁻¹ := by
  exact neg_le_neg (inv_anti₀ ha hab)

private theorem least_capacity_pos {Ω : Set Plane} :
    logCapacity Ω ≤ 1 ↔ 0 ≤ conductorEnergy Ω := by
  unfold logCapacity
  rw [← Real.exp_zero, Real.exp_le_exp]
  have h : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [show -2 * Real.pi * conductorEnergy Ω = -(2 * Real.pi * conductorEnergy Ω) by ring,
    neg_nonpos]
  exact mul_nonneg_iff_of_pos_left h

private theorem capacity_positive_form {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) (hc : logCapacity Ω ≤ 1) :
    ∀ x, 0 ≤ form T x := by
  intro x
  by_cases hx : M x = 0
  · exact F.zero_mass_nonneg x hx
  · have hmass : M ((M x)⁻¹ • x) = 1 := by simp [hx]
    have h := (least_capacity_pos.mp hc).trans (F.unit_mass_lower _ hmass)
    have hscale : form T ((M x)⁻¹ • x) = ((M x)⁻¹)^2 * form T x := by
      simp only [form, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hscale] at h
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero (inv_ne_zero hx))).1 h

private theorem mass_of_neg_eigen {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) {μ : ℝ} (hμ : μ < 0)
    {x : Density Ω} (hx : x ≠ 0) (he : T x = μ • x) :
    M x ≠ 0 := by
  intro hmass
  have hn := F.zero_mass_nonneg x hmass
  rw [form_of_eigen he] at hn
  exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos hμ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)))

private theorem unique_negative_potential_eigen {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) {a b : ℝ} (ha : a < 0) (hb : b < 0)
    (hea : HasEigenvalue (T : Density Ω →ₗ[ℝ] Density Ω) a)
    (heb : HasEigenvalue (T : Density Ω →ₗ[ℝ] Density Ω) b) : a = b := by
  by_contra hab
  obtain ⟨x, hx, hx0⟩ := hea.exists_hasEigenvector
  obtain ⟨y, hy, hy0⟩ := heb.exists_hasEigenvector
  rw [mem_eigenspace_iff] at hx hy
  change T x = a • x at hx
  change T y = b • y at hy
  have hm := mass_of_neg_eigen F ha hx0 hx
  have hxy : ⟪x, y⟫_ℝ = 0 := by
    have h := F.symmetric.apply_clm x y
    rw [hx, hy, real_inner_smul_left, real_inner_smul_right] at h
    exact (mul_eq_zero.mp (show (a - b) * ⟪x, y⟫_ℝ = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hab)
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, hxy]
  let z := M y • x - M x • y
  have hM : M z = 0 := by simp [z, mul_comm]
  have hexpand : form T z = a * (M y)^2 * ‖x‖^2 + b * (M x)^2 * ‖y‖^2 := by
    simp only [z, form, map_sub, map_smul, hx, hy, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hxy, hyx, real_inner_self_eq_norm_sq]
    ring
  have h₁ : a * (M y)^2 * ‖x‖^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)) (sq_nonneg _)
  have h₂ : b * (M x)^2 * ‖y‖^2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hm))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy0))
  have hz := F.zero_mass_nonneg z hM
  linarith

private theorem neumann_largest {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) (hΩ : Ω.Nonempty) :
    IsGreatest (NeumannSpectrum Ω ν) 0 := by
  refine ⟨?_, ?_⟩
  · change ∃ u, Eigenfunction Ω 0 u ∧ _
    refine ⟨fun _ => 1, ⟨contDiff_const, contDiff_const.contDiffOn, ?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hΩ
      exact ⟨x, hx, one_ne_zero⟩
    · intro x _
      have hz (i : Fin 2) : partialCoord (fun _ => 1) i = fun _ => 0 := by
        ext y
        simp [partialCoord]
      simp only [laplacian, hz, zero_mul]
      simp [partialCoord]
    · intro x _
      simp [normalDeriv]
  · intro a ha
    obtain ⟨u, hu, hn⟩ := ha
    obtain ⟨hpos, heq⟩ := F.neumann_identity a u hu hn
    apply nonpos_of_mul_nonpos_left _ hpos
    rw [heq]
    exact neg_nonpos.mpr (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem positive_nonlocal_of_large_capacity {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) (hc : 1 < logCapacity Ω) :
    ∃ q ∈ NonlocalSpectrum Ω ν, 0 < q := by
  have ht : conductorEnergy Ω < 0 :=
    lt_of_not_ge fun h => hc.not_ge (least_capacity_pos.mpr h)
  obtain ⟨x, _, hx⟩ := F.unit_mass_approx (-conductorEnergy Ω / 2) (by linarith)
  have hpos : 0 < form (-T) x := by
    have he : form (-T) x = -form T x := by simp [form, inner_neg_left]
    rw [he]
    linarith [hx]
  have hneg : IsCompactOperator (-T) := F.compact.neg
  have hsym : (-T).IsSymmetric := by
    intro u v
    change ⟪(-T) u, v⟫_ℝ = ⟪u, (-T) v⟫_ℝ
    simp only [neg_apply, inner_neg_left, inner_neg_right,
      F.symmetric.apply_clm]
  obtain ⟨a, ha, hEig, _⟩ := top_eigen_of_positive hneg hsym ⟨x, hpos⟩
  have hEig' : HasEigenvalue (T : Density Ω →ₗ[ℝ] Density Ω) (-a) :=
    hasEigenvalue_neg_iff.mp hEig
  refine ⟨a⁻¹, ?_, inv_pos.mpr ha⟩
  simpa using nonlocal_eigen_of_potential F (neg_ne_zero.mpr ha.ne') hEig'

private theorem negative_nonlocal_of_small_capacity {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) (hc : logCapacity Ω ≤ 1)
    {q : ℝ} (hq : q ∈ NonlocalSpectrum Ω ν) : q < 0 := by
  obtain ⟨hne, he⟩ := (F.green_repr q).1 hq
  by_contra! hq0
  have hqpos : 0 < q := lt_of_le_of_ne hq0 hne.symm
  obtain ⟨x, hx, hx0⟩ := he.exists_hasEigenvector
  rw [mem_eigenspace_iff] at hx
  have h := capacity_positive_form F hc x
  rw [form_of_eigen hx] at h
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hqpos))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)))

private theorem unique_positive_nonlocal {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hea : a ∈ NonlocalSpectrum Ω ν) (heb : b ∈ NonlocalSpectrum Ω ν) : a = b := by
  have h := unique_negative_potential_eigen F (neg_lt_zero.mpr (inv_pos.mpr ha))
    (neg_lt_zero.mpr (inv_pos.mpr hb)) ((F.green_repr a).1 hea).2 ((F.green_repr b).1 heb).2
  exact inv_injective (neg_injective h)

private theorem largest_negative_nonlocal {Ω : Set Plane} {ν : Plane → Plane}
    {T : Density Ω →L[ℝ] Density Ω} {M : Density Ω →ₗ[ℝ] ℝ}
    (F : PotentialFacts Ω ν T M) :
    ∃ d β : ℝ, IsGreatest (DirichletSpectrum Ω) d ∧
      IsGreatest {q ∈ NonlocalSpectrum Ω ν | q < 0} β ∧ d ≤ β := by
  obtain ⟨κ, hκ, hd, u, hu, v, hnorm, hform⟩ := ground_energy F
  have hpos : ∃ x, 0 < form T x := by
    by_contra! h
    have hs := Finset.sum_nonpos (s := (Finset.univ : Finset (Fin 2))) (fun i _ => h (v i))
    rw [hform] at hs
    exact (not_lt_of_ge hs) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))
  obtain ⟨a, ha, hae, hub⟩ := top_eigen_of_positive F.compact F.symmetric hpos
  refine ⟨-κ, -a⁻¹, hd, ⟨⟨nonlocal_eigen_of_potential F ha.ne' hae, neg_lt_zero.mpr
      (inv_pos.mpr ha)⟩, ?_⟩, ?_⟩
  · intro q hq
    have hqt : 0 < -q⁻¹ := by
      exact neg_pos.mpr (inv_lt_zero.mpr hq.2)
    have hle := eigen_form_bound ((F.green_repr q).1 hq.1).2 hub
    simpa using real_neg_inv_order hqt hle
  · have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun i _ => hub (v i))
    rw [hform, ← Finset.mul_sum, hnorm, ← mul_assoc] at hs
    have hprod : 1 ≤ a * κ :=
      le_of_mul_le_mul_right (by simpa using hs) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))
    have hinv : κ⁻¹ ≤ a := by
      rw [inv_eq_one_div, div_le_iff₀ hκ]
      exact hprod
    simpa using real_neg_inv_order (inv_pos.mpr hκ) hinv

end OMA.S_mo_250861

open OMA.S_mo_250861 Set

theorem OMA.solution : type_of% @OMA.S_mo_250861.main := by
  intro Ω _hOpen _hBounded _hConnected hΩ ν _hSmooth T M F
  obtain ⟨d, β, hd, hβ, hdβ⟩ := largest_negative_nonlocal F
  have hN := neumann_largest F hΩ
  have h0 : 0 ∉ NonlocalSpectrum Ω ν := fun h => ((F.green_repr 0).1 h).1 rfl
  have hClosest : ∀ s ∈ NonlocalSpectrum Ω ν,
      (∀ q ∈ NonlocalSpectrum Ω ν, |s| ≤ |q|) → d ≤ s := by
    intro s _ h
    have hle := h β hβ.1.1
    rw [abs_of_neg hβ.1.2] at hle
    exact hdβ.trans (by linarith [neg_le_abs s])
  by_cases hc : logCapacity Ω ≤ 1
  · have hneg : ∀ q ∈ NonlocalSpectrum Ω ν, q < 0 :=
      fun _ hq => negative_nonlocal_of_small_capacity F hc hq
    have hp : IsGreatest (NonlocalSpectrum Ω ν) β :=
      ⟨hβ.1.1, fun _ hq => hβ.2 ⟨hq, hneg _ hq⟩⟩
    refine ⟨d, β, β, hd, hN, hβ, hp, hdβ, le_rfl, h0, fun _ => rfl,
      fun h => False.elim (h.not_ge hc), ⟨β, hp.1, ?_⟩, hClosest⟩
    intro q hq
    rw [abs_of_neg hβ.1.2, abs_of_neg (hneg q hq)]
    exact neg_le_neg (hp.2 hq)
  · have hc' := lt_of_not_ge hc
    obtain ⟨p, hp, hp0⟩ := positive_nonlocal_of_large_capacity F hc'
    have hcomp {q} (hq : q ∈ NonlocalSpectrum Ω ν) : q < 0 ∨ q = p := by
      by_cases hq0 : q < 0
      · exact Or.inl hq0
      · have hqpos : 0 < q := lt_of_le_of_ne (le_of_not_gt hq0) (fun h => h0 (h ▸ hq))
        exact Or.inr (unique_positive_nonlocal F hqpos hp0 hq hp)
    have hp' : IsGreatest (NonlocalSpectrum Ω ν) p :=
      ⟨hp, fun _ hq => (hcomp hq).elim (fun h => h.le.trans hp0.le) le_of_eq⟩
    refine ⟨d, β, p, hd, hN, hβ, hp', hdβ, hβ.1.2.le.trans hp0.le, h0,
      fun h => False.elim (hc h), fun _ => hp0, ?_, hClosest⟩
    by_cases h : |β| ≤ |p|
    · refine ⟨β, hβ.1.1, fun q hq => ?_⟩
      rcases hcomp hq with hq' | rfl
      · rw [abs_of_neg hβ.1.2, abs_of_neg hq']
        exact neg_le_neg (hβ.2 ⟨hq, hq'⟩)
      · exact h
    · refine ⟨p, hp, fun q hq => ?_⟩
      rcases hcomp hq with hq' | rfl
      · refine (le_of_not_ge h).trans ?_
        rw [abs_of_neg hβ.1.2, abs_of_neg hq']
        exact neg_le_neg (hβ.2 ⟨hq, hq'⟩)
      · exact le_rfl
