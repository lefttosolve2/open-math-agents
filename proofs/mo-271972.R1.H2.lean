import OMAReductions.R_mo_271972_R1

/-!
# The FHMRZ equivariant normal construction for origin-symmetric 3D convex bodies

We prove hypothesis `H2` of `mo-271972.R1`: for every origin-symmetric compact convex body
`K ⊆ EuclideanSpace ℝ (Fin 3)` with nonempty interior, there exists a continuous `D₄`-equivariant
map `Φ : SO(3) → (Fin 3 → EuclideanSpace ℝ (Fin 3))` such that for every `U ∈ SO(3)`:
- `Φ U` is linearly independent;
- `Φ (g₁ U) = ![-Φ U 0, Φ U 2, Φ U 1]` and `Φ (g₂ U) = ![Φ U 0, -Φ U 2, Φ U 1]`;
- the two half-space intersections `{⟨Φ U 0, x⟩ > 0, ⟨Φ U 1, x⟩ > 0}` and
  `{⟨Φ U 0, x⟩ > 0, ⟨Φ U 2, x⟩ > 0}` each cut `volume K / 4`;
- the quadrant `{⟨Φ U 0, x⟩ = 0, ⟨Φ U 1, x⟩ > 0, ⟨Φ U 2, x⟩ > 0}` cuts a quarter of the
  2D Hausdorff measure of the central section `K ∩ {⟨Φ U 0, x⟩ = 0}`.

## Proof overview
1. **Ball sandwich:** Origin symmetry and convexity place `0 ∈ interior K`, yielding
   `Metric.ball 0 r ⊆ K ⊆ Metric.closedBall 0 R` with `0 < r ≤ R`.
2. **Compact-uniqueness continuity:** Any function `t : X → [a, b]` characterized as the unique
   zero on `[a, b]` of a jointly continuous `F : X × [a, b] → ℝ` is continuous (`continuousOn_unique_root`).
3. **2D section angle `α(U) ∈ (0, π/2)`:** Pulling back `μH[2]` on `K ∩ {⟨u₀, x⟩ = 0}` along the
   linear isometry `(a, b) ↦ a • u₁ + b • u₂` turns the quadrant area into a 2D Lebesgue integral.
   By dominated convergence (using `Convex.addHaar_frontier`), strict monotonicity of the wedge
   `{0 < cos α · a + sin α · b ∧ 0 < cos α · a - sin α · b}`, and IVT on `[0, π/2]`, there is a
   unique continuous `α(U) ∈ (0, π/2)` giving a quarter of the section area, satisfying
   `α(g₁ U) = α(U)` and `α(g₂ U) = π/2 - α(U)`. Setting `v₁ = cos α · u₁ + sin α · u₂` and
   `v₂ = cos α · u₁ - sin α · u₂` gives the required `D₄`-equivariance in `u₀ᗮ`.
4. **Vertical tilt `s(u₀, v) ∈ [-S, S]`:** For orthonormal `(u₀, v)`, the volume
   `volume (K ∩ {⟨u₀, x⟩ > 0 ∧ ⟨v + s • u₀, x⟩ > 0})` is jointly continuous (by DCT and
   `plane_null`), strictly increasing in `s`, and crosses `volume K / 4` on `[-S, S]` (via a slab
   volume bound). Its unique continuous root satisfies `s(-u₀, v) = s(u₀, -v) = -s(u₀, v)`.
5. Setting `Φ U = ![u₀, v₁ + s(u₀, v₁) • u₀, v₂ + s(u₀, v₂) • u₀]` satisfies every condition.
-/

-- Step mo-271972.R1.H2: hypothesis H2 of reduction mo-271972.R1
-- Credit: @josephabickel

namespace OMA.P_mo_271972_R1_H2

open MeasureTheory Set Filter Topology
open scoped Matrix
open OMA.R_mo_271972_R1

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev SO3Set : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))

/- ## Section 1: Compact-uniqueness continuity and convex body geometry -/

/-- If `t x ∈ [a, b]` is the unique zero on `[a, b]` of a jointly continuous function `F x ·`,
then `t` is continuous on `S`. -/
private lemma continuousOn_unique_root {X : Type*} [TopologicalSpace X]
    {S : Set X} {a b : ℝ} (F : X → ℝ → ℝ) (t : X → ℝ)
    (hF : ContinuousOn (fun p : X × ℝ => F p.1 p.2) (S ×ˢ Icc a b))
    (hmem : ∀ x ∈ S, t x ∈ Icc a b)
    (hroot : ∀ x ∈ S, F x (t x) = 0)
    (huniq : ∀ x ∈ S, ∀ s ∈ Icc a b, F x s = 0 → s = t x) :
    ContinuousOn t S := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_nhds]
  intro U hU htxU
  by_contra hnot
  have hfreq : ∃ᶠ y in 𝓝[S] x, t y ∈ Uᶜ := by
    intro hev
    exact hnot (hev.mono (fun y hy => not_not.mp hy))
  let l : Filter X := 𝓝[S] x ⊓ 𝓟 (t ⁻¹' Uᶜ)
  have hl_ne : l.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have hl_le : l ≤ 𝓝[S] x := inf_le_left
  have hmap_le : map t l ≤ 𝓟 (Icc a b \ U) := by
    rw [le_principal_iff, mem_map]
    refine Filter.mem_inf_of_inter (mem_of_superset self_mem_nhdsWithin (fun y hy => hmem y hy))
      (mem_principal_self _) (fun y ⟨hy1, hy2⟩ => ⟨hy1, hy2⟩)
  obtain ⟨s, hs_mem, hs_cl⟩ := (isCompact_Icc.diff hU).exists_mapClusterPt hmap_le
  have hsIcc : s ∈ Icc a b := hs_mem.1
  have hmap : MapClusterPt s (𝓝[S] x) t := hs_cl.mono hl_le
  rw [mapClusterPt_iff_ultrafilter] at hmap
  obtain ⟨u, hu_le, hu_lim⟩ := hmap
  have hu_S : ∀ᶠ y in (u : Filter X), y ∈ S :=
    hu_le self_mem_nhdsWithin
  have hu_x : Tendsto (fun y : X => y) (u : Filter X) (𝓝 x) :=
    (tendsto_id.mono_left hu_le).mono_right nhdsWithin_le_nhds
  have hu_prod : Tendsto (fun y : X => (y, t y)) (u : Filter X) (𝓝[S ×ˢ Icc a b] (x, s)) := by
    rw [nhdsWithin_prod_eq]
    refine Filter.Tendsto.prodMk ?_ ?_
    · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_x hu_S
    · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (hu_S.mono (fun y hy => hmem y hy))
  have hFlim : Tendsto (fun y : X => F y (t y)) (u : Filter X) (𝓝 (F x s)) :=
    (hF (x, s) ⟨hx, hsIcc⟩).tendsto.comp hu_prod
  have hFzero : Tendsto (fun y : X => F y (t y)) (u : Filter X) (𝓝 0) :=
    tendsto_const_nhds.congr' (hu_S.mono (fun y hy => (hroot y hy).symm))
  have hFxs : F x s = 0 := tendsto_nhds_unique hFlim hFzero
  have hstx : s = t x := huniq x hx s hsIcc hFxs
  exact hs_mem.2 (hstx ▸ htxU)

/-- Origin symmetry, convexity, and nonempty interior imply `0 ∈ interior K`. -/
private lemma zero_mem_interior_of_symm {K : Set E3}
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    (0 : E3) ∈ interior K := by
  obtain ⟨x, hx⟩ := hint
  have hneg_mem : -x ∈ interior K := by
    have heq : (Homeomorph.neg E3) ⁻¹' K = K := by
      ext y
      exact ⟨fun hy => by simpa using hsym (-y) hy, fun hy => hsym y hy⟩
    have hpre := (Homeomorph.neg E3).preimage_interior K
    rw [heq] at hpre
    have hmem : -x ∈ (Homeomorph.neg E3) ⁻¹' interior K := by
      simpa using hx
    rw [hpre] at hmem
    exact hmem
  have h0 : (0 : E3) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact hconv.interior hx hneg_mem (by norm_num) (by norm_num) (by norm_num)

/-- If `K` is convex with `0 ∈ interior K`, `t > 1`, and `t • y ∈ K`, then `y ∈ interior K`. -/
private lemma mem_interior_of_smul_mem {K : Set E3}
    (hconv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K) {t : ℝ} (ht : 1 < t) {y : E3}
    (hy : t • y ∈ K) : y ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  have hsub : Metric.ball y ((1 - 1 / t) * r) ⊆ K := by
    intro z hz
    have h1t : 0 < 1 - 1 / t := by
      have : 1 / t < 1 := (div_lt_one (by linarith)).mpr ht
      linarith
    let w : E3 := (1 - 1 / t)⁻¹ • (z - y)
    have hw : w ∈ Metric.ball (0 : E3) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hz' : ‖z - y‖ < (1 - 1 / t) * r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t), inv_mul_lt_iff₀ h1t]
      exact hz'
    have hz_eq : z = (1 / t) • (t • y) + (1 - 1 / t) • w := by
      dsimp only [w]
      rw [smul_smul, one_div_mul_cancel (by linarith), one_smul, smul_smul,
        mul_inv_cancel₀ (ne_of_gt h1t), one_smul]
      abel
    rw [hz_eq]
    exact hconv hy (interior_subset (hball hw)) (by positivity) (le_of_lt h1t) (by ring)
  exact mem_interior.mpr ⟨Metric.ball y ((1 - 1 / t) * r), hsub, Metric.isOpen_ball,
    Metric.mem_ball_self (by
      have : 1 / t < 1 := (div_lt_one (by linarith)).mpr ht
      positivity)⟩

/-- Extract radii `0 < r ≤ R` with `Metric.ball 0 r ⊆ interior K` and `K ⊆ Metric.closedBall 0 R`. -/
private lemma exists_ball_sandwich {K : Set E3}
    (hconv : Convex ℝ K) (hKc : IsCompact K) (hint : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ Metric.ball (0 : E3) r ⊆ interior K ∧
      K ⊆ Metric.closedBall (0 : E3) R := by
  have h0 : (0 : E3) ∈ interior K := zero_mem_interior_of_symm hconv hint hsym
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : E3)
  refine ⟨r, max r R₀, hr, le_max_left _ _, hball,
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))⟩

/- ## Section 2: Rows of `SO(3)` matrices and isometric section embeddings -/

/-- Row `i` of a `3 × 3` real matrix viewed in `EuclideanSpace ℝ (Fin 3)`. -/
private def rowVec (U : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : E3 :=
  WithLp.toLp 2 (U i)

private lemma continuous_rowVec (i : Fin 3) : Continuous (fun U : Matrix (Fin 3) (Fin 3) ℝ => rowVec U i) := by
  unfold rowVec
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_apply i)

private lemma continuous_e2_coord (i : Fin 2) : Continuous (fun p : E2 => p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

private lemma rowVec_orthonormal {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    Orthonormal ℝ (rowVec U) := by
  have horth : U * Uᵀ = 1 := by
    have hmem : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := (Matrix.mem_specialOrthogonalGroup_iff.mp hU).1
    exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hmem
  have hinner : ∀ i j : Fin 3, inner ℝ (rowVec U i) (rowVec U j) = if i = j then 1 else 0 := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) horth
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have hcomm : ∑ k : Fin 3, U j k * U i k = ∑ k : Fin 3, U i k * U j k :=
      Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    simpa [rowVec, hcomm] using hij
  rw [orthonormal_iff_ite]
  exact hinner

private lemma rowVec_g1 (U : Matrix (Fin 3) (Fin 3) ℝ) :
    rowVec (Matrix.of ![-U 0, U 1, -U 2]) 0 = -rowVec U 0 ∧
    rowVec (Matrix.of ![-U 0, U 1, -U 2]) 1 = rowVec U 1 ∧
    rowVec (Matrix.of ![-U 0, U 1, -U 2]) 2 = -rowVec U 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> simp [rowVec]

private lemma rowVec_g2 (U : Matrix (Fin 3) (Fin 3) ℝ) :
    rowVec (Matrix.of ![U 0, U 2, -U 1]) 0 = rowVec U 0 ∧
    rowVec (Matrix.of ![U 0, U 2, -U 1]) 1 = rowVec U 2 ∧
    rowVec (Matrix.of ![U 0, U 2, -U 1]) 2 = -rowVec U 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> simp [rowVec]

/-- Linear map `ℝ² → ℝ³` sending `(a, b)` to `a • u₁ + b • u₂`. -/
private def planeMap (U : Matrix (Fin 3) (Fin 3) ℝ) : E2 →ₗ[ℝ] E3 where
  toFun p := p 0 • rowVec U 1 + p 1 • rowVec U 2
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by simp [smul_add, smul_smul]

private lemma planeMap_apply (U : Matrix (Fin 3) (Fin 3) ℝ) (p : E2) :
    planeMap U p = p 0 • rowVec U 1 + p 1 • rowVec U 2 := rfl

private lemma continuous_planeMap (U : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (planeMap U) := by
  change Continuous (fun p : E2 => p 0 • rowVec U 1 + p 1 • rowVec U 2)
  exact ((continuous_e2_coord 0).smul continuous_const).add ((continuous_e2_coord 1).smul continuous_const)

private lemma isometry_planeMap {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    Isometry (planeMap U) := by
  have horth := rowVec_orthonormal hU
  have h11 : inner ℝ (rowVec U 1) (rowVec U 1) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 1, one_pow]
  have h22 : inner ℝ (rowVec U 2) (rowVec U 2) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 2, one_pow]
  have h12 : inner ℝ (rowVec U 1) (rowVec U 2) = 0 := horth.2 (by decide : (1 : Fin 3) ≠ 2)
  have h21 : inner ℝ (rowVec U 2) (rowVec U 1) = 0 := horth.2 (by decide : (2 : Fin 3) ≠ 1)
  refine AddMonoidHomClass.isometry_of_norm (planeMap U) (fun p => ?_)
  have hsq : ‖planeMap U p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, planeMap_apply]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial, h11, h22, h12, h21, mul_one, mul_zero,
      add_zero, zero_add]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  nlinarith [norm_nonneg (planeMap U p), norm_nonneg p]

private lemma planeMap_inner_zero {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) (p : E2) :
    inner ℝ (rowVec U 0) (planeMap U p) = 0 := by
  have horth := rowVec_orthonormal hU
  rw [planeMap_apply, inner_add_right, inner_smul_right, inner_smul_right,
    horth.2 (by decide : (0 : Fin 3) ≠ 1), horth.2 (by decide : (0 : Fin 3) ≠ 2)]
  ring

private lemma range_planeMap {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    Set.range (planeMap U) = {x : E3 | inner ℝ (rowVec U 0) x = 0} := by
  have horth : U * Uᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hU).1
  have horth' : Uᵀ * U = 1 := mul_eq_one_comm.mp horth
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact planeMap_inner_zero hU p
  · intro hx0
    refine ⟨WithLp.toLp 2 ![inner ℝ (rowVec U 1) x, inner ℝ (rowVec U 2) x], ?_⟩
    rw [planeMap_apply]
    have h0' : ∑ j : Fin 3, x j * U 0 j = 0 := by
      change inner ℝ (rowVec U 0) x = 0 at hx0
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hx0
      exact hx0
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rowVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three] at h0' ⊢
    have hcol : ∀ j : Fin 3, U 0 k * U 0 j + U 1 k * U 1 j + U 2 k * U 2 j = if k = j then 1 else 0 := by
      intro j
      have hkj := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M k j) horth'
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using hkj
    have hc0 := hcol 0
    have hc1 := hcol 1
    have hc2 := hcol 2
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq] at hc0 hc1 hc2 ⊢
      linear_combination x 0 * hc0 + x 1 * hc1 + x 2 * hc2 - U 0 0 * h0'
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq] at hc0 hc1 hc2 ⊢
      linear_combination x 0 * hc0 + x 1 * hc1 + x 2 * hc2 - U 0 1 * h0'
    · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq] at hc0 hc1 hc2 ⊢
      linear_combination x 0 * hc0 + x 1 * hc1 + x 2 * hc2 - U 0 2 * h0'

private lemma planeMap_inner_v {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) (c₁ c₂ : ℝ) (p : E2) :
    inner ℝ (c₁ • rowVec U 1 + c₂ • rowVec U 2) (planeMap U p) = c₁ * p 0 + c₂ * p 1 := by
  have horth := rowVec_orthonormal hU
  have h11 : inner ℝ (rowVec U 1) (rowVec U 1) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 1, one_pow]
  have h22 : inner ℝ (rowVec U 2) (rowVec U 2) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 2, one_pow]
  have h12 : inner ℝ (rowVec U 1) (rowVec U 2) = 0 := horth.2 (by decide : (1 : Fin 3) ≠ 2)
  have h21 : inner ℝ (rowVec U 2) (rowVec U 1) = 0 := horth.2 (by decide : (2 : Fin 3) ≠ 1)
  rw [planeMap_apply, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
  simp only [starRingEnd_apply, star_trivial, h11, h22, h12, h21]
  ring

private lemma hausdorff_quarter_aux {c : NNReal} {μ₁ μ₂ : Measure E2}
    (hEq : c • μ₁ = μ₂) (hball_pos : (0 : ENNReal) < μ₂ (Metric.ball (0 : E2) 1))
    {A B : Set E2} (hAB : A ⊆ B) (hBfin : μ₂ B ≠ ⊤)
    (hvol : (μ₂ A).toReal = (μ₂ B).toReal / 4) :
    μ₁ A = μ₁ B / 4 := by
  have hc0 : (c : ENNReal) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure E2 => μ (Metric.ball (0 : E2) 1)) hEq
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, h0, zero_mul] at h1
    exact (ne_of_gt hball_pos) h1.symm
  have hc_top : (c : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hvol_eq : ∀ S : Set E2, μ₂ S = (c : ENNReal) * μ₁ S := fun S => by
    have h1 := congrArg (fun μ : Measure E2 => μ S) hEq.symm
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
    exact h1
  have hAfin : μ₂ A ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono hAB)
  have hvol_quarter : μ₂ A = μ₂ B / 4 :=
    (ENNReal.toReal_eq_toReal_iff' hAfin (ENNReal.div_ne_top hBfin (by norm_num))).mp (by
      rw [hvol, ENNReal.toReal_div]
      norm_num)
  rw [hvol_eq A, hvol_eq B, mul_div_assoc] at hvol_quarter
  exact (ENNReal.mul_right_inj hc0 hc_top).mp hvol_quarter

/-- Clean version with `A ⊆ B` avoiding any `volume A = ⊤` case. -/
private lemma hausdorff_quarter_of_volume_quarter' {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set)
    {A B : Set E2} (hAB : A ⊆ B) (hBfin : volume B ≠ ⊤)
    (hvol : (volume A).toReal = (volume B).toReal / 4) :
    μH[2] (planeMap U '' A) = μH[2] (planeMap U '' B) / 4 := by
  rw [(isometry_planeMap hU).hausdorffMeasure_image (Or.inl (by norm_num)),
      (isometry_planeMap hU).hausdorffMeasure_image (Or.inl (by norm_num))]
  have hE := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E2)
  rw [Measure.euclideanHausdorffMeasure_def] at hE
  have hrank : ((Module.finrank ℝ E2 : ℕ) : ℝ) = 2 := by simp [E2]
  have hq := hausdorff_quarter_aux hE (Metric.measure_ball_pos volume (0 : E2) one_pos)
    hAB hBfin hvol
  have hA : μH[(Module.finrank ℝ E2 : ℝ)] A = μH[2] A := congrArg (fun d : ℝ => μH[d] A) hrank
  have hB : μH[(Module.finrank ℝ E2 : ℝ)] B = μH[2] B := congrArg (fun d : ℝ => μH[d] B) hrank
  rwa [hA, hB] at hq

private lemma linearIsometryEquiv_vol2_preimage (L : E2 ≃ₗᵢ[ℝ] E2) (S : Set E2) :
    volume (L ⁻¹' S) = volume S := by
  have hmp : MeasurePreserving L.toHomeomorph.toMeasurableEquiv volume volume := L.measurePreserving
  exact hmp.measure_preimage_equiv S

private lemma linearIsometryEquiv_vol3_preimage (L : E3 ≃ₗᵢ[ℝ] E3) (S : Set E3) :
    volume (L ⁻¹' S) = volume S := by
  have hmp : MeasurePreserving L.toHomeomorph.toMeasurableEquiv volume volume := L.measurePreserving
  exact hmp.measure_preimage_equiv S

private lemma vol2_neg (S : Set E2) : volume (-S) = volume S := by
  have hpre : (-S : Set E2) = (LinearIsometryEquiv.neg ℝ : E2 ≃ₗᵢ[ℝ] E2) ⁻¹' S := rfl
  rw [hpre]
  exact linearIsometryEquiv_vol2_preimage (LinearIsometryEquiv.neg ℝ) S

private def flipY : E2 ≃ₗᵢ[ℝ] E2 where
  toFun p := WithLp.toLp 2 ![p 0, -p 1]
  invFun p := WithLp.toLp 2 ![p 0, -p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp; ring
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    have hsq : ‖(WithLp.toLp 2 ![p 0, -p 1] : E2)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    change ‖(WithLp.toLp 2 ![p 0, -p 1] : E2)‖ = ‖p‖
    nlinarith [norm_nonneg (WithLp.toLp 2 ![p 0, -p 1] : E2), norm_nonneg p]

private def rot90 : E2 ≃ₗᵢ[ℝ] E2 where
  toFun p := WithLp.toLp 2 ![-p 1, p 0]
  invFun p := WithLp.toLp 2 ![p 1, -p 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp; ring
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    have hsq : ‖(WithLp.toLp 2 ![-p 1, p 0] : E2)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    change ‖(WithLp.toLp 2 ![-p 1, p 0] : E2)‖ = ‖p‖
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-p 1, p 0] : E2), norm_nonneg p]

/- ## Section 3: 2D section quadrant area and unique `D₄`-equivariant angle `α(U)` -/

private def secSet (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) : Set E2 :=
  planeMap U ⁻¹' K

private def wedge2 (α : ℝ) : Set E2 :=
  {p : E2 | 0 < Real.cos α * p 0 + Real.sin α * p 1 ∧ 0 < Real.cos α * p 0 - Real.sin α * p 1}

private noncomputable def secArea (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (volume (secSet K U)).toReal

private noncomputable def quadArea (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ) : ℝ :=
  (volume (secSet K U ∩ wedge2 α)).toReal

private lemma line2_null (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : E2 | a * p 0 + b * p 1 = 0} = 0 := by
  let L : E2 →ₗ[ℝ] ℝ :=
    { toFun := fun p => a * p 0 + b * p 1
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro htop
    rcases hab with ha | hb
    · have hm : (WithLp.toLp 2 ![1, 0] : E2) ∈ LinearMap.ker L := by rw [htop]; trivial
      simp [L] at hm
      exact ha hm
    · have hm : (WithLp.toLp 2 ![0, 1] : E2) ∈ LinearMap.ker L := by rw [htop]; trivial
      simp [L] at hm
      exact hb hm
  have hset : {p : E2 | a * p 0 + b * p 1 = 0} = (LinearMap.ker L : Set E2) := by
    ext p
    simp [L]
  rw [hset]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hker

private lemma secSet_props {K : Set E3} {r R : ℝ}
    (hconv : Convex ℝ K) (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    Convex ℝ (secSet K U) ∧ IsClosed (secSet K U) ∧
      Metric.ball (0 : E2) r ⊆ secSet K U ∧ secSet K U ⊆ Metric.closedBall (0 : E2) R ∧
      (∀ p ∈ secSet K U, -p ∈ secSet K U) := by
  have hiso := isometry_planeMap hU
  refine ⟨hconv.linear_preimage (planeMap U), hKc.isClosed.preimage hiso.continuous, ?_, ?_, ?_⟩
  · intro p hp
    have hnorm : ‖planeMap U p‖ < r := by
      have := hiso.dist_eq p 0
      simp only [map_zero, dist_zero_right] at this
      rw [this]
      simpa [Metric.mem_ball, dist_zero_right] using hp
    change planeMap U p ∈ K
    exact interior_subset (hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm))
  · intro p hp
    have hnorm : ‖planeMap U p‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
    have := hiso.dist_eq p 0
    simp only [map_zero, dist_zero_right] at this
    rw [Metric.mem_closedBall, dist_zero_right, ← this]
    exact hnorm
  · intro p hp
    change planeMap U (-p) ∈ K
    rw [map_neg]
    exact hsym _ hp

private lemma secSet_interior_maps_to_interior {K : Set E3}
    (hconv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} {p : E2} (hp : p ∈ interior (secSet K U)) :
    planeMap U p ∈ interior K := by
  by_cases hp0 : p = 0
  · subst hp0; simpa using h0
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    let t : ℝ := 1 + ε / (2 * ‖p‖)
    have hpnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have ht : 1 < t := by
      dsimp only [t]
      linarith [div_pos hε (by positivity : (0 : ℝ) < 2 * ‖p‖)]
    have htp : t • p ∈ secSet K U := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : t • p - p = (ε / (2 * ‖p‖)) • p := by
        dsimp only [t]
        rw [add_smul, one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
        mul_div_assoc, mul_comm 2 ‖p‖, ← div_div, div_self (ne_of_gt hpnorm), mul_one_div]
      linarith
    have hmem : t • planeMap U p ∈ K := by
      rw [← map_smul]
      exact htp
    exact mem_interior_of_smul_mem hconv h0 ht hmem

private lemma continuousOn_secArea {K : Set E3} {r R : ℝ}
    (hconv : Convex ℝ K) (hKc : IsCompact K) (h0 : (0 : E3) ∈ interior K)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R) :
    ContinuousOn (secArea K) SO3Set := by
  intro U hU
  have : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  have hprops := secSet_props hconv hKc hsym hball hR hU
  have hbound_int : Integrable ((Metric.closedBall (0 : E2) R).indicator (1 : E2 → ℝ)) volume :=
    (integrableOn_const (by exact (isCompact_closedBall (0 : E2) R).measure_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hmeas_sec : ∀ V : Matrix (Fin 3) (Fin 3) ℝ, MeasurableSet (secSet K V) := fun V =>
    hKc.isClosed.measurableSet.preimage (continuous_planeMap V).measurable
  have hrew : ∀ V : Matrix (Fin 3) (Fin 3) ℝ,
      secArea K V = ∫ p : E2, (secSet K V).indicator (1 : E2 → ℝ) p := fun V => by
    unfold secArea
    rw [integral_indicator_one (hmeas_sec V)]
    rfl
  rw [ContinuousWithinAt, hrew U]
  have hgoal : Tendsto (fun V => ∫ p : E2, (secSet K V).indicator (1 : E2 → ℝ) p)
      (𝓝[SO3Set] U) (𝓝 (∫ p : E2, (secSet K U).indicator (1 : E2 → ℝ) p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := (Metric.closedBall (0 : E2) R).indicator (1 : E2 → ℝ)) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall (fun V => ?_)
      exact (aestronglyMeasurable_const.indicator (hmeas_sec V))
    · refine eventually_nhdsWithin_of_forall (fun V hV => ?_)
      refine Eventually.of_forall (fun p => ?_)
      have hsub := (secSet_props hconv hKc hsym hball hR hV).2.2.2.1
      by_cases hp : p ∈ secSet K V
      · simp [hp, hsub hp]
      · simp only [Set.indicator_of_notMem hp, norm_zero]
        by_cases hpR : p ∈ Metric.closedBall (0 : E2) R <;> simp [hpR]
    · have hfront : volume (frontier (secSet K U)) = 0 :=
        hprops.1.addHaar_frontier volume
      refine ae_iff.mpr (measure_mono_null (fun p hp => ?_) hfront)
      by_contra hnotf
      apply hp
      by_cases hpU : p ∈ secSet K U
      · have hpint : p ∈ interior (secSet K U) := by
          rw [frontier, hprops.2.1.closure_eq] at hnotf
          exact not_not.mp (fun h => hnotf ⟨hpU, h⟩)
        have hmap_int : planeMap U p ∈ interior K := secSet_interior_maps_to_interior hconv h0 hpint
        have hcont_eval : Continuous (fun V : Matrix (Fin 3) (Fin 3) ℝ => planeMap V p) := by
          change Continuous (fun V : Matrix (Fin 3) (Fin 3) ℝ => p 0 • rowVec V 1 + p 1 • rowVec V 2)
          exact ((continuous_const (y := p 0)).smul (continuous_rowVec 1)).add
            ((continuous_const (y := p 1)).smul (continuous_rowVec 2))
        have hev : ∀ᶠ V in 𝓝[SO3Set] U, planeMap V p ∈ interior K :=
          nhdsWithin_le_nhds (hcont_eval.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hmap_int))
        exact tendsto_const_nhds.congr' (hev.mono (fun V hV => by
          dsimp only
          have hpV : p ∈ secSet K V := interior_subset (s := K) hV
          rw [Set.indicator_of_mem hpU, Set.indicator_of_mem hpV]))
      · have hcont_eval : Continuous (fun V : Matrix (Fin 3) (Fin 3) ℝ => planeMap V p) := by
          change Continuous (fun V : Matrix (Fin 3) (Fin 3) ℝ => p 0 • rowVec V 1 + p 1 • rowVec V 2)
          exact ((continuous_const (y := p 0)).smul (continuous_rowVec 1)).add
            ((continuous_const (y := p 1)).smul (continuous_rowVec 2))
        have hopen : IsOpen Kᶜ := hKc.isClosed.isOpen_compl
        have hev : ∀ᶠ V in 𝓝[SO3Set] U, planeMap V p ∉ K :=
          nhdsWithin_le_nhds (hcont_eval.continuousAt.preimage_mem_nhds (hopen.mem_nhds hpU))
        exact tendsto_const_nhds.congr' (hev.mono (fun V hV => by
          dsimp only
          have hpV : p ∉ secSet K V := hV
          rw [Set.indicator_of_notMem hpU, Set.indicator_of_notMem hpV]))
  exact hgoal.congr (fun V => (hrew V).symm)

private lemma continuousOn_quadArea {K : Set E3} {r R : ℝ}
    (hconv : Convex ℝ K) (hKc : IsCompact K) (h0 : (0 : E3) ∈ interior K)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R) :
    ContinuousOn (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ => quadArea K q.1 q.2)
      (SO3Set ×ˢ univ) := by
  intro ⟨U, α⟩ ⟨hU, _⟩
  have : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  have hprops := secSet_props hconv hKc hsym hball hR hU
  have hbound_int : Integrable ((Metric.closedBall (0 : E2) R).indicator (1 : E2 → ℝ)) volume :=
    (integrableOn_const (by exact (isCompact_closedBall (0 : E2) R).measure_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hmeas_q : ∀ (V : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ), MeasurableSet (secSet K V ∩ wedge2 β) :=
    fun V β => by
      refine (hKc.isClosed.measurableSet.preimage (continuous_planeMap V).measurable).inter ?_
      have hc1 : Continuous (fun p : E2 => Real.cos β * p 0 + Real.sin β * p 1) :=
        (continuous_const.mul (continuous_e2_coord 0)).add (continuous_const.mul (continuous_e2_coord 1))
      have hc2 : Continuous (fun p : E2 => Real.cos β * p 0 - Real.sin β * p 1) :=
        (continuous_const.mul (continuous_e2_coord 0)).sub (continuous_const.mul (continuous_e2_coord 1))
      have hm1 : MeasurableSet {p : E2 | 0 < Real.cos β * p 0 + Real.sin β * p 1} :=
        measurableSet_lt measurable_const hc1.measurable
      have hm2 : MeasurableSet {p : E2 | 0 < Real.cos β * p 0 - Real.sin β * p 1} :=
        measurableSet_lt measurable_const hc2.measurable
      exact hm1.inter hm2
  have hrew : ∀ q : Matrix (Fin 3) (Fin 3) ℝ × ℝ,
      quadArea K q.1 q.2 = ∫ p : E2, (secSet K q.1 ∩ wedge2 q.2).indicator (1 : E2 → ℝ) p :=
    fun q => by
      unfold quadArea
      rw [integral_indicator_one (hmeas_q q.1 q.2)]
      rfl
  rw [ContinuousWithinAt, hrew (U, α)]
  have hgoal : Tendsto (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ =>
        ∫ p : E2, (secSet K q.1 ∩ wedge2 q.2).indicator (1 : E2 → ℝ) p)
      (𝓝[SO3Set ×ˢ univ] (U, α))
      (𝓝 (∫ p : E2, (secSet K U ∩ wedge2 α).indicator (1 : E2 → ℝ) p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := (Metric.closedBall (0 : E2) R).indicator (1 : E2 → ℝ)) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall (fun q => ?_)
      exact (aestronglyMeasurable_const.indicator (hmeas_q q.1 q.2))
    · refine eventually_nhdsWithin_of_forall (fun q hq => ?_)
      refine Eventually.of_forall (fun p => ?_)
      have hsub := (secSet_props hconv hKc hsym hball hR hq.1).2.2.2.1
      by_cases hp : p ∈ secSet K q.1 ∩ wedge2 q.2
      · simp [hp, hsub hp.1]
      · simp only [Set.indicator_of_notMem hp, norm_zero]
        by_cases hpR : p ∈ Metric.closedBall (0 : E2) R <;> simp [hpR]
    · have hcs_ne : Real.cos α ≠ 0 ∨ Real.sin α ≠ 0 := by
        by_contra h
        push Not at h
        have := Real.sin_sq_add_cos_sq α
        rw [h.1, h.2] at this
        norm_num at this
      have hcs_ne2 : Real.cos α ≠ 0 ∨ -Real.sin α ≠ 0 := by
        rcases hcs_ne with h | h
        · exact Or.inl h
        · exact Or.inr (neg_ne_zero.mpr h)
      let bad : Set E2 := frontier (secSet K U) ∪
        {p : E2 | Real.cos α * p 0 + Real.sin α * p 1 = 0} ∪
        {p : E2 | Real.cos α * p 0 + (-Real.sin α) * p 1 = 0}
      have hbad_null : volume bad = 0 := by
        refine measure_union_null (measure_union_null (hprops.1.addHaar_frontier volume)
          (line2_null (Real.cos α) (Real.sin α) hcs_ne))
          (line2_null (Real.cos α) (-Real.sin α) hcs_ne2)
      refine ae_iff.mpr (measure_mono_null (fun p hp => ?_) hbad_null)
      by_contra hnotb
      apply hp
      have hnotf : p ∉ frontier (secSet K U) := fun h => hnotb (Or.inl (Or.inl h))
      have hne1 : Real.cos α * p 0 + Real.sin α * p 1 ≠ 0 := fun h => hnotb (Or.inl (Or.inr h))
      have hne2 : Real.cos α * p 0 - Real.sin α * p 1 ≠ 0 := fun h =>
        hnotb (Or.inr (by change Real.cos α * p 0 + (-Real.sin α) * p 1 = 0; linarith))
      have hcont_eval : Continuous (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ => planeMap q.1 p) := by
        change Continuous (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ => p 0 • rowVec q.1 1 + p 1 • rowVec q.1 2)
        exact ((continuous_const (y := p 0)).smul ((continuous_rowVec 1).comp continuous_fst)).add
          ((continuous_const (y := p 1)).smul ((continuous_rowVec 2).comp continuous_fst))
      have hcont_l1 : Continuous (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ =>
          Real.cos q.2 * p 0 + Real.sin q.2 * p 1) :=
        ((Real.continuous_cos.comp continuous_snd).mul continuous_const).add
          ((Real.continuous_sin.comp continuous_snd).mul continuous_const)
      have hcont_l2 : Continuous (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ =>
          Real.cos q.2 * p 0 - Real.sin q.2 * p 1) :=
        ((Real.continuous_cos.comp continuous_snd).mul continuous_const).sub
          ((Real.continuous_sin.comp continuous_snd).mul continuous_const)
      by_cases hmem : p ∈ secSet K U ∩ wedge2 α
      · have hpint : p ∈ interior (secSet K U) := by
          rw [frontier, hprops.2.1.closure_eq] at hnotf
          exact not_not.mp (fun h => hnotf ⟨hmem.1, h⟩)
        have hmap_int : planeMap U p ∈ interior K := secSet_interior_maps_to_interior hconv h0 hpint
        have hev1 : ∀ᶠ q in 𝓝[SO3Set ×ˢ univ] (U, α), planeMap q.1 p ∈ interior K :=
          nhdsWithin_le_nhds ((hcont_eval.continuousAt (x := (U, α))).preimage_mem_nhds
            (isOpen_interior.mem_nhds hmap_int))
        have hev2 : ∀ᶠ q in 𝓝[SO3Set ×ˢ univ] (U, α), 0 < Real.cos q.2 * p 0 + Real.sin q.2 * p 1 :=
          nhdsWithin_le_nhds ((hcont_l1.continuousAt (x := (U, α))).preimage_mem_nhds
            (isOpen_Ioi.mem_nhds hmem.2.1))
        have hev3 : ∀ᶠ q in 𝓝[SO3Set ×ˢ univ] (U, α), 0 < Real.cos q.2 * p 0 - Real.sin q.2 * p 1 :=
          nhdsWithin_le_nhds ((hcont_l2.continuousAt (x := (U, α))).preimage_mem_nhds
            (isOpen_Ioi.mem_nhds hmem.2.2))
        exact tendsto_const_nhds.congr' ((hev1.and (hev2.and hev3)).mono (fun q hq => by
          dsimp only
          have hqmem : p ∈ secSet K q.1 ∩ wedge2 q.2 :=
            ⟨interior_subset (s := K) hq.1, hq.2.1, hq.2.2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hqmem]))
      · by_cases hpU : p ∈ secSet K U
        · have hnotw : p ∉ wedge2 α := fun hw => hmem ⟨hpU, hw⟩
          have hneg : Real.cos α * p 0 + Real.sin α * p 1 < 0 ∨
              Real.cos α * p 0 - Real.sin α * p 1 < 0 := by
            by_contra h
            push Not at h
            exact hnotw ⟨lt_of_le_of_ne h.1 hne1.symm, lt_of_le_of_ne h.2 hne2.symm⟩
          rcases hneg with hl1 | hl2
          · have hev : ∀ᶠ q in 𝓝[SO3Set ×ˢ univ] (U, α),
                Real.cos q.2 * p 0 + Real.sin q.2 * p 1 < 0 :=
              nhdsWithin_le_nhds ((hcont_l1.continuousAt (x := (U, α))).preimage_mem_nhds
                (isOpen_Iio.mem_nhds hl1))
            exact tendsto_const_nhds.congr' (hev.mono (fun q hq => by
              dsimp only
              have hqn : p ∉ secSet K q.1 ∩ wedge2 q.2 := fun hm =>
                lt_asymm hq hm.2.1
              rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hqn]))
          · have hev : ∀ᶠ q in 𝓝[SO3Set ×ˢ univ] (U, α),
                Real.cos q.2 * p 0 - Real.sin q.2 * p 1 < 0 :=
              nhdsWithin_le_nhds ((hcont_l2.continuousAt (x := (U, α))).preimage_mem_nhds
                (isOpen_Iio.mem_nhds hl2))
            exact tendsto_const_nhds.congr' (hev.mono (fun q hq => by
              dsimp only
              have hqn : p ∉ secSet K q.1 ∩ wedge2 q.2 := fun hm =>
                lt_asymm hq hm.2.2
              rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hqn]))
        · have hev : ∀ᶠ q in 𝓝[SO3Set ×ˢ univ] (U, α), planeMap q.1 p ∉ K :=
            nhdsWithin_le_nhds ((hcont_eval.continuousAt (x := (U, α))).preimage_mem_nhds
              (hKc.isClosed.isOpen_compl.mem_nhds hpU))
          exact tendsto_const_nhds.congr' (hev.mono (fun q hq => by
            dsimp only
            have hqn : p ∉ secSet K q.1 ∩ wedge2 q.2 := fun hm => hq hm.1
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hqn]))
  exact hgoal.congr (fun q => (hrew q).symm)

private lemma quadArea_zero {K : Set E3} {r R : ℝ}
    (hconv : Convex ℝ K) (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    quadArea K U 0 = secArea K U / 2 := by
  have hprops := secSet_props hconv hKc hsym hball hR hU
  have hfin : volume (secSet K U) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E2) R).measure_lt_top.ne
      (measure_mono hprops.2.2.2.1)
  have hw0 : wedge2 0 = {p : E2 | 0 < p 0} := by
    ext p; simp [wedge2]
  have hpos_neg : volume (secSet K U ∩ {p : E2 | 0 < p 0}) =
      volume (secSet K U ∩ {p : E2 | p 0 < 0}) := by
    have hneg_set : -(secSet K U ∩ {p : E2 | 0 < p 0}) = secSet K U ∩ {p : E2 | p 0 < 0} := by
      ext p
      rw [Set.mem_neg, mem_inter_iff, mem_inter_iff]
      change (-p ∈ secSet K U ∧ 0 < (-p) 0) ↔ (p ∈ secSet K U ∧ p 0 < 0)
      rw [PiLp.neg_apply, neg_pos]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa using hprops.2.2.2.2 (-p) h1, h2⟩,
             fun ⟨h1, h2⟩ => ⟨hprops.2.2.2.2 p h1, h2⟩⟩
    rw [← hneg_set, vol2_neg]
  have hnull : volume (secSet K U ∩ {p : E2 | p 0 = 0}) = 0 := by
    refine measure_mono_null inter_subset_right ?_
    have heq : {p : E2 | p 0 = 0} = {p : E2 | 1 * p 0 + 0 * p 1 = 0} := by ext p; simp
    rw [heq]
    exact line2_null 1 0 (Or.inl one_ne_zero)
  have hmeas : MeasurableSet {p : E2 | 0 < p 0} :=
    measurableSet_lt measurable_const (continuous_e2_coord 0).measurable
  have hsplit : volume (secSet K U ∩ {p : E2 | 0 < p 0}) +
      volume (secSet K U ∩ {p : E2 | p 0 < 0}) = volume (secSet K U) := by
    rw [← measure_inter_add_sdiff (secSet K U) hmeas]
    congr 1
    apply le_antisymm
    · exact measure_mono (fun p ⟨h1, h2⟩ => ⟨h1, by change ¬ (0 < p 0); change p 0 < 0 at h2; linarith⟩)
    · calc
        volume (secSet K U \ {p : E2 | 0 < p 0})
            ≤ volume ((secSet K U ∩ {p : E2 | p 0 < 0}) ∪
                (secSet K U ∩ {p : E2 | p 0 = 0})) := by
              refine measure_mono (fun p ⟨h1, h2⟩ => ?_)
              change ¬ (0 < p 0) at h2
              rcases lt_or_eq_of_le (not_lt.mp h2) with h | h
              · exact Or.inl ⟨h1, h⟩
              · exact Or.inr ⟨h1, h⟩
        _ ≤ volume (secSet K U ∩ {p : E2 | p 0 < 0}) +
              volume (secSet K U ∩ {p : E2 | p 0 = 0}) := measure_union_le _ _
        _ = volume (secSet K U ∩ {p : E2 | p 0 < 0}) := by rw [hnull, add_zero]
  have hreal := toReal_add_eq hsplit hfin
  have heqR := congrArg ENNReal.toReal hpos_neg
  unfold quadArea secArea
  rw [hw0]
  linarith

private lemma quadArea_pi_div_two (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    quadArea K U (Real.pi / 2) = 0 := by
  unfold quadArea
  have hemp : wedge2 (Real.pi / 2) = ∅ := by
    ext p
    simp only [wedge2, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
      zero_add, zero_sub, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro h
    linarith
  rw [hemp, inter_empty, measure_empty, ENNReal.toReal_zero]

private lemma secArea_pos {K : Set E3} {r R : ℝ} (hr : 0 < r)
    (hconv : Convex ℝ K) (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    0 < secArea K U := by
  have hprops := secSet_props hconv hKc hsym hball hR hU
  have hfin : volume (secSet K U) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E2) R).measure_lt_top.ne
      (measure_mono hprops.2.2.2.1)
  have hpos : 0 < volume (secSet K U) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E2) hr) (measure_mono hprops.2.2.1)
  exact ENNReal.toReal_pos (ne_of_gt hpos) hfin

private lemma quadArea_strictAntiOn {K : Set E3} {r R : ℝ} (hr : 0 < r)
    (hconv : Convex ℝ K) (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    StrictAntiOn (quadArea K U) (Icc 0 (Real.pi / 2)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hprops := secSet_props hconv hKc hsym hball hR hU
  have hfin : volume (secSet K U) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E2) R).measure_lt_top.ne
      (measure_mono hprops.2.2.2.1)
  have hsub : secSet K U ∩ wedge2 α₂ ⊆ secSet K U ∩ wedge2 α₁ := by
    intro p ⟨hpK, hp1, hp2⟩
    refine ⟨hpK, ?_, ?_⟩
    · by_cases hα₂_eq : α₂ = Real.pi / 2
      · subst hα₂_eq
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
          zero_add, zero_sub] at hp1 hp2
        linarith
      · have hc2 : 0 < Real.cos α₂ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₁.1, Real.pi_pos], lt_of_le_of_ne hα₂.2 hα₂_eq⟩
        have hs2 : 0 < Real.sin α₂ :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hα₁.1]) (by linarith [hα₂.2, Real.pi_pos])
        have hc1 : Real.cos α₂ < Real.cos α₁ :=
          Real.strictAntiOn_cos ⟨hα₁.1, by linarith [hα₁.2, Real.pi_pos]⟩
            ⟨hα₂.1, by linarith [hα₂.2, Real.pi_pos]⟩ hlt
        have hs1 : Real.sin α₁ < Real.sin α₂ :=
          Real.strictMonoOn_sin ⟨by linarith [hα₁.1, Real.pi_pos], hα₁.2⟩
            ⟨by linarith [hα₂.1, Real.pi_pos], hα₂.2⟩ hlt
        have hs1_nn : 0 ≤ Real.sin α₁ := Real.sin_nonneg_of_nonneg_of_le_pi hα₁.1 (by linarith [hα₁.2, Real.pi_pos])
        have hp0 : 0 < p 0 := by nlinarith
        have habs : |p 1| * Real.sin α₂ < p 0 * Real.cos α₂ := by
          rcases le_total 0 (p 1) with h1 | h1
          · rw [abs_of_nonneg h1]; linarith
          · rw [abs_of_nonpos h1]; linarith
        have hstep : |p 1| * Real.sin α₁ < p 0 * Real.cos α₁ := by
          have h1 : |p 1| * Real.sin α₁ ≤ |p 1| * Real.sin α₂ :=
            mul_le_mul_of_nonneg_left (le_of_lt hs1) (abs_nonneg _)
          have h2 : p 0 * Real.cos α₂ < p 0 * Real.cos α₁ :=
            mul_lt_mul_of_pos_left hc1 hp0
          linarith
        have hle1 : -p 1 ≤ |p 1| := neg_le_abs (p 1)
        nlinarith [mul_le_mul_of_nonneg_right hle1 hs1_nn]
    · by_cases hα₂_eq : α₂ = Real.pi / 2
      · subst hα₂_eq
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
          zero_add, zero_sub] at hp1 hp2
        linarith
      · have hc2 : 0 < Real.cos α₂ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₁.1, Real.pi_pos], lt_of_le_of_ne hα₂.2 hα₂_eq⟩
        have hs2 : 0 < Real.sin α₂ :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hα₁.1]) (by linarith [hα₂.2, Real.pi_pos])
        have hc1 : Real.cos α₂ < Real.cos α₁ :=
          Real.strictAntiOn_cos ⟨hα₁.1, by linarith [hα₁.2, Real.pi_pos]⟩
            ⟨hα₂.1, by linarith [hα₂.2, Real.pi_pos]⟩ hlt
        have hs1 : Real.sin α₁ < Real.sin α₂ :=
          Real.strictMonoOn_sin ⟨by linarith [hα₁.1, Real.pi_pos], hα₁.2⟩
            ⟨by linarith [hα₂.1, Real.pi_pos], hα₂.2⟩ hlt
        have hs1_nn : 0 ≤ Real.sin α₁ := Real.sin_nonneg_of_nonneg_of_le_pi hα₁.1 (by linarith [hα₁.2, Real.pi_pos])
        have hp0 : 0 < p 0 := by nlinarith
        have habs : |p 1| * Real.sin α₂ < p 0 * Real.cos α₂ := by
          rcases le_total 0 (p 1) with h1 | h1
          · rw [abs_of_nonneg h1]; linarith
          · rw [abs_of_nonpos h1]; linarith
        have hstep : |p 1| * Real.sin α₁ < p 0 * Real.cos α₁ := by
          have h1 : |p 1| * Real.sin α₁ ≤ |p 1| * Real.sin α₂ :=
            mul_le_mul_of_nonneg_left (le_of_lt hs1) (abs_nonneg _)
          have h2 : p 0 * Real.cos α₂ < p 0 * Real.cos α₁ :=
            mul_lt_mul_of_pos_left hc1 hp0
          linarith
        have hle1 : p 1 ≤ |p 1| := le_abs_self (p 1)
        nlinarith [mul_le_mul_of_nonneg_right hle1 hs1_nn]
  -- Construct a nonempty open set inside (secSet K U ∩ wedge2 α₁) \ (secSet K U ∩ wedge2 α₂)
  let θ : ℝ := Real.pi / 2 - (α₁ + α₂) / 2
  let pstar : E2 := WithLp.toLp 2 ![(r / 2) * Real.cos θ, (r / 2) * Real.sin θ]
  let Wopen : Set E2 := Metric.ball (0 : E2) r ∩ wedge2 α₁ ∩
    {p : E2 | Real.cos α₂ * p 0 - Real.sin α₂ * p 1 < 0}
  have hWopen : IsOpen Wopen := by
    refine (Metric.isOpen_ball.inter ?_).inter ?_
    · have ho1 : IsOpen {p : E2 | 0 < Real.cos α₁ * p 0 + Real.sin α₁ * p 1} :=
        isOpen_lt continuous_const ((continuous_const.mul (continuous_e2_coord 0)).add
          (continuous_const.mul (continuous_e2_coord 1)))
      have ho2 : IsOpen {p : E2 | 0 < Real.cos α₁ * p 0 - Real.sin α₁ * p 1} :=
        isOpen_lt continuous_const ((continuous_const.mul (continuous_e2_coord 0)).sub
          (continuous_const.mul (continuous_e2_coord 1)))
      exact ho1.inter ho2
    · exact isOpen_lt ((continuous_const.mul (continuous_e2_coord 0)).sub
        (continuous_const.mul (continuous_e2_coord 1))) continuous_const
  have hpstar_mem : pstar ∈ Wopen := by
    have hnorm_sq : ‖pstar‖ ^ 2 = (r / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two]
      simp only [pstar, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hball_mem : pstar ∈ Metric.ball (0 : E2) r := by
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg pstar]
    have hcos_sub_id : ∀ a b : ℝ, Real.cos a * Real.cos b + Real.sin a * Real.sin b = Real.cos (b - a) :=
      fun a b => by rw [Real.cos_sub]; ring
    have hcos_add_id : ∀ a b : ℝ, Real.cos a * Real.cos b - Real.sin a * Real.sin b = Real.cos (b + a) :=
      fun a b => by rw [Real.cos_add]; ring
    have hsum1 : Real.cos α₁ * ((r / 2) * Real.cos θ) + Real.sin α₁ * ((r / 2) * Real.sin θ) =
        (r / 2) * Real.sin ((α₁ + α₂) / 2 + α₁) := by
      have h1 := hcos_sub_id α₁ θ
      have h2 : Real.cos (θ - α₁) = Real.sin ((α₁ + α₂) / 2 + α₁) := by
        dsimp only [θ]
        rw [show Real.pi / 2 - (α₁ + α₂) / 2 - α₁ = Real.pi / 2 - ((α₁ + α₂) / 2 + α₁) by ring,
          Real.cos_pi_div_two_sub]
      rw [← h2, ← h1]; ring
    have hdiff1 : Real.cos α₁ * ((r / 2) * Real.cos θ) - Real.sin α₁ * ((r / 2) * Real.sin θ) =
        (r / 2) * Real.sin ((α₂ - α₁) / 2) := by
      have h1 := hcos_add_id α₁ θ
      have h2 : Real.cos (θ + α₁) = Real.sin ((α₂ - α₁) / 2) := by
        dsimp only [θ]
        rw [show Real.pi / 2 - (α₁ + α₂) / 2 + α₁ = Real.pi / 2 - ((α₂ - α₁) / 2) by ring,
          Real.cos_pi_div_two_sub]
      rw [← h2, ← h1]; ring
    have hdiff2 : Real.cos α₂ * ((r / 2) * Real.cos θ) - Real.sin α₂ * ((r / 2) * Real.sin θ) =
        -((r / 2) * Real.sin ((α₂ - α₁) / 2)) := by
      have h1 := hcos_add_id α₂ θ
      have h2 : Real.cos (θ + α₂) = -Real.sin ((α₂ - α₁) / 2) := by
        dsimp only [θ]
        rw [show Real.pi / 2 - (α₁ + α₂) / 2 + α₂ = Real.pi / 2 + ((α₂ - α₁) / 2) by ring,
          Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      have h3 : Real.cos α₂ * ((r / 2) * Real.cos θ) - Real.sin α₂ * ((r / 2) * Real.sin θ) =
          (r / 2) * (Real.cos α₂ * Real.cos θ - Real.sin α₂ * Real.sin θ) := by ring
      rw [h3, h1, h2]; ring
    have hs_pos1 : 0 < Real.sin ((α₁ + α₂) / 2 + α₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα₁.1]) (by linarith [hα₁.2, hα₂.2, Real.pi_pos])
    have hs_pos2 : 0 < Real.sin ((α₂ - α₁) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα₁.1, hα₂.2, Real.pi_pos])
    refine ⟨⟨hball_mem, ?_, ?_⟩, ?_⟩
    · change 0 < Real.cos α₁ * ((r / 2) * Real.cos θ) + Real.sin α₁ * ((r / 2) * Real.sin θ)
      rw [hsum1]; positivity
    · change 0 < Real.cos α₁ * ((r / 2) * Real.cos θ) - Real.sin α₁ * ((r / 2) * Real.sin θ)
      rw [hdiff1]; positivity
    · change Real.cos α₂ * ((r / 2) * Real.cos θ) - Real.sin α₂ * ((r / 2) * Real.sin θ) < 0
      rw [hdiff2]; linarith [mul_pos (half_pos hr) hs_pos2]
  have hWsub : Wopen ⊆ (secSet K U ∩ wedge2 α₁) \ (secSet K U ∩ wedge2 α₂) := by
    intro p ⟨⟨hb, hw1⟩, hlt2⟩
    refine ⟨⟨hprops.2.2.1 hb, hw1⟩, fun hm => ?_⟩
    have hlt2' : Real.cos α₂ * p 0 - Real.sin α₂ * p 1 < 0 := hlt2
    have hgt2 : 0 < Real.cos α₂ * p 0 - Real.sin α₂ * p 1 := hm.2.2
    linarith
  have hWpos : 0 < volume Wopen := hWopen.measure_pos volume ⟨pstar, hpstar_mem⟩
  have hmeas2 : MeasurableSet (secSet K U ∩ wedge2 α₂) := by
    refine hprops.2.1.measurableSet.inter ?_
    have hm1 : MeasurableSet {p : E2 | 0 < Real.cos α₂ * p 0 + Real.sin α₂ * p 1} :=
      measurableSet_lt measurable_const ((continuous_const.mul (continuous_e2_coord 0)).add
        (continuous_const.mul (continuous_e2_coord 1))).measurable
    have hm2 : MeasurableSet {p : E2 | 0 < Real.cos α₂ * p 0 - Real.sin α₂ * p 1} :=
      measurableSet_lt measurable_const ((continuous_const.mul (continuous_e2_coord 0)).sub
        (continuous_const.mul (continuous_e2_coord 1))).measurable
    exact hm1.inter hm2
  have hdiff_eq : volume (secSet K U ∩ wedge2 α₂) +
      volume ((secSet K U ∩ wedge2 α₁) \ (secSet K U ∩ wedge2 α₂)) =
      volume (secSet K U ∩ wedge2 α₁) := by
    have h := measure_inter_add_sdiff (μ := volume) (secSet K U ∩ wedge2 α₁) hmeas2
    rwa [inter_eq_right.mpr hsub] at h
  have hfin1 : volume (secSet K U ∩ wedge2 α₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hdiff_fin : volume ((secSet K U ∩ wedge2 α₁) \ (secSet K U ∩ wedge2 α₂)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin1 (measure_mono sdiff_subset)
  have hdiff_pos : 0 < (volume ((secSet K U ∩ wedge2 α₁) \ (secSet K U ∩ wedge2 α₂))).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hWpos (measure_mono hWsub))) hdiff_fin
  have hreal := toReal_add_eq hdiff_eq hfin1
  unfold quadArea
  linarith

private lemma secArea_g1 (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    secArea K (Matrix.of ![-U 0, U 1, -U 2]) = secArea K U := by
  have hpre : secSet K (Matrix.of ![-U 0, U 1, -U 2]) = flipY ⁻¹' secSet K U := by
    ext p
    have hg1 := rowVec_g1 U
    change p 0 • rowVec (Matrix.of ![-U 0, U 1, -U 2]) 1 +
      p 1 • rowVec (Matrix.of ![-U 0, U 1, -U 2]) 2 ∈ K ↔
      (flipY p) 0 • rowVec U 1 + (flipY p) 1 • rowVec U 2 ∈ K
    rw [hg1.2.1, hg1.2.2]
    have heq : p 0 • rowVec U 1 + p 1 • -rowVec U 2 =
        (flipY p) 0 • rowVec U 1 + (flipY p) 1 • rowVec U 2 := by
      simp [flipY]
    rw [heq]
  unfold secArea
  rw [hpre, linearIsometryEquiv_vol2_preimage]

private lemma quadArea_g1 (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ) :
    quadArea K (Matrix.of ![-U 0, U 1, -U 2]) α = quadArea K U α := by
  have hpre : secSet K (Matrix.of ![-U 0, U 1, -U 2]) ∩ wedge2 α =
      flipY ⁻¹' (secSet K U ∩ wedge2 α) := by
    ext p
    have hg1 := rowVec_g1 U
    change (planeMap (Matrix.of ![-U 0, U 1, -U 2]) p ∈ K ∧
      0 < Real.cos α * p 0 + Real.sin α * p 1 ∧ 0 < Real.cos α * p 0 - Real.sin α * p 1) ↔
      (planeMap U (flipY p) ∈ K ∧
      0 < Real.cos α * (flipY p) 0 + Real.sin α * (flipY p) 1 ∧
      0 < Real.cos α * (flipY p) 0 - Real.sin α * (flipY p) 1)
    rw [planeMap_apply, planeMap_apply, hg1.2.1, hg1.2.2]
    have h1 : p 0 • rowVec U 1 + p 1 • -rowVec U 2 =
        (flipY p) 0 • rowVec U 1 + (flipY p) 1 • rowVec U 2 := by simp [flipY]
    have hf0 : (flipY p) 0 = p 0 := rfl
    have hf1 : (flipY p) 1 = -p 1 := rfl
    rw [h1, hf0, hf1]
    constructor <;> rintro ⟨hK, ha, hb⟩ <;> exact ⟨hK, by linarith, by linarith⟩
  unfold quadArea
  rw [hpre, linearIsometryEquiv_vol2_preimage]

private lemma secArea_g2 (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    secArea K (Matrix.of ![U 0, U 2, -U 1]) = secArea K U := by
  have hpre : secSet K (Matrix.of ![U 0, U 2, -U 1]) = rot90 ⁻¹' secSet K U := by
    ext p
    have hg2 := rowVec_g2 U
    change p 0 • rowVec (Matrix.of ![U 0, U 2, -U 1]) 1 +
      p 1 • rowVec (Matrix.of ![U 0, U 2, -U 1]) 2 ∈ K ↔
      (rot90 p) 0 • rowVec U 1 + (rot90 p) 1 • rowVec U 2 ∈ K
    rw [hg2.2.1, hg2.2.2]
    have heq : p 0 • rowVec U 2 + p 1 • -rowVec U 1 =
        (rot90 p) 0 • rowVec U 1 + (rot90 p) 1 • rowVec U 2 := by
      simp [rot90, add_comm]
    rw [heq]
  unfold secArea
  rw [hpre, linearIsometryEquiv_vol2_preimage]

private lemma quadArea_g2 {K : Set E3} {r R : ℝ}
    (hconv : Convex ℝ K) (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) (α : ℝ) :
    quadArea K (Matrix.of ![U 0, U 2, -U 1]) (Real.pi / 2 - α) =
      secArea K U / 2 - quadArea K U α := by
  have hprops := secSet_props hconv hKc hsym hball hR hU
  have hfin : volume (secSet K U) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E2) R).measure_lt_top.ne
      (measure_mono hprops.2.2.2.1)
  let L1 : Set E2 := {q : E2 | 0 < Real.cos α * q 0 + Real.sin α * q 1}
  let L2neg : Set E2 := {q : E2 | Real.cos α * q 0 - Real.sin α * q 1 < 0}
  have hpre : secSet K (Matrix.of ![U 0, U 2, -U 1]) ∩ wedge2 (Real.pi / 2 - α) =
      rot90 ⁻¹' (secSet K U ∩ (L1 ∩ L2neg)) := by
    ext p
    have hg2 := rowVec_g2 U
    change (planeMap (Matrix.of ![U 0, U 2, -U 1]) p ∈ K ∧
      0 < Real.cos (Real.pi / 2 - α) * p 0 + Real.sin (Real.pi / 2 - α) * p 1 ∧
      0 < Real.cos (Real.pi / 2 - α) * p 0 - Real.sin (Real.pi / 2 - α) * p 1) ↔
      (planeMap U (rot90 p) ∈ K ∧
      0 < Real.cos α * (rot90 p) 0 + Real.sin α * (rot90 p) 1 ∧
      Real.cos α * (rot90 p) 0 - Real.sin α * (rot90 p) 1 < 0)
    rw [planeMap_apply, planeMap_apply, hg2.2.1, hg2.2.2,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have h1 : p 0 • rowVec U 2 + p 1 • -rowVec U 1 =
        (rot90 p) 0 • rowVec U 1 + (rot90 p) 1 • rowVec U 2 := by simp [rot90, add_comm]
    have hr0 : (rot90 p) 0 = -p 1 := rfl
    have hr1 : (rot90 p) 1 = p 0 := rfl
    rw [h1, hr0, hr1]
    constructor <;> rintro ⟨hK, hA, hB⟩ <;> exact ⟨hK, by linarith, by linarith⟩
  have hvol_rot : quadArea K (Matrix.of ![U 0, U 2, -U 1]) (Real.pi / 2 - α) =
      (volume (secSet K U ∩ (L1 ∩ L2neg))).toReal := by
    unfold quadArea
    rw [hpre, linearIsometryEquiv_vol2_preimage]
  have hcs_ne : Real.cos α ≠ 0 ∨ Real.sin α ≠ 0 := by
    by_contra h
    push Not at h
    have := Real.sin_sq_add_cos_sq α
    rw [h.1, h.2] at this
    norm_num at this
  have hcs_ne2 : Real.cos α ≠ 0 ∨ -Real.sin α ≠ 0 := by
    rcases hcs_ne with h | h
    · exact Or.inl h
    · exact Or.inr (neg_ne_zero.mpr h)
  -- Half-plane area: volume (secSet K U ∩ L1) = secArea K U / 2
  have hhalf : (volume (secSet K U ∩ L1)).toReal = secArea K U / 2 := by
    have hneg_eq : -(secSet K U ∩ L1) = secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 < 0} := by
      ext q
      rw [Set.mem_neg, mem_inter_iff, mem_inter_iff]
      change (-q ∈ secSet K U ∧ 0 < Real.cos α * (-q) 0 + Real.sin α * (-q) 1) ↔
        (q ∈ secSet K U ∧ Real.cos α * q 0 + Real.sin α * q 1 < 0)
      rw [PiLp.neg_apply, PiLp.neg_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by simpa using hprops.2.2.2.2 (-q) h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨hprops.2.2.2.2 q h1, by linarith⟩
    have hsym_v : volume (secSet K U ∩ L1) =
        volume (secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 < 0}) := by
      rw [← hneg_eq, vol2_neg]
    have hnull1 : volume (secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 = 0}) = 0 :=
      measure_mono_null inter_subset_right (line2_null (Real.cos α) (Real.sin α) hcs_ne)
    have hmeas1 : MeasurableSet L1 :=
      measurableSet_lt measurable_const ((continuous_const.mul (continuous_e2_coord 0)).add
        (continuous_const.mul (continuous_e2_coord 1))).measurable
    have hsplit1 : volume (secSet K U ∩ L1) +
        volume (secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 < 0}) =
        volume (secSet K U) := by
      rw [← measure_inter_add_sdiff (secSet K U) hmeas1]
      congr 1
      apply le_antisymm
      · exact measure_mono (fun q ⟨h1, h2⟩ => ⟨h1, by
          simp only [L1, mem_ofPred_eq]
          change Real.cos α * q 0 + Real.sin α * q 1 < 0 at h2
          linarith⟩)
      · calc
          volume (secSet K U \ L1)
              ≤ volume ((secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 < 0}) ∪
                  (secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 = 0})) := by
                refine measure_mono (fun q ⟨h1, h2⟩ => ?_)
                change ¬ (0 < Real.cos α * q 0 + Real.sin α * q 1) at h2
                rcases lt_or_eq_of_le (not_lt.mp h2) with h | h
                · exact Or.inl ⟨h1, h⟩
                · exact Or.inr ⟨h1, h⟩
          _ ≤ volume (secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 < 0}) +
                volume (secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 = 0}) :=
              measure_union_le _ _
          _ = volume (secSet K U ∩ {q : E2 | Real.cos α * q 0 + Real.sin α * q 1 < 0}) := by
              rw [hnull1, add_zero]
    have hr1 := toReal_add_eq hsplit1 hfin
    have hsr := congrArg ENNReal.toReal hsym_v
    unfold secArea; linarith
  -- Split secSet K U ∩ L1 by L2
  have hnull2 : volume ((secSet K U ∩ L1) ∩ {q : E2 | Real.cos α * q 0 - Real.sin α * q 1 = 0}) = 0 := by
    refine measure_mono_null inter_subset_right ?_
    have heq : {q : E2 | Real.cos α * q 0 - Real.sin α * q 1 = 0} =
        {q : E2 | Real.cos α * q 0 + (-Real.sin α) * q 1 = 0} := by ext q; simp [sub_eq_add_neg]
    rw [heq]
    exact line2_null (Real.cos α) (-Real.sin α) hcs_ne2
  let L2pos : Set E2 := {q : E2 | 0 < Real.cos α * q 0 - Real.sin α * q 1}
  have hmeas2 : MeasurableSet L2pos :=
    measurableSet_lt measurable_const ((continuous_const.mul (continuous_e2_coord 0)).sub
      (continuous_const.mul (continuous_e2_coord 1))).measurable
  have hsplit2 : volume ((secSet K U ∩ L1) ∩ L2pos) + volume ((secSet K U ∩ L1) ∩ L2neg) =
      volume (secSet K U ∩ L1) := by
    rw [← measure_inter_add_sdiff (secSet K U ∩ L1) hmeas2]
    congr 1
    apply le_antisymm
    · exact measure_mono (fun q ⟨h1, h2⟩ => ⟨h1, by
        simp only [L2pos, mem_ofPred_eq]
        change Real.cos α * q 0 - Real.sin α * q 1 < 0 at h2
        linarith⟩)
    · calc
        volume ((secSet K U ∩ L1) \ L2pos)
            ≤ volume (((secSet K U ∩ L1) ∩ L2neg) ∪
                ((secSet K U ∩ L1) ∩ {q : E2 | Real.cos α * q 0 - Real.sin α * q 1 = 0})) := by
              refine measure_mono (fun q ⟨h1, h2⟩ => ?_)
              change ¬ (0 < Real.cos α * q 0 - Real.sin α * q 1) at h2
              rcases lt_or_eq_of_le (not_lt.mp h2) with h | h
              · exact Or.inl ⟨h1, h⟩
              · exact Or.inr ⟨h1, h⟩
        _ ≤ volume ((secSet K U ∩ L1) ∩ L2neg) +
              volume ((secSet K U ∩ L1) ∩ {q : E2 | Real.cos α * q 0 - Real.sin α * q 1 = 0}) :=
            measure_union_le _ _
        _ = volume ((secSet K U ∩ L1) ∩ L2neg) := by rw [hnull2, add_zero]
  have hfinL1 : volume (secSet K U ∩ L1) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hr2 := toReal_add_eq hsplit2 hfinL1
  have hset1 : (secSet K U ∩ L1) ∩ L2pos = secSet K U ∩ wedge2 α := by
    ext q; simp [L1, L2pos, wedge2, and_assoc]
  have hset2 : (secSet K U ∩ L1) ∩ L2neg = secSet K U ∩ (L1 ∩ L2neg) := by
    ext q; simp [and_assoc]
  rw [hset1, hset2] at hr2
  rw [hvol_rot]
  unfold quadArea
  linarith

/- ## Section 4: Vertical tilt `s(u₀, v)` in `ℝ³` -/

private def OrthoPairs : Set (E3 × E3) :=
  {p : E3 × E3 | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.1 p.2 = 0}

private noncomputable def tiltVol (K : Set E3) (u v : E3) (s : ℝ) : ℝ :=
  (volume (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s • u) x})).toReal

private lemma tilt_vec_ne_zero {u v : E3} (hp : (u, v) ∈ OrthoPairs) (s : ℝ) :
    v + s • u ≠ 0 := by
  intro h0
  have hsq : inner ℝ (v + s • u) (v + s • u) = 0 := by rw [h0, inner_zero_right]
  have hu1 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hp.1]; norm_num
  have hv1 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hp.2.1]; norm_num
  have huv : inner ℝ u v = 0 := hp.2.2
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right] at hsq
  simp only [starRingEnd_apply, star_trivial, hu1, hv1, huv, hvu] at hsq
  nlinarith [sq_nonneg s]

private lemma continuousOn_tiltVol {K : Set E3} (hKc : IsCompact K) :
    ContinuousOn (fun q : (E3 × E3) × ℝ => tiltVol K q.1.1 q.1.2 q.2)
      (OrthoPairs ×ˢ univ) := by
  intro ⟨⟨u, v⟩, s⟩ ⟨huv, _⟩
  have hbound_int : Integrable (K.indicator (1 : E3 → ℝ)) volume :=
    (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator hKc.isClosed.measurableSet
  have hmeas : ∀ u' v' : E3, ∀ s' : ℝ,
      MeasurableSet (K ∩ {x : E3 | 0 < inner ℝ u' x ∧ 0 < inner ℝ (v' + s' • u') x}) :=
    fun u' v' s' => by
      have hm1 : MeasurableSet {x : E3 | 0 < inner ℝ u' x} :=
        measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
      have hm2 : MeasurableSet {x : E3 | 0 < inner ℝ (v' + s' • u') x} :=
        measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
      exact hKc.isClosed.measurableSet.inter (hm1.inter hm2)
  have hrew : ∀ q : (E3 × E3) × ℝ,
      tiltVol K q.1.1 q.1.2 q.2 =
        ∫ x : E3, (K ∩ {x : E3 | 0 < inner ℝ q.1.1 x ∧
          0 < inner ℝ (q.1.2 + q.2 • q.1.1) x}).indicator (1 : E3 → ℝ) x := fun q => by
    unfold tiltVol
    rw [integral_indicator_one (hmeas q.1.1 q.1.2 q.2)]
    rfl
  rw [ContinuousWithinAt, hrew ((u, v), s)]
  have hgoal : Tendsto (fun q : (E3 × E3) × ℝ =>
        ∫ x : E3, (K ∩ {x : E3 | 0 < inner ℝ q.1.1 x ∧
          0 < inner ℝ (q.1.2 + q.2 • q.1.1) x}).indicator (1 : E3 → ℝ) x)
      (𝓝[OrthoPairs ×ˢ univ] ((u, v), s))
      (𝓝 (∫ x : E3, (K ∩ {x : E3 | 0 < inner ℝ u x ∧
          0 < inner ℝ (v + s • u) x}).indicator (1 : E3 → ℝ) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := K.indicator (1 : E3 → ℝ)) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall (fun q => ?_)
      exact aestronglyMeasurable_const.indicator (hmeas q.1.1 q.1.2 q.2)
    · refine Eventually.of_forall (fun q => Eventually.of_forall (fun x => ?_))
      by_cases hx : x ∈ K ∩ {x : E3 | 0 < inner ℝ q.1.1 x ∧ 0 < inner ℝ (q.1.2 + q.2 • q.1.1) x}
      · simp [hx, hx.1]
      · simp only [Set.indicator_of_notMem hx, norm_zero]
        by_cases hxK : x ∈ K <;> simp [hxK]
    · have hu0 : u ≠ 0 := fun h => by have := huv.1; simp [h] at this
      have hw0 : v + s • u ≠ 0 := tilt_vec_ne_zero huv s
      let bad : Set E3 := (K ∩ {x : E3 | inner ℝ u x = 0}) ∪
        (K ∩ {x : E3 | inner ℝ (v + s • u) x = 0})
      have hbad_null : volume bad = 0 :=
        measure_union_null (plane_null u hu0 K) (plane_null (v + s • u) hw0 K)
      refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) hbad_null)
      by_contra hnotb
      apply hx
      by_cases hxK : x ∈ K
      · have hne1 : inner ℝ u x ≠ 0 := fun h => hnotb (Or.inl ⟨hxK, h⟩)
        have hne2 : inner ℝ (v + s • u) x ≠ 0 := fun h => hnotb (Or.inr ⟨hxK, h⟩)
        have hc1 : Continuous (fun q : (E3 × E3) × ℝ => inner ℝ q.1.1 x) :=
          (continuous_fst.comp continuous_fst).inner continuous_const
        have hc2 : Continuous (fun q : (E3 × E3) × ℝ => inner ℝ (q.1.2 + q.2 • q.1.1) x) :=
          ((continuous_snd.comp continuous_fst).add
            (continuous_snd.smul (continuous_fst.comp continuous_fst))).inner continuous_const
        rcases lt_or_gt_of_ne hne1 with h1 | h1
        · have hev : ∀ᶠ q in 𝓝[OrthoPairs ×ˢ univ] ((u, v), s), inner ℝ q.1.1 x < 0 :=
            nhdsWithin_le_nhds ((hc1.continuousAt (x := ((u, v), s))).preimage_mem_nhds
              (isOpen_Iio.mem_nhds h1))
          exact tendsto_const_nhds.congr' (hev.mono (fun q hq => by
            have h1n : ¬ (0 < inner ℝ u x ∧ 0 < inner ℝ (v + s • u) x) := fun h => by linarith [h.1]
            have hqn : ¬ (0 < inner ℝ q.1.1 x ∧ 0 < inner ℝ (q.1.2 + q.2 • q.1.1) x) :=
              fun h => by linarith [h.1]
            simp [hxK, h1n, hqn]))
        · rcases lt_or_gt_of_ne hne2 with h2 | h2
          · have hev : ∀ᶠ q in 𝓝[OrthoPairs ×ˢ univ] ((u, v), s),
                inner ℝ (q.1.2 + q.2 • q.1.1) x < 0 :=
              nhdsWithin_le_nhds ((hc2.continuousAt (x := ((u, v), s))).preimage_mem_nhds
                (isOpen_Iio.mem_nhds h2))
            exact tendsto_const_nhds.congr' (hev.mono (fun q hq => by
              have h1n : ¬ (0 < inner ℝ u x ∧ 0 < inner ℝ (v + s • u) x) := fun h => by linarith [h.2]
              have hqn : ¬ (0 < inner ℝ q.1.1 x ∧ 0 < inner ℝ (q.1.2 + q.2 • q.1.1) x) :=
                fun h => by linarith [h.2]
              simp [hxK, h1n, hqn]))
          · have hev1 : ∀ᶠ q in 𝓝[OrthoPairs ×ˢ univ] ((u, v), s), 0 < inner ℝ q.1.1 x :=
              nhdsWithin_le_nhds (hc1.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds h1))
            have hev2 : ∀ᶠ q in 𝓝[OrthoPairs ×ˢ univ] ((u, v), s),
                0 < inner ℝ (q.1.2 + q.2 • q.1.1) x :=
              nhdsWithin_le_nhds (hc2.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds h2))
            exact tendsto_const_nhds.congr' ((hev1.and hev2).mono (fun q hq => by
              simp [hxK, h1, h2, hq.1, hq.2]))
      · exact tendsto_const_nhds.congr' (Eventually.of_forall (fun q => by simp [hxK]))
  exact hgoal.congr (fun q => (hrew q).symm)

private lemma tiltVol_strictMono {K : Set E3} {r : ℝ} (hr : 0 < r)
    (hKc : IsCompact K) (hball : Metric.ball (0 : E3) r ⊆ interior K)
    {u v : E3} (huv : (u, v) ∈ OrthoPairs) :
    StrictMono (tiltVol K u v) := by
  intro s₁ s₂ hlt
  have hfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hsub : K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₁ • u) x} ⊆
      K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₂ • u) x} := by
    intro x ⟨hxK, hux, h1⟩
    refine ⟨hxK, hux, ?_⟩
    rw [inner_add_left, inner_smul_left] at h1 ⊢
    simp only [starRingEnd_apply, star_trivial] at h1 ⊢
    nlinarith
  let sm : ℝ := (s₁ + s₂) / 2
  let c : ℝ := r / (2 * (1 + |sm|))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let xstar : E3 := c • (u - sm • v)
  have hu1 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, huv.1]; norm_num
  have hv1 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, huv.2.1]; norm_num
  have huv0 : inner ℝ u v = 0 := huv.2.2
  have hvu0 : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv0
  have hxstar_ball : xstar ∈ Metric.ball (0 : E3) r := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [xstar]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    have htri : ‖u - sm • v‖ ≤ 1 + |sm| := by
      calc
        ‖u - sm • v‖ ≤ ‖u‖ + ‖sm • v‖ := norm_sub_le u (sm • v)
        _ = 1 + |sm| := by rw [huv.1, norm_smul, Real.norm_eq_abs, huv.2.1, mul_one]
    have hden : (0 : ℝ) < 1 + |sm| := by positivity
    calc
      c * ‖u - sm • v‖ ≤ c * (1 + |sm|) := mul_le_mul_of_nonneg_left htri (le_of_lt hc_pos)
      _ = r / 2 := by dsimp only [c]; field_simp [ne_of_gt hden]
      _ < r := by linarith
  have hxstar_u : 0 < inner ℝ u xstar := by
    dsimp only [xstar]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hu1, huv0]
    nlinarith
  have hxstar_1 : inner ℝ (v + s₁ • u) xstar < 0 := by
    dsimp only [xstar]
    rw [inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      hu1, hv1, huv0, hvu0]
    simp only [starRingEnd_apply, star_trivial]
    have hdiff : s₁ - sm < 0 := by dsimp only [sm]; linarith
    nlinarith
  have hxstar_2 : 0 < inner ℝ (v + s₂ • u) xstar := by
    dsimp only [xstar]
    rw [inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      hu1, hv1, huv0, hvu0]
    simp only [starRingEnd_apply, star_trivial]
    have hdiff : 0 < s₂ - sm := by dsimp only [sm]; linarith
    nlinarith
  let W : Set E3 := Metric.ball (0 : E3) r ∩ {x : E3 | 0 < inner ℝ u x} ∩
    {x : E3 | inner ℝ (v + s₁ • u) x < 0} ∩ {x : E3 | 0 < inner ℝ (v + s₂ • u) x}
  have hWopen : IsOpen W :=
    ((Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))).inter
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const)).inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id))
  have hWsub : W ⊆ (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₂ • u) x}) \
      (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₁ • u) x}) := by
    intro x ⟨⟨⟨hb, hu⟩, h1⟩, h2⟩
    refine ⟨⟨interior_subset (hball hb), hu, h2⟩, fun hm => ?_⟩
    have ha : inner ℝ (v + s₁ • u) x < 0 := h1
    have hb' : 0 < inner ℝ (v + s₁ • u) x := hm.2.2
    linarith
  have hWpos : 0 < volume W := hWopen.measure_pos volume ⟨xstar, ⟨⟨⟨hxstar_ball, hxstar_u⟩, hxstar_1⟩, hxstar_2⟩⟩
  have hmeas1 : MeasurableSet (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₁ • u) x}) := by
    have hm1 : MeasurableSet {x : E3 | 0 < inner ℝ u x} :=
      measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
    have hm2 : MeasurableSet {x : E3 | 0 < inner ℝ (v + s₁ • u) x} :=
      measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
    exact hKc.isClosed.measurableSet.inter (hm1.inter hm2)
  have hdiff_eq : volume (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₁ • u) x}) +
      volume ((K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₂ • u) x}) \
        (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₁ • u) x})) =
      volume (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₂ • u) x}) := by
    have h := measure_inter_add_sdiff (μ := volume)
      (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₂ • u) x}) hmeas1
    rwa [inter_eq_right.mpr hsub] at h
  have hfin2 : volume (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₂ • u) x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hdiff_fin : volume ((K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₂ • u) x}) \
      (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₁ • u) x})) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin2 (measure_mono sdiff_subset)
  have hdiff_pos : 0 < (volume ((K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₂ • u) x}) \
      (K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s₁ • u) x}))).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hWpos (measure_mono hWsub))) hdiff_fin
  have hreal := toReal_add_eq hdiff_eq hfin2
  unfold tiltVol
  linarith

private lemma half_vol_K {K : Set E3} (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    {u : E3} (hu : u ≠ 0) :
    (volume (K ∩ {x : E3 | 0 < inner ℝ u x})).toReal = (volume K).toReal / 2 := by
  have h := half_sector volume vol_neg K hsym hKc.measure_lt_top.ne ![u, u, u] 0
    (by simpa using plane_null u hu K) (fun _ => true)
  have hset : K ∩ OMA.S_mo_271972.sector ![u, u, u] (fun _ => true) {0} =
      K ∩ {x : E3 | 0 < inner ℝ u x} := by
    ext x
    simp [OMA.S_mo_271972.sector]
  rw [hset] at h
  exact h

private lemma tiltVol_neg_v {K : Set E3} (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    {u v : E3} (huv : (u, v) ∈ OrthoPairs) (s : ℝ) :
    tiltVol K u (-v) (-s) = (volume K).toReal / 2 - tiltVol K u v s := by
  have hu0 : u ≠ 0 := fun h => by have := huv.1; simp [h] at this
  have hw0 : v + s • u ≠ 0 := tilt_vec_ne_zero huv s
  have hhalf := half_vol_K hKc hsym hu0
  have hfin : volume (K ∩ {x : E3 | 0 < inner ℝ u x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono inter_subset_left)
  have hsplit := split_meas volume (K ∩ {x : E3 | 0 < inner ℝ u x}) (v + s • u)
    (measure_mono_null (inter_subset_inter_left _ inter_subset_left) (plane_null (v + s • u) hw0 K))
  have hreal := toReal_add_eq hsplit hfin
  have hs1 : (K ∩ {x : E3 | 0 < inner ℝ u x}) ∩ {x : E3 | 0 < inner ℝ (v + s • u) x} =
      K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + s • u) x} := by
    ext x; simp [and_assoc]
  have hs2 : (K ∩ {x : E3 | 0 < inner ℝ u x}) ∩ {x : E3 | inner ℝ (v + s • u) x < 0} =
      K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (-v + (-s) • u) x} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
    have hneg : -v + (-s) • u = -(v + s • u) := by rw [neg_smul, ← neg_add]
    rw [hneg, inner_neg_left]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith⟩
  rw [hs1, hs2] at hreal
  unfold tiltVol
  linarith

private lemma tiltVol_neg_u {K : Set E3} (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    {u v : E3} (huv : (u, v) ∈ OrthoPairs) (s : ℝ) :
    tiltVol K (-u) v (-s) = (volume K).toReal / 2 - tiltVol K u v s := by
  have hset : K ∩ {x : E3 | 0 < inner ℝ (-u) x ∧ 0 < inner ℝ (v + (-s) • (-u)) x} =
      -(K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (-v + (-s) • u) x}) := by
    ext x
    rw [Set.mem_neg, mem_inter_iff, mem_inter_iff]
    change (x ∈ K ∧ 0 < inner ℝ (-u) x ∧ 0 < inner ℝ (v + (-s) • (-u)) x) ↔
      (-x ∈ K ∧ 0 < inner ℝ u (-x) ∧ 0 < inner ℝ (-v + (-s) • u) (-x))
    rw [inner_neg_left, inner_neg_right, neg_smul, smul_neg, neg_neg]
    have h1 : inner ℝ (v + s • u) x = inner ℝ (-v + (-s) • u) (-x) := by
      have : -v + (-s) • u = -(v + s • u) := by rw [neg_smul, ← neg_add]
      rw [this, inner_neg_left, inner_neg_right, neg_neg]
    rw [h1]
    constructor
    · rintro ⟨hxK, hux, h2⟩
      exact ⟨hsym x hxK, hux, h2⟩
    · rintro ⟨hxK, hux, h2⟩
      exact ⟨by simpa using hsym (-x) hxK, hux, h2⟩
  have heq : tiltVol K (-u) v (-s) = tiltVol K u (-v) (-s) := by
    unfold tiltVol
    rw [hset, vol_neg]
  rw [heq]
  exact tiltVol_neg_v hKc hsym huv s

/-- Volume bound on a thin slab inside `closedBall 0 R` orthogonal to unit vector `u`
(given any unit vector `v ⊥ u` to complete an explicit orthonormal frame via cross product). -/
private lemma slab_volume_le {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {u v : E3} (huv : (u, v) ∈ OrthoPairs) :
    (volume (Metric.closedBall (0 : E3) R ∩ {x : E3 | 0 < inner ℝ u x ∧ inner ℝ u x ≤ δ})).toReal ≤
      (2 * R) ^ 2 * δ := by
  let w : E3 := WithLp.toLp 2
    ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := huv.1
    have hsq : ‖u‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three] at hsq
    nlinarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := huv.2.1
    have hsq : ‖v‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three] at hsq
    nlinarith
  have huv0 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    have h := huv.2.2
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three] at h
    linarith
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![u.ofLp, v.ofLp, w.ofLp]
  have hMMt : M * Mᵀ = 1 := by
    ext i j
    simp only [M, w, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte]
    · linear_combination hu2
    · linear_combination huv0
    · ring
    · linear_combination huv0
    · linear_combination hv2
    · ring
    · ring
    · ring
    · linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * hu2 + hv2 -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * huv0
  have hMtM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMt
  let L : E3 ≃ₗᵢ[ℝ] E3 :=
    { toFun := fun x => WithLp.toLp 2 (M *ᵥ x.ofLp)
      invFun := fun y => WithLp.toLp 2 (Mᵀ *ᵥ y.ofLp)
      left_inv := fun x => by
        ext k
        change (Mᵀ *ᵥ (M *ᵥ x.ofLp)) k = x k
        rw [Matrix.mulVec_mulVec, hMtM, Matrix.one_mulVec]
      right_inv := fun y => by
        ext k
        change (M *ᵥ (Mᵀ *ᵥ y.ofLp)) k = y k
        rw [Matrix.mulVec_mulVec, hMMt, Matrix.one_mulVec]
      map_add' := fun x y => by
        ext k
        change (M *ᵥ (x.ofLp + y.ofLp)) k = (M *ᵥ x.ofLp) k + (M *ᵥ y.ofLp) k
        rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c x => by
        ext k
        change (M *ᵥ (c • x.ofLp)) k = c * (M *ᵥ x.ofLp) k
        rw [Matrix.mulVec_smul]; rfl
      norm_map' := fun x => by
        have hsq : ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : E3)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, star_trivial]
          change (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
            hMtM, Matrix.one_mulVec]
        change ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : E3)‖ = ‖x‖
        nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ x.ofLp) : E3), norm_nonneg x] }
  let boxPi : Set (Fin 3 → ℝ) := Set.pi univ (fun i : Fin 3 => if i = 0 then Icc 0 δ else Icc (-R) R)
  let box : Set E3 := WithLp.ofLp ⁻¹' boxPi
  have hsub : Metric.closedBall (0 : E3) R ∩
      {x : E3 | 0 < inner ℝ u x ∧ inner ℝ u x ≤ δ} ⊆ L ⁻¹' box := by
    intro x ⟨hxR, hx0, hxδ⟩
    change (L x).ofLp ∈ boxPi
    intro i _
    have hLnorm : ‖L x‖ ≤ R := by
      rw [L.norm_map]
      simpa [Metric.mem_closedBall, dist_zero_right] using hxR
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, mem_Icc]
      have h0eq : (L x) 0 = inner ℝ u x := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
        change (M *ᵥ x.ofLp) 0 = _
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
          Fin.sum_univ_three]
        ring
      rw [h0eq]
      exact ⟨le_of_lt hx0, hxδ⟩
    · simp only [hi, ↓reduceIte, mem_Icc]
      have habs : |(L x) i| ≤ R := le_trans (PiLp.norm_apply_le (L x) i) hLnorm
      exact abs_le.mp habs
  have hvol_box : volume box = ENNReal.ofReal ((2 * R) ^ 2 * δ) := by
    have hmeas_pi : volume box = ∏ i : Fin 3, volume (if i = 0 then Icc (0 : ℝ) δ else Icc (-R) R) := by
      have hmb : MeasurableSet boxPi := MeasurableSet.univ_pi (fun i => by
        by_cases hi : i = 0 <;> simp [hi, measurableSet_Icc])
      have hpres := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hmb.nullMeasurableSet
      change volume box = volume boxPi at hpres
      rw [hpres]
      exact Measure.pi_pi (fun _ : Fin 3 => (volume : Measure ℝ))
        (fun i : Fin 3 => if i = 0 then Icc (0 : ℝ) δ else Icc (-R) R)
    rw [hmeas_pi, Fin.prod_univ_three]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h20, Real.volume_Icc, sub_zero, sub_neg_eq_add]
    rw [← ENNReal.ofReal_mul (le_of_lt hδ), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hvol_le : volume (Metric.closedBall (0 : E3) R ∩
      {x : E3 | 0 < inner ℝ u x ∧ inner ℝ u x ≤ δ}) ≤ ENNReal.ofReal ((2 * R) ^ 2 * δ) := by
    calc
      volume (Metric.closedBall (0 : E3) R ∩ {x : E3 | 0 < inner ℝ u x ∧ inner ℝ u x ≤ δ})
          ≤ volume (L ⁻¹' box) := measure_mono hsub
      _ = volume box := linearIsometryEquiv_vol3_preimage L box
      _ = ENNReal.ofReal ((2 * R) ^ 2 * δ) := hvol_box
  calc
    (volume (Metric.closedBall (0 : E3) R ∩
        {x : E3 | 0 < inner ℝ u x ∧ inner ℝ u x ≤ δ})).toReal
        ≤ (ENNReal.ofReal ((2 * R) ^ 2 * δ)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    _ = (2 * R) ^ 2 * δ := ENNReal.toReal_ofReal (by positivity)

private lemma tiltVol_large_gt {K : Set E3} {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K) (hKR : K ⊆ Metric.closedBall (0 : E3) R)
    (hSbig : 16 * R ^ 3 / (volume K).toReal < S) (hVpos : 0 < (volume K).toReal)
    {u v : E3} (huv : (u, v) ∈ OrthoPairs) :
    (volume K).toReal / 4 < tiltVol K u v S := by
  have hu0 : u ≠ 0 := fun h => by have := huv.1; simp [h] at this
  have hhalf := half_vol_K hKc hsym hu0
  have hfin : volume (K ∩ {x : E3 | 0 < inner ℝ u x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono inter_subset_left)
  have hmeas : MeasurableSet {x : E3 | 0 < inner ℝ (v + S • u) x} :=
    measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
  have hsplit := measure_inter_add_sdiff (μ := volume) (K ∩ {x : E3 | 0 < inner ℝ u x}) hmeas
  have hreal := toReal_add_eq hsplit hfin
  have hs1 : (K ∩ {x : E3 | 0 < inner ℝ u x}) ∩ {x : E3 | 0 < inner ℝ (v + S • u) x} =
      K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (v + S • u) x} := by
    ext x; simp [and_assoc]
  rw [hs1] at hreal
  have hsub_slab : (K ∩ {x : E3 | 0 < inner ℝ u x}) \ {x : E3 | 0 < inner ℝ (v + S • u) x} ⊆
      Metric.closedBall (0 : E3) R ∩ {x : E3 | 0 < inner ℝ u x ∧ inner ℝ u x ≤ R / S} := by
    intro x ⟨⟨hxK, hux⟩, hnot⟩
    refine ⟨hKR hxK, hux, ?_⟩
    have hle0 : inner ℝ (v + S • u) x ≤ 0 := not_lt.mp hnot
    rw [inner_add_left, inner_smul_left] at hle0
    simp only [starRingEnd_apply, star_trivial] at hle0
    have hvx : |inner ℝ v x| ≤ R := by
      calc
        |inner ℝ v x| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
        _ = ‖x‖ := by rw [huv.2.1, one_mul]
        _ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hxK
    have hvx_lb : -R ≤ inner ℝ v x := (abs_le.mp hvx).1
    rw [le_div_iff₀ hS]
    nlinarith
  have hslab_fin : volume (Metric.closedBall (0 : E3) R ∩
      {x : E3 | 0 < inner ℝ u x ∧ inner ℝ u x ≤ R / S}) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E3) R).measure_lt_top.ne
      (measure_mono inter_subset_left)
  have hdiff_le : (volume ((K ∩ {x : E3 | 0 < inner ℝ u x}) \
      {x : E3 | 0 < inner ℝ (v + S • u) x})).toReal ≤ (2 * R) ^ 2 * (R / S) :=
    le_trans (ENNReal.toReal_mono hslab_fin (measure_mono hsub_slab))
      (slab_volume_le hR (div_pos hR hS) huv)
  have hlt_q : (2 * R) ^ 2 * (R / S) < (volume K).toReal / 4 := by
    have h1 : 16 * R ^ 3 < S * (volume K).toReal := (div_lt_iff₀ hVpos).mp hSbig
    have h2 : (2 * R) ^ 2 * (R / S) = 4 * R ^ 3 / S := by ring
    rw [h2, div_lt_iff₀ hS]
    linarith
  unfold tiltVol
  linarith

/-- Existence of the unique continuous `D₄`-equivariant angle `α : SO(3) → (0, π/2)`
such that `quadArea K U (α U) = secArea K U / 4`. -/
private lemma exists_equivariant_angle {K : Set E3} {r R : ℝ} (hr : 0 < r)
    (hconv : Convex ℝ K) (hKc : IsCompact K) (h0 : (0 : E3) ∈ interior K)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R) :
    ∃ α : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
      ContinuousOn α SO3Set ∧
      (∀ U ∈ SO3Set, 0 < α U ∧ α U < Real.pi / 2) ∧
      (∀ U ∈ SO3Set, quadArea K U (α U) = secArea K U / 4) ∧
      (∀ U ∈ SO3Set, α (Matrix.of ![-U 0, U 1, -U 2]) = α U) ∧
      (∀ U ∈ SO3Set, α (Matrix.of ![U 0, U 2, -U 1]) = Real.pi / 2 - α U) := by
  have hα_exists : ∀ U ∈ SO3Set, ∃ α ∈ Icc (0 : ℝ) (Real.pi / 2),
      quadArea K U α - secArea K U / 4 = 0 := by
    intro U hU
    have hcont : ContinuousOn (fun α => quadArea K U α - secArea K U / 4) (Icc 0 (Real.pi / 2)) := by
      have hmap : ContinuousOn (fun a : ℝ => (U, a)) (Icc 0 (Real.pi / 2)) :=
        (continuous_const.prodMk continuous_id).continuousOn
      have hq : ContinuousOn (fun a : ℝ => quadArea K U a) (Icc 0 (Real.pi / 2)) := by
        exact ContinuousOn.comp (f := fun a : ℝ => (U, a))
          (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ => quadArea K q.1 q.2)
          (continuousOn_quadArea hconv hKc h0 hsym hball hR) hmap (fun _ _ => ⟨hU, trivial⟩)
      exact hq.sub continuousOn_const
    have hspos := secArea_pos hr hconv hKc hsym hball hR hU
    have h0_pos : 0 < quadArea K U 0 - secArea K U / 4 := by
      rw [quadArea_zero hconv hKc hsym hball hR hU]; linarith
    have hpi_neg : quadArea K U (Real.pi / 2) - secArea K U / 4 < 0 := by
      rw [quadArea_pi_div_two]; linarith
    exact intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2) hcont
      ⟨le_of_lt hpi_neg, le_of_lt h0_pos⟩
  classical
  let α : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun U =>
    if hU : U ∈ SO3Set then Classical.choose (hα_exists U hU) else Real.pi / 4
  have hα_mem : ∀ U ∈ SO3Set, α U ∈ Icc (0 : ℝ) (Real.pi / 2) := fun U hU => by
    simp only [α, dif_pos hU]; exact (Classical.choose_spec (hα_exists U hU)).1
  have hα_root : ∀ U ∈ SO3Set, quadArea K U (α U) - secArea K U / 4 = 0 := fun U hU => by
    simp only [α, dif_pos hU]; exact (Classical.choose_spec (hα_exists U hU)).2
  have hα_uniq : ∀ U ∈ SO3Set, ∀ a ∈ Icc (0 : ℝ) (Real.pi / 2),
      quadArea K U a - secArea K U / 4 = 0 → a = α U := by
    intro U hU a ha hroot
    have hanti := quadArea_strictAntiOn hr hconv hKc hsym hball hR hU
    have heq : quadArea K U a = quadArea K U (α U) := by linarith [hα_root U hU]
    exact hanti.injOn ha (hα_mem U hU) heq
  refine ⟨α, ?_, ?_, fun U hU => by linarith [hα_root U hU], ?_, ?_⟩
  · refine continuousOn_unique_root (fun U a => quadArea K U a - secArea K U / 4) α ?_
      hα_mem hα_root hα_uniq
    have hq : ContinuousOn (fun q : Matrix (Fin 3) (Fin 3) ℝ × ℝ => quadArea K q.1 q.2)
        (SO3Set ×ˢ Icc 0 (Real.pi / 2)) :=
      (continuousOn_quadArea hconv hKc h0 hsym hball hR).mono
        (prod_mono Subset.rfl (subset_univ _))
    have hs : ContinuousOn (fun p : Matrix (Fin 3) (Fin 3) ℝ × ℝ => secArea K p.1 / 4)
        (SO3Set ×ˢ Icc 0 (Real.pi / 2)) :=
      ((continuousOn_secArea hconv hKc h0 hsym hball hR).comp
        continuous_fst.continuousOn (fun p hp => hp.1)).div_const 4
    exact hq.sub hs
  · intro U hU
    have hm := hα_mem U hU
    have hr' := hα_root U hU
    have hspos := secArea_pos hr hconv hKc hsym hball hR hU
    refine ⟨lt_of_le_of_ne hm.1 (fun h0' => ?_), lt_of_le_of_ne hm.2 (fun hpi' => ?_)⟩
    · rw [← h0', quadArea_zero hconv hKc hsym hball hR hU] at hr'; linarith
    · rw [hpi', quadArea_pi_div_two] at hr'; linarith
  · intro U hU
    have hroot : quadArea K (Matrix.of ![-U 0, U 1, -U 2]) (α U) -
        secArea K (Matrix.of ![-U 0, U 1, -U 2]) / 4 = 0 := by
      rw [quadArea_g1, secArea_g1]
      exact hα_root U hU
    exact (hα_uniq _ (g1_mem U hU) (α U) (hα_mem U hU) hroot).symm
  · intro U hU
    have hm := hα_mem U hU
    have hroot : quadArea K (Matrix.of ![U 0, U 2, -U 1]) (Real.pi / 2 - α U) -
        secArea K (Matrix.of ![U 0, U 2, -U 1]) / 4 = 0 := by
      rw [quadArea_g2 hconv hKc hsym hball hR hU, secArea_g2]
      linarith [hα_root U hU]
    exact (hα_uniq _ (g2_mem U hU) (Real.pi / 2 - α U) ⟨by linarith [hm.2], by linarith [hm.1]⟩ hroot).symm

private noncomputable def tiltF (K : Set E3) (p : E3 × E3) (s : ℝ) : ℝ :=
  tiltVol K p.1 p.2 s - (volume K).toReal / 4

private lemma exists_tilt_pointwise {K : Set E3} {R S : ℝ} (hRpos : 0 < R) (hSpos : 0 < S)
    (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hR : K ⊆ Metric.closedBall (0 : E3) R)
    (hSbig : 16 * R ^ 3 / (volume K).toReal < S) (hvolK_pos : 0 < (volume K).toReal)
    {p : E3 × E3} (hp : p ∈ OrthoPairs) :
    ∃ s ∈ Icc (-S) S, tiltF K p s = 0 := by
  rcases p with ⟨u, v⟩
  have hcont : ContinuousOn (fun s => tiltF K (u, v) s) (Icc (-S) S) := by
    have hmap : ContinuousOn (fun s : ℝ => ((u, v), s)) (Icc (-S) S) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have ht : ContinuousOn (fun s : ℝ => tiltVol K u v s) (Icc (-S) S) :=
      ContinuousOn.comp (f := fun s : ℝ => ((u, v), s))
        (g := fun q : (E3 × E3) × ℝ => tiltVol K q.1.1 q.1.2 q.2)
        (continuousOn_tiltVol hKc) hmap (fun _ _ => ⟨hp, trivial⟩)
    exact ht.sub continuousOn_const
  have hpos_S : 0 < tiltF K (u, v) S := by
    unfold tiltF
    linarith [tiltVol_large_gt hRpos hSpos hKc hsym hR hSbig hvolK_pos hp]
  have hneg_S : tiltF K (u, v) (-S) < 0 := by
    unfold tiltF
    have hpneg : (u, -v) ∈ OrthoPairs :=
      ⟨hp.1, by simpa using hp.2.1, by rw [inner_neg_right, hp.2.2, neg_zero]⟩
    have hgt := tiltVol_large_gt hRpos hSpos hKc hsym hR hSbig hvolK_pos hpneg
    have hsym_v := tiltVol_neg_v hKc hsym hpneg S
    simp only [neg_neg] at hsym_v
    linarith
  exact intermediate_value_Icc (by linarith) hcont ⟨le_of_lt hneg_S, le_of_lt hpos_S⟩

/-- Existence of the unique continuous odd vertical tilt `tilt : OrthoPairs → ℝ`
such that `tiltVol K u v (tilt (u, v)) = (volume K).toReal / 4`. -/
private lemma exists_odd_tilt {K : Set E3} {r R : ℝ} (hr : 0 < r) (hRpos : 0 < R)
    (hKc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hball : Metric.ball (0 : E3) r ⊆ interior K) (hR : K ⊆ Metric.closedBall (0 : E3) R)
    (hvolK_pos : 0 < (volume K).toReal) :
    ∃ tilt : E3 × E3 → ℝ,
      ContinuousOn tilt OrthoPairs ∧
      (∀ p ∈ OrthoPairs, tiltVol K p.1 p.2 (tilt p) = (volume K).toReal / 4) ∧
      (∀ u v : E3, (u, v) ∈ OrthoPairs → tilt (u, -v) = -tilt (u, v)) ∧
      (∀ u v : E3, (u, v) ∈ OrthoPairs → tilt (-u, v) = -tilt (u, v)) := by
  obtain ⟨S, hSpos, hSbig⟩ : ∃ S : ℝ, 0 < S ∧ 16 * R ^ 3 / (volume K).toReal < S :=
    ⟨16 * R ^ 3 / (volume K).toReal + 1, by positivity, by linarith⟩
  have htilt_fn : ∃ tilt : E3 × E3 → ℝ,
      (∀ p ∈ OrthoPairs, tilt p ∈ Icc (-S) S) ∧
      (∀ p ∈ OrthoPairs, tiltF K p (tilt p) = 0) := by
    classical
    refine ⟨fun p => if hp : p ∈ OrthoPairs then
        Classical.choose (exists_tilt_pointwise hRpos hSpos hKc hsym hR hSbig hvolK_pos hp) else 0,
      fun p hp => by
        simp only [dif_pos hp]
        exact (Classical.choose_spec (exists_tilt_pointwise hRpos hSpos hKc hsym hR hSbig hvolK_pos hp)).1,
      fun p hp => by
        simp only [dif_pos hp]
        exact (Classical.choose_spec (exists_tilt_pointwise hRpos hSpos hKc hsym hR hSbig hvolK_pos hp)).2⟩
  obtain ⟨tilt, htilt_mem, htilt_root⟩ := htilt_fn
  have htilt_uniq : ∀ p ∈ OrthoPairs, ∀ s ∈ Icc (-S) S, tiltF K p s = 0 → s = tilt p := by
    intro p hp s _ hroot
    have hmono := tiltVol_strictMono hr hKc hball hp
    have hr1 : tiltVol K p.1 p.2 s - (volume K).toReal / 4 = 0 := hroot
    have hr2 : tiltVol K p.1 p.2 (tilt p) - (volume K).toReal / 4 = 0 := htilt_root p hp
    exact hmono.injective (by linarith)
  have hcont_F : ContinuousOn (fun q : (E3 × E3) × ℝ => tiltF K q.1 q.2)
      (OrthoPairs ×ˢ Icc (-S) S) := by
    have htv : ContinuousOn (fun q : (E3 × E3) × ℝ => tiltVol K q.1.1 q.1.2 q.2)
        (OrthoPairs ×ˢ Icc (-S) S) :=
      (continuousOn_tiltVol hKc).mono (prod_mono Subset.rfl (subset_univ _))
    exact htv.sub continuousOn_const
  refine ⟨tilt, ?_, fun p hp => by have hr := htilt_root p hp; unfold tiltF at hr; linarith, ?_, ?_⟩
  · exact continuousOn_unique_root (tiltF K) tilt hcont_F htilt_mem htilt_root htilt_uniq
  · intro u v hp
    have hp' : (u, -v) ∈ OrthoPairs :=
      ⟨hp.1, by simpa using hp.2.1, by rw [inner_neg_right, hp.2.2, neg_zero]⟩
    have hm := htilt_mem (u, v) hp
    have hroot : tiltF K (u, -v) (-tilt (u, v)) = 0 := by
      unfold tiltF
      have hr := htilt_root (u, v) hp
      unfold tiltF at hr
      rw [tiltVol_neg_v hKc hsym hp]
      linarith
    exact (htilt_uniq (u, -v) hp' (-tilt (u, v)) ⟨by linarith [hm.2], by linarith [hm.1]⟩ hroot).symm
  · intro u v hp
    have hp' : (-u, v) ∈ OrthoPairs :=
      ⟨by simpa using hp.1, hp.2.1, by rw [inner_neg_left, hp.2.2, neg_zero]⟩
    have hm := htilt_mem (u, v) hp
    have hroot : tiltF K (-u, v) (-tilt (u, v)) = 0 := by
      unfold tiltF
      have hr := htilt_root (u, v) hp
      unfold tiltF at hr
      rw [tiltVol_neg_u hKc hsym hp]
      linarith
    exact (htilt_uniq (-u, v) hp' (-tilt (u, v)) ⟨by linarith [hm.2], by linarith [hm.1]⟩ hroot).symm

end OMA.P_mo_271972_R1_H2

open MeasureTheory Set Filter Topology
open scoped Matrix
open OMA.R_mo_271972_R1
open OMA.P_mo_271972_R1_H2

theorem OMA.solution : OMA.R_mo_271972_R1.H2 := by
  intro K hconv hKc hint hsym
  obtain ⟨r, R, hr, hrR, hball, hR⟩ := exists_ball_sandwich hconv hKc hint hsym
  have hRpos : 0 < R := lt_of_lt_of_le hr hrR
  have h0 : (0 : E3) ∈ interior K := zero_mem_interior_of_symm hconv hint hsym
  have hvolK_fin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hvolK_pos : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E3) hr)
      (measure_mono (hball.trans interior_subset)))) hvolK_fin
  obtain ⟨α, hα_cont, hα_open, hα_root, hα_g1, hα_g2⟩ :=
    exists_equivariant_angle hr hconv hKc h0 hsym hball hR
  obtain ⟨tilt, htilt_cont, htilt_root, htilt_neg_v, htilt_neg_u⟩ :=
    exists_odd_tilt hr hRpos hKc hsym hball hR hvolK_pos
  -- Assemble v₁, v₂, and Φ
  let v1 : Matrix (Fin 3) (Fin 3) ℝ → E3 := fun U =>
    Real.cos (α U) • rowVec U 1 + Real.sin (α U) • rowVec U 2
  let v2 : Matrix (Fin 3) (Fin 3) ℝ → E3 := fun U =>
    Real.cos (α U) • rowVec U 1 - Real.sin (α U) • rowVec U 2
  let Φ : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → E3) := fun U =>
    ![rowVec U 0,
      v1 U + tilt (rowVec U 0, v1 U) • rowVec U 0,
      v2 U + tilt (rowVec U 0, v2 U) • rowVec U 0]
  have hv_ortho : ∀ U ∈ SO3Set, (rowVec U 0, v1 U) ∈ OrthoPairs ∧ (rowVec U 0, v2 U) ∈ OrthoPairs := by
    intro U hU
    have horth := rowVec_orthonormal hU
    have h00 : ‖rowVec U 0‖ = 1 := horth.1 0
    have h11 : inner ℝ (rowVec U 1) (rowVec U 1) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 1, one_pow]
    have h22 : inner ℝ (rowVec U 2) (rowVec U 2) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 2, one_pow]
    have h01 : inner ℝ (rowVec U 0) (rowVec U 1) = 0 := horth.2 (by decide)
    have h02 : inner ℝ (rowVec U 0) (rowVec U 2) = 0 := horth.2 (by decide)
    have h12 : inner ℝ (rowVec U 1) (rowVec U 2) = 0 := horth.2 (by decide)
    have h21 : inner ℝ (rowVec U 2) (rowVec U 1) = 0 := horth.2 (by decide)
    have hsc := Real.sin_sq_add_cos_sq (α U)
    have hn1 : ‖v1 U‖ = 1 := by
      have hsq : ‖v1 U‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [v1]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_smul_right]
        simp only [starRingEnd_apply, star_trivial, h11, h22, h12, h21]
        nlinarith
      nlinarith [norm_nonneg (v1 U)]
    have hn2 : ‖v2 U‖ = 1 := by
      have hsq : ‖v2 U‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [v2]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_smul_right]
        simp only [starRingEnd_apply, star_trivial, h11, h22, h12, h21]
        nlinarith
      nlinarith [norm_nonneg (v2 U)]
    refine ⟨⟨h00, hn1, ?_⟩, ⟨h00, hn2, ?_⟩⟩
    · dsimp only [v1]; rw [inner_add_right, inner_smul_right, inner_smul_right, h01, h02]; ring
    · dsimp only [v2]; rw [inner_sub_right, inner_smul_right, inner_smul_right, h01, h02]; ring
  have hv1_cont : ContinuousOn v1 SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hα_cont).smul (continuous_rowVec 1).continuousOn).add
      ((Real.continuous_sin.comp_continuousOn hα_cont).smul (continuous_rowVec 2).continuousOn)
  have hv2_cont : ContinuousOn v2 SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hα_cont).smul (continuous_rowVec 1).continuousOn).sub
      ((Real.continuous_sin.comp_continuousOn hα_cont).smul (continuous_rowVec 2).continuousOn)
  refine ⟨Φ, ?_, ?_⟩
  · -- Continuity of Φ on SO(3)
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact (continuous_rowVec 0).continuousOn
    · have ht1 : ContinuousOn (fun U => tilt (rowVec U 0, v1 U)) SO3Set :=
        htilt_cont.comp ((continuous_rowVec 0).continuousOn.prodMk hv1_cont) (fun U hU => (hv_ortho U hU).1)
      exact hv1_cont.add (ht1.smul (continuous_rowVec 0).continuousOn)
    · have ht2 : ContinuousOn (fun U => tilt (rowVec U 0, v2 U)) SO3Set :=
        htilt_cont.comp ((continuous_rowVec 0).continuousOn.prodMk hv2_cont) (fun U hU => (hv_ortho U hU).2)
      exact hv2_cont.add (ht2.smul (continuous_rowVec 0).continuousOn)
  · intro U hU
    have horth := rowVec_orthonormal hU
    have hαo := hα_open U hU
    have hcos_pos : 0 < Real.cos (α U) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hαo.1, Real.pi_pos], hαo.2⟩
    have hsin_pos : 0 < Real.sin (α U) :=
      Real.sin_pos_of_pos_of_lt_pi hαo.1 (by linarith [hαo.2, Real.pi_pos])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Linear independence of Φ U
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      have h00 : inner ℝ (rowVec U 0) (rowVec U 0) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 0, one_pow]
      have h11 : inner ℝ (rowVec U 1) (rowVec U 1) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 1, one_pow]
      have h22 : inner ℝ (rowVec U 2) (rowVec U 2) = 1 := by rw [real_inner_self_eq_norm_sq, horth.1 2, one_pow]
      have h01 : inner ℝ (rowVec U 0) (rowVec U 1) = 0 := horth.2 (by decide)
      have h02 : inner ℝ (rowVec U 0) (rowVec U 2) = 0 := horth.2 (by decide)
      have h10 : inner ℝ (rowVec U 1) (rowVec U 0) = 0 := horth.2 (by decide)
      have h12 : inner ℝ (rowVec U 1) (rowVec U 2) = 0 := horth.2 (by decide)
      have h20 : inner ℝ (rowVec U 2) (rowVec U 0) = 0 := horth.2 (by decide)
      have h21 : inner ℝ (rowVec U 2) (rowVec U 1) = 0 := horth.2 (by decide)
      have heq1 : (c 1 + c 2) * Real.cos (α U) = 0 := by
        have h := congrArg (fun x => inner ℝ (rowVec U 1) x) hc
        simp only [Φ, v1, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, inner_zero_right, inner_add_right, inner_sub_right,
          inner_smul_right, h10, h11, h12] at h
        linarith
      have heq2 : (c 1 - c 2) * Real.sin (α U) = 0 := by
        have h := congrArg (fun x => inner ℝ (rowVec U 2) x) hc
        simp only [Φ, v1, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, inner_zero_right, inner_add_right, inner_sub_right,
          inner_smul_right, h20, h21, h22] at h
        linarith
      have hc12 : c 1 + c 2 = 0 := (mul_eq_zero.mp heq1).resolve_right (ne_of_gt hcos_pos)
      have hc12' : c 1 - c 2 = 0 := (mul_eq_zero.mp heq2).resolve_right (ne_of_gt hsin_pos)
      have hc1 : c 1 = 0 := by linarith
      have hc2 : c 2 = 0 := by linarith
      have hc0 : c 0 = 0 := by
        have h := congrArg (fun x => inner ℝ (rowVec U 0) x) hc
        simp only [Φ, v1, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hc1, hc2, zero_smul, add_zero, inner_zero_right,
          inner_smul_right, h00, mul_one] at h
        exact h
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    · -- g₁ equivariance
      have hg1 := rowVec_g1 U
      have hα1 := hα_g1 U hU
      have hv1_g1 : v1 (Matrix.of ![-U 0, U 1, -U 2]) = v2 U := by
        dsimp only [v1, v2]
        rw [hα1, hg1.2.1, hg1.2.2, smul_neg, sub_eq_add_neg]
      have hv2_g1 : v2 (Matrix.of ![-U 0, U 1, -U 2]) = v1 U := by
        dsimp only [v1, v2]
        rw [hα1, hg1.2.1, hg1.2.2, smul_neg, sub_neg_eq_add]
      ext i k
      fin_cases i
      · simp [Φ, hg1.1]
      · simp [Φ, hg1.1, hv1_g1, htilt_neg_u (rowVec U 0) (v2 U) (hv_ortho U hU).2]
      · simp [Φ, hg1.1, hv2_g1, htilt_neg_u (rowVec U 0) (v1 U) (hv_ortho U hU).1]
    · -- g₂ equivariance
      have hg2 := rowVec_g2 U
      have hα2 := hα_g2 U hU
      have hv1_g2 : v1 (Matrix.of ![U 0, U 2, -U 1]) = -v2 U := by
        dsimp only [v1, v2]
        rw [hα2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hg2.2.1, hg2.2.2]
        rw [smul_neg, neg_sub]
        abel
      have hv2_g2 : v2 (Matrix.of ![U 0, U 2, -U 1]) = v1 U := by
        dsimp only [v1, v2]
        rw [hα2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hg2.2.1, hg2.2.2]
        rw [smul_neg, sub_neg_eq_add, add_comm]
      ext i k
      fin_cases i
      · simp [Φ, hg2.1]
      · simp [Φ, hg2.1, hv1_g2, htilt_neg_v (rowVec U 0) (v2 U) (hv_ortho U hU).2]; ring
      · simp [Φ, hg2.1, hv2_g2]
    · -- First 3D volume quarter equation
      have hr1 := htilt_root (rowVec U 0, v1 U) (hv_ortho U hU).1
      have hfin1 : volume (K ∩ {x : E3 | 0 < inner ℝ (Φ U 0) x ∧ 0 < inner ℝ (Φ U 1) x}) ≠ ⊤ :=
        ne_top_of_le_ne_top hvolK_fin (measure_mono inter_subset_left)
      have hfin4 : volume K / 4 ≠ ⊤ := ENNReal.div_ne_top hvolK_fin (by norm_num)
      rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin4, ENNReal.toReal_div]
      norm_num
      exact hr1
    · -- Second 3D volume quarter equation
      have hr2 := htilt_root (rowVec U 0, v2 U) (hv_ortho U hU).2
      have hfin2 : volume (K ∩ {x : E3 | 0 < inner ℝ (Φ U 0) x ∧ 0 < inner ℝ (Φ U 2) x}) ≠ ⊤ :=
        ne_top_of_le_ne_top hvolK_fin (measure_mono inter_subset_left)
      have hfin4 : volume K / 4 ≠ ⊤ := ENNReal.div_ne_top hvolK_fin (by norm_num)
      rw [← ENNReal.toReal_eq_toReal_iff' hfin2 hfin4, ENNReal.toReal_div]
      norm_num
      exact hr2
    · -- 2D section quadrant area quarter equation
      have hsec_eq : K ∩ {x : E3 | inner ℝ (Φ U 0) x = 0} = planeMap U '' secSet K U := by
        ext x
        simp only [Φ, Matrix.cons_val_zero, mem_inter_iff, mem_ofPred_eq, mem_image, secSet,
          mem_preimage]
        constructor
        · rintro ⟨hxK, hx0⟩
          have hmem_r : x ∈ Set.range (planeMap U) := by rw [range_planeMap hU]; exact hx0
          obtain ⟨p, rfl⟩ := hmem_r
          exact ⟨p, hxK, rfl⟩
        · rintro ⟨p, hpK, rfl⟩
          exact ⟨hpK, planeMap_inner_zero hU p⟩
      have hquad_eq : K ∩ {x : E3 | inner ℝ (Φ U 0) x = 0 ∧ 0 < inner ℝ (Φ U 1) x ∧
          0 < inner ℝ (Φ U 2) x} = planeMap U '' (secSet K U ∩ wedge2 (α U)) := by
        ext x
        simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mem_inter_iff, mem_ofPred_eq, mem_image, secSet,
          mem_preimage, wedge2]
        constructor
        · rintro ⟨hxK, hx0, h1, h2⟩
          have hmem_r : x ∈ Set.range (planeMap U) := by rw [range_planeMap hU]; exact hx0
          obtain ⟨p, rfl⟩ := hmem_r
          refine ⟨p, ⟨hxK, ?_, ?_⟩, rfl⟩
          · rw [inner_add_left, inner_smul_left, hx0, mul_zero, add_zero] at h1
            have := planeMap_inner_v hU (Real.cos (α U)) (Real.sin (α U)) p
            simpa [v1, this] using h1
          · rw [inner_add_left, inner_smul_left, hx0, mul_zero, add_zero] at h2
            have := planeMap_inner_v hU (Real.cos (α U)) (-Real.sin (α U)) p
            have hv2_eq : v2 U = Real.cos (α U) • rowVec U 1 + (-Real.sin (α U)) • rowVec U 2 := by
              dsimp only [v2]; rw [neg_smul, sub_eq_add_neg]
            rw [hv2_eq, this] at h2
            linarith
        · rintro ⟨p, ⟨hpK, h1, h2⟩, rfl⟩
          have hx0 := planeMap_inner_zero hU p
          refine ⟨hpK, hx0, ?_, ?_⟩
          · rw [inner_add_left, inner_smul_left, hx0, mul_zero, add_zero]
            have := planeMap_inner_v hU (Real.cos (α U)) (Real.sin (α U)) p
            simpa [v1, this] using h1
          · rw [inner_add_left, inner_smul_left, hx0, mul_zero, add_zero]
            have := planeMap_inner_v hU (Real.cos (α U)) (-Real.sin (α U)) p
            have hv2_eq : v2 U = Real.cos (α U) • rowVec U 1 + (-Real.sin (α U)) • rowVec U 2 := by
              dsimp only [v2]; rw [neg_smul, sub_eq_add_neg]
            rw [hv2_eq, this]
            linarith
      rw [hsec_eq, hquad_eq]
      have hprops := secSet_props hconv hKc hsym hball hR hU
      have hBfin : volume (secSet K U) ≠ ⊤ :=
        ne_top_of_le_ne_top (isCompact_closedBall (0 : E2) R).measure_lt_top.ne
          (measure_mono hprops.2.2.2.1)
      refine hausdorff_quarter_of_volume_quarter' hU inter_subset_left hBfin ?_
      exact hα_root U hU
