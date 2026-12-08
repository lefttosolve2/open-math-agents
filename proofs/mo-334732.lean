import OMAStatements.S_mo_334732

/-!
# Disproof of MathOverflow 334732

We disprove the claim at `m = n = 1` using the compact flat Calabi-Yau elliptic curve
`Y = ℂ / (ℤ + i ℤ)` equipped with its translation holomorphic atlas and flat Kähler form
`ω_Y = i dw ∧ dw̄` (whose Chern-Weil Ricci form vanishes identically).

On `ℂ × Y` (with coordinates `(z, [w])`, `z = x₁ + i y₁`, `w = x₂ + i y₂`), take the smooth
closed real `(1, 1)`-forms
* `ω₀ = i dz ∧ dz̄ = 2 dx₁ ∧ dy₁`, and
* `η₀ = i dz ∧ dz̄ + i (dz ∧ dw̄ + dw ∧ dz̄) = 2 dx₁ ∧ dy₁ + 2 (dx₁ ∧ dy₂ - dy₁ ∧ dx₂)`.

Both pull back to `0` on every fiber `{z} × Y`, and `ω₀ - η₀ = d(-2 x₁ dy₂ + 2 y₁ dx₂)` is
globally `d`-exact on `ℂ × Y`, so `[ω₀] = [η₀]` in `H²(ℂ × Y)`.

For any holomorphic automorphism `T ∈ Aut(ℂ × Y)` and fixed `z ∈ ℂ`, the entire map
`ζ ↦ (T(z, [ζ]))₁` is bounded by compactness of `Y`, hence constant by Liouville's theorem.
Therefore `(T^* ω₀)((1, 0), (0, i)) = 0` everywhere. In particular `T^* ω₀ ≠ η₀` (since
`η₀((1, 0), (0, i)) = 2`). Moreover, if `T^* ω₀ - η₀ = √(-1) ∂∂̄ φ = (1 / 2) d(d^c φ)` for a
smooth real potential `φ : ℂ × Y → ℝ`, lifting to `Ψ(z, w) = φ(z, [w])` and applying symmetry
of second derivatives yields `∂_{x₂}(∂_{x₁} Ψ)(0, x₂ + i y₂) + ∂_{y₂}(∂_{y₁} Ψ)(0, x₂ + i y₂) = -4`
for all `(x₂, y₂) ∈ ℝ²`; integrating over `[0, 1]²` via Fubini's theorem, the fundamental
theorem of calculus, and `(ℤ + i ℤ)`-periodicity yields `-4 = 0`, a contradiction.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace MO334732Disproof

open OMA.S_mo_334732

/-! ### 1. The compact Calabi-Yau elliptic curve `Y = ℂ / (ℤ + i ℤ)` -/

private abbrev E1 : Type := Fin 1 → ℂ
private abbrev P1 : Type := E1 × E1

private def mk1 (z : ℂ) : E1 := fun _ => z

private def gaussLat : AddSubgroup E1 where
  carrier := {w | ∃ a b : ℤ, w 0 = (a : ℂ) + (b : ℂ) * Complex.I}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simp [h₁, h₂]; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, h⟩
    exact ⟨-a, -b, by simp [h]; ring⟩

private lemma gaussLat_eq_zero {w : E1} (hw : w ∈ gaussLat) (hn : ‖w‖ < 1) : w = 0 := by
  rcases hw with ⟨a, b, h⟩
  have h0 : ‖w 0‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm w 0) hn
  have hsq : Complex.normSq (w 0) < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (w 0)]
  have hre : (w 0).re = (a : ℝ) := by simp [h]
  have him : (w 0).im = (b : ℝ) := by simp [h]
  rw [Complex.normSq_apply, hre, him] at hsq
  have hz : a * a + b * b < 1 := by exact_mod_cast hsq
  have ha : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have hb : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  ext i; rw [Subsingleton.elim i 0, h, ha, hb]; simp

private lemma isClosed_gaussLat : IsClosed (gaussLat : Set E1) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq 1 one_pos
  have hev : ∀ᶠ k in atTop, u k = u N :=
    eventually_atTop.mpr ⟨N, fun k hk => sub_eq_zero.mp <|
      gaussLat_eq_zero (gaussLat.sub_mem (hu k) (hu N))
        (by simpa only [dist_eq_norm] using hN k hk N le_rfl)⟩
  have hlim : Tendsto u atTop (𝓝 (u N)) := tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hx hlim ▸ hu N

private abbrev EC : Type := E1 ⧸ gaussLat

private def proj : E1 →+ EC := QuotientAddGroup.mk' gaussLat

private lemma proj_cont : Continuous (proj : E1 → EC) := continuous_quot_mk

private lemma proj_open : IsOpenMap (proj : E1 → EC) :=
  QuotientAddGroup.isOpenMap_coe

private lemma proj_surj : Function.Surjective (proj : E1 → EC) :=
  QuotientAddGroup.mk'_surjective gaussLat

private lemma proj_eq_iff {u v : E1} : proj u = proj v ↔ u - v ∈ gaussLat := by
  change QuotientAddGroup.mk u = QuotientAddGroup.mk v ↔ _
  rw [QuotientAddGroup.eq]
  exact ⟨fun h => by simpa [sub_eq_add_neg, add_comm] using gaussLat.neg_mem h,
         fun h => by simpa [sub_eq_add_neg, add_comm] using gaussLat.neg_mem h⟩

private lemma t2_EC : T2Space EC := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨u, rfl⟩ := proj_surj x
  obtain ⟨v, rfl⟩ := proj_surj y
  have hnot : u - v ∉ (gaussLat : Set E1) := fun h => hxy (proj_eq_iff.mpr h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_gaussLat.isOpen_compl (u - v) hnot
  refine ⟨proj '' Metric.ball u (r / 2), proj '' Metric.ball v (r / 2),
    proj_open _ Metric.isOpen_ball, proj_open _ Metric.isOpen_ball,
    ⟨u, Metric.mem_ball_self (half_pos hr), rfl⟩,
    ⟨v, Metric.mem_ball_self (half_pos hr), rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u', hu', rfl⟩ ⟨v', hv', heq⟩
  have hmem : u' - v' ∈ gaussLat := proj_eq_iff.mp heq.symm
  have hdist : dist (u' - v') (u - v) < r := by
    rw [Metric.mem_ball, dist_eq_norm] at hu' hv'
    rw [dist_eq_norm]
    have he : (u' - v') - (u - v) = (u' - u) - (v' - v) := by abel
    rw [he]
    calc ‖(u' - u) - (v' - v)‖ ≤ ‖u' - u‖ + ‖v' - v‖ := norm_sub_le _ _
      _ < r / 2 + r / 2 := add_lt_add hu' hv'
      _ = r := add_halves r
  exact hball hdist hmem

private lemma secondCountable_EC : SecondCountableTopology EC := by
  have hb : TopologicalSpace.IsTopologicalBasis
      ((fun U : Set E1 => (proj : E1 → EC) '' U) '' TopologicalSpace.countableBasis E1) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact proj_open U (TopologicalSpace.isOpen_of_mem_countableBasis hU)
    · intro y V hy hV
      obtain ⟨u, rfl⟩ := proj_surj y
      obtain ⟨U, hUb, huU, hUV⟩ :=
        (TopologicalSpace.isBasis_countableBasis E1).exists_subset_of_mem_open
          (show u ∈ proj ⁻¹' V from hy) (hV.preimage proj_cont)
      exact ⟨proj '' U, ⟨U, hUb, rfl⟩, ⟨u, huU, rfl⟩, image_subset_iff.mpr hUV⟩
  exact ⟨⟨_, (TopologicalSpace.countable_countableBasis E1).image _, hb.eq_generateFrom⟩⟩

private lemma compact_EC : CompactSpace EC := by
  refine ⟨?_⟩
  let f : ℝ × ℝ → E1 := fun p => mk1 ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hf : Continuous f :=
    continuous_pi fun _ =>
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hK : IsCompact ((proj ∘ f) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (proj_cont.comp hf)
  have huniv : (univ : Set EC) = (proj ∘ f) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext y; refine ⟨fun _ => ?_, fun _ => trivial⟩
    obtain ⟨w, rfl⟩ := proj_surj y
    refine ⟨(Int.fract (w 0).re, Int.fract (w 0).im),
      ⟨⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩,
       ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩⟩, ?_⟩
    apply proj_eq_iff.mpr
    refine ⟨-⌊(w 0).re⌋, -⌊(w 0).im⌋, ?_⟩
    have hw : w 0 = ((w 0).re : ℂ) + ((w 0).im : ℂ) * Complex.I := (Complex.re_add_im (w 0)).symm
    simp only [f, mk1, Pi.sub_apply, Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast,
      Int.cast_neg]
    linear_combination -hw
  rwa [huniv]

private lemma connected_EC : ConnectedSpace EC :=
  @ConnectedSpace.mk EC _
    ⟨by rw [← image_univ_of_surjective proj_surj]
        exact isPreconnected_univ.image _ proj_cont.continuousOn⟩
    ⟨proj 0⟩

/-! ### 2. Translation holomorphic atlas on `Y = ℂ / (ℤ + i ℤ)` -/

private noncomputable def r0 : ℝ := 1 / 4

private lemma r0_pos : 0 < r0 := by norm_num [r0]

private lemma proj_injOn_ball (c : E1) : InjOn (proj : E1 → EC) (Metric.ball c r0) := by
  intro u hu v hv heq
  apply sub_eq_zero.mp
  apply gaussLat_eq_zero (proj_eq_iff.mp heq)
  rw [Metric.mem_ball, dist_eq_norm] at hu hv
  have he : u - v = (u - c) - (v - c) := by abel
  rw [he]
  calc ‖(u - c) - (v - c)‖ ≤ ‖u - c‖ + ‖v - c‖ := norm_sub_le _ _
    _ < r0 + r0 := add_lt_add hu hv
    _ < 1 := by norm_num [r0]

private noncomputable def ecToFun (c : E1) (y : EC) : E1 :=
  letI := Classical.propDecidable
  if h : ∃ u ∈ Metric.ball c r0, proj u = y then Classical.choose h else c

private lemma ecToFun_proj (c : E1) {u : E1} (hu : u ∈ Metric.ball c r0) :
    ecToFun c (proj u) = u := by
  have hex : ∃ u' ∈ Metric.ball c r0, proj u' = proj u := ⟨u, hu, rfl⟩
  have hspec := Classical.choose_spec hex
  have heq : ecToFun c (proj u) = Classical.choose hex := by unfold ecToFun; exact dif_pos hex
  exact heq.trans (proj_injOn_ball c hspec.1 hu hspec.2)

private noncomputable def ecChart (c : E1) : OpenPartialHomeomorph EC E1 where
  toFun := ecToFun c
  invFun := proj
  source := proj '' Metric.ball c r0
  target := Metric.ball c r0
  map_source' := by rintro _ ⟨u, hu, rfl⟩; rwa [ecToFun_proj c hu]
  map_target' := fun u hu => ⟨u, hu, rfl⟩
  left_inv' := by rintro _ ⟨u, hu, rfl⟩; rw [ecToFun_proj c hu]
  right_inv' := fun u hu => ecToFun_proj c hu
  open_source := proj_open _ Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_open_iff (proj_open _ Metric.isOpen_ball)]
    intro V hV
    have heq : proj '' Metric.ball c r0 ∩ ecToFun c ⁻¹' V =
        proj '' (Metric.ball c r0 ∩ V) := by
      ext y; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hyV⟩
        rw [mem_preimage, ecToFun_proj c hu] at hyV
        exact ⟨u, ⟨hu, hyV⟩, rfl⟩
      · rintro ⟨u, ⟨hu, huV⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by show ecToFun c (proj u) ∈ V; rwa [ecToFun_proj c hu]⟩
    rw [heq]; exact proj_open _ (Metric.isOpen_ball.inter hV)
  continuousOn_invFun := proj_cont.continuousOn

private lemma ecChart_trans_eventually (c₁ c₂ : E1) {u₀ : E1}
    (h1 : u₀ ∈ Metric.ball c₁ r0) (h2 : proj u₀ ∈ (ecChart c₂).source) :
    let δ : E1 := ecChart c₂ (proj u₀) - u₀
    δ ∈ gaussLat ∧ ∀ᶠ u in 𝓝 u₀, (ecChart c₂ ∘ (ecChart c₁).symm) u = u + δ := by
  rcases h2 with ⟨u₂, hu₂, hpu₂⟩
  have hec : ecChart c₂ (proj u₀) = u₂ := by
    change ecToFun c₂ (proj u₀) = u₂; rw [← hpu₂]; exact ecToFun_proj c₂ hu₂
  intro δ
  have hδ : δ = u₂ - u₀ := by simp [δ, hec]
  have hδL : δ ∈ gaussLat := hδ ▸ proj_eq_iff.mp hpu₂
  have hadd : u₀ + δ ∈ Metric.ball c₂ r0 := by simpa [hδ] using hu₂
  have hev1 : ∀ᶠ u in 𝓝 u₀, u ∈ Metric.ball c₁ r0 := Metric.isOpen_ball.mem_nhds h1
  have hev2 : ∀ᶠ u in 𝓝 u₀, u + δ ∈ Metric.ball c₂ r0 :=
    ((continuous_id.add continuous_const).isOpen_preimage _ Metric.isOpen_ball).mem_nhds hadd
  refine ⟨hδL, (hev1.and hev2).mono fun u ⟨_, hu2⟩ => ?_⟩
  change ecToFun c₂ (proj u) = u + δ
  have hpu : proj (u + δ) = proj u := proj_eq_iff.mpr (by simpa using hδL)
  rw [← hpu]; exact ecToFun_proj c₂ hu2

private noncomputable instance instChartedEC : ChartedSpace E1 EC where
  atlas := {e | ∃ c : E1, e = ecChart c}
  chartAt y := ecChart (Quotient.out y)
  mem_chart_source y :=
    ⟨Quotient.out y, Metric.mem_ball_self r0_pos, Quotient.out_eq y⟩
  chart_mem_atlas y := ⟨Quotient.out y, rfl⟩

private lemma isManifold_EC : IsManifold (modelWithCornersSelf ℂ E1) ∞ EC := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩ u₀ hu₀
  have h1 : u₀ ∈ Metric.ball c₁ r0 := hu₀.1.1
  have h2 : proj u₀ ∈ (ecChart c₂).source := hu₀.1.2
  obtain ⟨_, hev⟩ := ecChart_trans_eventually c₁ c₂ h1 h2
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt

private lemma ecChart_trans_fderiv (c₁ c₂ : E1) {x : EC}
    (hx : x ∈ (ecChart c₁).source ∩ (ecChart c₂).source) :
    fderiv ℝ (ecChart c₂ ∘ (ecChart c₁).symm) (ecChart c₁ x) = ContinuousLinearMap.id ℝ E1 := by
  have h1 : ecChart c₁ x ∈ Metric.ball c₁ r0 := (ecChart c₁).map_source hx.1
  have hpx : proj (ecChart c₁ x) = x := (ecChart c₁).left_inv hx.1
  have h2 : proj (ecChart c₁ x) ∈ (ecChart c₂).source := hpx.symm ▸ hx.2
  obtain ⟨_, hev⟩ := ecChart_trans_eventually c₁ c₂ h1 h2
  exact (((hasFDerivAt_id (ecChart c₁ x)).add_const _).congr_of_eventuallyEq hev).fderiv

private noncomputable def pChart (c : E1) : OpenPartialHomeomorph (E1 × EC) P1 :=
  (OpenPartialHomeomorph.refl E1).prod (ecChart c)

private lemma pChart_mem (c : E1) : pChart c ∈ prodAtlas 1 1 EC :=
  ⟨ecChart c, ⟨c, rfl⟩, rfl⟩

private lemma mem_prodAtlas_iff {pe : OpenPartialHomeomorph (E1 × EC) P1} :
    pe ∈ prodAtlas 1 1 EC ↔ ∃ c : E1, pe = pChart c :=
  ⟨by rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩,
   by rintro ⟨c, rfl⟩; exact pChart_mem c⟩

private lemma pChart_trans_fderiv (c₁ c₂ : E1) {p : E1 × EC}
    (hp : p ∈ (pChart c₁).source ∩ (pChart c₂).source) :
    fderiv ℝ (pChart c₂ ∘ (pChart c₁).symm) (pChart c₁ p) = ContinuousLinearMap.id ℝ P1 := by
  have h1 : ecChart c₁ p.2 ∈ Metric.ball c₁ r0 := (ecChart c₁).map_source hp.1.2
  have hpx : proj (ecChart c₁ p.2) = p.2 := (ecChart c₁).left_inv hp.1.2
  obtain ⟨_, hev⟩ := ecChart_trans_eventually c₁ c₂ h1 (hpx.symm ▸ hp.2.2)
  set δ : E1 := ecChart c₂ (proj (ecChart c₁ p.2)) - ecChart c₁ p.2
  have hevP : ∀ᶠ q : P1 in 𝓝 (pChart c₁ p),
      (pChart c₂ ∘ (pChart c₁).symm) q = q + (0, δ) := by
    have hsnd : Tendsto Prod.snd (𝓝 (pChart c₁ p)) (𝓝 (ecChart c₁ p.2)) :=
      continuous_snd.continuousAt
    exact (hsnd.eventually hev).mono fun q hq => Prod.ext (by simp [pChart]) hq
  exact (((hasFDerivAt_id (pChart c₁ p)).add_const _).congr_of_eventuallyEq hevP).fderiv

/-! ### 3. Flat Kähler structure and `c₁(Y) = 0` on `EC` -/

private noncomputable def re0 : E1 →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj (0 : Fin 1))

private noncomputable def im0 : E1 →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (0 : Fin 1))

private noncomputable def wedge2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  f.smulRight g - g.smulRight f

private lemma wedge2_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : V →L[ℝ] ℝ) (v w : V) :
    wedge2 f g v w = f v * g w - g v * f w := by
  simp [wedge2]

private lemma const_isClosedTwoForm_EC (B : E1 →L[ℝ] E1 →L[ℝ] ℝ)
    (hskew : ∀ v, B v v = 0) :
    IsClosedTwoForm (atlas E1 EC) (fun _ _ => B) := by
  refine ⟨⟨fun _ _ => contDiffOn_const, fun _ _ _ _ v => hskew v, ?_⟩, fun _ _ _ _ _ _ _ => ?_⟩
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ x hx v w
    rw [ecChart_trans_fderiv c₁ c₂ hx]; rfl
  · simp [fderiv_const_apply]

private lemma isCompactCalabiYau_EC : IsCompactCalabiYau 1 EC := by
  refine ⟨t2_EC, secondCountable_EC, compact_EC, connected_EC, isManifold_EC, ?_⟩
  let B : E1 →L[ℝ] E1 →L[ℝ] ℝ := (2 : ℝ) • wedge2 re0 im0
  let ωY : ChartTwoForm E1 EC := fun _ _ => B
  let ρ : ChartTwoForm E1 EC := fun _ _ => 0
  let β : ChartOneForm E1 EC := fun _ _ => 0
  have hω11 : IsClosedReal11Form (atlas E1 EC) ωY := by
    refine ⟨const_isClosedTwoForm_EC B (fun v => by simp [B, wedge2_apply]; ring),
      fun _ _ _ _ v w => ?_⟩
    simp [ωY, B, wedge2_apply, re0, im0]; ring
  have hωK : IsKahlerForm (atlas E1 EC) ωY := by
    refine ⟨hω11, fun _ _ _ _ v hv => ?_⟩
    have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => Subsingleton.elim i 0 ▸ h)
    have hpos : 0 < Complex.normSq (v 0) := Complex.normSq_pos.mpr hv0
    rw [Complex.normSq_apply] at hpos
    simp only [ωY, B, smul_apply, smul_eq_mul, wedge2_apply, re0, im0,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    linarith
  have hρ11 : IsClosedReal11Form (atlas E1 EC) ρ :=
    ⟨const_isClosedTwoForm_EC 0 (fun _ => rfl), fun _ _ _ _ _ _ => rfl⟩
  have hlog : ∀ e : OpenPartialHomeomorph EC E1,
      (fun u' : E1 => Real.log ((kahlerHermMatrix ωY e u').det.re)) = fun _ => 0 := fun e => by
    ext u'
    have hdet : (kahlerHermMatrix ωY e u').det = 1 := by
      rw [Matrix.det_unique]
      apply Complex.ext <;> simp [kahlerHermMatrix, ωY, B, wedge2_apply, re0, im0]
    rw [hdet]; simp
  have hdc : ∀ e : OpenPartialHomeomorph EC E1, localDcLogDet ωY e = fun _ => 0 := fun e => by
    unfold localDcLogDet; rw [hlog e]; ext u' v; simp
  have hRic : IsRicciForm (atlas E1 EC) ωY ρ :=
    ⟨hρ11, fun e _ u _ v w => by simp [ρ, hdc e]⟩
  have hβ : IsExtDeriv1 (atlas E1 EC) β ρ :=
    ⟨⟨fun _ _ => contDiffOn_const, fun _ _ _ _ _ _ _ => rfl⟩, hρ11.1.1,
     fun _ _ _ _ _ _ => by simp [β, ρ]⟩
  exact ⟨ωY, ρ, hωK, hRic, β, hβ⟩

/-! ### 4. Counterexample closed real `(1, 1)`-forms `ω₀` and `η₀` on `ℂ × EC` -/

private noncomputable def dx1 : P1 →L[ℝ] ℝ := re0.comp (ContinuousLinearMap.fst ℝ E1 E1)
private noncomputable def dy1 : P1 →L[ℝ] ℝ := im0.comp (ContinuousLinearMap.fst ℝ E1 E1)
private noncomputable def dx2 : P1 →L[ℝ] ℝ := re0.comp (ContinuousLinearMap.snd ℝ E1 E1)
private noncomputable def dy2 : P1 →L[ℝ] ℝ := im0.comp (ContinuousLinearMap.snd ℝ E1 E1)

private noncomputable def omegaCLM : P1 →L[ℝ] P1 →L[ℝ] ℝ := (2 : ℝ) • wedge2 dx1 dy1

private noncomputable def gammaCLM : P1 →L[ℝ] P1 →L[ℝ] ℝ :=
  (2 : ℝ) • (wedge2 dx1 dy2 - wedge2 dy1 dx2)

private noncomputable def omegaForm : ChartTwoForm P1 (E1 × EC) := fun _ _ => omegaCLM
private noncomputable def etaForm : ChartTwoForm P1 (E1 × EC) := fun _ _ => omegaCLM + gammaCLM

private lemma const_isClosedTwoForm_P1 (B : P1 →L[ℝ] P1 →L[ℝ] ℝ) (hskew : ∀ v, B v v = 0) :
    IsClosedTwoForm (prodAtlas 1 1 EC) (fun _ _ => B) := by
  refine ⟨⟨fun _ _ => contDiffOn_const, fun _ _ _ _ v => hskew v, ?_⟩, fun _ _ _ _ _ _ _ => ?_⟩
  · intro pe₁ h₁ pe₂ h₂ p hp v w
    rcases mem_prodAtlas_iff.mp h₁ with ⟨c₁, rfl⟩
    rcases mem_prodAtlas_iff.mp h₂ with ⟨c₂, rfl⟩
    rw [pChart_trans_fderiv c₁ c₂ hp]; rfl
  · simp [fderiv_const_apply]

private lemma omegaForm_11 : IsClosedReal11Form (prodAtlas 1 1 EC) omegaForm := by
  refine ⟨const_isClosedTwoForm_P1 omegaCLM (fun v => by simp [omegaCLM, wedge2_apply]; ring),
    fun _ _ _ _ v w => ?_⟩
  simp [omegaForm, omegaCLM, wedge2_apply, dx1, dy1, re0, im0]; ring

private lemma etaForm_11 : IsClosedReal11Form (prodAtlas 1 1 EC) etaForm := by
  refine ⟨const_isClosedTwoForm_P1 (omegaCLM + gammaCLM)
      (fun v => by simp [omegaCLM, gammaCLM, wedge2_apply]; ring),
    fun _ _ _ _ v w => ?_⟩
  simp [etaForm, omegaCLM, gammaCLM, wedge2_apply, dx1, dy1, dx2, dy2, re0, im0]; ring

private lemma fiber_agree (z : E1) (ηz ωz : ChartTwoForm E1 EC)
    (hη : IsPullbackTwoForm (atlas E1 EC) (prodAtlas 1 1 EC) (fun y => (z, y)) etaForm ηz)
    (hω : IsPullbackTwoForm (atlas E1 EC) (prodAtlas 1 1 EC) (fun y => (z, y)) omegaForm ωz) :
    TwoFormEq (atlas E1 EC) ηz ωz := by
  rintro _ ⟨c, rfl⟩ u hu
  ext v w
  have hx : proj u ∈ (ecChart c).source := ⟨u, hu, rfl⟩
  have hfx : (z, proj u) ∈ (pChart c).source := ⟨trivial, hx⟩
  have h1 := hη.2 (ecChart c) ⟨c, rfl⟩ (pChart c) (pChart_mem c) (proj u) hx hfx v w
  have h2 := hω.2 (ecChart c) ⟨c, rfl⟩ (pChart c) (pChart_mem c) (proj u) hx hfx v w
  have hecu : ecChart c (proj u) = u := (ecChart c).right_inv hu
  rw [hecu] at h1 h2
  have hfd : fderiv ℝ (pChart c ∘ (fun y => (z, y)) ∘ (ecChart c).symm) u =
      ContinuousLinearMap.inr ℝ E1 E1 := by
    have hev : ∀ᶠ u' in 𝓝 u,
        (pChart c ∘ (fun y => (z, y)) ∘ (ecChart c).symm) u' = (z, u') :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hu) fun u' hu' =>
        Prod.ext rfl (ecToFun_proj c hu')
    have hf0 : HasFDerivAt (fun u' : E1 => (z, u')) (ContinuousLinearMap.inr ℝ E1 E1) u :=
      (hasFDerivAt_const z u).prodMk (hasFDerivAt_id u)
    exact (hf0.congr_of_eventuallyEq hev).fderiv
  rw [h1, h2, hfd]
  simp [etaForm, omegaForm, omegaCLM, gammaCLM, wedge2_apply, dx1, dy1, dx2, dy2]

private lemma omega_eta_cohomologous :
    AreDeRhamCohomologous (prodAtlas 1 1 EC) omegaForm etaForm := by
  let L : P1 →L[ℝ] P1 →L[ℝ] ℝ :=
    (-2 : ℝ) • dx1.smulRight dy2 + (2 : ℝ) • dy1.smulRight dx2
  refine ⟨fun _ u => L u, ⟨fun _ _ => L.contDiff.contDiffOn, ?_⟩, ?_, ?_⟩
  · intro pe₁ h₁ pe₂ h₂ p hp v
    rcases mem_prodAtlas_iff.mp h₁ with ⟨c₁, rfl⟩
    rcases mem_prodAtlas_iff.mp h₂ with ⟨c₂, rfl⟩
    rw [pChart_trans_fderiv c₁ c₂ hp]
    simp [L, pChart, dx1, dy1]
  · have hsm := (const_isClosedTwoForm_P1 (-gammaCLM)
      (fun v => by simp [gammaCLM, wedge2_apply]; ring)).1
    have heq : (fun (e : OpenPartialHomeomorph (E1 × EC) P1) (u : P1) =>
        omegaForm e u - etaForm e u) = fun _ _ => -gammaCLM := by
      funext e u; apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro w
      simp [omegaForm, etaForm]
    rwa [heq]
  · intro pe _ u _ v w
    rw [L.fderiv]
    simp [L, omegaForm, etaForm, gammaCLM, wedge2_apply]; ring

/-! ### 5. Obstruction for every `T ∈ Aut(ℂ × EC)` via Liouville and double integration -/

private lemma aut_fst_indep_of_fiber {T : (E1 × EC) ≃ (E1 × EC)}
    (hT : IsHolomorphicAut (prodAtlas 1 1 EC) T) (z w : E1) :
    (T (z, proj w)).1 = (T (z, proj 0)).1 := by
  let g : ℂ → ℂ := fun ζ => (T (z, proj (mk1 ζ))).1 0
  have hg_diff : Differentiable ℂ g := fun ζ₀ => by
    let w₀ : E1 := mk1 ζ₀
    let c₂ : E1 := Quotient.out (T (z, proj w₀)).2
    have hsrc1 : (z, proj w₀) ∈ (pChart w₀).source :=
      ⟨trivial, w₀, Metric.mem_ball_self r0_pos, rfl⟩
    have hsrc2 : T (z, proj w₀) ∈ (pChart c₂).source :=
      ⟨trivial, c₂, Metric.mem_ball_self r0_pos, Quotient.out_eq _⟩
    have hcd := hT.1.2 (pChart w₀) (pChart_mem w₀) (pChart c₂) (pChart_mem c₂)
    let S : Set P1 := (pChart w₀).target ∩
      (pChart w₀).symm ⁻¹' ((pChart w₀).source ∩ T ⁻¹' (pChart c₂).source)
    have hS_open : IsOpen S :=
      (pChart w₀).open_target.inter <|
        ((pChart w₀).open_source.inter ((pChart c₂).open_source.preimage hT.1.1)).preimage
          (show Continuous (pChart w₀).symm from continuous_id.prodMap proj_cont)
    have hmem : (z, w₀) ∈ S :=
      ⟨⟨trivial, Metric.mem_ball_self r0_pos⟩, hsrc1, hsrc2⟩
    have hda : DifferentiableAt ℂ (pChart c₂ ∘ T ∘ (pChart w₀).symm) (z, w₀) :=
      ((hcd (z, w₀) hmem).contDiffAt (hS_open.mem_nhds hmem)).differentiableAt
        (by simp)
    have hemb : DifferentiableAt ℂ (fun ζ : ℂ => (z, mk1 ζ)) ζ₀ :=
      (differentiableAt_const z).prodMk (differentiableAt_pi.mpr fun _ => differentiableAt_id)
    have hfst : DifferentiableAt ℂ (fun q : P1 => q.1 0)
        ((pChart c₂ ∘ T ∘ (pChart w₀).symm) (z, w₀)) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
        (ContinuousLinearMap.fst ℂ E1 E1)).differentiableAt
    exact hfst.comp ζ₀ (hda.comp ζ₀ hemb)
  have hg_bdd : Bornology.IsBounded (range g) := by
    let k : EC → ℂ := fun y => (T (z, y)).1 0
    have hk : Continuous k :=
      ((continuous_apply 0).comp (continuous_fst.comp hT.1.1)).comp
        (Continuous.prodMk_right z)
    have : CompactSpace EC := compact_EC
    exact (isCompact_univ.image hk).isBounded.subset (by rintro _ ⟨ζ, rfl⟩; exact ⟨_, trivial, rfl⟩)
  ext i; rw [Subsingleton.elim i 0]
  have hmw : mk1 (w 0) = w := funext fun j => by rw [Subsingleton.elim j 0]; rfl
  have hm0 : mk1 0 = (0 : E1) := rfl
  have hconst : g (w 0) = g 0 := hg_diff.apply_eq_apply_of_bounded hg_bdd (w 0) 0
  simpa only [g, hmw, hm0] using hconst

private lemma pullback_omega_mixed_zero {T : (E1 × EC) ≃ (E1 × EC)}
    {Tω : ChartTwoForm P1 (E1 × EC)}
    (hT : IsHolomorphicAut (prodAtlas 1 1 EC) T)
    (hpb : IsPullbackTwoForm (prodAtlas 1 1 EC) (prodAtlas 1 1 EC) T omegaForm Tω)
    (c : E1) {u : P1} (hu : u ∈ (pChart c).target) (p₁ q₂ : E1) :
    Tω (pChart c) u (p₁, 0) (0, q₂) = 0 := by
  let x : E1 × EC := (u.1, proj u.2)
  have hx1 : x ∈ (pChart c).source := ⟨trivial, u.2, hu.2, rfl⟩
  let c₂ : E1 := Quotient.out (T x).2
  have hx2 : T x ∈ (pChart c₂).source :=
    ⟨trivial, c₂, Metric.mem_ball_self r0_pos, Quotient.out_eq _⟩
  have hpu : pChart c x = u := Prod.ext rfl (ecToFun_proj c hu.2)
  have hval := hpb.2 (pChart c) (pChart_mem c) (pChart c₂) (pChart_mem c₂) x hx1 hx2
    (p₁, 0) (0, q₂)
  rw [hpu] at hval
  let F : P1 → P1 := pChart c₂ ∘ T ∘ (pChart c).symm
  have hF_diff : DifferentiableAt ℝ F u := by
    let S : Set P1 := (pChart c).target ∩
      (pChart c).symm ⁻¹' ((pChart c).source ∩ T ⁻¹' (pChart c₂).source)
    have hSo : IsOpen S :=
      (pChart c).open_target.inter <|
        ((pChart c).open_source.inter ((pChart c₂).open_source.preimage hT.1.1)).preimage
          (show Continuous (pChart c).symm from continuous_id.prodMap proj_cont)
    have hcd := hT.1.2 (pChart c) (pChart_mem c) (pChart c₂) (pChart_mem c₂) u ⟨hu, hx1, hx2⟩
    exact ((hcd.contDiffAt (hSo.mem_nhds ⟨hu, hx1, hx2⟩)).differentiableAt
      (by simp)).restrictScalars ℝ
  have hfst_zero : (fderiv ℝ F u (0, q₂)).1 = 0 := by
    have hline : HasDerivAt (fun t : ℝ => (F (u + t • ((0 : E1), q₂))).1)
        (fderiv ℝ F u (0, q₂)).1 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u + t • ((0 : E1), q₂)) ((0 : E1), q₂) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : E1), q₂)).const_add u
      have h2 : HasFDerivAt (Prod.fst ∘ F)
          ((ContinuousLinearMap.fst ℝ E1 E1).comp (fderiv ℝ F u)) (u + (0 : ℝ) • ((0 : E1), q₂)) := by
        simpa using (ContinuousLinearMap.fst ℝ E1 E1).hasFDerivAt.comp u hF_diff.hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have hconst : (fun t : ℝ => (F (u + t • ((0 : E1), q₂))).1) =
        fun _ => (T (u.1, proj 0)).1 := by
      funext t; change (T (u.1 + t • (0 : E1), proj (u.2 + t • q₂))).1 = _
      rw [smul_zero, add_zero]; exact aut_fst_indep_of_fiber hT u.1 (u.2 + t • q₂)
    rw [hconst] at hline
    exact hline.unique (hasDerivAt_const 0 _)
  rw [hval]; change omegaCLM (fderiv ℝ F u (p₁, 0)) (fderiv ℝ F u (0, q₂)) = 0
  simp [omegaCLM, wedge2_apply, dx1, dy1, hfst_zero]

theorem disproof_main : ¬ (type_of% @OMA.S_mo_334732.main) := by
  intro hmain
  obtain ⟨T, Tω, hT, hpb, hEq | hDdb⟩ :=
    @hmain 1 1 EC _ instChartedEC isCompactCalabiYau_EC
      omegaForm etaForm omegaForm_11 etaForm_11 fiber_agree omega_eta_cohomologous
  · let v₀ : P1 := (mk1 1, 0)
    let w₀ : P1 := (0, mk1 Complex.I)
    have h0 : (0 : P1) ∈ (pChart 0).target := ⟨trivial, Metric.mem_ball_self r0_pos⟩
    have he := DFunLike.congr_fun
      (DFunLike.congr_fun (hEq (pChart 0) (pChart_mem 0) 0 h0) v₀) w₀
    rw [pullback_omega_mixed_zero hT hpb 0 h0 (mk1 1) (mk1 Complex.I)] at he
    have hη : etaForm (pChart 0) 0 v₀ w₀ = 2 := by
      simp [etaForm, omegaCLM, gammaCLM, wedge2_apply, dx1, dy1, dx2, dy2, re0, im0,
        v₀, w₀, mk1]
    linarith
  · rcases hDdb with ⟨φ, hφ_sm, _, _, hφ_ed⟩
    let Ψ : P1 → ℝ := fun u => φ (u.1, proj u.2)
    have hΨ_loc : ∀ u : P1, φ ∘ (pChart u.2).symm = Ψ := fun _ => rfl
    have hΨ_smooth : ContDiff ℝ ∞ Ψ := contDiff_iff_contDiffAt.mpr fun u =>
      (hφ_sm (pChart u.2) (pChart_mem u.2) u
        ⟨trivial, Metric.mem_ball_self r0_pos⟩).contDiffAt
        ((pChart u.2).open_target.mem_nhds ⟨trivial, Metric.mem_ball_self r0_pos⟩)
    let J : P1 →L[ℝ] P1 := (Complex.I • ContinuousLinearMap.id ℂ P1).restrictScalars ℝ
    let v₀ : P1 := (mk1 1, 0)
    let w₀ : P1 := (0, mk1 Complex.I)
    let e₂ : P1 := (0, mk1 1)
    let iv₀ : P1 := (mk1 Complex.I, 0)
    let pt (x y : ℝ) : P1 := (0, mk1 ((x : ℂ) + (y : ℂ) * Complex.I))
    have hpt_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ => pt q.1 q.2) :=
      contDiff_const.prodMk <| contDiff_pi.mpr fun _ =>
        (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    let DΨ : P1 → P1 →L[ℝ] ℝ := fderiv ℝ Ψ
    have hDΨ_smooth : ContDiff ℝ ∞ DΨ :=
      hΨ_smooth.fderiv_right (by simp)
    let A (x y : ℝ) : ℝ := DΨ (pt x y) v₀
    let B (x y : ℝ) : ℝ := DΨ (pt x y) iv₀
    let Ax (x y : ℝ) : ℝ := fderiv ℝ DΨ (pt x y) e₂ v₀
    let By (x y : ℝ) : ℝ := fderiv ℝ DΨ (pt x y) w₀ iv₀
    have hAx_deriv : ∀ x y : ℝ, HasDerivAt (fun s => A s y) (Ax x y) x := fun x y => by
      have h1 : HasDerivAt (fun s : ℝ => pt s y) e₂ x := by
        refine (hasDerivAt_const x (0 : E1)).prodMk (hasDerivAt_pi.mpr fun _ => ?_)
        simpa [e₂, mk1] using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const
          ((y : ℂ) * Complex.I)
      have h2 : HasFDerivAt DΨ (fderiv ℝ DΨ (pt x y)) (pt x y) :=
        (hDΨ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h3 := h2.comp_hasDerivAt x h1
      exact ((ContinuousLinearMap.apply ℝ ℝ v₀).hasFDerivAt.comp_hasDerivAt x h3)
    have hBy_deriv : ∀ x y : ℝ, HasDerivAt (fun s => B x s) (By x y) y := fun x y => by
      have h1 : HasDerivAt (fun s : ℝ => pt x s) w₀ y := by
        refine (hasDerivAt_const y (0 : E1)).prodMk (hasDerivAt_pi.mpr fun _ => ?_)
        simpa [w₀, mk1] using
          ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
      have h2 : HasFDerivAt DΨ (fderiv ℝ DΨ (pt x y)) (pt x y) :=
        (hDΨ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h3 := h2.comp_hasDerivAt y h1
      exact ((ContinuousLinearMap.apply ℝ ℝ iv₀).hasFDerivAt.comp_hasDerivAt y h3)
    have hpde : ∀ x y : ℝ, Ax x y + By x y = -4 := fun x y => by
      let u := pt x y
      have hu : u ∈ (pChart u.2).target := ⟨trivial, Metric.mem_ball_self r0_pos⟩
      have hed := hφ_ed (pChart u.2) (pChart_mem u.2) u hu v₀ w₀
      have hlhs : ((2 : ℝ) • (Tω (pChart u.2) u - etaForm (pChart u.2) u)) v₀ w₀ = -4 := by
        simp only [smul_apply, sub_apply, smul_eq_mul]
        rw [pullback_omega_mixed_zero hT hpb u.2 hu (mk1 1) (mk1 Complex.I)]
        have hη : etaForm (pChart u.2) u v₀ w₀ = 2 := by
          simp [etaForm, omegaCLM, gammaCLM, wedge2_apply, dx1, dy1, dx2, dy2, re0, im0,
            v₀, w₀, mk1]
        rw [hη]; norm_num
      have hdc_eq : dcForm φ (pChart u.2) = fun u' => -(DΨ u').comp J := by
        funext u'; apply ContinuousLinearMap.ext; intro q; simp [dcForm, hΨ_loc u, DΨ, J]
      have hdiffD : HasFDerivAt DΨ (fderiv ℝ DΨ u) u :=
        (hDΨ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      let compJ : (P1 →L[ℝ] ℝ) →L[ℝ] (P1 →L[ℝ] ℝ) := -(J.precomp ℝ)
      have hdc_fd : fderiv ℝ (dcForm φ (pChart u.2)) u = compJ.comp (fderiv ℝ DΨ u) := by
        have hce : dcForm φ (pChart u.2) = compJ ∘ DΨ := by
          funext u'; apply ContinuousLinearMap.ext; intro q; rw [hdc_eq]; rfl
        rw [hce]; exact (compJ.hasFDerivAt.comp u hdiffD).fderiv
      have hJw : J w₀ = -e₂ := by
        apply Prod.ext <;> ext i <;> simp [J, w₀, e₂, mk1]
      have hJv : J v₀ = iv₀ := by
        apply Prod.ext <;> ext i <;> simp [J, v₀, iv₀, mk1]
      have hsymm : fderiv ℝ DΨ u v₀ e₂ = fderiv ℝ DΨ u e₂ v₀ :=
        second_derivative_symmetric
          (fun q => (hΨ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt (x := q))
          hdiffD v₀ e₂
      rw [hlhs, hdc_fd] at hed
      have hv_eval : compJ (fderiv ℝ DΨ u v₀) w₀ = fderiv ℝ DΨ u e₂ v₀ := by
        change -(fderiv ℝ DΨ u v₀ (J w₀)) = _
        rw [hJw, map_neg, neg_neg, hsymm]
      have hw_eval : compJ (fderiv ℝ DΨ u w₀) v₀ = -fderiv ℝ DΨ u w₀ iv₀ := by
        change -(fderiv ℝ DΨ u w₀ (J v₀)) = _
        rw [hJv]
      simp only [ContinuousLinearMap.comp_apply, hv_eval, hw_eval, sub_neg_eq_add] at hed
      exact hed.symm
    have hA_per : ∀ y : ℝ, A 1 y = A 0 y := fun y => by
      have heq : Ψ ∘ (fun q : P1 => q + e₂) = Ψ := by
        ext q; simp only [Function.comp_apply, Ψ, Prod.fst_add, Prod.snd_add, e₂, add_zero]
        congr 2; apply proj_eq_iff.mpr; exact ⟨1, 0, by simp [mk1]⟩
      have hpt1 : pt 1 y = pt 0 y + e₂ := by
        apply Prod.ext <;> ext i <;> simp [pt, e₂, mk1, add_comm]
      have hfd : fderiv ℝ (Ψ ∘ fun q : P1 => q + e₂) (pt 0 y) = DΨ (pt 1 y) := by
        have h1 : HasFDerivAt (fun q : P1 => q + e₂) (ContinuousLinearMap.id ℝ P1) (pt 0 y) :=
          (hasFDerivAt_id (pt 0 y)).add_const e₂
        have h2 : HasFDerivAt Ψ (DΨ (pt 1 y)) (pt 0 y + e₂) :=
          hpt1 ▸ (hΨ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
        simpa using (h2.comp (pt 0 y) h1).fderiv
      rw [heq] at hfd
      exact DFunLike.congr_fun hfd.symm v₀
    have hB_per : ∀ x : ℝ, B x 1 = B x 0 := fun x => by
      have heq : Ψ ∘ (fun q : P1 => q + w₀) = Ψ := by
        ext q; simp only [Function.comp_apply, Ψ, Prod.fst_add, Prod.snd_add, w₀, add_zero]
        congr 2; apply proj_eq_iff.mpr; exact ⟨0, 1, by simp [mk1]⟩
      have hpt1 : pt x 1 = pt x 0 + w₀ := by
        apply Prod.ext <;> ext i <;> simp [pt, w₀, mk1]
      have hfd : fderiv ℝ (Ψ ∘ fun q : P1 => q + w₀) (pt x 0) = DΨ (pt x 1) := by
        have h1 : HasFDerivAt (fun q : P1 => q + w₀) (ContinuousLinearMap.id ℝ P1) (pt x 0) :=
          (hasFDerivAt_id (pt x 0)).add_const w₀
        have h2 : HasFDerivAt Ψ (DΨ (pt x 1)) (pt x 0 + w₀) :=
          hpt1 ▸ (hΨ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
        simpa using (h2.comp (pt x 0) h1).fderiv
      rw [heq] at hfd
      exact DFunLike.congr_fun hfd.symm iv₀
    have hD2_cont : Continuous (fderiv ℝ DΨ) :=
      (hDΨ_smooth.fderiv_right (m := 0) (by simp)).continuous
    have hAx_cont : Continuous (fun q : ℝ × ℝ => Ax q.1 q.2) :=
      (ContinuousLinearMap.apply ℝ ℝ v₀).continuous.comp <|
        ((ContinuousLinearMap.apply ℝ (P1 →L[ℝ] ℝ) e₂).continuous.comp
          (hD2_cont.comp hpt_smooth.continuous))
    have hBy_cont : Continuous (fun q : ℝ × ℝ => By q.1 q.2) :=
      (ContinuousLinearMap.apply ℝ ℝ iv₀).continuous.comp <|
        ((ContinuousLinearMap.apply ℝ (P1 →L[ℝ] ℝ) w₀).continuous.comp
          (hD2_cont.comp hpt_smooth.continuous))
    have hintA : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, Ax x y) = 0 := fun y => by
      have hc : Continuous (fun x => Ax x y) := hAx_cont.comp (Continuous.prodMk_left y)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hAx_deriv x y)
        (hc.intervalIntegrable 0 1), hA_per y, sub_self]
    have hintB : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, By x y) = 0 := fun x => by
      have hc : Continuous (fun y => By x y) := hBy_cont.comp (Continuous.prodMk_right x)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hBy_deriv x y)
        (hc.intervalIntegrable 0 1), hB_per x, sub_self]
    have htot : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (Ax x y + By x y)) = -4 := by
      simp [hpde]
    have hsplit : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, (Ax x y + By x y)) =
        ∫ x in (0 : ℝ)..1, By x y := fun y => by
      have h1 : IntervalIntegrable (fun x => Ax x y) MeasureTheory.volume 0 1 :=
        (hAx_cont.comp (Continuous.prodMk_left y)).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun x => By x y) MeasureTheory.volume 0 1 :=
        (hBy_cont.comp (Continuous.prodMk_left y)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add h1 h2, hintA y, zero_add]
    simp_rw [hsplit] at htot
    have hswap : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, By x y) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, By x y := by
      have hbox : MeasureTheory.IntegrableOn (fun q : ℝ × ℝ => By q.2 q.1)
          (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) :=
        (hBy_cont.comp continuous_swap).continuousOn.integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc) |>.mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      have hbox' : MeasureTheory.Integrable (fun q : ℝ × ℝ => By q.2 q.1)
          ((MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)).prod
            (MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1))) := by
        rw [MeasureTheory.IntegrableOn, Set.uIoc_of_le (zero_le_one' ℝ),
          (show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
            MeasureTheory.volume.prod MeasureTheory.volume from rfl),
          ← MeasureTheory.Measure.prod_restrict] at hbox
        exact hbox
      exact MeasureTheory.integral_integral_swap hbox'
    rw [hswap] at htot
    simp_rw [hintB] at htot
    norm_num at htot

end MO334732Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334732.main) :=
  MO334732Disproof.disproof_main
