import OMAStatements.S_mo_397661

/-!
# Proof of MathOverflow 397661

We explicitly construct flat Kähler surfaces homeomorphic to both `P² ×̃ ℝ²` and `K² ×̃ ℝ²`:
- `M_P = (ℂ² \ (ℝ × {0})) / {±1}`, equipped with the standard flat Hermitian metric on `ℂ²` and
  an explicit `ℤ₂`-equivariant homeomorphism `ℂ² \ (ℝ × {0}) ≃ₜ S² × ℝ²` descending to
  `M_P ≃ₜ P² ×̃ ℝ²`.
- `M_K = ℂ² / Γ`, where `Γ = π₁(K²)` acts freely and properly discontinuously by the unitary
  holomorphic affine isometries `(m, n) • (z₁, z₂) = (z₁ + m, (-1)^m z₂ + n)`, giving a complete
  flat Kähler surface homeomorphic to `K² ×̃ ℝ²`.
-/

namespace OMA.P_mo_397661

open OMA.S_mo_397661 Topology Filter

/-- Standard flat Hermitian inner product on `ℂ × ℂ`. -/
private def stdHerm (u v : ℂ × ℂ) : ℂ :=
  u.1 * star v.1 + u.2 * star v.2

private lemma stdHerm_add_left (u₁ u₂ v : ℂ × ℂ) :
    stdHerm (u₁ + u₂) v = stdHerm u₁ v + stdHerm u₂ v := by
  simp only [stdHerm, Prod.fst_add, Prod.snd_add]
  ring

private lemma stdHerm_smul_left (c : ℂ) (u v : ℂ × ℂ) :
    stdHerm (c • u) v = c * stdHerm u v := by
  simp only [stdHerm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma stdHerm_conj_symm (u v : ℂ × ℂ) :
    stdHerm v u = star (stdHerm u v) := by
  simp only [stdHerm, star_add, star_mul', star_star, mul_comm]

private lemma stdHerm_pos_def (u : ℂ × ℂ) (hu : u ≠ 0) :
    0 < (stdHerm u u).re := by
  have h1 : (stdHerm u u).re =
      u.1.re * u.1.re + u.1.im * u.1.im + (u.2.re * u.2.re + u.2.im * u.2.im) := by
    simp only [stdHerm, Complex.add_re, Complex.mul_re, RCLike.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [h1]
  have hne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Prod.ext h.1 h.2)
  rcases hne with hne1 | hne2
  · have hre_or_im : u.1.re ≠ 0 ∨ u.1.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hne1 (Complex.ext h.1 h.2)
    rcases hre_or_im with hr | hi
    · have : 0 < u.1.re * u.1.re := mul_self_pos.mpr hr
      nlinarith [mul_self_nonneg u.1.im, mul_self_nonneg u.2.re, mul_self_nonneg u.2.im]
    · have : 0 < u.1.im * u.1.im := mul_self_pos.mpr hi
      nlinarith [mul_self_nonneg u.1.re, mul_self_nonneg u.2.re, mul_self_nonneg u.2.im]
  · have hre_or_im : u.2.re ≠ 0 ∨ u.2.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hne2 (Complex.ext h.1 h.2)
    rcases hre_or_im with hr | hi
    · have : 0 < u.2.re * u.2.re := mul_self_pos.mpr hr
      nlinarith [mul_self_nonneg u.1.re, mul_self_nonneg u.1.im, mul_self_nonneg u.2.im]
    · have : 0 < u.2.im * u.2.im := mul_self_pos.mpr hi
      nlinarith [mul_self_nonneg u.1.re, mul_self_nonneg u.1.im, mul_self_nonneg u.2.re]

/-- Data for a flat Kähler quotient of an open subset `U ⊆ ℂ × ℂ` by a properly discontinuous
action of a group `G` via unitary complex affine transformations. -/
private structure FlatQuotData where
  U : Set (ℂ × ℂ)
  hU_open : IsOpen U
  G : Type
  act : G → (ℂ × ℂ) → (ℂ × ℂ)
  eG : G
  act_id : ∀ z, act eG z = z
  act_comp : ∀ g₁ g₂ : G, ∃ g₃ : G, ∀ z, act g₁ (act g₂ z) = act g₃ z
  act_inv : ∀ g : G, ∃ g' : G, (∀ z, act g' (act g z) = z) ∧ (∀ z, act g (act g' z) = z)
  act_mem : ∀ g : G, ∀ z ∈ U, act g z ∈ U
  act_isometry : ∀ g : G, ∀ x y, dist (act g x) (act g y) = dist x y
  act_lin : G → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)
  act_trans : G → ℂ × ℂ
  act_eq_affine : ∀ g z, act g z = act_lin g z + act_trans g
  act_unitary : ∀ g u v, stdHerm (act_lin g u) (act_lin g v) = stdHerm u v
  rad : U → ℝ
  rad_pos : ∀ z : U, 0 < rad z
  rad_sub : ∀ z : U, Metric.ball z.1 (rad z) ⊆ U
  rad_disj : ∀ z : U, ∀ w₁ ∈ Metric.ball z.1 (rad z), ∀ w₂ ∈ Metric.ball z.1 (rad z),
    ∀ g : G, act g w₁ = w₂ → w₁ = w₂
  orbit_sep : ∀ z₁ z₂ : U, (∀ g : G, act g z₁.1 ≠ z₂.1) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, δ ≤ dist z₁.1 (act g z₂.1)

namespace FlatQuotData

private def setoid (D : FlatQuotData) : Setoid D.U where
  r x y := ∃ g : D.G, D.act g x.1 = y.1
  iseqv :=
    { refl := fun x => ⟨D.eG, D.act_id x.1⟩
      symm := fun ⟨g, hg⟩ => by
        obtain ⟨g', hg', _⟩ := D.act_inv g
        exact ⟨g', by rw [← hg, hg']⟩
      trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => by
        obtain ⟨g₃, hg₃⟩ := D.act_comp g₂ g₁
        exact ⟨g₃, by rw [← hg₃, hg₁, hg₂]⟩ }

private abbrev Carrier (D : FlatQuotData) : Type := Quotient D.setoid

private def proj (D : FlatQuotData) : D.U → D.Carrier := Quotient.mk D.setoid

private lemma continuous_act (D : FlatQuotData) (g : D.G) : Continuous (D.act g) := by
  have h : D.act g = fun z => D.act_lin g z + D.act_trans g := funext (D.act_eq_affine g)
  rw [h]
  exact (D.act_lin g).continuous.add continuous_const

private lemma contDiff_act (D : FlatQuotData) (g : D.G) :
    ContDiff ℂ (⊤ : WithTop ℕ∞) (D.act g) := by
  have h : D.act g = fun z => D.act_lin g z + D.act_trans g := funext (D.act_eq_affine g)
  rw [h]
  exact (D.act_lin g).contDiff.add contDiff_const

private lemma fderiv_act (D : FlatQuotData) (g : D.G) (z : ℂ × ℂ) :
    fderiv ℂ (D.act g) z = D.act_lin g := by
  have h : D.act g = fun w => D.act_lin g w + D.act_trans g := funext (D.act_eq_affine g)
  rw [h]
  exact ((D.act_lin g).hasFDerivAt.add_const (D.act_trans g)).fderiv

private def actSub (D : FlatQuotData) (g : D.G) (x : D.U) : D.U :=
  ⟨D.act g x.1, D.act_mem g x.1 x.2⟩

private lemma continuous_actSub (D : FlatQuotData) (g : D.G) : Continuous (D.actSub g) :=
  ((D.continuous_act g).comp continuous_subtype_val).subtype_mk _

private lemma isOpenMap_proj (D : FlatQuotData) : IsOpenMap D.proj := by
  intro V hV
  rw [isOpen_coinduced]
  change IsOpen (D.proj ⁻¹' (D.proj '' V))
  have hpre : D.proj ⁻¹' (D.proj '' V) = ⋃ g : D.G, (D.actSub g) ⁻¹' V := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hrel : D.setoid.r y x := Quotient.exact hxy
      obtain ⟨g, hg⟩ := hrel
      obtain ⟨g', hg', _⟩ := D.act_inv g
      refine ⟨g', ?_⟩
      have heq : D.actSub g' x = y := Subtype.ext (by simp [actSub, ← hg, hg'])
      rw [heq]
      exact hy
    · rintro ⟨g, hg⟩
      refine ⟨D.actSub g x, hg, Quotient.sound ?_⟩
      obtain ⟨g', hg', _⟩ := D.act_inv g
      exact ⟨g', by simp [actSub, hg']⟩
  rw [hpre]
  exact isOpen_iUnion fun g => hV.preimage (D.continuous_actSub g)

private lemma secondCountable (D : FlatQuotData) : SecondCountableTopology D.Carrier :=
  TopologicalSpace.Quotient.secondCountableTopology D.isOpenMap_proj

private lemma t2Space (D : FlatQuotData) : T2Space D.Carrier := by
  refine ⟨fun p₁ p₂ hne => ?_⟩
  induction p₁ using Quotient.ind with
  | _ x₁ =>
    induction p₂ using Quotient.ind with
    | _ x₂ =>
      have hnot : ∀ g : D.G, D.act g x₁.1 ≠ x₂.1 := by
        intro g hg
        exact hne (Quotient.sound ⟨g, hg⟩)
      obtain ⟨δ, hδ, hsep⟩ := D.orbit_sep x₁ x₂ hnot
      let V₁ : Set D.U := Subtype.val ⁻¹' Metric.ball x₁.1 (δ / 3)
      let V₂ : Set D.U := Subtype.val ⁻¹' Metric.ball x₂.1 (δ / 3)
      refine ⟨D.proj '' V₁, D.proj '' V₂,
        D.isOpenMap_proj V₁ (Metric.isOpen_ball.preimage continuous_subtype_val),
        D.isOpenMap_proj V₂ (Metric.isOpen_ball.preimage continuous_subtype_val),
        ⟨x₁, Metric.mem_ball_self (by positivity), rfl⟩,
        ⟨x₂, Metric.mem_ball_self (by positivity), rfl⟩, ?_⟩
      rw [Set.disjoint_iff]
      rintro q ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hq⟩⟩
      have hrel : D.setoid.r y₂ y₁ := Quotient.exact hq
      obtain ⟨g, hg⟩ := hrel
      have hd1 : dist x₁.1 y₁.1 < δ / 3 := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hy₁
      have hd2 : dist y₂.1 x₂.1 < δ / 3 := Metric.mem_ball.mp hy₂
      have htri : dist x₁.1 (D.act g x₂.1) ≤ dist x₁.1 y₁.1 + dist y₁.1 (D.act g x₂.1) :=
        dist_triangle _ _ _
      have hd_mid : dist y₁.1 (D.act g x₂.1) = dist y₂.1 x₂.1 := by
        rw [← hg, D.act_isometry g y₂.1 x₂.1]
      have hle := hsep g
      linarith

private noncomputable def chart (D : FlatQuotData) (z₀ : D.U) :
    OpenPartialHomeomorph D.Carrier (ℂ × ℂ) := by
  classical
  let B : Set (ℂ × ℂ) := Metric.ball z₀.1 (D.rad z₀)
  let V : Set D.U := Subtype.val ⁻¹' B
  let S : Set D.Carrier := D.proj '' V
  let invF : (ℂ × ℂ) → D.Carrier := fun w => if hw : w ∈ D.U then D.proj ⟨w, hw⟩ else D.proj z₀
  let toF : D.Carrier → (ℂ × ℂ) := fun p => if hp : p ∈ S then (Classical.choose hp).1 else z₀.1
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hV_open : IsOpen V := hB_open.preimage continuous_subtype_val
  have hS_open : IsOpen S := D.isOpenMap_proj V hV_open
  have htoF_mem : ∀ p (hp : p ∈ S), toF p ∈ B := by
    intro p hp
    simp only [toF, dif_pos hp]
    exact (Classical.choose_spec hp).1
  have htoF_proj : ∀ p (hp : p ∈ S), invF (toF p) = p := by
    intro p hp
    simp only [toF, dif_pos hp]
    have hspec := Classical.choose_spec hp
    have hw : (Classical.choose hp).1 ∈ D.U := (Classical.choose hp).2
    simp only [invF, dif_pos hw]
    exact hspec.2
  have hinvF_mem : ∀ w ∈ B, invF w ∈ S := by
    intro w hw
    have hwU : w ∈ D.U := D.rad_sub z₀ hw
    simp only [invF, dif_pos hwU]
    exact ⟨⟨w, hwU⟩, hw, rfl⟩
  have hright : ∀ w ∈ B, toF (invF w) = w := by
    intro w hw
    have hp : invF w ∈ S := hinvF_mem w hw
    have hwU : w ∈ D.U := D.rad_sub z₀ hw
    set u : ℂ × ℂ := toF (invF w)
    have hmem : u ∈ B := htoF_mem (invF w) hp
    have heq : invF u = invF w := htoF_proj (invF w) hp
    have htoU : u ∈ D.U := D.rad_sub z₀ hmem
    have heq' : D.proj ⟨u, htoU⟩ = D.proj ⟨w, hwU⟩ := by
      simpa only [invF, dif_pos htoU, dif_pos hwU] using heq
    obtain ⟨g, hg⟩ := Quotient.exact heq'
    exact D.rad_disj z₀ u hmem w hw g hg
  have hcont_inv : ContinuousOn invF B := by
    rw [continuousOn_open_iff hB_open]
    intro W hW
    have heq : B ∩ invF ⁻¹' W = Subtype.val '' (V ∩ D.proj ⁻¹' W) := by
      ext w
      constructor
      · rintro ⟨hwB, hwW⟩
        have hwU : w ∈ D.U := D.rad_sub z₀ hwB
        simp only [Set.mem_preimage, invF, dif_pos hwU] at hwW
        exact ⟨⟨w, hwU⟩, ⟨hwB, hwW⟩, rfl⟩
      · rintro ⟨⟨w, hwU⟩, ⟨hwB, hwW⟩, rfl⟩
        exact ⟨hwB, by simp only [Set.mem_preimage, invF, dif_pos hwU]; exact hwW⟩
    rw [heq]
    exact D.hU_open.isOpenEmbedding_subtypeVal.isOpenMap _
      (hV_open.inter (hW.preimage continuous_quotient_mk'))
  have hcont_to : ContinuousOn toF S := by
    rw [continuousOn_open_iff hS_open]
    intro W hW
    have heq : S ∩ toF ⁻¹' W = D.proj '' (Subtype.val ⁻¹' (B ∩ W)) := by
      ext p
      constructor
      · rintro ⟨hpS, hpW⟩
        have hspec := Classical.choose_spec hpS
        have hto : toF p = (Classical.choose hpS).1 := dif_pos hpS
        rw [Set.mem_preimage, hto] at hpW
        exact ⟨Classical.choose hpS, ⟨hspec.1, hpW⟩, hspec.2⟩
      · rintro ⟨u, ⟨huB, huW⟩, rfl⟩
        have hpS : D.proj u ∈ S := ⟨u, huB, rfl⟩
        refine ⟨hpS, ?_⟩
        have hinv : invF u.1 = D.proj u := dif_pos u.2
        rw [Set.mem_preimage, ← hinv, hright u.1 huB]
        exact huW
    rw [heq]
    exact D.isOpenMap_proj _ ((hB_open.inter hW).preimage continuous_subtype_val)
  exact
    { toFun := toF
      invFun := invF
      source := S
      target := B
      map_source' := htoF_mem
      map_target' := hinvF_mem
      left_inv' := htoF_proj
      right_inv' := hright
      open_source := hS_open
      open_target := hB_open
      continuousOn_toFun := hcont_to
      continuousOn_invFun := hcont_inv }

private lemma chart_invFun_eq (D : FlatQuotData) (z₀ : D.U) {w : ℂ × ℂ} (hw : w ∈ D.U) :
    (D.chart z₀).symm w = D.proj ⟨w, hw⟩ := by
  classical
  change (if hw' : w ∈ D.U then D.proj ⟨w, hw'⟩ else D.proj z₀) = D.proj ⟨w, hw⟩
  exact dif_pos hw

private lemma chart_self_mem (D : FlatQuotData) (z₀ : D.U) :
    D.proj z₀ ∈ (D.chart z₀).source :=
  ⟨z₀, Metric.mem_ball_self (D.rad_pos z₀), rfl⟩

private lemma chart_transition_locally_act (D : FlatQuotData) (z₁ z₂ : D.U)
    {w : ℂ × ℂ} (hw : w ∈ ((D.chart z₁).symm.trans (D.chart z₂)).source) :
    ∃ g : D.G, (D.chart z₂ ∘ (D.chart z₁).symm) =ᶠ[𝓝 w] D.act g := by
  have hw1 : w ∈ (D.chart z₁).target := hw.1
  have hp2 : (D.chart z₁).symm w ∈ (D.chart z₂).source := hw.2
  have hwU : w ∈ D.U := D.rad_sub z₁ hw1
  set w' : ℂ × ℂ := D.chart z₂ ((D.chart z₁).symm w)
  have hw'2 : w' ∈ (D.chart z₂).target := (D.chart z₂).map_source hp2
  have hw'U : w' ∈ D.U := D.rad_sub z₂ hw'2
  have hproj : D.proj ⟨w', hw'U⟩ = D.proj ⟨w, hwU⟩ := by
    rw [← D.chart_invFun_eq z₂ hw'U, ← D.chart_invFun_eq z₁ hwU]
    exact (D.chart z₂).left_inv hp2
  obtain ⟨g, hg⟩ := Quotient.exact hproj.symm
  refine ⟨g, ?_⟩
  let O : Set (ℂ × ℂ) :=
    ((D.chart z₁).symm.trans (D.chart z₂)).source ∩ (D.act g) ⁻¹' (D.chart z₂).target
  have hO_open : IsOpen O :=
    ((D.chart z₁).symm.trans (D.chart z₂)).open_source.inter
      ((D.chart z₂).open_target.preimage (D.continuous_act g))
  have hwO : w ∈ O := ⟨hw, by rw [Set.mem_preimage, hg]; exact hw'2⟩
  filter_upwards [hO_open.mem_nhds hwO] with x hx
  have hx1 : x ∈ (D.chart z₁).target := hx.1.1
  have hxU : x ∈ D.U := D.rad_sub z₁ hx1
  have hgx2 : D.act g x ∈ (D.chart z₂).target := hx.2
  have hgxU : D.act g x ∈ D.U := D.rad_sub z₂ hgx2
  change D.chart z₂ ((D.chart z₁).symm x) = D.act g x
  rw [D.chart_invFun_eq z₁ hxU]
  have heq : D.proj ⟨x, hxU⟩ = (D.chart z₂).symm (D.act g x) := by
    rw [D.chart_invFun_eq z₂ hgxU]
    exact Quotient.sound ⟨g, rfl⟩
  rw [heq, (D.chart z₂).right_inv hgx2]

private noncomputable instance instChartedSpace (D : FlatQuotData) :
    ChartedSpace (ℂ × ℂ) D.Carrier where
  atlas := Set.range D.chart
  chartAt p := D.chart (Quotient.out p)
  mem_chart_source p := by
    have h := D.chart_self_mem (Quotient.out p)
    rwa [show D.proj (Quotient.out p) = p from Quotient.out_eq p] at h
  chart_mem_atlas p := ⟨Quotient.out p, rfl⟩

private lemma isManifold (D : FlatQuotData) :
    IsManifold (modelWithCornersSelf ℂ (ℂ × ℂ)) (⊤ : WithTop ℕ∞) D.Carrier := by
  refine isManifold_of_contDiffOn (modelWithCornersSelf ℂ (ℂ × ℂ)) (⊤ : WithTop ℕ∞) D.Carrier ?_
  rintro e₁ e₂ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
  intro w hw
  have hw' : w ∈ ((D.chart z₁).symm.trans (D.chart z₂)).source := by
    simpa [modelWithCornersSelf_coe_symm] using hw
  obtain ⟨g, hfg⟩ := D.chart_transition_locally_act z₁ z₂ hw'
  have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (D.chart z₂ ∘ (D.chart z₁).symm) w :=
    (D.contDiff_act g).contDiffAt.congr_of_eventuallyEq hfg
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_def] using
    hcd.contDiffWithinAt

private noncomputable def toKahlerSurface (D : FlatQuotData)
    (hConn : ConnectedSpace D.Carrier) : KahlerSurface := by
  refine
    { carrier := D.Carrier
      top := inferInstance
      t2 := D.t2Space
      sc := D.secondCountable
      conn := hConn
      charted := D.instChartedSpace
      holomorphic := D.isManifold
      hermitian := fun _ _ u v => stdHerm u v
      hermitian_smooth := fun _ _ _ _ => contDiffOn_const
      hermitian_add_left := fun _ _ _ _ => stdHerm_add_left
      hermitian_smul_left := fun _ _ _ _ => stdHerm_smul_left
      hermitian_conj_symm := fun _ _ _ _ => stdHerm_conj_symm
      hermitian_pos_def := fun _ _ _ _ => stdHerm_pos_def
      hermitian_compat := ?_
      kahler_closed := ?_ }
  · rintro e₁ ⟨z₁, rfl⟩ e₂ ⟨z₂, rfl⟩ p ⟨hp1, hp2⟩ u v
    have hw : D.chart z₁ p ∈ ((D.chart z₁).symm.trans (D.chart z₂)).source := by
      refine ⟨(D.chart z₁).map_source hp1, ?_⟩
      change (D.chart z₁).symm (D.chart z₁ p) ∈ (D.chart z₂).source
      rwa [(D.chart z₁).left_inv hp1]
    obtain ⟨g, hfg⟩ := D.chart_transition_locally_act z₁ z₂ hw
    rw [hfg.fderiv_eq, D.fderiv_act g]
    exact D.act_unitary g u v
  · intro e _ z _ u v w
    simp

end FlatQuotData

-- =========================================================================
-- Generic involution-quotient helper lemmas
-- =========================================================================

private lemma quot_involution_eq_iff {X : Type*} {σ : X → X} (hσ : ∀ x, σ (σ x) = x)
    (x y : X) :
    Quot.mk (fun a b => b = σ a) x = Quot.mk (fun a b => b = σ a) y ↔ x = y ∨ y = σ x := by
  constructor
  · intro h
    let P : Quot (fun a b => b = σ a) → (X → Prop) :=
      Quot.lift (fun a c => a = c ∨ c = σ a) fun a b hab => by
        subst hab
        funext c
        apply propext
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr (hσ a).symm
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (hσ a).symm
    have hP : P (Quot.mk _ x) y = P (Quot.mk _ y) y := congrArg (fun q => P q y) h
    have hy : P (Quot.mk _ y) y := Or.inl rfl
    rwa [← hP] at hy
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound rfl

/-- Two quotient maps from the same space with the exact same fibers induce a homeomorphism. -/
private noncomputable def homeomorphOfSameFibers {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X → Z} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hfib : ∀ x₁ x₂, f x₁ = f x₂ ↔ g x₁ = g x₂) : Y ≃ₜ Z := by
  classical
  let toF : Y → Z := fun y => g (Classical.choose (hf.surjective y))
  let invF : Z → Y := fun z => f (Classical.choose (hg.surjective z))
  have hto : ∀ x, toF (f x) = g x := fun x =>
    (hfib _ _).mp (Classical.choose_spec (hf.surjective (f x)))
  have hinv : ∀ x, invF (g x) = f x := fun x =>
    (hfib _ _).mpr (Classical.choose_spec (hg.surjective (g x)))
  have hcont_to : Continuous toF :=
    hf.continuous_iff.mpr (by simpa [Function.comp_def, hto] using hg.continuous)
  have hcont_inv : Continuous invF :=
    hg.continuous_iff.mpr (by simpa [Function.comp_def, hinv] using hf.continuous)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun y => by
        obtain ⟨x, rfl⟩ := hf.surjective y
        rw [hto, hinv]
      right_inv := fun z => by
        obtain ⟨x, rfl⟩ := hg.surjective z
        rw [hinv, hto]
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

-- =========================================================================
-- Part 1: Flat Kähler surface homeomorphic to P² ×̃ ℝ²
-- =========================================================================

/-- The open subset `U_P = ℂ² \ (ℝ × {0})`. -/
private def UP : Set (ℂ × ℂ) := {z | z.1.im ≠ 0 ∨ z.2 ≠ 0}

private lemma isOpen_UP : IsOpen UP := by
  have h1 : IsOpen {z : ℂ × ℂ | z.1.im ≠ 0} :=
    isOpen_ne.preimage (Complex.continuous_im.comp continuous_fst)
  have h2 : IsOpen {z : ℂ × ℂ | z.2 ≠ 0} :=
    isOpen_ne.preimage continuous_snd
  exact h1.union h2

/-- The `ℝ³` vector `(Im z₁, Re z₂, Im z₂)` associated to `z = (z₁, z₂) ∈ ℂ²`. -/
private def wVec (z : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z.1.im, z.2.re, z.2.im]

private lemma wVec_neg (z : ℂ × ℂ) : wVec (-z) = -wVec z := by
  ext i
  fin_cases i <;> simp [wVec]

private lemma wVec_ne_zero {z : ℂ × ℂ} (hz : z ∈ UP) : wVec z ≠ 0 := by
  intro h
  have h0 : z.1.im = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa [wVec] using this
  have h1 : z.2.re = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa [wVec] using this
  have h2 : z.2.im = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simpa [wVec] using this
  rcases hz with him | hz2
  · exact him h0
  · exact hz2 (Complex.ext h1 h2)

private lemma continuous_wVec : Continuous wVec := by
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Complex.continuous_im.comp continuous_fst
  · exact Complex.continuous_re.comp continuous_snd
  · exact Complex.continuous_im.comp continuous_snd

private noncomputable def p2Data : FlatQuotData where
  U := UP
  hU_open := isOpen_UP
  G := Bool
  act := fun b z => if b then -z else z
  eG := false
  act_id := fun _ => rfl
  act_comp := fun b₁ b₂ => ⟨xor b₁ b₂, fun z => by cases b₁ <;> cases b₂ <;> simp⟩
  act_inv := fun b => ⟨b, ⟨fun z => by cases b <;> simp, fun z => by cases b <;> simp⟩⟩
  act_mem := fun b z hz => by
    cases b
    · exact hz
    · rcases hz with him | hz2
      · exact Or.inl (by simp [him])
      · exact Or.inr (by simp [hz2])
  act_isometry := fun b x y => by
    cases b
    · rfl
    · exact dist_neg_neg x y
  act_lin := fun b => if b then -ContinuousLinearMap.id ℂ (ℂ × ℂ) else ContinuousLinearMap.id ℂ _
  act_trans := fun _ => 0
  act_eq_affine := fun b z => by cases b <;> simp
  act_unitary := fun b u v => by
    cases b
    · rfl
    · simp only [↓reduceIte, neg_apply, ContinuousLinearMap.id_apply, stdHerm,
        Prod.fst_neg, Prod.snd_neg, star_neg, neg_mul, mul_neg, neg_neg]
  rad := fun z => max |z.1.1.im| ‖z.1.2‖ / 2
  rad_pos := fun z => by
    have hpos : 0 < max |z.1.1.im| ‖z.1.2‖ := by
      rcases z.2 with him | hz2
      · exact lt_of_lt_of_le (abs_pos.mpr him) (le_max_left _ _)
      · exact lt_of_lt_of_le (norm_pos_iff.mpr hz2) (le_max_right _ _)
    linarith
  rad_sub := fun z w hw => by
    have hdist : max (dist w.1 z.1.1) (dist w.2 z.1.2) < max |z.1.1.im| ‖z.1.2‖ / 2 := by
      simpa [Metric.mem_ball, Prod.dist_eq] using hw
    have hd1 : dist w.1 z.1.1 < max |z.1.1.im| ‖z.1.2‖ / 2 := lt_of_le_of_lt (le_max_left _ _) hdist
    have hd2 : dist w.2 z.1.2 < max |z.1.1.im| ‖z.1.2‖ / 2 :=
      lt_of_le_of_lt (le_max_right _ _) hdist
    by_cases hle : ‖z.1.2‖ ≤ |z.1.1.im|
    · left
      rw [max_eq_left hle] at hd1
      have hpos : 0 < |z.1.1.im| := by
        rcases z.2 with him | hz2
        · exact abs_pos.mpr him
        · exact lt_of_lt_of_le (norm_pos_iff.mpr hz2) hle
      have him_diff : |w.1.im - z.1.1.im| ≤ ‖w.1 - z.1.1‖ := Complex.abs_im_le_norm (w.1 - z.1.1)
      have hlt : |w.1.im - z.1.1.im| < |z.1.1.im| / 2 := by
        calc |w.1.im - z.1.1.im| ≤ ‖w.1 - z.1.1‖ := him_diff
          _ = dist w.1 z.1.1 := (dist_eq_norm _ _).symm
          _ < |z.1.1.im| / 2 := hd1
      intro hw0
      rw [hw0, zero_sub, abs_neg] at hlt
      linarith
    · right
      push Not at hle
      rw [max_eq_right (le_of_lt hle)] at hd2
      have hpos : 0 < ‖z.1.2‖ := lt_of_le_of_lt (abs_nonneg _) hle
      intro hw0
      rw [hw0, dist_zero_left] at hd2
      linarith
  rad_disj := fun z w₁ hw₁ w₂ hw₂ b hb => by
    cases b
    · exact hb
    · exfalso
      simp only [↓reduceIte] at hb
      have hpos : 0 < max |z.1.1.im| ‖z.1.2‖ := by
        rcases z.2 with him | hz2
        · exact lt_of_lt_of_le (abs_pos.mpr him) (le_max_left _ _)
        · exact lt_of_lt_of_le (norm_pos_iff.mpr hz2) (le_max_right _ _)
      have h1 : dist w₁ z.1 < max |z.1.1.im| ‖z.1.2‖ / 2 := by simpa [Metric.mem_ball] using hw₁
      have h2 : dist w₂ z.1 < max |z.1.1.im| ‖z.1.2‖ / 2 := by simpa [Metric.mem_ball] using hw₂
      have hle_norm : max |z.1.1.im| ‖z.1.2‖ ≤ ‖z.1‖ := by
        rw [Prod.norm_def]
        exact max_le_max (Complex.abs_im_le_norm z.1.1) le_rfl
      have hsum : ‖z.1 + z.1‖ = ‖(z.1 - w₁) + (z.1 - w₂)‖ := by
        congr 1
        rw [← hb]
        abel
      have h2z : 2 * ‖z.1‖ = ‖z.1 + z.1‖ := by
        rw [← two_smul ℝ z.1, norm_smul, Real.norm_ofNat]
      have htri : ‖(z.1 - w₁) + (z.1 - w₂)‖ ≤ ‖z.1 - w₁‖ + ‖z.1 - w₂‖ := norm_add_le _ _
      rw [← dist_eq_norm, dist_comm, ← dist_eq_norm, dist_comm z.1 w₂] at htri
      linarith
  orbit_sep := fun z₁ z₂ hnot => by
    have h1 : z₁.1 ≠ z₂.1 := fun h => hnot false h
    have h2 : z₁.1 ≠ -z₂.1 := fun h => hnot true (by simp [h])
    refine ⟨min (dist z₁.1 z₂.1) (dist z₁.1 (-z₂.1)),
      lt_min (dist_pos.mpr h1) (dist_pos.mpr h2), fun b => ?_⟩
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Helper building a complex number from real and imaginary parts continuously. -/
private def mkComplex (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

private lemma continuous_mkComplex {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => mkComplex (f x) (g x)) :=
  (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

private lemma mkComplex_re (a b : ℝ) : (mkComplex a b).re = a := by simp [mkComplex]

private lemma mkComplex_im (a b : ℝ) : (mkComplex a b).im = b := by simp [mkComplex]

/-- Explicit `ℤ₂`-equivariant homeomorphism `U_P ≃ₜ S² × ℝ²`. -/
private noncomputable def homeoUP : UP ≃ₜ Sphere2 × (ℝ × ℝ) where
  toFun z :=
    (⟨‖wVec z.1‖⁻¹ • wVec z.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (wVec_ne_zero z.2))),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (wVec_ne_zero z.2))]⟩,
      (Real.log ‖wVec z.1‖, z.1.1.re / ‖wVec z.1‖))
  invFun p :=
    ⟨(mkComplex (p.2.2 * Real.exp p.2.1) (Real.exp p.2.1 * p.1.1 0),
      mkComplex (Real.exp p.2.1 * p.1.1 1) (Real.exp p.2.1 * p.1.1 2)), by
      have hs : ‖p.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
      have hne : p.1.1 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hs
        norm_num at hs
      have hex : p.1.1 0 ≠ 0 ∨ p.1.1 1 ≠ 0 ∨ p.1.1 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        ext i
        fin_cases i
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      have hexp : Real.exp p.2.1 ≠ 0 := Real.exp_ne_zero _
      rcases hex with h0 | h1 | h2
      · left
        rw [mkComplex_im]
        exact mul_ne_zero hexp h0
      · right
        intro hc
        have hre := congrArg Complex.re hc
        rw [mkComplex_re, Complex.zero_re] at hre
        exact mul_ne_zero hexp h1 hre
      · right
        intro hc
        have him := congrArg Complex.im hc
        rw [mkComplex_im, Complex.zero_im] at him
        exact mul_ne_zero hexp h2 him⟩
  left_inv z := by
    have hwn : 0 < ‖wVec z.1‖ := norm_pos_iff.mpr (wVec_ne_zero z.2)
    have hwn0 : ‖wVec z.1‖ ≠ 0 := ne_of_gt hwn
    apply Subtype.ext
    apply Prod.ext
    · apply Complex.ext
      · rw [mkComplex_re, Real.exp_log hwn]
        exact div_mul_cancel₀ _ hwn0
      · rw [mkComplex_im, Real.exp_log hwn]
        change ‖wVec z.1‖ * (‖wVec z.1‖⁻¹ * z.1.1.im) = z.1.1.im
        rw [← mul_assoc, mul_inv_cancel₀ hwn0, one_mul]
    · apply Complex.ext
      · rw [mkComplex_re, Real.exp_log hwn]
        change ‖wVec z.1‖ * (‖wVec z.1‖⁻¹ * z.1.2.re) = z.1.2.re
        rw [← mul_assoc, mul_inv_cancel₀ hwn0, one_mul]
      · rw [mkComplex_im, Real.exp_log hwn]
        change ‖wVec z.1‖ * (‖wVec z.1‖⁻¹ * z.1.2.im) = z.1.2.im
        rw [← mul_assoc, mul_inv_cancel₀ hwn0, one_mul]
  right_inv p := by
    dsimp only
    have hexp : 0 < Real.exp p.2.1 := Real.exp_pos _
    have hexp0 : Real.exp p.2.1 ≠ 0 := ne_of_gt hexp
    have hs : ‖p.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
    have hw_eq : wVec (mkComplex (p.2.2 * Real.exp p.2.1) (Real.exp p.2.1 * p.1.1 0),
        mkComplex (Real.exp p.2.1 * p.1.1 1) (Real.exp p.2.1 * p.1.1 2)) =
        Real.exp p.2.1 • p.1.1 := by
      ext i
      fin_cases i <;> simp [wVec, mkComplex_re, mkComplex_im]
    have hnorm : ‖wVec (mkComplex (p.2.2 * Real.exp p.2.1) (Real.exp p.2.1 * p.1.1 0),
        mkComplex (Real.exp p.2.1 * p.1.1 1) (Real.exp p.2.1 * p.1.1 2))‖ = Real.exp p.2.1 := by
      rw [hw_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hexp), hs, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change ‖wVec (mkComplex (p.2.2 * Real.exp p.2.1) (Real.exp p.2.1 * p.1.1 0),
          mkComplex (Real.exp p.2.1 * p.1.1 1) (Real.exp p.2.1 * p.1.1 2))‖⁻¹ •
        wVec (mkComplex (p.2.2 * Real.exp p.2.1) (Real.exp p.2.1 * p.1.1 0),
          mkComplex (Real.exp p.2.1 * p.1.1 1) (Real.exp p.2.1 * p.1.1 2)) = p.1.1
      rw [hnorm, hw_eq, smul_smul, inv_mul_cancel₀ hexp0, one_smul]
    · apply Prod.ext
      · change Real.log ‖wVec (mkComplex (p.2.2 * Real.exp p.2.1) (Real.exp p.2.1 * p.1.1 0),
          mkComplex (Real.exp p.2.1 * p.1.1 1) (Real.exp p.2.1 * p.1.1 2))‖ = p.2.1
        rw [hnorm, Real.log_exp]
      · change (mkComplex (p.2.2 * Real.exp p.2.1) (Real.exp p.2.1 * p.1.1 0)).re /
          ‖wVec (mkComplex (p.2.2 * Real.exp p.2.1) (Real.exp p.2.1 * p.1.1 0),
            mkComplex (Real.exp p.2.1 * p.1.1 1) (Real.exp p.2.1 * p.1.1 2))‖ = p.2.2
        rw [hnorm, mkComplex_re]
        exact mul_div_cancel_right₀ _ hexp0
  continuous_toFun := by
    have hc_w : Continuous (fun z : UP => wVec z.1) :=
      continuous_wVec.comp continuous_subtype_val
    have hc_n : Continuous (fun z : UP => ‖wVec z.1‖) := hc_w.norm
    have hne : ∀ z : UP, ‖wVec z.1‖ ≠ 0 := fun z =>
      norm_ne_zero_iff.mpr (wVec_ne_zero z.2)
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact ((hc_n.inv₀ hne).smul hc_w).subtype_mk _
    · exact hc_n.log hne
    · exact (Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)).div
        hc_n hne
  continuous_invFun := by
    have hc_exp : Continuous (fun p : Sphere2 × (ℝ × ℝ) => Real.exp p.2.1) :=
      Real.continuous_exp.comp (continuous_fst.comp continuous_snd)
    have hc_v : Continuous (fun p : Sphere2 × (ℝ × ℝ) => p.2.2) :=
      continuous_snd.comp continuous_snd
    have hc_coord : ∀ i : Fin 3, Continuous (fun p : Sphere2 × (ℝ × ℝ) => p.1.1 i) := fun i =>
      (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_fst)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_mkComplex (hc_v.mul hc_exp) (hc_exp.mul (hc_coord 0))
    · exact continuous_mkComplex (hc_exp.mul (hc_coord 1)) (hc_exp.mul (hc_coord 2))

private lemma p2Involution_invol (p : Sphere2 × (ℝ × ℝ)) :
    p2Involution (p2Involution p) = p := by
  rcases p with ⟨⟨s, hs⟩, ⟨u, v⟩⟩
  simp [p2Involution, antipodalSphere2, reflR2]

private lemma homeoUP_neg (z : UP) :
    homeoUP (p2Data.actSub true z) = p2Involution (homeoUP z) := by
  have hw : wVec (p2Data.actSub true z).1 = -wVec z.1 := by
    simpa [FlatQuotData.actSub, p2Data] using wVec_neg z.1
  apply Prod.ext
  · apply Subtype.ext
    change ‖wVec (p2Data.actSub true z).1‖⁻¹ • wVec (p2Data.actSub true z).1 =
      -(‖wVec z.1‖⁻¹ • wVec z.1)
    rw [hw, norm_neg, smul_neg]
  · apply Prod.ext
    · change Real.log ‖wVec (p2Data.actSub true z).1‖ = Real.log ‖wVec z.1‖
      rw [hw, norm_neg]
    · change (p2Data.actSub true z).1.1.re / ‖wVec (p2Data.actSub true z).1‖ =
        -(z.1.1.re / ‖wVec z.1‖)
      rw [hw, norm_neg]
      simp [FlatQuotData.actSub, p2Data, neg_div]

private noncomputable def homeoMP : p2Data.Carrier ≃ₜ P2TwistedR2 := by
  let f : p2Data.U → p2Data.Carrier := p2Data.proj
  let g : p2Data.U → P2TwistedR2 := Quot.mk _ ∘ homeoUP
  have hf : IsQuotientMap f := isQuotientMap_quotient_mk'
  have hg : IsQuotientMap g := isQuotientMap_quot_mk.comp homeoUP.isQuotientMap
  refine homeomorphOfSameFibers hf hg fun x₁ x₂ => ?_
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Quotient.exact h
    cases b
    · have hx : x₁ = x₂ := Subtype.ext hb
      rw [hx]
    · have hx : p2Data.actSub true x₁ = x₂ := Subtype.ext hb
      rw [← hx]
      exact (quot_involution_eq_iff p2Involution_invol _ _).mpr
        (Or.inr (homeoUP_neg x₁))
  · intro h
    rcases (quot_involution_eq_iff p2Involution_invol _ _).mp h with heq | heq
    · rw [homeoUP.injective heq]
    · rw [← homeoUP_neg x₁] at heq
      have hx : x₂ = p2Data.actSub true x₁ := homeoUP.injective heq
      exact Quotient.sound ⟨true, (congrArg Subtype.val hx).symm⟩

private lemma connected_P2TwistedR2 : ConnectedSpace P2TwistedR2 := by
  have : ConnectedSpace Sphere2 := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank]
      norm_cast
      simp
    have hconn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num)
    exact isConnected_iff_connectedSpace.mp hconn
  exact isQuotientMap_quot_mk.surjective.connectedSpace continuous_quot_mk

private lemma kahlerP2 :
    ∃ M : KahlerSurface, Nonempty (@Homeomorph M.carrier P2TwistedR2 M.top _) := by
  have : ConnectedSpace P2TwistedR2 := connected_P2TwistedR2
  have : ConnectedSpace p2Data.Carrier :=
    homeoMP.symm.surjective.connectedSpace homeoMP.symm.continuous
  exact ⟨p2Data.toKahlerSurface inferInstance, ⟨homeoMP⟩⟩

-- =========================================================================
-- Part 2: Complete flat Kähler surface homeomorphic to K² ×̃ ℝ²
-- =========================================================================

private def sgnC (m : ℤ) : ℂ := if Even m then 1 else -1

private lemma sgnC_zero : sgnC 0 = 1 := by simp [sgnC]

private lemma sgnC_neg (m : ℤ) : sgnC (-m) = sgnC m := by
  simp [sgnC, even_neg]

private lemma sgnC_mul_self (m : ℤ) : sgnC m * sgnC m = 1 := by
  by_cases h : Even m <;> simp [sgnC, h]

private lemma sgnC_add (m₁ m₂ : ℤ) : sgnC (m₁ + m₂) = sgnC m₁ * sgnC m₂ := by
  by_cases h1 : Even m₁ <;> by_cases h2 : Even m₂ <;> simp [sgnC, h1, h2, Int.even_add]

private lemma star_sgnC (m : ℤ) : star (sgnC m) = sgnC m := by
  by_cases h : Even m <;> simp [sgnC, h]

private lemma norm_sgnC (m : ℤ) : ‖sgnC m‖ = 1 := by
  by_cases h : Even m <;> simp [sgnC, h]

private def sgnZ (m : ℤ) : ℤ := if Even m then 1 else -1

private lemma sgnZ_cast (m : ℤ) : (sgnZ m : ℂ) = sgnC m := by
  by_cases h : Even m <;> simp [sgnZ, sgnC, h]

private def k2Act (g : ℤ × ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 + (g.1 : ℂ), sgnC g.1 * z.2 + (g.2 : ℂ))

private noncomputable def k2Lin (m : ℤ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (sgnC m • ContinuousLinearMap.snd ℂ ℂ ℂ)

private noncomputable def k2Data : FlatQuotData where
  U := Set.univ
  hU_open := isOpen_univ
  G := ℤ × ℤ
  act := k2Act
  eG := (0, 0)
  act_id := fun z => by simp [k2Act, sgnC_zero]
  act_comp := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ =>
    ⟨(m₁ + m₂, sgnZ m₁ * n₂ + n₁), fun z => by
      simp only [k2Act, sgnC_add, Int.cast_add, Int.cast_mul, sgnZ_cast]
      apply Prod.ext <;> ring⟩
  act_inv := fun ⟨m, n⟩ =>
    ⟨(-m, -(sgnZ m * n)),
      ⟨fun z => by
        simp only [k2Act, sgnC_neg, Int.cast_neg, Int.cast_mul, sgnZ_cast]
        apply Prod.ext
        · ring
        · calc sgnC m * (sgnC m * z.2 + n) + -(sgnC m * n)
              = (sgnC m * sgnC m) * z.2 := by ring
            _ = z.2 := by rw [sgnC_mul_self, one_mul],
       fun z => by
        simp only [k2Act, sgnC_neg, Int.cast_neg, Int.cast_mul, sgnZ_cast]
        apply Prod.ext
        · ring
        · calc sgnC m * (sgnC m * z.2 + -(sgnC m * n)) + n
              = (sgnC m * sgnC m) * z.2 - (sgnC m * sgnC m) * n + n := by ring
            _ = z.2 := by rw [sgnC_mul_self]; ring⟩⟩
  act_mem := fun _ _ _ => trivial
  act_isometry := fun ⟨m, n⟩ x y => by
    simp only [k2Act, Prod.dist_eq, dist_add_right]
    congr 1
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_sgnC, one_mul]
  act_lin := fun g => k2Lin g.1
  act_trans := fun g => ((g.1 : ℂ), (g.2 : ℂ))
  act_eq_affine := fun ⟨m, n⟩ z => by
    simp [k2Act, k2Lin]
  act_unitary := fun ⟨m, _⟩ u v => by
    have hfst : (k2Lin m u).1 = u.1 := rfl
    have hsnd : (k2Lin m u).2 = sgnC m * u.2 := rfl
    have hfst' : (k2Lin m v).1 = v.1 := rfl
    have hsnd' : (k2Lin m v).2 = sgnC m * v.2 := rfl
    simp only [stdHerm, hfst, hsnd, hfst', hsnd', star_mul', star_sgnC]
    calc u.1 * star v.1 + sgnC m * u.2 * (sgnC m * star v.2)
        = u.1 * star v.1 + (sgnC m * sgnC m) * (u.2 * star v.2) := by ring
      _ = u.1 * star v.1 + u.2 * star v.2 := by rw [sgnC_mul_self, one_mul]
  rad := fun _ => 1 / 4
  rad_pos := fun _ => by norm_num
  rad_sub := fun _ _ _ => trivial
  rad_disj := fun z w₁ hw₁ w₂ hw₂ ⟨m, n⟩ hmn => by
    have h1 : dist w₁ z.1 < 1 / 4 := by simpa [Metric.mem_ball] using hw₁
    have h2 : dist w₂ z.1 < 1 / 4 := by simpa [Metric.mem_ball] using hw₂
    have h12 : dist w₁ w₂ < 1 / 2 := by
      have := dist_triangle_right w₁ w₂ z.1
      linarith
    have hd1 : dist w₁.1 w₂.1 < 1 / 2 :=
      lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq] using h12)
    have hd2 : dist w₁.2 w₂.2 < 1 / 2 :=
      lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq] using h12)
    have hfst : w₁.1 + (m : ℂ) = w₂.1 := congrArg Prod.fst hmn
    have hm_abs : |(m : ℝ)| < 1 / 2 := by
      have heq : ‖w₁.1 - w₂.1‖ = |(m : ℝ)| := by
        have : w₁.1 - w₂.1 = -(m : ℂ) := by linear_combination hfst
        rw [this, norm_neg, Complex.norm_intCast]
      rw [← heq, ← dist_eq_norm]
      exact hd1
    have hm0 : m = 0 := by
      have : |(m : ℝ)| < 1 := by linarith
      exact_mod_cast (Int.abs_lt_one_iff.mp (by exact_mod_cast this))
    have hsnd : w₁.2 + (n : ℂ) = w₂.2 := by
      have := congrArg Prod.snd hmn
      simpa [k2Act, hm0, sgnC_zero] using this
    have hn_abs : |(n : ℝ)| < 1 / 2 := by
      have heq : ‖w₁.2 - w₂.2‖ = |(n : ℝ)| := by
        have : w₁.2 - w₂.2 = -(n : ℂ) := by linear_combination hsnd
        rw [this, norm_neg, Complex.norm_intCast]
      rw [← heq, ← dist_eq_norm]
      exact hd2
    have hn0 : n = 0 := by
      have : |(n : ℝ)| < 1 := by linarith
      exact_mod_cast (Int.abs_lt_one_iff.mp (by exact_mod_cast this))
    rw [← hmn]
    simp [k2Act, hm0, hn0, sgnC_zero]
  orbit_sep := fun z₁ z₂ hnot => by
    classical
    let M : ℤ := ⌈|z₁.1.1.re - z₂.1.1.re|⌉ + ⌈|z₁.1.2.re| + |z₂.1.2.re|⌉ + 2
    have hM0 : 0 ≤ M := by
      dsimp only [M]
      have h1 : (0 : ℤ) ≤ ⌈|z₁.1.1.re - z₂.1.1.re|⌉ := Int.ceil_nonneg (abs_nonneg _)
      have h2 : (0 : ℤ) ≤ ⌈|z₁.1.2.re| + |z₂.1.2.re|⌉ :=
        Int.ceil_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      omega
    let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
    have hne_g : ∀ g : ℤ × ℤ, 0 < dist z₁.1 (k2Act g z₂.1) := fun g =>
      dist_pos.mpr fun heq => by
        let g' : ℤ × ℤ := (-g.1, -(sgnZ g.1 * g.2))
        have hg' : k2Act g' (k2Act g z₂.1) = z₂.1 := by
          simp only [g', k2Act, sgnC_neg, Int.cast_neg, Int.cast_mul, sgnZ_cast]
          apply Prod.ext
          · ring
          · calc sgnC g.1 * (sgnC g.1 * z₂.1.2 + g.2) + -(sgnC g.1 * g.2)
                = (sgnC g.1 * sgnC g.1) * z₂.1.2 := by ring
              _ = z₂.1.2 := by rw [sgnC_mul_self, one_mul]
        exact hnot g' (by rw [heq, hg'])
    have hbox_ne : box.Nonempty :=
      ⟨(0, 0), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hM0⟩, Finset.mem_Icc.mpr ⟨by omega, hM0⟩⟩⟩
    let δ₀ : ℝ := box.inf' hbox_ne (fun g => dist z₁.1 (k2Act g z₂.1))
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hbox_ne).mpr fun g _ => hne_g g
    refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun g => ?_⟩
    by_cases hg : g ∈ box
    · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hg)
    · refine le_trans (min_le_left _ _) ?_
      rw [Prod.dist_eq]
      have hM1 : |z₁.1.1.re - z₂.1.1.re| + 1 ≤ (M : ℝ) := by
        have h1 : |z₁.1.1.re - z₂.1.1.re| ≤ (⌈|z₁.1.1.re - z₂.1.1.re|⌉ : ℝ) := Int.le_ceil _
        have h2 : (0 : ℝ) ≤ (⌈|z₁.1.2.re| + |z₂.1.2.re|⌉ : ℝ) := by
          exact_mod_cast Int.ceil_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        dsimp only [M]
        push_cast
        linarith
      have hM2 : |z₁.1.2.re| + |z₂.1.2.re| + 1 ≤ (M : ℝ) := by
        have h1 : (0 : ℝ) ≤ (⌈|z₁.1.1.re - z₂.1.1.re|⌉ : ℝ) := by
          exact_mod_cast Int.ceil_nonneg (abs_nonneg _)
        have h2 : |z₁.1.2.re| + |z₂.1.2.re| ≤ (⌈|z₁.1.2.re| + |z₂.1.2.re|⌉ : ℝ) := Int.le_ceil _
        dsimp only [M]
        push_cast
        linarith
      by_cases hm : g.1 ∈ Finset.Icc (-M) M
      · have hn : g.2 ∉ Finset.Icc (-M) M := fun hn => hg (Finset.mem_product.mpr ⟨hm, hn⟩)
        rw [Finset.mem_Icc] at hn
        have hn_big : (M : ℝ) < |(g.2 : ℝ)| := by
          have : M < |g.2| := by
            rcases lt_or_ge g.2 (-M) with hlt | hge
            · rw [abs_of_neg (by omega)]; omega
            · have : M < g.2 := by omega
              rw [abs_of_pos (by omega)]; exact this
          exact_mod_cast this
        have hsgn_re : |(sgnC g.1 * z₂.1.2).re| = |z₂.1.2.re| := by
          by_cases he : Even g.1 <;> simp [sgnC, he]
        have hre : 1 ≤ |z₁.1.2.re - (sgnC g.1 * z₂.1.2 + (g.2 : ℂ)).re| := by
          simp only [Complex.add_re, Complex.intCast_re]
          have htri := abs_sub_abs_le_abs_sub (g.2 : ℝ) (z₁.1.2.re - (sgnC g.1 * z₂.1.2).re)
          have h1 : |z₁.1.2.re - (sgnC g.1 * z₂.1.2).re| ≤ |z₁.1.2.re| + |z₂.1.2.re| := by
            calc |z₁.1.2.re - (sgnC g.1 * z₂.1.2).re|
                ≤ |z₁.1.2.re| + |(sgnC g.1 * z₂.1.2).re| := abs_sub _ _
              _ = |z₁.1.2.re| + |z₂.1.2.re| := by rw [hsgn_re]
          have heq : |(g.2 : ℝ) - (z₁.1.2.re - (sgnC g.1 * z₂.1.2).re)| =
              |z₁.1.2.re - ((sgnC g.1 * z₂.1.2).re + (g.2 : ℝ))| := by
            rw [← abs_neg]; congr 1; ring
          rw [heq] at htri
          linarith
        refine le_trans hre (le_trans ?_ (le_max_right _ _))
        rw [dist_eq_norm]
        exact Complex.abs_re_le_norm (z₁.1.2 - (k2Act g z₂.1).2)
      · rw [Finset.mem_Icc] at hm
        have hm_big : (M : ℝ) < |(g.1 : ℝ)| := by
          have : M < |g.1| := by
            rcases lt_or_ge g.1 (-M) with hlt | hge
            · rw [abs_of_neg (by omega)]; omega
            · have : M < g.1 := by omega
              rw [abs_of_pos (by omega)]; exact this
          exact_mod_cast this
        have hre : 1 ≤ |z₁.1.1.re - (z₂.1.1 + (g.1 : ℂ)).re| := by
          simp only [Complex.add_re, Complex.intCast_re]
          have htri := abs_sub_abs_le_abs_sub (g.1 : ℝ) (z₁.1.1.re - z₂.1.1.re)
          have heq : |(g.1 : ℝ) - (z₁.1.1.re - z₂.1.1.re)| =
              |z₁.1.1.re - (z₂.1.1.re + (g.1 : ℝ))| := by
            rw [← abs_neg]; congr 1; ring
          rw [heq] at htri
          linarith
        refine le_trans hre (le_trans ?_ (le_max_left _ _))
        rw [dist_eq_norm]
        exact Complex.abs_re_le_norm (z₁.1.1 - (k2Act g z₂.1).1)

private lemma k2Involution_invol (p : Torus2 × (ℝ × ℝ)) :
    k2Involution (k2Involution p) = p := by
  rcases p with ⟨⟨t₁, t₂⟩, ⟨u, v⟩⟩
  simp only [k2Involution, kleinInvolution, reflR2, neg_neg, add_assoc]
  congr 1
  congr 1
  have h1 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← QuotientAddGroup.mk_add]
    have : (1 / 2 : ℝ) + (1 / 2 : ℝ) = (1 : ℝ) := by norm_num
    rw [this]
    exact AddCircle.coe_period (1 : ℝ)
  rw [h1, add_zero]

/-- Open quotient projection `ℂ² → T² × ℝ²`. -/
private noncomputable def phiK (z : ℂ × ℂ) : Torus2 × (ℝ × ℝ) :=
  ((((z.1.re / 2 : ℝ) : AddCircle (1 : ℝ)), ((z.2.re : ℝ) : AddCircle (1 : ℝ))),
    (z.1.im, z.2.im))

private lemma addCircle_coe_eq_iff (x y : ℝ) :
    ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, x - y = k := by
  rw [QuotientAddGroup.eq]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩

private lemma isQuotientMap_phiK : IsQuotientMap phiK := by
  have hq : IsOpenMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    QuotientAddGroup.isOpenMap_coe
  have hsurj : Function.Surjective (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    QuotientAddGroup.mk_surjective
  have hcont : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    continuous_quotient_mk'
  let e : (ℂ × ℂ) ≃ₜ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun z => ((z.1.re / 2, z.2.re), (z.1.im, z.2.im))
      invFun := fun p => (mkComplex (2 * p.1.1) p.2.1, mkComplex p.1.2 p.2.2)
      left_inv := fun ⟨z₁, z₂⟩ => by
        apply Prod.ext
        · apply Complex.ext
          · rw [mkComplex_re]; ring
          · rw [mkComplex_im]
        · apply Complex.ext
          · rw [mkComplex_re]
          · rw [mkComplex_im]
      right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by
        simp [mkComplex_re, mkComplex_im]
      continuous_toFun :=
        (((Complex.continuous_re.comp continuous_fst).div_const 2).prodMk
          (Complex.continuous_re.comp continuous_snd)).prodMk
        ((Complex.continuous_im.comp continuous_fst).prodMk
          (Complex.continuous_im.comp continuous_snd))
      continuous_invFun :=
        (continuous_mkComplex
          (continuous_const.mul (continuous_fst.comp continuous_fst))
          (continuous_fst.comp continuous_snd)).prodMk
        (continuous_mkComplex
          (continuous_snd.comp continuous_fst)
          (continuous_snd.comp continuous_snd)) }
  let q2 : (ℝ × ℝ) × (ℝ × ℝ) → Torus2 × (ℝ × ℝ) :=
    Prod.map (Prod.map QuotientAddGroup.mk QuotientAddGroup.mk) id
  have hq2_open : IsOpenMap q2 := (hq.prodMap hq).prodMap IsOpenMap.id
  have hq2_cont : Continuous q2 := (hcont.prodMap hcont).prodMap continuous_id
  have hq2_surj : Function.Surjective q2 := (hsurj.prodMap hsurj).prodMap Function.surjective_id
  have hq2 : IsQuotientMap q2 := hq2_open.isQuotientMap hq2_cont hq2_surj
  change IsQuotientMap (q2 ∘ e)
  exact hq2.comp e.isQuotientMap

private lemma phiK_fibers (x₁ x₂ : ℂ × ℂ) :
    (∃ g : ℤ × ℤ, k2Act g x₁ = x₂) ↔
      Quot.mk (fun a b => b = k2Involution a) (phiK x₁) =
        Quot.mk (fun a b => b = k2Involution a) (phiK x₂) := by
  rw [quot_involution_eq_iff k2Involution_invol]
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    by_cases hm : Even m
    · left
      obtain ⟨k, rfl⟩ := hm
      simp only [phiK, k2Act, sgnC, show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte, one_mul,
        Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im, add_zero]
      apply Prod.ext
      · apply Prod.ext
        · symm
          rw [addCircle_coe_eq_iff]
          exact ⟨k, by push_cast; ring⟩
        · symm
          rw [addCircle_coe_eq_iff]
          exact ⟨n, by ring⟩
      · rfl
    · right
      have hodd : Odd m := Int.not_even_iff_odd.mp hm
      obtain ⟨k, rfl⟩ := hodd
      simp only [phiK, k2Act, k2Involution, kleinInvolution, reflR2, sgnC, hm, ↓reduceIte,
        neg_mul, one_mul, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.intCast_re, Complex.intCast_im, add_zero]
      apply Prod.ext
      · apply Prod.ext
        · rw [← QuotientAddGroup.mk_add, addCircle_coe_eq_iff]
          exact ⟨k, by push_cast; ring⟩
        · rw [← QuotientAddGroup.mk_neg, addCircle_coe_eq_iff]
          exact ⟨n, by ring⟩
      · rfl
  · rintro (heq | heq)
    · simp only [phiK, Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := heq
      rw [addCircle_coe_eq_iff] at h1 h2
      obtain ⟨k, hk⟩ := h1
      obtain ⟨n, hn⟩ := h2
      refine ⟨(-2 * k, -n), ?_⟩
      simp only [k2Act, sgnC, show Even (-2 * k) from ⟨-k, by ring⟩, ↓reduceIte, one_mul]
      apply Prod.ext <;> apply Complex.ext
      · simp only [Complex.add_re, Complex.intCast_re]; push_cast; linarith
      · simp only [Complex.add_im, Complex.intCast_im, add_zero]; exact h3
      · simp only [Complex.add_re, Complex.intCast_re]; push_cast; linarith
      · simp only [Complex.add_im, Complex.intCast_im, add_zero]; exact h4
    · simp only [phiK, k2Involution, kleinInvolution, reflR2, Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := heq
      rw [← QuotientAddGroup.mk_add, addCircle_coe_eq_iff] at h1
      rw [← QuotientAddGroup.mk_neg, addCircle_coe_eq_iff] at h2
      obtain ⟨k, hk⟩ := h1
      obtain ⟨n, hn⟩ := h2
      refine ⟨(2 * k + 1, n), ?_⟩
      have hodd : ¬ Even (2 * k + 1) := by
        rw [Int.not_even_iff_odd]
        exact ⟨k, rfl⟩
      simp only [k2Act, sgnC, hodd, ↓reduceIte, neg_mul, one_mul]
      apply Prod.ext <;> apply Complex.ext
      · simp only [Complex.add_re, Complex.intCast_re]; push_cast; linarith
      · simp only [Complex.add_im, Complex.intCast_im, add_zero]; exact h3.symm
      · simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re]; linarith
      · simp only [Complex.add_im, Complex.neg_im, Complex.intCast_im, add_zero]; exact h4.symm

private noncomputable def homeoMK : k2Data.Carrier ≃ₜ K2TwistedR2 := by
  let hsub : Homeomorph k2Data.U (ℂ × ℂ) := Homeomorph.Set.univ (ℂ × ℂ)
  let f : k2Data.U → k2Data.Carrier := k2Data.proj
  let g : k2Data.U → K2TwistedR2 := (Quot.mk _ ∘ phiK) ∘ hsub
  have hf : IsQuotientMap f := isQuotientMap_quotient_mk'
  have hg : IsQuotientMap g :=
    (isQuotientMap_quot_mk.comp isQuotientMap_phiK).comp hsub.isQuotientMap
  refine homeomorphOfSameFibers hf hg fun x₁ x₂ => ?_
  constructor
  · intro h
    exact (phiK_fibers x₁.1 x₂.1).mp (Quotient.exact h)
  · intro h
    exact Quotient.sound ((phiK_fibers x₁.1 x₂.1).mpr h)

private lemma kahlerK2 :
    ∃ M : KahlerSurface, Nonempty (@Homeomorph M.carrier K2TwistedR2 M.top _) := by
  have hsub : Homeomorph k2Data.U (ℂ × ℂ) := Homeomorph.Set.univ (ℂ × ℂ)
  have : ConnectedSpace k2Data.U := hsub.symm.surjective.connectedSpace hsub.symm.continuous
  have : ConnectedSpace k2Data.Carrier :=
    isQuotientMap_quotient_mk'.surjective.connectedSpace continuous_quotient_mk'
  exact ⟨k2Data.toKahlerSurface inferInstance, ⟨homeoMK⟩⟩

theorem main_proof :
    (∃ M : KahlerSurface, Nonempty (@Homeomorph M.carrier P2TwistedR2 M.top _)) ∧
    (∃ M : KahlerSurface, Nonempty (@Homeomorph M.carrier K2TwistedR2 M.top _)) :=
  ⟨kahlerP2, kahlerK2⟩

end OMA.P_mo_397661

theorem OMA.solution : type_of% @OMA.S_mo_397661.main :=
  OMA.P_mo_397661.main_proof
