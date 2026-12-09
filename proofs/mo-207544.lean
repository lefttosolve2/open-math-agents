import OMAStatements.S_mo_207544
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.PathConnected

namespace MO207544Proof

open Bundle Complex ContDiff Filter Function Manifold Metric Set TopologicalSpace Topology

/-! ### 1. The Riemann sphere `OnePoint ℂ` and its symmetries -/

noncomputable def invFunCP1 (x : OnePoint ℂ) : OnePoint ℂ :=
  open scoped Classical in
  Option.casesOn x ((0 : ℂ) : OnePoint ℂ) (fun z => if z = 0 then OnePoint.infty else (z⁻¹ : ℂ))

@[simp] lemma invFunCP1_infty : invFunCP1 OnePoint.infty = (0 : ℂ) := rfl
@[simp] lemma invFunCP1_none : invFunCP1 none = (0 : ℂ) := rfl
@[simp] lemma invFunCP1_zero : invFunCP1 (0 : ℂ) = OnePoint.infty := if_pos rfl
lemma invFunCP1_coe_ne {z : ℂ} (hz : z ≠ 0) : invFunCP1 (z : OnePoint ℂ) = (z⁻¹ : ℂ) := if_neg hz

lemma invFunCP1_involutive : Involutive invFunCP1 := by
  intro x
  cases x with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [invFunCP1_coe_ne hz, invFunCP1_coe_ne (inv_ne_zero hz), inv_inv]

lemma continuous_invFunCP1 : Continuous invFunCP1 := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | infty =>
    rw [ContinuousAt, invFunCP1_infty, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq (0 : ℂ)]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (Filter.mem_map.mp hU)
    have hmem : ((fun z : ℂ => (z : OnePoint ℂ)) '' (closedBall (0 : ℂ) r⁻¹)ᶜ) ∪ {OnePoint.infty} ∈
        nhds (OnePoint.infty : OnePoint ℂ) := by
      rw [OnePoint.nhds_infty_eq]
      refine Filter.mem_sup.mpr ⟨?_, Filter.mem_pure.mpr (Or.inr rfl)⟩
      rw [Filter.mem_map, Filter.mem_coclosedCompact_iff]
      refine (isCompact_closedBall (0 : ℂ) r⁻¹).of_isClosed_subset isClosed_closure
        (closure_minimal ?_ isClosed_closedBall)
      intro z hz; by_contra h; exact hz (Or.inl ⟨z, h, rfl⟩)
    rw [Filter.mem_map]
    filter_upwards [hmem] with y hy
    apply (show ((fun z : ℂ => (z : OnePoint ℂ)) '' ball (0 : ℂ) r) ⊆ U from
      image_subset_iff.mpr hrU)
    rcases hy with ⟨z, hz, rfl⟩ | hy
    · rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
      have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz; linarith [inv_nonneg.mpr hr.le]
      rw [invFunCP1_coe_ne hz0]
      exact ⟨z⁻¹, by rw [mem_ball, dist_zero_right, norm_inv]; exact inv_lt_of_inv_lt₀ hr hz, rfl⟩
    · rw [mem_singleton_iff.mp hy, invFunCP1_infty]
      exact ⟨0, mem_ball_self hr, rfl⟩
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, invFunCP1_zero, OnePoint.nhds_infty_eq]
      intro U hU
      rw [Filter.mem_sup, Filter.mem_map, Filter.mem_coclosedCompact_iff, Filter.mem_pure] at hU
      obtain ⟨R, hR⟩ := hU.1.isBounded.subset_ball 0
      have hpos : (0 : ℝ) < max R 1 := by positivity
      have hopen : IsOpen ((fun w : ℂ => (w : OnePoint ℂ)) '' ball (0 : ℂ) (max R 1)⁻¹) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
      have h0mem : ((0 : ℂ) : OnePoint ℂ) ∈
          (fun w : ℂ => (w : OnePoint ℂ)) '' ball (0 : ℂ) (max R 1)⁻¹ :=
        ⟨0, mem_ball_self (inv_pos.mpr hpos), rfl⟩
      rw [Filter.mem_map]
      filter_upwards [hopen.mem_nhds h0mem] with y ⟨w, hw, hy⟩
      subst hy
      by_cases hw0 : w = 0
      · subst hw0; change invFunCP1 (0 : ℂ) ∈ U; rw [invFunCP1_zero]; exact hU.2
      · change invFunCP1 (w : OnePoint ℂ) ∈ U; rw [invFunCP1_coe_ne hw0]
        by_contra hwU
        have hwK : w⁻¹ ∈ closure ((fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' U)ᶜ :=
          subset_closure hwU
        have h1 : ‖w⁻¹‖ < max R 1 :=
          lt_of_lt_of_le (mem_ball_zero_iff.mp (hR hwK)) (le_max_left R 1)
        have h2 : ‖w‖ < (max R 1)⁻¹ := mem_ball_zero_iff.mp hw
        rw [norm_inv] at h1
        exact (not_lt_of_ge h2.le) (inv_lt_of_inv_lt₀ (norm_pos_iff.mpr hw0) h1)
    · have hcont : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq z, Filter.tendsto_map'_iff,
        invFunCP1_coe_ne hz]
      refine hcont.congr' ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w (hw : w ≠ 0)
      exact (invFunCP1_coe_ne hw).symm

noncomputable def invCP1 : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toEquiv := invFunCP1_involutive.toPerm invFunCP1
  continuous_toFun := continuous_invFunCP1
  continuous_invFun := continuous_invFunCP1

@[simp] lemma invCP1_infty : invCP1 OnePoint.infty = (0 : ℂ) := rfl
@[simp] lemma invCP1_none : invCP1 none = (0 : ℂ) := rfl
@[simp] lemma invCP1_zero : invCP1 (0 : ℂ) = OnePoint.infty := invFunCP1_zero
lemma invCP1_coe_ne {z : ℂ} (hz : z ≠ 0) : invCP1 (z : OnePoint ℂ) = (z⁻¹ : ℂ) :=
  invFunCP1_coe_ne hz
@[simp] lemma invCP1_apply_apply (x : OnePoint ℂ) : invCP1 (invCP1 x) = x :=
  invFunCP1_involutive x

noncomputable def rotCP1 (ξ : ℂ) (hξ : ξ ≠ 0) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Homeomorph.onePointCongr
    { toEquiv := Equiv.mulLeft₀ ξ hξ
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }

@[simp] lemma rotCP1_infty (ξ : ℂ) (hξ : ξ ≠ 0) : rotCP1 ξ hξ OnePoint.infty = OnePoint.infty := rfl
@[simp] lemma rotCP1_none (ξ : ℂ) (hξ : ξ ≠ 0) : rotCP1 ξ hξ none = none := rfl
@[simp] lemma rotCP1_coe (ξ : ℂ) (hξ : ξ ≠ 0) (z : ℂ) :
    rotCP1 ξ hξ (z : OnePoint ℂ) = ((ξ * z : ℂ) : OnePoint ℂ) := rfl

lemma invCP1_rotCP1 (ξ : ℂ) (hξ : ξ ≠ 0) (x : OnePoint ℂ) :
    invCP1 (rotCP1 ξ hξ x) = rotCP1 ξ⁻¹ (inv_ne_zero hξ) (invCP1 x) := by
  cases x with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [rotCP1_coe, invCP1_coe_ne (mul_ne_zero hξ hz), invCP1_coe_ne hz, rotCP1_coe, mul_inv]

noncomputable def unSome : OnePoint ℂ → ℂ
  | some z => z
  | none => 0

lemma continuousAt_unSome (z : ℂ) : ContinuousAt unSome (z : OnePoint ℂ) := by
  rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq z, Filter.tendsto_map'_iff]
  exact continuousAt_id

lemma secondCountable_CP1 : SecondCountableTopology (OnePoint ℂ) := by
  obtain ⟨B1, hB1c, _, hB1⟩ := TopologicalSpace.exists_countable_basis ℂ
  let f1 : Set ℂ → Set (OnePoint ℂ) := fun s => (fun z : ℂ => (z : OnePoint ℂ)) '' s
  let f2 : Set ℂ → Set (OnePoint ℂ) := fun s => invCP1 '' f1 s
  have hbasis : IsTopologicalBasis (f1 '' B1 ∪ f2 '' B1) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact OnePoint.isOpenEmbedding_coe.isOpenMap s (hB1.isOpen hs)
      · exact invCP1.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap s (hB1.isOpen hs))
    · intro x V hxV hV
      cases x with
      | coe z =>
        obtain ⟨s, hsB, hxs, hsV⟩ := hB1.exists_subset_of_mem_open (a := z) hxV
          (hV.preimage OnePoint.continuous_coe)
        exact ⟨f1 s, Or.inl ⟨s, hsB, rfl⟩, ⟨z, hxs, rfl⟩, image_subset_iff.mpr hsV⟩
      | infty =>
        have h0V : ((0 : ℂ) : OnePoint ℂ) ∈ invCP1 ⁻¹' V := by
          change invCP1 (0 : ℂ) ∈ V; simpa using hxV
        obtain ⟨s, hsB, hxs, hsV⟩ := hB1.exists_subset_of_mem_open (a := (0 : ℂ)) h0V
          ((hV.preimage invCP1.continuous).preimage OnePoint.continuous_coe)
        refine ⟨f2 s, Or.inr ⟨s, hsB, rfl⟩, ⟨(0 : ℂ), ⟨0, hxs, rfl⟩, by simp⟩, ?_⟩
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hsV hy
  exact ⟨⟨f1 '' B1 ∪ f2 '' B1, (hB1c.image f1).union (hB1c.image f2), hbasis.eq_generateFrom⟩⟩

/-! ### 2. The compact curve `XTilde ⊂ OnePoint ℂ × OnePoint ℂ` -/

def poly0 (u v : ℂ) : ℂ := (2 * u ^ 10 + 1) * v ^ 10 + (u ^ 10 + 2)
def poly1 (u v : ℂ) : ℂ := (u ^ 10 + 2) * v ^ 10 + (2 * u ^ 10 + 1)

def XSet : Set (OnePoint ℂ × OnePoint ℂ) :=
  { q | match q with
    | (some u, some v) => poly0 u v = 0
    | (some u, none) => 2 * u ^ 10 + 1 = 0
    | (none, some v) => 2 * v ^ 10 + 1 = 0
    | (none, none) => False }

noncomputable def baseU : ℂ := exp ((log 2 + ↑Real.pi * I) / 10)

lemma baseU_pow : baseU ^ 10 = -2 := by
  unfold baseU
  rw [← exp_nat_mul]
  have h : (10 : ℕ) * ((log 2 + ↑Real.pi * I) / 10) = log 2 + ↑Real.pi * I := by
    push_cast; ring
  rw [h, exp_add, exp_log (by norm_num : (2 : ℂ) ≠ 0), exp_pi_mul_I]
  ring

lemma baseU_ne_zero : baseU ≠ 0 := exp_ne_zero _

lemma mem_XSet_swap {q : OnePoint ℂ × OnePoint ℂ} (hq : q ∈ XSet) : q.swap ∈ XSet := by
  rcases q with ⟨_ | u, _ | v⟩
  · exact hq
  · exact hq
  · exact hq
  · change poly0 v u = 0
    have h : poly0 u v = 0 := hq
    simp only [poly0] at h ⊢; linear_combination h

lemma mem_XSet_inv_prod {q : OnePoint ℂ × OnePoint ℂ} (hq : q ∈ XSet) :
    (invCP1 q.1, invCP1 q.2) ∈ XSet := by
  rcases q with ⟨_ | u, _ | v⟩
  · exact hq.elim
  · have hv : 2 * v ^ 10 + 1 = 0 := hq
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv
    change (invCP1 none, invCP1 (v : OnePoint ℂ)) ∈ XSet
    rw [invCP1_none, invCP1_coe_ne hv0]
    change poly0 0 v⁻¹ = 0
    have hvp : v ^ 10 ≠ 0 := pow_ne_zero 10 hv0
    simp only [poly0, inv_pow]; field_simp [hvp]; linear_combination hv
  · have hu : 2 * u ^ 10 + 1 = 0 := hq
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    change (invCP1 (u : OnePoint ℂ), invCP1 none) ∈ XSet
    rw [invCP1_coe_ne hu0, invCP1_none]
    change poly0 u⁻¹ 0 = 0
    have hup : u ^ 10 ≠ 0 := pow_ne_zero 10 hu0
    simp only [poly0, inv_pow]; field_simp [hup]; linear_combination hu
  · have h : poly0 u v = 0 := hq
    change (invCP1 (u : OnePoint ℂ), invCP1 (v : OnePoint ℂ)) ∈ XSet
    by_cases hu : u = 0
    · subst hu
      have hv0 : v ≠ 0 := by intro hv; simp [poly0, hv] at h
      rw [invCP1_zero, invCP1_coe_ne hv0]
      change 2 * (v⁻¹) ^ 10 + 1 = 0
      have hvp : v ^ 10 ≠ 0 := pow_ne_zero 10 hv0
      rw [inv_pow]; field_simp [hvp]; simp only [poly0] at h; linear_combination h
    · by_cases hv : v = 0
      · subst hv
        rw [invCP1_coe_ne hu, invCP1_zero]
        change 2 * (u⁻¹) ^ 10 + 1 = 0
        have hup : u ^ 10 ≠ 0 := pow_ne_zero 10 hu
        rw [inv_pow]; field_simp [hup]; simp only [poly0] at h; linear_combination h
      · rw [invCP1_coe_ne hu, invCP1_coe_ne hv]
        change poly0 u⁻¹ v⁻¹ = 0
        have hup : u ^ 10 ≠ 0 := pow_ne_zero 10 hu
        have hvp : v ^ 10 ≠ 0 := pow_ne_zero 10 hv
        simp only [poly0, inv_pow]; field_simp [hup, hvp]
        simp only [poly0] at h; linear_combination h

lemma mem_XSet_inv_fst_iff (u v : ℂ) :
    (invCP1 (u : OnePoint ℂ), (v : OnePoint ℂ)) ∈ XSet ↔ poly1 u v = 0 := by
  by_cases hu : u = 0
  · subst hu; rw [invCP1_zero]
    change 2 * v ^ 10 + 1 = 0 ↔ poly1 0 v = 0; simp [poly1]
  · rw [invCP1_coe_ne hu]
    change poly0 u⁻¹ v = 0 ↔ poly1 u v = 0
    have hup : u ^ 10 ≠ 0 := pow_ne_zero 10 hu
    simp only [poly0, poly1, inv_pow]
    constructor <;> intro h
    · have h' := congrArg (fun z => u ^ 10 * z) h
      field_simp [hup] at h'; linear_combination h'
    · field_simp [hup]; linear_combination h

lemma isClosed_XSet : IsClosed XSet := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  have emb : IsOpenEmbedding (fun r : ℂ × ℂ => ((r.1 : OnePoint ℂ), (r.2 : OnePoint ℂ))) :=
    OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
  have chart00 : ∀ u v : ℂ, ((u : OnePoint ℂ), (v : OnePoint ℂ)) ∉ XSet →
      XSetᶜ ∈ nhds ((u : OnePoint ℂ), (v : OnePoint ℂ)) := by
    intro u v huv
    have hopen : IsOpen {r : ℂ × ℂ | poly0 r.1 r.2 ≠ 0} :=
      isOpen_compl_singleton.preimage (by unfold poly0; fun_prop)
    refine Filter.mem_of_superset ((emb.isOpenMap _ hopen).mem_nhds ⟨(u, v), huv, rfl⟩) ?_
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩; exact hab
  have chart10 : ∀ u v : ℂ, (invCP1 (u : OnePoint ℂ), (v : OnePoint ℂ)) ∉ XSet →
      XSetᶜ ∈ nhds (invCP1 (u : OnePoint ℂ), (v : OnePoint ℂ)) := by
    intro u v huv
    have hopen : IsOpen {r : ℂ × ℂ | poly1 r.1 r.2 ≠ 0} :=
      isOpen_compl_singleton.preimage (by unfold poly1; fun_prop)
    let emb10 := (invCP1.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp emb
    have hmem : (u, v) ∈ {r : ℂ × ℂ | poly1 r.1 r.2 ≠ 0} :=
      fun h0 => huv ((mem_XSet_inv_fst_iff u v).mpr h0)
    refine Filter.mem_of_superset ((emb10.isOpenMap _ hopen).mem_nhds ⟨(u, v), hmem, rfl⟩) ?_
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    exact fun hX => hab ((mem_XSet_inv_fst_iff a b).mp hX)
  rcases q with ⟨qa, qb⟩
  cases qa with
  | infty => cases qb with
    | infty =>
      have h00 : (((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)) ∉ XSet := by
        change poly0 0 0 ≠ 0; norm_num [poly0]
      let hi : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ :=
        fun r => (invCP1 r.1, invCP1 r.2)
      have hhi : ContinuousAt hi (OnePoint.infty, OnePoint.infty) :=
        ((invCP1.continuous.comp continuous_fst).prodMk
          (invCP1.continuous.comp continuous_snd)).continuousAt
      have h00' : XSetᶜ ∈ nhds (hi (OnePoint.infty, OnePoint.infty)) := chart00 0 0 h00
      exact Filter.mem_of_superset (hhi.preimage_mem_nhds h00')
        fun r (hr : hi r ∉ XSet) hrX => hr (mem_XSet_inv_prod hrX)
    | coe v =>
      have hq' : (invCP1 (0 : ℂ), (v : OnePoint ℂ)) ∉ XSet := by rw [invCP1_zero]; exact hq
      simpa only [invCP1_zero] using chart10 0 v hq'
  | coe u => cases qb with
    | infty =>
      have hq' : (invCP1 (0 : ℂ), (u : OnePoint ℂ)) ∉ XSet := by rw [invCP1_zero]; exact hq
      have hnhds : XSetᶜ ∈ nhds (OnePoint.infty, (u : OnePoint ℂ)) := by
        simpa only [invCP1_zero] using chart10 0 u hq'
      have hpre : (Prod.swap : OnePoint ℂ × OnePoint ℂ → _) ⁻¹' XSetᶜ ∈
          nhds ((u : OnePoint ℂ), OnePoint.infty) :=
        continuous_swap.continuousAt.preimage_mem_nhds hnhds
      exact Filter.mem_of_superset hpre fun r hr hrX => hr (mem_XSet_swap hrX)
    | coe v => exact chart00 u v hq
abbrev XTilde : Type := ↥XSet

noncomputable def basePt : XTilde :=
  ⟨((baseU : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)), by
    change poly0 baseU 0 = 0; simp [poly0, baseU_pow]⟩

noncomputable def swapXTilde : XTilde ≃ₜ XTilde where
  toFun x := ⟨x.1.swap, mem_XSet_swap x.2⟩
  invFun x := ⟨x.1.swap, mem_XSet_swap x.2⟩
  left_inv x := Subtype.ext (Prod.swap_swap x.1)
  right_inv x := Subtype.ext (Prod.swap_swap x.1)
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _

instance instCompactXTilde : CompactSpace XTilde :=
  isCompact_iff_compactSpace.mp isClosed_XSet.isCompact

instance instSecondCountableXTilde : SecondCountableTopology XTilde := by
  have : SecondCountableTopology (OnePoint ℂ) := secondCountable_CP1
  infer_instance

/-! ### 3. Local holomorphic 10th roots and complex manifold structure on `XTilde` -/

noncomputable def tenthRoot (w₀ t : ℂ) : ℂ :=
  w₀ * exp (log (t / w₀ ^ 10) / 10)

lemma div_mem_slitPlane {w₀ t : ℂ} (hw₀ : w₀ ≠ 0) (ht : t ∈ ball (w₀ ^ 10) (‖w₀‖ ^ 10)) :
    t / w₀ ^ 10 ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have hwp : (0 : ℝ) < ‖w₀‖ ^ 10 := pow_pos (norm_pos_iff.mpr hw₀) 10
  rw [mem_ball, dist_eq_norm] at ht
  have h1 : ‖t / w₀ ^ 10 - 1‖ < 1 := by
    rw [div_sub_one (pow_ne_zero 10 hw₀), norm_div, norm_pow]; exact (div_lt_one hwp).mpr ht
  have h2 : |(t / w₀ ^ 10 - 1).re| < 1 := lt_of_le_of_lt (abs_re_le_norm _) h1
  simp only [sub_re, one_re] at h2
  linarith [(abs_lt.mp h2).1]

lemma tenthRoot_self {w₀ : ℂ} (hw₀ : w₀ ≠ 0) : tenthRoot w₀ (w₀ ^ 10) = w₀ := by
  simp [tenthRoot, div_self (pow_ne_zero 10 hw₀)]

lemma tenthRoot_pow {w₀ t : ℂ} (hw₀ : w₀ ≠ 0) (ht : t ∈ ball (w₀ ^ 10) (‖w₀‖ ^ 10)) :
    tenthRoot w₀ t ^ 10 = t := by
  have hwp : w₀ ^ 10 ≠ 0 := pow_ne_zero 10 hw₀
  have hsl : t / w₀ ^ 10 ≠ 0 := slitPlane_ne_zero (div_mem_slitPlane hw₀ ht)
  unfold tenthRoot
  rw [mul_pow, ← exp_nat_mul,
    show (10 : ℕ) * (log (t / w₀ ^ 10) / 10) = log (t / w₀ ^ 10) by push_cast; ring,
    exp_log hsl, mul_div_cancel₀ _ hwp]

lemma differentiableAt_tenthRoot {w₀ t : ℂ} (hw₀ : w₀ ≠ 0)
    (ht : t ∈ ball (w₀ ^ 10) (‖w₀‖ ^ 10)) :
    DifferentiableAt ℂ (tenthRoot w₀) t := by
  unfold tenthRoot
  have h1 : DifferentiableAt ℂ (fun z : ℂ => log (z / w₀ ^ 10)) t :=
    DifferentiableAt.comp t (differentiableAt_log (div_mem_slitPlane hw₀ ht))
      (differentiableAt_id.div_const (w₀ ^ 10))
  exact ((h1.div_const 10).cexp).const_mul w₀

lemma eq_one_of_pow_ten_eq_one {ξ : ℂ} (hpow : ξ ^ 10 = 1) (hclose : ‖ξ - 1‖ < 1 / 5) :
    ξ = 1 := by
  by_contra hne
  have hnorm : ‖ξ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) (by norm_num : 10 ≠ 0)).mp
      (by rw [← norm_pow, hpow, norm_one])
  have hsum : (ξ - 1) * (∑ k ∈ Finset.range 10, ξ ^ k) = 0 := by
    rw [mul_comm, geom_sum_mul, hpow, sub_self]
  have hsum0 : ∑ k ∈ Finset.range 10, ξ ^ k = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hne)
  have hsplit : ∑ k ∈ Finset.range 10, (ξ ^ k - 1) = -(10 : ℂ) := by
    rw [Finset.sum_sub_distrib, hsum0, Finset.sum_const, Finset.card_range]; norm_num
  have hbound : ∀ k : ℕ, ‖ξ ^ k - 1‖ ≤ k * ‖ξ - 1‖ := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [show ξ ^ (m + 1) - 1 = ξ * (ξ ^ m - 1) + (ξ - 1) by ring]
      calc ‖ξ * (ξ ^ m - 1) + (ξ - 1)‖
          ≤ ‖ξ‖ * ‖ξ ^ m - 1‖ + ‖ξ - 1‖ := by rw [← norm_mul]; exact norm_add_le _ _
        _ = ‖ξ ^ m - 1‖ + ‖ξ - 1‖ := by rw [hnorm, one_mul]
        _ ≤ ↑m * ‖ξ - 1‖ + ‖ξ - 1‖ := by linarith
        _ = ↑(m + 1) * ‖ξ - 1‖ := by push_cast; ring
  have h10 : (10 : ℝ) ≤ ∑ k ∈ Finset.range 10, (k : ℝ) * ‖ξ - 1‖ := by
    calc (10 : ℝ) = ‖-(10 : ℂ)‖ := by norm_num
      _ = ‖∑ k ∈ Finset.range 10, (ξ ^ k - 1)‖ := by rw [← hsplit]
      _ ≤ ∑ k ∈ Finset.range 10, ‖ξ ^ k - 1‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range 10, (k : ℝ) * ‖ξ - 1‖ := Finset.sum_le_sum fun k _ => hbound k
  rw [← Finset.sum_mul,
    show (∑ k ∈ Finset.range 10, (k : ℝ)) = 45 by simp [Finset.sum_range_succ]; norm_num] at h10
  linarith

lemma eq_of_pow_ten_eq_near {w₀ w₁ w₂ : ℂ} (hw₀ : w₀ ≠ 0) (hp : w₁ ^ 10 = w₂ ^ 10)
    (h1 : ‖w₁ - w₀‖ < ‖w₀‖ / 12) (h2 : ‖w₂ - w₀‖ < ‖w₀‖ / 12) : w₁ = w₂ := by
  have hpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have hw₂_norm : 11 / 12 * ‖w₀‖ < ‖w₂‖ := by
    have := norm_sub_norm_le w₀ w₂; rw [norm_sub_rev] at this; linarith
  have hw₂ : w₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hpow : (w₁ / w₂) ^ 10 = 1 := by rw [div_pow, hp, div_self (pow_ne_zero 10 hw₂)]
  have hclose : ‖w₁ / w₂ - 1‖ < 1 / 5 := by
    rw [div_sub_one hw₂, norm_div]
    have hdiff : ‖w₁ - w₂‖ < 2 / 12 * ‖w₀‖ := by
      calc ‖w₁ - w₂‖ = ‖(w₁ - w₀) - (w₂ - w₀)‖ := by ring_nf
        _ ≤ ‖w₁ - w₀‖ + ‖w₂ - w₀‖ := norm_sub_le _ _
        _ < 2 / 12 * ‖w₀‖ := by linarith
    rw [div_lt_iff₀ (by linarith)]; linarith
  exact (div_eq_one_iff_eq hw₂).mp (eq_one_of_pow_ten_eq_one hpow hclose)

noncomputable def rat0 (u : ℂ) : ℂ := -(u ^ 10 + 2) / (2 * u ^ 10 + 1)
noncomputable def rat1 (u : ℂ) : ℂ := -(2 * u ^ 10 + 1) / (u ^ 10 + 2)

lemma two_pow_add_one_ne_zero_of_poly0 {u v : ℂ} (h : poly0 u v = 0) : 2 * u ^ 10 + 1 ≠ 0 := by
  intro h0
  have h1 : u ^ 10 + 2 = 0 := by simpa [poly0, h0] using h
  have h3 : (3 : ℂ) = 0 := by linear_combination 2 * h1 - h0
  norm_num at h3

lemma poly0_iff_eq_rat0 {u v : ℂ} (hd : 2 * u ^ 10 + 1 ≠ 0) :
    poly0 u v = 0 ↔ v ^ 10 = rat0 u := by
  unfold poly0 rat0
  exact ⟨fun h => (eq_div_iff hd).mpr (by linear_combination h),
    fun h => by linear_combination (eq_div_iff hd).mp h⟩

lemma poly1_iff_eq_rat1 {u v : ℂ} (hd : u ^ 10 + 2 ≠ 0) :
    poly1 u v = 0 ↔ v ^ 10 = rat1 u := by
  unfold poly1 rat1
  exact ⟨fun h => (eq_div_iff hd).mpr (by linear_combination h),
    fun h => by linear_combination (eq_div_iff hd).mp h⟩

lemma differentiableAt_rat0 {u : ℂ} (hd : 2 * u ^ 10 + 1 ≠ 0) : DifferentiableAt ℂ rat0 u := by
  unfold rat0
  exact ((differentiableAt_id.pow 10).add (differentiableAt_const 2)).neg.div
    (((differentiableAt_id.pow 10).const_mul 2).add (differentiableAt_const 1)) hd

lemma differentiableAt_rat1 {u : ℂ} (hd : u ^ 10 + 2 ≠ 0) : DifferentiableAt ℂ rat1 u := by
  unfold rat1
  exact (((differentiableAt_id.pow 10).const_mul 2).add (differentiableAt_const 1)).neg.div
    ((differentiableAt_id.pow 10).add (differentiableAt_const 2)) hd

def chartTarget0 (v₀ : ℂ) : Set ℂ :=
  { u | 2 * u ^ 10 + 1 ≠ 0 ∧ rat0 u ∈ ball (v₀ ^ 10) (‖v₀‖ ^ 10) ∧
    ‖tenthRoot v₀ (rat0 u) - v₀‖ < ‖v₀‖ / 12 }

def chartTarget1 (v₀ : ℂ) : Set ℂ :=
  { u | u ^ 10 + 2 ≠ 0 ∧ rat1 u ∈ ball (v₀ ^ 10) (‖v₀‖ ^ 10) ∧
    ‖tenthRoot v₀ (rat1 u) - v₀‖ < ‖v₀‖ / 12 }

lemma isOpen_chartTarget0 {v₀ : ℂ} (hv₀ : v₀ ≠ 0) : IsOpen (chartTarget0 v₀) := by
  rw [isOpen_iff_mem_nhds]
  intro u ⟨hd, hb, hcl⟩
  have hcr := (differentiableAt_rat0 hd).continuousAt
  have hcg := (differentiableAt_tenthRoot hv₀ hb).continuousAt.comp hcr
  filter_upwards [(isOpen_compl_singleton.preimage
      (f := fun z : ℂ => 2 * z ^ 10 + 1) (by fun_prop)).mem_nhds hd,
    hcr.preimage_mem_nhds (isOpen_ball.mem_nhds hb),
    ((hcg.sub continuousAt_const).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hcl)]
    with z h1 h2 h3 using ⟨h1, h2, h3⟩

lemma isOpen_chartTarget1 {v₀ : ℂ} (hv₀ : v₀ ≠ 0) : IsOpen (chartTarget1 v₀) := by
  rw [isOpen_iff_mem_nhds]
  intro u ⟨hd, hb, hcl⟩
  have hcr := (differentiableAt_rat1 hd).continuousAt
  have hcg := (differentiableAt_tenthRoot hv₀ hb).continuousAt.comp hcr
  filter_upwards [(isOpen_compl_singleton.preimage
      (f := fun z : ℂ => z ^ 10 + 2) (by fun_prop)).mem_nhds hd,
    hcr.preimage_mem_nhds (isOpen_ball.mem_nhds hb),
    ((hcg.sub continuousAt_const).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hcl)]
    with z h1 h2 h3 using ⟨h1, h2, h3⟩

noncomputable def mkChart0 (v₀ : ℂ) (hv₀ : v₀ ≠ 0) : OpenPartialHomeomorph XTilde ℂ where
  toFun x := unSome x.1.1
  invFun u :=
    open scoped Classical in
    if hu : u ∈ chartTarget0 v₀ then
      ⟨((u : OnePoint ℂ), (tenthRoot v₀ (rat0 u) : OnePoint ℂ)),
        (poly0_iff_eq_rat0 hu.1).mpr (tenthRoot_pow hv₀ hu.2.1)⟩
    else basePt
  source := { x : XTilde | ∃ u v : ℂ, x.1 = ((u : OnePoint ℂ), (v : OnePoint ℂ)) ∧
    u ∈ chartTarget0 v₀ ∧ ‖v - v₀‖ < ‖v₀‖ / 12 }
  target := chartTarget0 v₀
  map_source' := by rintro x ⟨u, v, hx, hu, _⟩; simp [hx, unSome, hu]
  map_target' := by
    intro u hu; exact ⟨u, tenthRoot v₀ (rat0 u), by simp [hu], hu, hu.2.2⟩
  left_inv' := by
    rintro ⟨q, hq⟩ ⟨u, v, rfl, hu, hv⟩
    apply Subtype.ext
    simp only [unSome, hu, ↓reduceDIte, Prod.mk.injEq, true_and]
    exact congrArg OnePoint.some (eq_of_pow_ten_eq_near hv₀
      ((tenthRoot_pow hv₀ hu.2.1).trans ((poly0_iff_eq_rat0 hu.1).mp hq).symm) hu.2.2 hv)
  right_inv' := by intro u hu; simp [hu, unSome]
  open_source := by
    let emb : ℂ × ℂ → OnePoint ℂ × OnePoint ℂ := fun q => (q.1, q.2)
    have hemb : IsOpenEmbedding emb :=
      OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
    have hW := hemb.isOpenMap (chartTarget0 v₀ ×ˢ ball v₀ (‖v₀‖ / 12))
      ((isOpen_chartTarget0 hv₀).prod isOpen_ball)
    convert hW.preimage (continuous_subtype_val : Continuous (Subtype.val : XTilde → _)) using 1
    ext x
    constructor
    · rintro ⟨u, v, hx, hu, hv⟩; exact ⟨(u, v), ⟨hu, by simpa [dist_eq_norm] using hv⟩, hx.symm⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hx⟩; exact ⟨u, v, hx.symm, hu, by simpa [dist_eq_norm] using hv⟩
  open_target := isOpen_chartTarget0 hv₀
  continuousOn_toFun := by
    rintro x ⟨u, v, hx, _, _⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hc1 : ContinuousAt (fun y : XTilde => y.1.1) x :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have hc2 : ContinuousAt unSome x.1.1 := by rw [hx]; exact continuousAt_unSome u
    exact ContinuousAt.comp (g := unSome) hc2 hc1
  continuousOn_invFun := by
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    have hca : ContinuousAt (fun z : ℂ =>
        ((z : OnePoint ℂ), (tenthRoot v₀ (rat0 z) : OnePoint ℂ))) u :=
      OnePoint.continuous_coe.continuousAt.prodMk (OnePoint.continuous_coe.continuousAt.comp
        ((differentiableAt_tenthRoot hv₀ hu.2.1).continuousAt.comp
          (differentiableAt_rat0 hu.1).continuousAt))
    rw [IsInducing.subtypeVal.continuousAt_iff, ContinuousAt]
    have hca' : Tendsto (fun z : ℂ =>
        ((z : OnePoint ℂ), (tenthRoot v₀ (rat0 z) : OnePoint ℂ))) (nhds u)
        (nhds ((u : OnePoint ℂ), (tenthRoot v₀ (rat0 u) : OnePoint ℂ))) := hca
    simp only [Function.comp_apply, dif_pos hu]
    refine hca'.congr' ?_
    filter_upwards [(isOpen_chartTarget0 hv₀).mem_nhds hu] with z hz
    simp [hz]

noncomputable def mkChart1 (v₀ : ℂ) (hv₀ : v₀ ≠ 0) : OpenPartialHomeomorph XTilde ℂ where
  toFun x := unSome (invCP1 x.1.1)
  invFun u :=
    open scoped Classical in
    if hu : u ∈ chartTarget1 v₀ then
      ⟨(invCP1 (u : OnePoint ℂ), (tenthRoot v₀ (rat1 u) : OnePoint ℂ)),
        (mem_XSet_inv_fst_iff u _).mpr ((poly1_iff_eq_rat1 hu.1).mpr (tenthRoot_pow hv₀ hu.2.1))⟩
    else basePt
  source := { x : XTilde | ∃ u v : ℂ, x.1 = (invCP1 (u : OnePoint ℂ), (v : OnePoint ℂ)) ∧
    u ∈ chartTarget1 v₀ ∧ ‖v - v₀‖ < ‖v₀‖ / 12 }
  target := chartTarget1 v₀
  map_source' := by rintro x ⟨u, v, hx, hu, _⟩; simp [hx, unSome, hu]
  map_target' := by
    intro u hu; exact ⟨u, tenthRoot v₀ (rat1 u), by simp [hu], hu, hu.2.2⟩
  left_inv' := by
    rintro ⟨q, hq⟩ ⟨u, v, rfl, hu, hv⟩
    apply Subtype.ext
    simp only [invCP1_apply_apply, unSome, hu, ↓reduceDIte, Prod.mk.injEq, true_and]
    have hp1 : poly1 u v = 0 := (mem_XSet_inv_fst_iff u v).mp hq
    exact congrArg OnePoint.some (eq_of_pow_ten_eq_near hv₀
      ((tenthRoot_pow hv₀ hu.2.1).trans ((poly1_iff_eq_rat1 hu.1).mp hp1).symm) hu.2.2 hv)
  right_inv' := by intro u hu; simp [hu, unSome]
  open_source := by
    let emb : ℂ × ℂ → OnePoint ℂ × OnePoint ℂ := fun q => (invCP1 q.1, q.2)
    have hemb : IsOpenEmbedding emb :=
      (invCP1.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).prodMap
        OnePoint.isOpenEmbedding_coe
    have hW := hemb.isOpenMap (chartTarget1 v₀ ×ˢ ball v₀ (‖v₀‖ / 12))
      ((isOpen_chartTarget1 hv₀).prod isOpen_ball)
    convert hW.preimage (continuous_subtype_val : Continuous (Subtype.val : XTilde → _)) using 1
    ext x
    constructor
    · rintro ⟨u, v, hx, hu, hv⟩; exact ⟨(u, v), ⟨hu, by simpa [dist_eq_norm] using hv⟩, hx.symm⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hx⟩; exact ⟨u, v, hx.symm, hu, by simpa [dist_eq_norm] using hv⟩
  open_target := isOpen_chartTarget1 hv₀
  continuousOn_toFun := by
    rintro x ⟨u, v, hx, _, _⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hc1 : ContinuousAt (fun y : XTilde => invCP1 y.1.1) x :=
      (invCP1.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousAt
    have hc2 : ContinuousAt unSome (invCP1 x.1.1) := by
      rw [hx, invCP1_apply_apply]; exact continuousAt_unSome u
    exact ContinuousAt.comp (g := unSome) hc2 hc1
  continuousOn_invFun := by
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    have hca : ContinuousAt (fun z : ℂ =>
        (invCP1 (z : OnePoint ℂ), (tenthRoot v₀ (rat1 z) : OnePoint ℂ))) u :=
      (invCP1.continuous.continuousAt.comp OnePoint.continuous_coe.continuousAt).prodMk
        (OnePoint.continuous_coe.continuousAt.comp
          ((differentiableAt_tenthRoot hv₀ hu.2.1).continuousAt.comp
            (differentiableAt_rat1 hu.1).continuousAt))
    rw [IsInducing.subtypeVal.continuousAt_iff, ContinuousAt]
    have hca' : Tendsto (fun z : ℂ =>
        (invCP1 (z : OnePoint ℂ), (tenthRoot v₀ (rat1 z) : OnePoint ℂ))) (nhds u)
        (nhds (invCP1 (u : OnePoint ℂ), (tenthRoot v₀ (rat1 u) : OnePoint ℂ))) := hca
    simp only [Function.comp_apply, dif_pos hu]
    refine hca'.congr' ?_
    filter_upwards [(isOpen_chartTarget1 hv₀).mem_nhds hu] with z hz
    simp [hz]

lemma mkChart0_symm_val {v₀ u : ℂ} (hv : v₀ ≠ 0) (hu : u ∈ chartTarget0 v₀) :
    ((mkChart0 v₀ hv).symm u).1 = ((u : OnePoint ℂ), (tenthRoot v₀ (rat0 u) : OnePoint ℂ)) :=
  open scoped Classical in congrArg Subtype.val (dif_pos (c := u ∈ chartTarget0 v₀) hu)

lemma mkChart1_symm_val {v₀ u : ℂ} (hv : v₀ ≠ 0) (hu : u ∈ chartTarget1 v₀) :
    ((mkChart1 v₀ hv).symm u).1 =
      (invCP1 (u : OnePoint ℂ), (tenthRoot v₀ (rat1 u) : OnePoint ℂ)) :=
  open scoped Classical in congrArg Subtype.val (dif_pos (c := u ∈ chartTarget1 v₀) hu)

lemma mem_mkChart0_self {u v : ℂ} (hp : poly0 u v = 0) (hv : v ≠ 0) :
    (⟨((u : OnePoint ℂ), (v : OnePoint ℂ)), hp⟩ : XTilde) ∈ (mkChart0 v hv).source := by
  have hd := two_pow_add_one_ne_zero_of_poly0 hp
  have hr : rat0 u = v ^ 10 := ((poly0_iff_eq_rat0 hd).mp hp).symm
  refine ⟨u, v, rfl, ⟨hd, ?_, ?_⟩, by
    rw [sub_self, norm_zero]; exact div_pos (norm_pos_iff.mpr hv) (by norm_num)⟩
  · rw [hr]; exact mem_ball_self (pow_pos (norm_pos_iff.mpr hv) 10)
  · rw [hr, tenthRoot_self hv, sub_self, norm_zero]
    exact div_pos (norm_pos_iff.mpr hv) (by norm_num)

lemma mem_mkChart1_zero {v : ℂ} (hv : 2 * v ^ 10 + 1 = 0) (hv0 : v ≠ 0) :
    (⟨(none, (v : OnePoint ℂ)), hv⟩ : XTilde) ∈ (mkChart1 v hv0).source := by
  have hd : (0 : ℂ) ^ 10 + 2 ≠ 0 := by norm_num
  have hp1 : poly1 0 v = 0 := by simpa [poly1] using hv
  have hr : rat1 0 = v ^ 10 := ((poly1_iff_eq_rat1 hd).mp hp1).symm
  refine ⟨0, v, by rw [invCP1_zero]; rfl, ⟨hd, ?_, ?_⟩, by
    rw [sub_self, norm_zero]; exact div_pos (norm_pos_iff.mpr hv0) (by norm_num)⟩
  · rw [hr]; exact mem_ball_self (pow_pos (norm_pos_iff.mpr hv0) 10)
  · rw [hr, tenthRoot_self hv0, sub_self, norm_zero]
    exact div_pos (norm_pos_iff.mpr hv0) (by norm_num)

/- Every chart in our atlas is one of the 4 standard coordinate charts. -/
inductive GoodChart : OpenPartialHomeomorph XTilde ℂ → Prop
  | c0 (v₀ : ℂ) (hv : v₀ ≠ 0) : GoodChart (mkChart0 v₀ hv)
  | c0s (v₀ : ℂ) (hv : v₀ ≠ 0) : GoodChart (swapXTilde.transOpenPartialHomeomorph (mkChart0 v₀ hv))
  | c1 (v₀ : ℂ) (hv : v₀ ≠ 0) : GoodChart (mkChart1 v₀ hv)
  | c1s (v₀ : ℂ) (hv : v₀ ≠ 0) : GoodChart (swapXTilde.transOpenPartialHomeomorph (mkChart1 v₀ hv))

lemma chart_u_ne {u v : ℂ} (hp : poly0 u v = 0) (hv : ¬v ≠ 0) : u ≠ 0 := by
  intro h0; rw [not_not.mp hv, h0] at hp; norm_num [poly0] at hp

lemma chart_inf_ne {w : ℂ} (hp : 2 * w ^ 10 + 1 = 0) : w ≠ 0 := by
  intro h0; simp [h0] at hp

noncomputable def chartOfXTilde : XTilde → OpenPartialHomeomorph XTilde ℂ
  | ⟨(some u, some v), hp⟩ =>
    open scoped Classical in
    if hv : v ≠ 0 then mkChart0 v hv
    else swapXTilde.transOpenPartialHomeomorph (mkChart0 u (chart_u_ne hp hv))
  | ⟨(none, some v), hp⟩ => mkChart1 v (chart_inf_ne hp)
  | ⟨(some u, none), hp⟩ => swapXTilde.transOpenPartialHomeomorph (mkChart1 u (chart_inf_ne hp))
  | ⟨(none, none), hp⟩ => False.elim hp

lemma chartOfXTilde_good (x : XTilde) : GoodChart (chartOfXTilde x) := by
  rcases x with ⟨⟨_ | u, _ | v⟩, hp⟩
  · exact hp.elim
  · exact GoodChart.c1 v (chart_inf_ne hp)
  · exact GoodChart.c1s u (chart_inf_ne hp)
  · by_cases hv : v ≠ 0
    · dsimp only [chartOfXTilde]; rw [dif_pos hv]; exact GoodChart.c0 v hv
    · dsimp only [chartOfXTilde]; rw [dif_neg hv]; exact GoodChart.c0s u (chart_u_ne hp hv)

lemma mem_chartOfXTilde (x : XTilde) : x ∈ (chartOfXTilde x).source := by
  rcases x with ⟨⟨_ | u, _ | v⟩, hp⟩
  · exact hp.elim
  · exact mem_mkChart1_zero hp (chart_inf_ne hp)
  · exact mem_mkChart1_zero hp (chart_inf_ne hp)
  · by_cases hv : v ≠ 0
    · dsimp only [chartOfXTilde]; rw [dif_pos hv]; exact mem_mkChart0_self hp hv
    · dsimp only [chartOfXTilde]; rw [dif_neg hv]
      exact mem_mkChart0_self (mem_XSet_swap hp) (chart_u_ne hp hv)

/- Helper: holomorphicity of each coordinate projection on any `GoodChart`. -/
lemma proj_diffAt_of_map {f : ℂ → OnePoint ℂ} {z : ℂ}
    (hf : (∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧ f =ᶠ[nhds z] fun w => (g w : OnePoint ℂ)) ∨
          (∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
            f =ᶠ[nhds z] fun w => invCP1 (g w : OnePoint ℂ))) :
    (∀ u : ℂ, f z = (u : OnePoint ℂ) → DifferentiableAt ℂ (fun w => unSome (f w)) z) ∧
    (∀ u : ℂ, f z = invCP1 (u : OnePoint ℂ) →
      DifferentiableAt ℂ (fun w => unSome (invCP1 (f w))) z) := by
  have aux : ∀ {g : ℂ → ℂ}, DifferentiableAt ℂ g z → ∀ u : ℂ,
      invCP1 (g z : OnePoint ℂ) = (u : OnePoint ℂ) →
      DifferentiableAt ℂ (fun w => unSome (invCP1 (g w : OnePoint ℂ))) z := by
    intro g hg u hgu
    have hgz : g z ≠ 0 := by
      intro h0; rw [h0, invCP1_zero] at hgu; exact nomatch hgu
    refine (DifferentiableAt.comp z (differentiableAt_inv_iff.mpr hgz) hg).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hgz)]
      with w (hw : g w ≠ 0)
    simp [invCP1_coe_ne hw, unSome]
  rcases hf with ⟨g, hg, hfeq⟩ | ⟨g, hg, hfeq⟩
  · refine ⟨fun _ _ => hg.congr_of_eventuallyEq (hfeq.mono fun w hw => by simp [hw, unSome]),
      fun u hu => (aux hg u ?_).congr_of_eventuallyEq
        (hfeq.mono fun w hw => by simp [hw])⟩
    have h0 : f z = (g z : OnePoint ℂ) := hfeq.self_of_nhds
    rw [← h0, hu, invCP1_apply_apply]
  · refine ⟨fun u hu => (aux hg u (hfeq.self_of_nhds.symm.trans hu)).congr_of_eventuallyEq
        (hfeq.mono fun w hw => by simp [hw]),
      fun _ _ => hg.congr_of_eventuallyEq (hfeq.mono fun w hw => by simp [hw, unSome])⟩

lemma goodChart_inv_coords {e : OpenPartialHomeomorph XTilde ℂ} (he : GoodChart e)
    {z : ℂ} (hz : z ∈ e.target) :
    ((∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
        (fun w => (e.symm w).1.1) =ᶠ[nhds z] fun w => (g w : OnePoint ℂ)) ∨
      (∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
        (fun w => (e.symm w).1.1) =ᶠ[nhds z] fun w => invCP1 (g w : OnePoint ℂ))) ∧
    ((∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
        (fun w => (e.symm w).1.2) =ᶠ[nhds z] fun w => (g w : OnePoint ℂ)) ∨
      (∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
        (fun w => (e.symm w).1.2) =ᶠ[nhds z] fun w => invCP1 (g w : OnePoint ℂ))) := by
  cases he with
  | c0 v₀ hv =>
    have hzT : z ∈ chartTarget0 v₀ := hz
    rcases hzT with ⟨hz1, hz2, hz3⟩
    have hz0 : z ∈ chartTarget0 v₀ := ⟨hz1, hz2, hz3⟩
    have hmem : chartTarget0 v₀ ∈ nhds z := (isOpen_chartTarget0 hv).mem_nhds hz0
    have hd2 : DifferentiableAt ℂ (fun w => tenthRoot v₀ (rat0 w)) z :=
      DifferentiableAt.comp (g := tenthRoot v₀) z (differentiableAt_tenthRoot hv hz2)
        (differentiableAt_rat0 hz1)
    exact ⟨Or.inl ⟨id, differentiableAt_id, Filter.mem_of_superset hmem fun w hw =>
        congrArg Prod.fst (mkChart0_symm_val hv hw)⟩,
      Or.inl ⟨_, hd2, Filter.mem_of_superset hmem fun w hw =>
        congrArg Prod.snd (mkChart0_symm_val hv hw)⟩⟩
  | c0s v₀ hv =>
    have hzT : z ∈ chartTarget0 v₀ := hz
    rcases hzT with ⟨hz1, hz2, hz3⟩
    have hz0 : z ∈ chartTarget0 v₀ := ⟨hz1, hz2, hz3⟩
    have hmem : chartTarget0 v₀ ∈ nhds z := (isOpen_chartTarget0 hv).mem_nhds hz0
    have hd2 : DifferentiableAt ℂ (fun w => tenthRoot v₀ (rat0 w)) z :=
      DifferentiableAt.comp (g := tenthRoot v₀) z (differentiableAt_tenthRoot hv hz2)
        (differentiableAt_rat0 hz1)
    exact ⟨Or.inl ⟨_, hd2, Filter.mem_of_superset hmem fun w hw =>
        congrArg Prod.snd (mkChart0_symm_val hv hw)⟩,
      Or.inl ⟨id, differentiableAt_id, Filter.mem_of_superset hmem fun w hw =>
        congrArg Prod.fst (mkChart0_symm_val hv hw)⟩⟩
  | c1 v₀ hv =>
    have hzT : z ∈ chartTarget1 v₀ := hz
    rcases hzT with ⟨hz1, hz2, hz3⟩
    have hz0 : z ∈ chartTarget1 v₀ := ⟨hz1, hz2, hz3⟩
    have hmem : chartTarget1 v₀ ∈ nhds z := (isOpen_chartTarget1 hv).mem_nhds hz0
    have hd2 : DifferentiableAt ℂ (fun w => tenthRoot v₀ (rat1 w)) z :=
      DifferentiableAt.comp (g := tenthRoot v₀) z (differentiableAt_tenthRoot hv hz2)
        (differentiableAt_rat1 hz1)
    exact ⟨Or.inr ⟨id, differentiableAt_id, Filter.mem_of_superset hmem fun w hw =>
        congrArg Prod.fst (mkChart1_symm_val hv hw)⟩,
      Or.inl ⟨_, hd2, Filter.mem_of_superset hmem fun w hw =>
        congrArg Prod.snd (mkChart1_symm_val hv hw)⟩⟩
  | c1s v₀ hv =>
    have hzT : z ∈ chartTarget1 v₀ := hz
    rcases hzT with ⟨hz1, hz2, hz3⟩
    have hz0 : z ∈ chartTarget1 v₀ := ⟨hz1, hz2, hz3⟩
    have hmem : chartTarget1 v₀ ∈ nhds z := (isOpen_chartTarget1 hv).mem_nhds hz0
    have hd2 : DifferentiableAt ℂ (fun w => tenthRoot v₀ (rat1 w)) z :=
      DifferentiableAt.comp (g := tenthRoot v₀) z (differentiableAt_tenthRoot hv hz2)
        (differentiableAt_rat1 hz1)
    exact ⟨Or.inl ⟨_, hd2, Filter.mem_of_superset hmem fun w hw =>
        congrArg Prod.snd (mkChart1_symm_val hv hw)⟩,
      Or.inr ⟨id, differentiableAt_id, Filter.mem_of_superset hmem fun w hw =>
        congrArg Prod.fst (mkChart1_symm_val hv hw)⟩⟩

lemma goodChart_toFun_diffAt {e' : OpenPartialHomeomorph XTilde ℂ} (he' : GoodChart e')
    {f : ℂ → XTilde} {z : ℂ} (hfz : f z ∈ e'.source)
    (hc1 : (∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
        (fun w => (f w).1.1) =ᶠ[nhds z] fun w => (g w : OnePoint ℂ)) ∨
      (∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
        (fun w => (f w).1.1) =ᶠ[nhds z] fun w => invCP1 (g w : OnePoint ℂ)))
    (hc2 : (∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
        (fun w => (f w).1.2) =ᶠ[nhds z] fun w => (g w : OnePoint ℂ)) ∨
      (∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
        (fun w => (f w).1.2) =ᶠ[nhds z] fun w => invCP1 (g w : OnePoint ℂ))) :
    DifferentiableAt ℂ (fun w => e' (f w)) z := by
  cases he' with
  | c0 v₀ hv =>
    rcases hfz with ⟨u, _, hu, _, _⟩
    exact (proj_diffAt_of_map hc1).1 u (congrArg Prod.fst hu)
  | c0s v₀ hv =>
    rcases hfz with ⟨u, _, hu, _, _⟩
    exact (proj_diffAt_of_map hc2).1 u (congrArg Prod.fst hu)
  | c1 v₀ hv =>
    rcases hfz with ⟨u, _, hu, _, _⟩
    exact (proj_diffAt_of_map hc1).2 u (congrArg Prod.fst hu)
  | c1s v₀ hv =>
    rcases hfz with ⟨u, _, hu, _, _⟩
    exact (proj_diffAt_of_map hc2).2 u (congrArg Prod.fst hu)

lemma goodChart_transition {e e' : OpenPartialHomeomorph XTilde ℂ}
    (he : GoodChart e) (he' : GoodChart e') :
    ContDiffOn ℂ ω (e' ∘ e.symm) (e.symm ⁻¹' e'.source ∩ e.target) := by
  have hopen : IsOpen (e.symm ⁻¹' e'.source ∩ e.target) :=
    by simpa [inter_comm] using
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source
  refine DifferentiableOn.contDiffOn (fun z hz => ?_) hopen
  obtain ⟨hc1, hc2⟩ := goodChart_inv_coords he hz.2
  exact (goodChart_toFun_diffAt he' hz.1 hc1 hc2).differentiableWithinAt

noncomputable instance instChartedXTilde : ChartedSpace ℂ XTilde where
  atlas := { e | GoodChart e }
  chartAt := chartOfXTilde
  mem_chart_source := mem_chartOfXTilde
  chart_mem_atlas := chartOfXTilde_good

instance instManifoldXTilde : IsManifold 𝓘(ℂ, ℂ) ω XTilde := by
  refine @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ (@HasGroupoid.mk _ _ _ _ _ _ ?_)
  intro e e' he he'
  exact mem_groupoid_of_pregroupoid.mpr ⟨by
    exact (goodChart_transition he he').mono fun _ hz => ⟨hz.1.2, hz.1.1⟩, by
    exact (goodChart_transition he' he).mono fun _ hz => ⟨hz.1.2, hz.1.1⟩⟩

/-! ### 4. Maximum modulus principle and connectedness of `XTilde` -/

lemma holo_const_on_compact {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] {f : M → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) (x y : M) : f x = f y := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    (continuous_norm.comp hf.continuous).continuousOn
  suffices h : ∀ z : M, f z = f x₀ by rw [h x, h y]
  let S : Set M := { z | f z = f x₀ }
  have hcl : IsClosed S := isClosed_eq hf.continuous continuous_const
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z (hz : f z = f x₀)
    let e := chartAt ℂ z
    have hzt : e z ∈ e.target := e.map_source (mem_chart_source ℂ z)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e z) hzt
    have hdiff : DifferentiableOn ℂ (f ∘ e.symm) (ball (e z) r) := by
      intro w hw
      have hws : e.symm w ∈ e.source := e.map_target (hball hw)
      have he_symm : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm w :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := z)).mdifferentiableOn
          (by simp) w (hball hw) |>.mdifferentiableAt (e.open_target.mem_nhds (hball hw))
      have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f ∘ e.symm) w :=
        MDifferentiableAt.comp w (hf (e.symm w)) he_symm
      exact (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
        hmd.mdifferentiableWithinAt).mono (subset_univ _)
    have hmax : IsMaxOn (norm ∘ (f ∘ e.symm)) (ball (e z) r) (e z) := by
      intro w _
      simp only [Function.comp_apply, e.left_inv (mem_chart_source ℂ z), hz]
      exact hx₀ (mem_univ _)
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (e z) r).isPreconnected isOpen_ball hdiff (mem_ball_self hr) hmax
    have hnhds : e.source ∩ e ⁻¹' ball (e z) r ∈ nhds z :=
      (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ z, mem_ball_self hr⟩
    filter_upwards [hnhds] with a ⟨has, hab⟩
    have := heq hab
    simp only [Function.comp_apply, Function.const_apply, e.left_inv has,
      e.left_inv (mem_chart_source ℂ z), hz] at this
    exact this
  have huniv : S = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨x₀, rfl⟩
  intro z; have : z ∈ S := by rw [huniv]; trivial
  exact this

lemma isPreconnected_compl_finite (F : Set ℂ) (hF : F.Finite) : IsPreconnected Fᶜ := by
  have hneF : Fᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact Set.infinite_univ (h ▸ hF)
  intro U V hU hV hsub ⟨x₀, hx₀, hx₀U⟩ ⟨y, hy, hyV⟩
  have join : ∀ a ∈ Fᶜ, ∀ b ∈ Fᶜ, JoinedIn Fᶜ a b := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; exact JoinedIn.refl ha
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    let m : ℝ → ℂ := fun t => (a + b) / 2 + (t : ℂ) * (I * (b - a))
    have hinj1 : ∀ p ∈ F,
        { t : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, (1 - (s : ℂ)) * a + s * m t = p }.Subsingleton := by
      intro p hp t₁ ⟨s₁, hs₁, h₁⟩ t₂ ⟨s₂, hs₂, h₂⟩
      have hs₁0 : s₁ ≠ 0 := by rintro rfl; simp at h₁; exact ha (h₁ ▸ hp)
      have hs₂0 : s₂ ≠ 0 := by rintro rfl; simp at h₂; exact ha (h₂ ▸ hp)
      have hdiv1 : (p - a) / (b - a) = (s₁ : ℂ) * (1 / 2 + (t₁ : ℂ) * I) := by
        rw [div_eq_iff hne]; linear_combination -h₁
      have hdiv2 : (p - a) / (b - a) = (s₂ : ℂ) * (1 / 2 + (t₂ : ℂ) * I) := by
        rw [div_eq_iff hne]; linear_combination -h₂
      have heq12 := hdiv1.symm.trans hdiv2
      have hre : s₁ * (1 / 2) = s₂ * (1 / 2) := by
        have := congrArg Complex.re heq12
        simpa [mul_re, add_re] using this
      have hss : s₁ = s₂ := by linarith
      subst hss
      have him : t₁ = t₂ := by
        have h2 := mul_left_cancel₀ (ofReal_ne_zero.mpr hs₁0) heq12
        have := congrArg Complex.im h2
        simpa [add_im] using this
      exact him
    have hinj2 : ∀ p ∈ F,
        { t : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, (1 - (s : ℂ)) * m t + s * b = p }.Subsingleton := by
      intro p hp t₁ ⟨s₁, hs₁, h₁⟩ t₂ ⟨s₂, hs₂, h₂⟩
      have hs₁1 : 1 - s₁ ≠ 0 := by
        intro h0; have : s₁ = 1 := by linarith
        subst this; simp at h₁; exact hb (h₁ ▸ hp)
      have hs₂1 : 1 - s₂ ≠ 0 := by
        intro h0; have : s₂ = 1 := by linarith
        subst this; simp at h₂; exact hb (h₂ ▸ hp)
      have hdiv1 : (b - p) / (b - a) = ((1 - s₁ : ℝ) : ℂ) * (1 / 2 - (t₁ : ℂ) * I) := by
        push_cast; rw [div_eq_iff hne]; linear_combination h₁
      have hdiv2 : (b - p) / (b - a) = ((1 - s₂ : ℝ) : ℂ) * (1 / 2 - (t₂ : ℂ) * I) := by
        push_cast; rw [div_eq_iff hne]; linear_combination h₂
      have heq12 := hdiv1.symm.trans hdiv2
      have hre : (1 - s₁) * (1 / 2) = (1 - s₂) * (1 / 2) := by
        have := congrArg Complex.re heq12
        simpa [mul_re, sub_re] using this
      have hss : s₁ = s₂ := by linarith
      subst hss
      have h2 := mul_left_cancel₀ (ofReal_ne_zero.mpr hs₁1) heq12
      have him := congrArg Complex.im h2
      simpa [sub_im] using him
    let badT := (⋃ p ∈ F, { t : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, (1 - (s : ℂ)) * a + s * m t = p }) ∪
      (⋃ p ∈ F, { t : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, (1 - (s : ℂ)) * m t + s * b = p })
    have hbadFin : badT.Finite :=
      (hF.biUnion fun p hp => (hinj1 p hp).finite).union
        (hF.biUnion fun p hp => (hinj2 p hp).finite)
    have hneT : badTᶜ.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      exact Set.infinite_univ (h ▸ hbadFin)
    obtain ⟨t, ht⟩ := hneT
    rw [mem_compl_iff, mem_union, not_or] at ht
    have j1 : JoinedIn Fᶜ a (m t) := by
      refine ⟨{ toFun := fun s => (1 - ((s : ℝ) : ℂ)) * a + (s : ℝ) * m t
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun s hs => ?_⟩
      exact ht.1 (mem_iUnion₂.mpr ⟨_, hs, s.1, s.2, rfl⟩)
    have j2 : JoinedIn Fᶜ (m t) b := by
      refine ⟨{ toFun := fun s => (1 - ((s : ℝ) : ℂ)) * m t + (s : ℝ) * b
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun s hs => ?_⟩
      exact ht.2 (mem_iUnion₂.mpr ⟨_, hs, s.1, s.2, rfl⟩)
    exact j1.trans j2
  obtain ⟨γ, hγ⟩ := join x₀ hx₀ y hy
  have hpc : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  obtain ⟨z, ⟨t, rfl⟩, hzU, hzV⟩ := hpc U V hU hV
    (by rintro _ ⟨t, rfl⟩; exact hsub (hγ t)) ⟨x₀, ⟨0, γ.source⟩, hx₀U⟩ ⟨y, ⟨1, γ.target⟩, hyV⟩
  exact ⟨γ t, hγ t, hzU, hzV⟩

noncomputable def xi10 : ℂ := exp (2 * ↑Real.pi * I / 10)

lemma xi10_pow_ten : xi10 ^ 10 = 1 := by
  unfold xi10
  rw [← exp_nat_mul,
    show (10 : ℕ) * (2 * ↑Real.pi * I / 10) = 2 * ↑Real.pi * I by push_cast; ring,
    exp_two_pi_mul_I]

lemma norm_xi10 : ‖xi10‖ = 1 := by
  unfold xi10
  rw [show (2 * ↑Real.pi * I / 10 : ℂ) = ((2 * Real.pi / 10 : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

lemma pow_ten_eq_one_iff (z : ℂ) : z ^ 10 = 1 ↔ ∃ k ∈ Finset.range 10, z = xi10 ^ k := by
  constructor
  · intro hz
    let P : Polynomial ℂ := Polynomial.X ^ 10 - 1
    have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1
    let S : Finset ℂ := (Finset.range 10).image (fun k => xi10 ^ k)
    have hinj : Set.InjOn (fun k : ℕ => xi10 ^ k) (Finset.range 10) := by
      intro a ha b hb (hab : xi10 ^ a = xi10 ^ b)
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      unfold xi10 at hab
      simp only [← exp_nat_mul] at hab
      rw [exp_eq_exp_iff_exists_int] at hab
      rcases hab with ⟨m, hm⟩
      have h1 : ((a : ℂ) - b) = 10 * (m : ℂ) := by
        have hpi : (2 * ↑Real.pi * I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
        apply mul_right_cancel₀ hpi
        linear_combination 10 * hm
      have h2 : (a : ℤ) - b = 10 * m := by exact_mod_cast h1
      omega
    have hcard : S.card = 10 := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub' : S ⊆ P.roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm k 10, pow_mul, xi10_pow_ten, one_pow, sub_self]
    have hdeg : P.roots.toFinset.card ≤ 10 :=
      le_trans (Multiset.toFinset_card_le _)
        (le_trans (Polynomial.card_roots' P)
          (le_of_eq (Polynomial.natDegree_X_pow_sub_C (n := 10) (r := (1 : ℂ)))))
    have heq : S = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub' (by omega)
    have hmem : z ∈ S := by
      rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      simp [P, hz]
    rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, _, rfl⟩
    rw [← pow_mul, mul_comm k 10, pow_mul, xi10_pow_ten, one_pow]

lemma finite_pow_ten_eq (c : ℂ) : { u : ℂ | u ^ 10 = c }.Finite := by
  let P : Polynomial ℂ := Polynomial.X ^ 10 - Polynomial.C c
  have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) c
  refine P.roots.toFinset.finite_toSet.subset ?_
  intro u (hu : u ^ 10 = c)
  simp [Polynomial.mem_roots hP, P, hu]

instance instConnectedXTilde : ConnectedSpace XTilde := by
  refine @ConnectedSpace.mk XTilde _ ⟨?_⟩ ⟨basePt⟩
  let C : Set XTilde := connectedComponent basePt
  suffices hC : C = univ by
    rw [← hC]; exact isPreconnected_connectedComponent
  have sub_cc : ∀ {S : Set XTilde}, IsPreconnected S → ∀ {a b : XTilde},
      a ∈ S → a ∈ C → b ∈ S → b ∈ C := by
    intro S hS a b ha haC hb
    have hca : connectedComponent a = C := (connectedComponent_eq haC).symm
    rw [← hca]; exact IsPreconnected.subset_connectedComponent hS ha hb
  let Bad : Set ℂ := { u : ℂ | u ^ 10 = -(1 / 2 : ℂ) } ∪ { u : ℂ | u ^ 10 = -2 }
  have hBadFin : Bad.Finite := (finite_pow_ten_eq _).union (finite_pow_ten_eq _)
  have mem_Bad_iff : ∀ u : ℂ, u ∈ Bad ↔ 2 * u ^ 10 + 1 = 0 ∨ u ^ 10 + 2 = 0 := by
    intro u; exact ⟨fun h => h.elim (fun h1 => Or.inl (by
        have e1 : u ^ 10 = -(1 / 2 : ℂ) := h1; linear_combination 2 * e1))
      (fun h2 => Or.inr (by have e2 : u ^ 10 = -2 := h2; linear_combination e2)),
      fun h => h.elim (fun h1 => Or.inl (show u ^ 10 = -(1 / 2 : ℂ) by
        linear_combination (1 / 2 : ℂ) * h1))
      (fun h2 => Or.inr (show u ^ 10 = -2 by linear_combination h2))⟩
  have rat0_ne : ∀ u ∉ Bad, 2 * u ^ 10 + 1 ≠ 0 ∧ rat0 u ≠ 0 := by
    intro u hu
    rw [mem_Bad_iff, not_or] at hu
    exact ⟨hu.1, div_ne_zero (neg_ne_zero.mpr hu.2) hu.1⟩
  -- Step 1: find one `u₁ ∉ Bad` whose entire 10-point fiber lies in `C`.
  have h0T : (0 : ℂ) ∈ chartTarget0 baseU := by
    have hr0 : rat0 0 = baseU ^ 10 := by unfold rat0; simp [baseU_pow]
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [hr0]; exact mem_ball_self (pow_pos (norm_pos_iff.mpr baseU_ne_zero) 10)
    · rw [hr0, tenthRoot_self baseU_ne_zero, sub_self, norm_zero]
      exact div_pos (norm_pos_iff.mpr baseU_ne_zero) (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_chartTarget0 baseU_ne_zero) 0 h0T
  let v₁ : ℂ := ((min (ε / 2) (1 / 2) : ℝ) : ℂ)
  have hv₁_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  have hv₁_ne : v₁ ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hv₁_pos)
  have hv₁_norm : ‖v₁‖ < ε := by
    simp only [v₁, norm_real, Real.norm_of_nonneg hv₁_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let ev := swapXTilde.transOpenPartialHomeomorph (mkChart0 baseU baseU_ne_zero)
  have hball_in_C : ∀ v ∈ ball (0 : ℂ) ε, ev.symm v ∈ C := by
    have himg : IsPreconnected (ev.symm '' ball (0 : ℂ) ε) :=
      (convex_ball (0 : ℂ) ε).isPreconnected.image ev.symm
        (ev.continuousOn_symm.mono hball)
    have h0_eq : ev.symm 0 = basePt := by
      apply Subtype.ext
      have hr0 : rat0 0 = baseU ^ 10 := by unfold rat0; simp [baseU_pow]
      simp [ev, mkChart0, swapXTilde, h0T, hr0, tenthRoot_self baseU_ne_zero, basePt]
    intro v hv
    exact sub_cc himg ⟨0, mem_ball_self hε, rfl⟩ (h0_eq.symm ▸ mem_connectedComponent)
      ⟨v, hv, rfl⟩
  let u₁ : ℂ := tenthRoot baseU (rat0 v₁)
  have hv₁_T : v₁ ∈ chartTarget0 baseU := hball (mem_ball_zero_iff.mpr hv₁_norm)
  have hp_u₁v₁ : poly0 u₁ v₁ = 0 := by
    have : poly0 v₁ u₁ = 0 :=
      (poly0_iff_eq_rat0 hv₁_T.1).mpr (tenthRoot_pow baseU_ne_zero hv₁_T.2.1)
    exact mem_XSet_swap (q := ((v₁ : OnePoint ℂ), (u₁ : OnePoint ℂ))) this
  have hu₁_notBad : u₁ ∉ Bad := by
    rw [mem_Bad_iff, not_or]
    refine ⟨two_pow_add_one_ne_zero_of_poly0 hp_u₁v₁, fun h0 => ?_⟩
    have : (2 * u₁ ^ 10 + 1) * v₁ ^ 10 = 0 := by
      simp only [poly0] at hp_u₁v₁; linear_combination hp_u₁v₁ - h0
    exact pow_ne_zero 10 hv₁_ne
      ((mul_eq_zero.mp this).resolve_left (two_pow_add_one_ne_zero_of_poly0 hp_u₁v₁))
  have hu₁_fib : ∀ v : ℂ, ∀ h : poly0 u₁ v = 0,
      (⟨((u₁ : OnePoint ℂ), (v : OnePoint ℂ)), h⟩ : XTilde) ∈ C := by
    intro v hv
    have hd := (rat0_ne u₁ hu₁_notBad).1
    have hveq : (v / v₁) ^ 10 = 1 := by
      have hvp1 : v ^ 10 = rat0 u₁ := (poly0_iff_eq_rat0 hd).mp hv
      have hvp2 : v₁ ^ 10 = rat0 u₁ := (poly0_iff_eq_rat0 hd).mp hp_u₁v₁
      rw [div_pow, hvp1, hvp2]
      exact div_self (rat0_ne u₁ hu₁_notBad).2
    obtain ⟨k, _, hk⟩ := (pow_ten_eq_one_iff (v / v₁)).mp hveq
    have hv_eq : v = xi10 ^ k * v₁ := (div_eq_iff hv₁_ne).mp hk
    have hvk_ball : v ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, hv_eq, norm_mul, norm_pow, norm_xi10, one_pow, one_mul]
      exact hv₁_norm
    have hvk_pow : v ^ 10 = v₁ ^ 10 := by
      rw [hv_eq, mul_pow, ← pow_mul, mul_comm k 10, pow_mul, xi10_pow_ten, one_pow, one_mul]
    have hrat_eq : rat0 v = rat0 v₁ := by unfold rat0; rw [hvk_pow]
    convert hball_in_C v hvk_ball using 1
    apply Subtype.ext
    have hvT : v ∈ chartTarget0 baseU := hball hvk_ball
    change _ = ((mkChart0 baseU baseU_ne_zero).symm v).1.swap
    rw [mkChart0_symm_val baseU_ne_zero hvT, hrat_eq]; rfl
  -- Step 2: clopenness of the full-fiber locus on the connected set `Badᶜ`.
  let Good : Set ℂ := { u ∈ Badᶜ | ∀ v : ℂ, ∀ h : poly0 u v = 0,
    (⟨((u : OnePoint ℂ), (v : OnePoint ℂ)), h⟩ : XTilde) ∈ C }
  have local_sections : ∀ u₀ ∈ Badᶜ, ∃ δ > 0, ball u₀ δ ⊆ Badᶜ ∧
      ∃ g : ℕ → ℂ → XTilde, (∀ k, ContinuousOn (g k) (ball u₀ δ)) ∧
        (∀ k u, u ∈ ball u₀ δ → ∃ v : ℂ, (g k u).1 = ((u : OnePoint ℂ), (v : OnePoint ℂ))) ∧
        (∀ u ∈ ball u₀ δ, ∀ v : ℂ, ∀ h : poly0 u v = 0,
          ∃ k ∈ Finset.range 10, g k u = ⟨((u : OnePoint ℂ), (v : OnePoint ℂ)), h⟩) := by
    intro u₀ hu₀
    obtain ⟨hd₀, hr₀⟩ := rat0_ne u₀ hu₀
    let v₀ : ℂ := exp (log (rat0 u₀) / 10)
    have hv₀_pow : v₀ ^ 10 = rat0 u₀ := by
      unfold v₀
      rw [← exp_nat_mul,
        show (10 : ℕ) * (log (rat0 u₀) / 10) = log (rat0 u₀) by push_cast; ring,
        exp_log hr₀]
    have hv₀_ne : v₀ ≠ 0 := exp_ne_zero _
    have hp₀ : poly0 u₀ v₀ = 0 := (poly0_iff_eq_rat0 hd₀).mpr hv₀_pow
    have hu₀T : u₀ ∈ chartTarget0 v₀ := by
      refine ⟨hd₀, ?_, ?_⟩
      · rw [← hv₀_pow]; exact mem_ball_self (pow_pos (norm_pos_iff.mpr hv₀_ne) 10)
      · rw [← hv₀_pow, tenthRoot_self hv₀_ne, sub_self, norm_zero]
        exact div_pos (norm_pos_iff.mpr hv₀_ne) (by norm_num)
    have hop : IsOpen (Badᶜ ∩ chartTarget0 v₀) :=
      hBadFin.isClosed.isOpen_compl.inter (isOpen_chartTarget0 hv₀_ne)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hop u₀ ⟨hu₀, hu₀T⟩
    let g : ℕ → ℂ → XTilde := fun k u =>
      open scoped Classical in
      if hu : u ∈ chartTarget0 v₀ then
        ⟨((u : OnePoint ℂ), ((xi10 ^ k * tenthRoot v₀ (rat0 u) : ℂ) : OnePoint ℂ)),
          (poly0_iff_eq_rat0 hu.1).mpr (by
            rw [mul_pow, ← pow_mul, mul_comm k 10, pow_mul, xi10_pow_ten, one_pow, one_mul,
              tenthRoot_pow hv₀_ne hu.2.1])⟩
      else basePt
    refine ⟨δ, hδ, fun u hu => (hδsub hu).1, g, ?_, ?_, ?_⟩
    · intro k u hu
      have huT : u ∈ chartTarget0 v₀ := (hδsub hu).2
      refine ContinuousAt.continuousWithinAt ?_
      rw [IsInducing.subtypeVal.continuousAt_iff, ContinuousAt]
      have hca : Tendsto (fun z : ℂ =>
          ((z : OnePoint ℂ), ((xi10 ^ k * tenthRoot v₀ (rat0 z) : ℂ) : OnePoint ℂ))) (nhds u)
          (nhds ((u : OnePoint ℂ), ((xi10 ^ k * tenthRoot v₀ (rat0 u) : ℂ) : OnePoint ℂ))) :=
        OnePoint.continuous_coe.continuousAt.prodMk (OnePoint.continuous_coe.continuousAt.comp
          (continuousAt_const.mul ((differentiableAt_tenthRoot hv₀_ne huT.2.1).continuousAt.comp
            (differentiableAt_rat0 huT.1).continuousAt)))
      simp only [Function.comp_apply, g, dif_pos huT]
      refine hca.congr' ?_
      filter_upwards [(isOpen_chartTarget0 hv₀_ne).mem_nhds huT] with z hz
      simp [hz]
    · intro k u hu
      have huT : u ∈ chartTarget0 v₀ := (hδsub hu).2
      exact ⟨xi10 ^ k * tenthRoot v₀ (rat0 u), by simp only [g, dif_pos huT]⟩
    · intro u hu v hv
      have huT : u ∈ chartTarget0 v₀ := (hδsub hu).2
      have hw_pow : tenthRoot v₀ (rat0 u) ^ 10 = rat0 u := tenthRoot_pow hv₀_ne huT.2.1
      have hw_ne : tenthRoot v₀ (rat0 u) ≠ 0 := by
        intro h0; exact (rat0_ne u (hδsub hu).1).2 (by rw [← hw_pow, h0, zero_pow (by norm_num)])
      have hq : (v / tenthRoot v₀ (rat0 u)) ^ 10 = 1 := by
        have hvr : v ^ 10 = rat0 u := (poly0_iff_eq_rat0 huT.1).mp hv
        rw [div_pow, hvr, hw_pow]
        exact div_self (rat0_ne u (hδsub hu).1).2
      obtain ⟨k, hk, hkeq⟩ := (pow_ten_eq_one_iff _).mp hq
      refine ⟨k, hk, Subtype.ext ?_⟩
      have hveq : v = xi10 ^ k * tenthRoot v₀ (rat0 u) := (div_eq_iff hw_ne).mp hkeq
      simp [g, huT, hveq]
  have hGood_open : IsOpen Good := by
    rw [isOpen_iff_mem_nhds]
    intro u₀ ⟨hu₀, hfib₀⟩
    obtain ⟨δ, hδ, hδB, g, hgC, hgF, hgS⟩ := local_sections u₀ hu₀
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with u hu
    refine ⟨hδB hu, fun v hv => ?_⟩
    obtain ⟨k, _, hgk⟩ := hgS u hu v hv
    rw [← hgk]
    have himg : IsPreconnected (g k '' ball u₀ δ) :=
      (convex_ball u₀ δ).isPreconnected.image (g k) (hgC k)
    obtain ⟨v', hv'⟩ := hgF k u₀ (mem_ball_self hδ)
    have h0C : g k u₀ ∈ C := by
      have h0eq : g k u₀ = ⟨((u₀ : OnePoint ℂ), (v' : OnePoint ℂ)), hv' ▸ (g k u₀).2⟩ :=
        Subtype.ext hv'
      rw [h0eq]; exact hfib₀ v' _
    exact sub_cc himg ⟨u₀, mem_ball_self hδ, rfl⟩ h0C ⟨u, hu, rfl⟩
  have hBad_open : IsOpen (Badᶜ \ Good) := by
    rw [isOpen_iff_mem_nhds]
    intro u₀ ⟨hu₀, hnot⟩
    obtain ⟨δ, hδ, hδB, g, hgC, hgF, hgS⟩ := local_sections u₀ hu₀
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with u hu
    refine ⟨hδB hu, fun ⟨_, hfib⟩ => hnot ⟨hu₀, fun v hv => ?_⟩⟩
    obtain ⟨k, _, hgk⟩ := hgS u₀ (mem_ball_self hδ) v hv
    rw [← hgk]
    have himg : IsPreconnected (g k '' ball u₀ δ) :=
      (convex_ball u₀ δ).isPreconnected.image (g k) (hgC k)
    obtain ⟨v', hv'⟩ := hgF k u hu
    have huC : g k u ∈ C := by
      have hueq : g k u = ⟨((u : OnePoint ℂ), (v' : OnePoint ℂ)), hv' ▸ (g k u).2⟩ :=
        Subtype.ext hv'
      rw [hueq]; exact hfib v' _
    exact sub_cc himg ⟨u, hu, rfl⟩ huC ⟨u₀, mem_ball_self hδ, rfl⟩
  have hGood_all : ∀ u ∈ Badᶜ, u ∈ Good := by
    intro u hu
    by_contra hnu
    obtain ⟨w, hw, hw1, hw2⟩ := (isPreconnected_compl_finite Bad hBadFin) Good (Badᶜ \ Good)
      hGood_open hBad_open (fun z hz => by_cases (fun h : z ∈ Good => Or.inl h)
        (fun h => Or.inr ⟨hz, h⟩))
      ⟨u₁, hu₁_notBad, ⟨hu₁_notBad, hu₁_fib⟩⟩ ⟨u, hu, ⟨hu, hnu⟩⟩
    exact hw2.2 hw1
  -- Step 3: density of fibers over `Badᶜ` in `XTilde` closes `C = univ`.
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  refine isClosed_connectedComponent.mem_of_frequently_of_tendsto (f := id)
    ?_ tendsto_id
  rw [Filter.frequently_iff]
  intro U hU
  let e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hxt : e x ∈ e.target := e.map_source hxs
  obtain ⟨W, hWU, hWopen, hxW⟩ := mem_nhds_iff.mp hU
  have hop' : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hWopen
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hop' (e x)
    ⟨hxt, by simpa [e.left_inv hxs] using hxW⟩
  have ball_inf : (ball (e x) r).Infinite := by
    let seq : ℕ → ℂ := fun n => e x + ((r / (n + 2 : ℝ) : ℝ) : ℂ)
    have hinj : Injective seq := fun m n h => by
      have h1 : r / (m + 2 : ℝ) = r / (n + 2 : ℝ) :=
        ofReal_injective (add_left_cancel h)
      have hm : (0 : ℝ) < m + 2 := by positivity
      have hn : (0 : ℝ) < n + 2 := by positivity
      have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have := (div_eq_div_iff hm.ne' hn.ne').mp h1
        nlinarith
      exact_mod_cast (by linarith : (m : ℝ) = n)
    refine (infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    have hn : (1 : ℝ) < n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : (0 : ℝ) < r / (n + 2) := by positivity
    simp only [seq, mem_ball, dist_self_add_left, norm_real,
      Real.norm_of_nonneg hpos.le]
    exact div_lt_self hr hn
  -- Show only finitely many `z ∈ ball (e x) r` fail to have `(e.symm z).1 = (some u, some v)`
  -- with `u ∉ Bad`.
  have hex_gen : ∀ {e' : OpenPartialHomeomorph XTilde ℂ}, GoodChart e' →
      ∀ (z₀ : ℂ), (ball z₀ r).Infinite → ball z₀ r ⊆ e'.target ∩ e'.symm ⁻¹' W →
      ∃ z ∈ ball z₀ r, ∃ u v : ℂ,
        (e'.symm z).1 = ((u : OnePoint ℂ), (v : OnePoint ℂ)) ∧ u ∉ Bad := by
    intro e' hgood z₀ hbinf hsub
    rcases hgood with ⟨v₀, hv⟩ | ⟨v₀, hv⟩ | ⟨v₀, hv⟩ | ⟨v₀, hv⟩
    · obtain ⟨z, hz, hzB⟩ := (hbinf.sdiff hBadFin).nonempty
      have hzT : z ∈ chartTarget0 v₀ := (hsub hz).1
      exact ⟨z, hz, z, tenthRoot v₀ (rat0 z), mkChart0_symm_val hv hzT, hzB⟩
    · let F2 : Set ℂ := { z | z ^ 10 = -5 } ∪ { (0 : ℂ) }
      have hF2 : F2.Finite := (finite_pow_ten_eq (-5)).union (finite_singleton 0)
      obtain ⟨z, hz, hzF⟩ := (hbinf.sdiff hF2).nonempty
      have hz0 : z ≠ 0 := fun h => hzF (Or.inr h)
      have hzT : z ∈ chartTarget0 v₀ := (hsub hz).1
      refine ⟨z, hz, tenthRoot v₀ (rat0 z), z,
        by change ((mkChart0 v₀ hv).symm z).1.swap = _; rw [mkChart0_symm_val hv hzT]; rfl, ?_⟩
      have htp : tenthRoot v₀ (rat0 z) ^ 10 = rat0 z := tenthRoot_pow hv hzT.2.1
      rw [mem_Bad_iff, htp, not_or]; unfold rat0
      have hd := hzT.1
      refine ⟨fun h => ?_, fun h => pow_ne_zero 10 hz0 ?_⟩
      · have h3 : (-3 : ℂ) = 0 := by
          have : 2 * -(z ^ 10 + 2) + (2 * z ^ 10 + 1) = 0 := by
            field_simp [hd] at h; linear_combination h
          linear_combination this
        norm_num at h3
      · have h1 := congrArg (· * (2 * z ^ 10 + 1)) h
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hd] at h1
        linear_combination (1 / 3 : ℂ) * h1
    · let F1 : Set ℂ := {(0 : ℂ)} ∪ (Inv.inv ⁻¹' Bad)
      have hF1 : F1.Finite := (finite_singleton 0).union (hBadFin.preimage inv_injective.injOn)
      obtain ⟨z, hz, hzF⟩ := (hbinf.sdiff hF1).nonempty
      have hz0 : z ≠ 0 := fun h => hzF (Or.inl h)
      have hzB : z⁻¹ ∉ Bad := fun h => hzF (Or.inr h)
      have hzT : z ∈ chartTarget1 v₀ := (hsub hz).1
      refine ⟨z, hz, z⁻¹, tenthRoot v₀ (rat1 z), ?_, hzB⟩
      rw [mkChart1_symm_val hv hzT, invCP1_coe_ne hz0]
    · let F3 : Set ℂ := {(0 : ℂ)} ∪ { z | z ^ 10 = -(1 / 5 : ℂ) }
      have hF3 : F3.Finite := (finite_singleton 0).union (finite_pow_ten_eq _)
      obtain ⟨z, hz, hzF⟩ := (hbinf.sdiff hF3).nonempty
      have hz0 : z ≠ 0 := fun h => hzF (Or.inl h)
      have hzT : z ∈ chartTarget1 v₀ := (hsub hz).1
      refine ⟨z, hz, tenthRoot v₀ (rat1 z), z⁻¹, ?_, ?_⟩
      · change ((mkChart1 v₀ hv).symm z).1.swap = _
        rw [mkChart1_symm_val hv hzT, invCP1_coe_ne hz0]; rfl
      · have htp : tenthRoot v₀ (rat1 z) ^ 10 = rat1 z := tenthRoot_pow hv hzT.2.1
        rw [mem_Bad_iff, htp, not_or]; unfold rat1
        have hd := hzT.1
        refine ⟨fun h => pow_ne_zero 10 hz0 ?_, fun h => ?_⟩
        · have h1 := congrArg (· * (z ^ 10 + 2)) h
          rw [zero_mul, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd] at h1
          linear_combination -(1 / 3 : ℂ) * h1
        · field_simp [hd] at h
          have h3 : (3 : ℂ) = 0 := by linear_combination h
          norm_num at h3
  obtain ⟨z, hz, u, v, huv, huB⟩ := hex_gen (chart_mem_atlas ℂ x) (e x) ball_inf hrsub
  refine ⟨e.symm z, hWU (hrsub hz).2, ?_⟩
  have heq : e.symm z = ⟨((u : OnePoint ℂ), (v : OnePoint ℂ)), huv ▸ (e.symm z).2⟩ :=
    Subtype.ext huv
  rw [heq]
  exact (hGood_all u huB).2 v _

/-! ### 5. Free holomorphic `D₅`-action on `XTilde` -/

abbrev D5 : Type := ZMod 5 × Bool

def d5Mul (g₁ g₂ : D5) : D5 :=
  match g₁.2 with
  | false => (g₁.1 + g₂.1, g₂.2)
  | true => (g₁.1 - g₂.1, !g₂.2)

def d5Inv (g : D5) : D5 :=
  match g.2 with
  | false => (-g.1, false)
  | true => (g.1, true)

lemma d5Mul_assoc (a b c : D5) : d5Mul (d5Mul a b) c = d5Mul a (d5Mul b c) := by
  rcases a with ⟨ma, false | true⟩ <;> rcases b with ⟨mb, false | true⟩ <;>
    rcases c with ⟨mc, false | true⟩ <;> simp [d5Mul] <;> ring

@[simp] lemma d5Mul_one (a : D5) : d5Mul a (0, false) = a := by
  rcases a with ⟨m, false | true⟩ <;> simp [d5Mul]

@[simp] lemma one_d5Mul (a : D5) : d5Mul (0, false) a = a := by
  rcases a with ⟨m, false | true⟩ <;> simp [d5Mul]

@[simp] lemma d5Inv_mul (a : D5) : d5Mul (d5Inv a) a = (0, false) := by
  rcases a with ⟨m, false | true⟩ <;> simp [d5Mul, d5Inv]

@[simp] lemma d5Mul_inv (a : D5) : d5Mul a (d5Inv a) = (0, false) := by
  rcases a with ⟨m, false | true⟩ <;> simp [d5Mul, d5Inv]

noncomputable def zeta5 : ℂ := exp (2 * ↑Real.pi * I / 5)

lemma zeta5_ne_zero : zeta5 ≠ 0 := exp_ne_zero _

lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  unfold zeta5
  rw [← exp_nat_mul,
    show (5 : ℕ) * (2 * ↑Real.pi * I / 5) = 2 * ↑Real.pi * I by push_cast; ring,
    exp_two_pi_mul_I]

noncomputable def zpow5 (m : ZMod 5) : ℂ := zeta5 ^ m.val

lemma zpow5_ne_zero (m : ZMod 5) : zpow5 m ≠ 0 := pow_ne_zero _ zeta5_ne_zero

@[simp] lemma zpow5_zero : zpow5 0 = 1 := by simp [zpow5]

lemma zpow5_add (a b : ZMod 5) : zpow5 (a + b) = zpow5 a * zpow5 b := by
  unfold zpow5
  rw [ZMod.val_add, ← pow_add]
  have hmod : ∀ n : ℕ, zeta5 ^ (n % 5) = zeta5 ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 5]
    rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
  exact hmod _

lemma zpow5_neg (a : ZMod 5) : zpow5 (-a) = (zpow5 a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← zpow5_add, neg_add_cancel, zpow5_zero]

lemma zpow5_pow_five (m : ZMod 5) : zpow5 m ^ 5 = 1 := by
  unfold zpow5; rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]

lemma zpow5_pow_ten (m : ZMod 5) : zpow5 m ^ 10 = 1 := by
  rw [show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, zpow5_pow_five, one_pow]

lemma zpow5_eq_one_iff (m : ZMod 5) : zpow5 m = 1 ↔ m = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact zpow5_zero⟩
  unfold zpow5 zeta5 at h
  rw [← exp_nat_mul, ← exp_zero, exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have hpi : (2 * ↑Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have h1 : (m.val : ℂ) = 5 * (k : ℂ) :=
    mul_right_cancel₀ hpi (by linear_combination 5 * hk)
  have h2 : (m.val : ℤ) = 5 * k := by exact_mod_cast h1
  have hlt : m.val < 5 := m.val_lt
  have h0 : m.val = 0 := by omega
  exact (ZMod.val_eq_zero m).mp h0

noncomputable def actAmb (g : D5) (q : OnePoint ℂ × OnePoint ℂ) : OnePoint ℂ × OnePoint ℂ :=
  let r := if g.2 then (invCP1 q.1, invCP1 q.2) else q
  (rotCP1 (zpow5 g.1) (zpow5_ne_zero _) r.1, rotCP1 (zpow5 (2 * g.1)) (zpow5_ne_zero _) r.2)

lemma rot_mem_XSet (m : ZMod 5) {q : OnePoint ℂ × OnePoint ℂ} (hq : q ∈ XSet) :
    (rotCP1 (zpow5 m) (zpow5_ne_zero _) q.1,
      rotCP1 (zpow5 (2 * m)) (zpow5_ne_zero _) q.2) ∈ XSet := by
  rcases q with ⟨a, b⟩
  cases a with
  | infty => cases b with
    | infty => exact hq
    | coe v =>
      simp only [rotCP1_infty, rotCP1_coe]
      change 2 * (zpow5 (2 * m) * v) ^ 10 + 1 = 0
      rw [mul_pow, zpow5_pow_ten, one_mul]; exact hq
  | coe u => cases b with
    | infty =>
      simp only [rotCP1_infty, rotCP1_coe]
      change 2 * (zpow5 m * u) ^ 10 + 1 = 0
      rw [mul_pow, zpow5_pow_ten, one_mul]; exact hq
    | coe v =>
      simp only [rotCP1_coe]
      change poly0 (zpow5 m * u) (zpow5 (2 * m) * v) = 0
      simp only [poly0, mul_pow, zpow5_pow_ten, one_mul]; exact hq

noncomputable def act (g : D5) (x : XTilde) : XTilde :=
  ⟨actAmb g x.1, by
    unfold actAmb
    cases g.2
    · exact rot_mem_XSet g.1 x.2
    · exact rot_mem_XSet g.1 (mem_XSet_inv_prod x.2)⟩

@[simp] lemma act_one (x : XTilde) : act (0, false) x = x := by
  apply Subtype.ext
  rcases x with ⟨⟨a, b⟩, _⟩
  cases a <;> cases b <;> simp [act, actAmb]

lemma rotCP1_mul (a b : ZMod 5) (x : OnePoint ℂ) :
    rotCP1 (zpow5 a) (zpow5_ne_zero _) (rotCP1 (zpow5 b) (zpow5_ne_zero _) x) =
      rotCP1 (zpow5 (a + b)) (zpow5_ne_zero _) x := by
  cases x with
  | infty => rfl
  | coe z =>
    simp [zpow5_add, mul_assoc]

lemma act_mul (g₁ g₂ : D5) (x : XTilde) : act (d5Mul g₁ g₂) x = act g₁ (act g₂ x) := by
  apply Subtype.ext
  have h2sub : ∀ a b : ZMod 5, 2 * (a - b) = 2 * a + -(2 * b) := fun a b => by ring
  have h2add : ∀ a b : ZMod 5, 2 * (a + b) = 2 * a + 2 * b := fun a b => by ring
  have inv_rot : ∀ m : ZMod 5, ∀ y : OnePoint ℂ,
      invCP1 (rotCP1 (zpow5 m) (zpow5_ne_zero _) y) =
        rotCP1 (zpow5 (-m)) (zpow5_ne_zero _) (invCP1 y) := by
    intro m y; rw [invCP1_rotCP1]; simp only [← zpow5_neg]
  rcases g₁ with ⟨m₁, false | true⟩ <;> rcases g₂ with ⟨m₂, false | true⟩ <;>
    simp [act, actAmb, d5Mul, inv_rot, rotCP1_mul, sub_eq_add_neg, mul_add]

lemma act_free (g : D5) (x : XTilde) (h : act g x = x) : g = (0, false) := by
  have hamb : actAmb g x.1 = x.1 := congrArg Subtype.val h
  rcases g with ⟨m, false | true⟩
  · by_contra hm
    have hm0 : m ≠ 0 := fun h0 => hm (by simp [h0])
    have h2m0 : (2 : ZMod 5) * m ≠ 0 := by
      intro h0
      have : (3 : ZMod 5) * (2 * m) = 0 := by rw [h0, mul_zero]
      have : ((6 : ZMod 5)) * m = 0 := by linear_combination this
      have h6 : (6 : ZMod 5) = 1 := rfl
      rw [h6, one_mul] at this; exact hm0 this
    have fix_rot : ∀ k : ZMod 5, k ≠ 0 → ∀ y : OnePoint ℂ,
        rotCP1 (zpow5 k) (zpow5_ne_zero _) y = y → y = none ∨ y = ((0 : ℂ) : OnePoint ℂ) := by
      intro k hk y hy
      cases y with
      | infty => exact Or.inl rfl
      | coe z =>
        right
        have hz : zpow5 k * z = z := by
          change rotCP1 _ _ (z : OnePoint ℂ) = (z : OnePoint ℂ) at hy
          rw [rotCP1_coe] at hy; exact OnePoint.coe_injective hy
        by_cases hz0 : z = 0
        · exact congrArg _ hz0
        · exfalso
          have h1 : zpow5 k = 1 := mul_right_cancel₀ hz0 (by rw [one_mul]; exact hz)
          exact hk ((zpow5_eq_one_iff k).mp h1)
    have h1 := fix_rot m hm0 x.1.1 (congrArg Prod.fst hamb)
    have h2 := fix_rot (2 * m) h2m0 x.1.2 (congrArg Prod.snd hamb)
    have hp := x.2
    rcases x with ⟨⟨a, b⟩, hp⟩
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hp
    · change 2 * (0 : ℂ) ^ 10 + 1 = 0 at hp; norm_num at hp
    · change 2 * (0 : ℂ) ^ 10 + 1 = 0 at hp; norm_num at hp
    · change poly0 0 0 = 0 at hp; norm_num [poly0] at hp
  · have fix_ref : ∀ k : ZMod 5, ∀ y : OnePoint ℂ,
        rotCP1 (zpow5 k) (zpow5_ne_zero _) (invCP1 y) = y →
        ∃ z : ℂ, y = (z : OnePoint ℂ) ∧ z ^ 10 = 1 := by
      intro k y hy
      cases y with
      | infty =>
        rw [invCP1_infty, rotCP1_coe, mul_zero] at hy
        exact nomatch hy
      | coe z =>
        change rotCP1 _ _ (invCP1 (z : OnePoint ℂ)) = (z : OnePoint ℂ) at hy
        by_cases hz : z = 0
        · subst hz; simp at hy
        · rw [invCP1_coe_ne hz, rotCP1_coe] at hy
          have heq : zpow5 k * z⁻¹ = z := OnePoint.coe_injective hy
          have hsq : z ^ 2 = zpow5 k := by
            have := congrArg (· * z) heq
            field_simp [hz] at this; linear_combination -this
          refine ⟨z, rfl, ?_⟩
          rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, hsq, zpow5_pow_five]
    obtain ⟨u, hu, hu10⟩ := fix_ref m x.1.1 (congrArg Prod.fst hamb)
    obtain ⟨v, hv, hv10⟩ := fix_ref (2 * m) x.1.2 (congrArg Prod.snd hamb)
    have hp : (x.1.1, x.1.2) ∈ XSet := x.2
    rw [hu, hv] at hp
    change poly0 u v = 0 at hp
    simp only [poly0, hu10, hv10] at hp
    norm_num at hp

lemma contMDiff_act (g : D5) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (act g) := by
  have hcont : Continuous (act g) := by
    refine Continuous.subtype_mk ?_ _
    unfold actAmb
    cases g.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ((rotCP1 _ _).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((rotCP1 _ _).continuous.comp (continuous_snd.comp continuous_subtype_val))
    · exact ((rotCP1 _ _).continuous.comp
          (invCP1.continuous.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((rotCP1 _ _).continuous.comp
          (invCP1.continuous.comp (continuous_snd.comp continuous_subtype_val)))
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  let e := chartAt ℂ x
  let e' := chartAt ℂ (act g x)
  have he : GoodChart e := chart_mem_atlas ℂ x
  have he' : GoodChart e' := chart_mem_atlas ℂ (act g x)
  let S : Set ℂ := e.target ∩ e.symm ⁻¹' (act g ⁻¹' e'.source)
  have hS : IsOpen S :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (e'.open_source.preimage hcont)
  have hmemS : e x ∈ S :=
    ⟨e.map_source (mem_chart_source ℂ x),
      show act g (e.symm (e x)) ∈ e'.source by
        rw [e.left_inv (mem_chart_source ℂ x)]; exact mem_chart_source ℂ (act g x)⟩
  have hdiff : DifferentiableOn ℂ (e' ∘ act g ∘ e.symm) S := by
    intro z hz
    obtain ⟨hc1, hc2⟩ := goodChart_inv_coords he hz.1
    have map_rot : ∀ (k : ZMod 5) {f : ℂ → OnePoint ℂ},
        ((∃ h : ℂ → ℂ, DifferentiableAt ℂ h z ∧
            f =ᶠ[nhds z] fun w => (h w : OnePoint ℂ)) ∨
          (∃ h : ℂ → ℂ, DifferentiableAt ℂ h z ∧
            f =ᶠ[nhds z] fun w => invCP1 (h w : OnePoint ℂ))) →
        ((∃ h : ℂ → ℂ, DifferentiableAt ℂ h z ∧
            (fun w => rotCP1 (zpow5 k) (zpow5_ne_zero _) (f w)) =ᶠ[nhds z]
              fun w => (h w : OnePoint ℂ)) ∨
          (∃ h : ℂ → ℂ, DifferentiableAt ℂ h z ∧
            (fun w => rotCP1 (zpow5 k) (zpow5_ne_zero _) (f w)) =ᶠ[nhds z]
              fun w => invCP1 (h w : OnePoint ℂ))) := by
      intro k f hf
      rcases hf with ⟨h, hh, hfeq⟩ | ⟨h, hh, hfeq⟩
      · exact Or.inl ⟨fun w => zpow5 k * h w, hh.const_mul _,
          hfeq.mono fun w hw => by simp [hw]⟩
      · refine Or.inr ⟨fun w => zpow5 (-k) * h w, hh.const_mul _,
          hfeq.mono fun w hw => ?_⟩
        dsimp only
        rw [hw]
        have hir := invCP1_rotCP1 (zpow5 (-k)) (zpow5_ne_zero _) ((h w : ℂ) : OnePoint ℂ)
        rw [rotCP1_coe] at hir
        have hk1 : (zpow5 (-k))⁻¹ = zpow5 k := by rw [← zpow5_neg, neg_neg]
        have hrot : ∀ u : OnePoint ℂ,
            rotCP1 (zpow5 (-k))⁻¹ (inv_ne_zero (zpow5_ne_zero (-k))) u =
            rotCP1 (zpow5 k) (zpow5_ne_zero k) u := by
          intro u; cases u <;> simp [hk1]
        rw [← hrot, ← hir]
    have swap_inv : ∀ {f : ℂ → OnePoint ℂ},
        ((∃ h : ℂ → ℂ, DifferentiableAt ℂ h z ∧
            f =ᶠ[nhds z] fun w => (h w : OnePoint ℂ)) ∨
          (∃ h : ℂ → ℂ, DifferentiableAt ℂ h z ∧
            f =ᶠ[nhds z] fun w => invCP1 (h w : OnePoint ℂ))) →
        ((∃ h : ℂ → ℂ, DifferentiableAt ℂ h z ∧
            (fun w => invCP1 (f w)) =ᶠ[nhds z] fun w => (h w : OnePoint ℂ)) ∨
          (∃ h : ℂ → ℂ, DifferentiableAt ℂ h z ∧
            (fun w => invCP1 (f w)) =ᶠ[nhds z] fun w => invCP1 (h w : OnePoint ℂ))) := by
      intro f hf
      rcases hf with ⟨h, hh, hfeq⟩ | ⟨h, hh, hfeq⟩
      · exact Or.inr ⟨h, hh, hfeq.mono fun w hw => by simp [hw]⟩
      · exact Or.inl ⟨h, hh, hfeq.mono fun w hw => by simp [hw]⟩
    have hgc : DifferentiableAt ℂ (fun w => e' (act g (e.symm w))) z := by
      rcases g with ⟨m, false | true⟩
      · exact goodChart_toFun_diffAt he' (f := fun w => act (m, false) (e.symm w)) hz.2
          (map_rot m hc1) (map_rot (2 * m) hc2)
      · exact goodChart_toFun_diffAt he' (f := fun w => act (m, true) (e.symm w)) hz.2
          (map_rot m (swap_inv hc1)) (map_rot (2 * m) (swap_inv hc2))
    exact hgc.differentiableWithinAt
  exact ((hdiff.contDiffOn hS).contDiffAt (hS.mem_nhds hmemS)).contDiffWithinAt

lemma continuous_act (g : D5) : Continuous (act g) := (contMDiff_act g).continuous

lemma isOpenMap_act (g : D5) : IsOpenMap (act g) := by
  intro U hU
  have : act g '' U = act (d5Inv g) ⁻¹' U := by
    ext y; simp only [mem_image, mem_preimage]
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [← act_mul, d5Inv_mul, act_one],
      fun hy => ⟨act (d5Inv g) y, hy, by rw [← act_mul, d5Mul_inv, act_one]⟩⟩
  rw [this]; exact hU.preimage (continuous_act _)

/-! ### 6. Disjoint `D₅`-neighborhoods and finite free holomorphic quotients `SurfX`, `SurfY` -/

lemma exists_d5_disjoint_nhds (x : XTilde) :
    ∃ W : Set XTilde, IsOpen W ∧ x ∈ W ∧ W ⊆ (chartAt ℂ x).source ∧
      ∀ g₁ g₂ : D5, g₁ ≠ g₂ → Disjoint (act g₁ '' W) (act g₂ '' W) := by
  have sep : ∀ g : D5, g ≠ (0, false) →
      ∃ U : Set XTilde, IsOpen U ∧ x ∈ U ∧ Disjoint U (act g '' U) := by
    intro g hg
    have hne : x ≠ act g x := fun h => hg (act_free g x h.symm)
    obtain ⟨A, B, hA, hB, hxA, hgxB, hAB⟩ := t2_separation hne
    refine ⟨A ∩ act g ⁻¹' B, hA.inter (hB.preimage (continuous_act g)), ⟨hxA, hgxB⟩,
      disjoint_left.mpr ?_⟩
    rintro _ ⟨ha, _⟩ ⟨y, ⟨_, hyB⟩, rfl⟩
    exact disjoint_left.mp hAB ha hyB
  choose U hUo hxU hUd using sep
  let W : Set XTilde := (chartAt ℂ x).source ∩ ⋂ (g : D5) (hg : g ≠ (0, false)), U g hg
  have hWo : IsOpen W := (chartAt ℂ x).open_source.inter <|
    isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun hg => hUo g hg
  have hxW : x ∈ W := ⟨mem_chart_source ℂ x, mem_iInter₂.mpr fun g hg => hxU g hg⟩
  refine ⟨W, hWo, hxW, inter_subset_left, fun g₁ g₂ hne => disjoint_left.mpr ?_⟩
  rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
  let g : D5 := d5Mul (d5Inv g₁) g₂
  have hg0 : g ≠ (0, false) := by
    intro h0; apply hne
    calc g₁ = d5Mul g₁ (0, false) := (d5Mul_one g₁).symm
      _ = d5Mul g₁ (d5Mul (d5Inv g₁) g₂) := by rw [← h0]
      _ = d5Mul (d5Mul g₁ (d5Inv g₁)) g₂ := (d5Mul_assoc _ _ _).symm
      _ = g₂ := by rw [d5Mul_inv, one_d5Mul]
  have hy₁U : y₁ ∈ U g hg0 := mem_iInter₂.mp hy₁.2 g hg0
  have hy₂U : y₂ ∈ U g hg0 := mem_iInter₂.mp hy₂.2 g hg0
  have hgy : act g y₂ = y₁ := by
    calc act g y₂ = act (d5Inv g₁) (act g₂ y₂) := act_mul _ _ _
      _ = act (d5Inv g₁) (act g₁ y₁) := by rw [← heq]
      _ = y₁ := by rw [← act_mul, d5Inv_mul, act_one]
  exact disjoint_left.mp (hUd g hg0) hy₁U ⟨y₂, hy₂U, hgy⟩

noncomputable def goodNhds (x : XTilde) : Set XTilde := (exists_d5_disjoint_nhds x).choose

lemma isOpen_goodNhds (x : XTilde) : IsOpen (goodNhds x) :=
  (exists_d5_disjoint_nhds x).choose_spec.1
lemma self_mem_goodNhds (x : XTilde) : x ∈ goodNhds x :=
  (exists_d5_disjoint_nhds x).choose_spec.2.1
lemma goodNhds_subset_chart (x : XTilde) : goodNhds x ⊆ (chartAt ℂ x).source :=
  (exists_d5_disjoint_nhds x).choose_spec.2.2.1
lemma goodNhds_disjoint (x : XTilde) {g₁ g₂ : D5} (h : g₁ ≠ g₂) :
    Disjoint (act g₁ '' goodNhds x) (act g₂ '' goodNhds x) :=
  (exists_d5_disjoint_nhds x).choose_spec.2.2.2 g₁ g₂ h

lemma goodNhds_eq_of_act {x y₁ y₂ : XTilde} (hy₁ : y₁ ∈ goodNhds x) (hy₂ : y₂ ∈ goodNhds x)
    {g : D5} (heq : act g y₁ = y₂) : g = (0, false) ∧ y₁ = y₂ := by
  have hg : g = (0, false) := by
    by_contra hne
    exact disjoint_left.mp (goodNhds_disjoint x hne) ⟨y₁, hy₁, heq⟩
      ⟨y₂, hy₂, act_one y₂⟩
  subst hg; exact ⟨rfl, by simpa using heq⟩

structure IsSubgrp (H : Set D5) : Prop where
  one_mem : (0, false) ∈ H
  mul_mem : ∀ {a b}, a ∈ H → b ∈ H → d5Mul a b ∈ H
  inv_mem : ∀ {a}, a ∈ H → d5Inv a ∈ H

def subSetoid (H : Set D5) (hH : IsSubgrp H) : Setoid XTilde where
  r x y := ∃ g ∈ H, act g x = y
  iseqv :=
    { refl := fun x => ⟨(0, false), hH.one_mem, act_one x⟩
      symm := by
        rintro x y ⟨g, hg, rfl⟩
        exact ⟨d5Inv g, hH.inv_mem hg, by rw [← act_mul, d5Inv_mul, act_one]⟩
      trans := by
        rintro x y z ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        exact ⟨d5Mul g₂ g₁, hH.mul_mem hg₂ hg₁, act_mul _ _ _⟩ }

def SubQuot (H : Set D5) (hH : IsSubgrp H) : Type := Quotient (subSetoid H hH)

instance (H : Set D5) (hH : IsSubgrp H) : TopologicalSpace (SubQuot H hH) :=
  inferInstanceAs (TopologicalSpace (Quotient (subSetoid H hH)))

def qSub (H : Set D5) (hH : IsSubgrp H) : XTilde → SubQuot H hH :=
  Quotient.mk (subSetoid H hH)

lemma continuous_qSub (H : Set D5) (hH : IsSubgrp H) : Continuous (qSub H hH) :=
  continuous_quot_mk

lemma surjective_qSub (H : Set D5) (hH : IsSubgrp H) : Surjective (qSub H hH) :=
  Quotient.mk_surjective

lemma qSub_eq_iff {H : Set D5} {hH : IsSubgrp H} {x y : XTilde} :
    qSub H hH x = qSub H hH y ↔ ∃ g ∈ H, act g x = y :=
  Quotient.eq (r := subSetoid H hH)

lemma preimage_image_qSub (H : Set D5) (hH : IsSubgrp H) (U : Set XTilde) :
    qSub H hH ⁻¹' (qSub H hH '' U) = ⋃ g ∈ H, act g '' U := by
  ext y; simp only [mem_preimage, mem_image, mem_iUnion, exists_prop, qSub_eq_iff]
  exact ⟨by rintro ⟨x, hx, g, hg, rfl⟩; exact ⟨g, hg, x, hx, rfl⟩,
    by rintro ⟨g, hg, x, hx, rfl⟩; exact ⟨x, hx, g, hg, rfl⟩⟩

lemma isOpenMap_qSub (H : Set D5) (hH : IsSubgrp H) : IsOpenMap (qSub H hH) := by
  intro U hU
  change IsOpen (qSub H hH ⁻¹' (qSub H hH '' U))
  rw [preimage_image_qSub]
  exact isOpen_biUnion fun g _ => isOpenMap_act g U hU

lemma injOn_qSub_goodNhds (H : Set D5) (hH : IsSubgrp H) (x : XTilde) :
    InjOn (qSub H hH) (goodNhds x) := by
  intro y₁ hy₁ y₂ hy₂ h
  obtain ⟨g, _, hg⟩ := qSub_eq_iff.mp h
  exact (goodNhds_eq_of_act hy₁ hy₂ hg).2

instance (H : Set D5) (hH : IsSubgrp H) : CompactSpace (SubQuot H hH) :=
  Quotient.compactSpace

instance (H : Set D5) (hH : IsSubgrp H) : ConnectedSpace (SubQuot H hH) :=
  @ConnectedSpace.mk (SubQuot H hH) _
    ⟨by rw [← image_univ_of_surjective (surjective_qSub H hH)]
        exact isPreconnected_univ.image _ (continuous_qSub H hH).continuousOn⟩
    ⟨qSub H hH basePt⟩

instance instT2SubQuot (H : Set D5) (hH : IsSubgrp H) : T2Space (SubQuot H hH) := by
  refine ⟨fun z₁ z₂ hne => ?_⟩
  obtain ⟨x₁, rfl⟩ := surjective_qSub H hH z₁
  obtain ⟨x₂, rfl⟩ := surjective_qSub H hH z₂
  have sep : ∀ g : D5, g ∈ H →
      ∃ A B : Set XTilde, IsOpen A ∧ IsOpen B ∧ x₁ ∈ A ∧ x₂ ∈ B ∧ Disjoint (act g '' A) B := by
    intro g hg
    have hgx : act g x₁ ≠ x₂ := fun h => hne (qSub_eq_iff.mpr ⟨g, hg, h⟩)
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hgx
    refine ⟨act g ⁻¹' U, V, hU.preimage (continuous_act g), hV, hxU, hxV,
      disjoint_left.mpr ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hyV; exact disjoint_left.mp hUV hy hyV
  choose A B hAo hBo hxA hxB hAB using sep
  let A₀ := ⋂ g, ⋂ (hg : g ∈ H), A g hg
  let B₀ := ⋂ g, ⋂ (hg : g ∈ H), B g hg
  have hA₀ : IsOpen A₀ :=
    isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun hg => hAo g hg
  have hB₀ : IsOpen B₀ :=
    isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun hg => hBo g hg
  refine ⟨qSub H hH '' A₀, qSub H hH '' B₀, isOpenMap_qSub H hH _ hA₀,
    isOpenMap_qSub H hH _ hB₀,
    ⟨x₁, mem_iInter₂.mpr fun g hg => hxA g hg, rfl⟩,
    ⟨x₂, mem_iInter₂.mpr fun g hg => hxB g hg, rfl⟩, disjoint_left.mpr ?_⟩
  rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
  obtain ⟨g, hg, hgy⟩ := (qSub_eq_iff (H := H) (hH := hH)).mp heq.symm
  have hy₁A : y₁ ∈ A g hg := by simp only [A₀, mem_iInter] at hy₁; exact hy₁ g hg
  have hy₂B : y₂ ∈ B g hg := by simp only [B₀, mem_iInter] at hy₂; exact hy₂ g hg
  exact disjoint_left.mp (hAB g hg) ⟨y₁, hy₁A, hgy⟩ hy₂B

instance instSecondCountableSubQuot (H : Set D5) (hH : IsSubgrp H) :
    SecondCountableTopology (SubQuot H hH) := by
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis XTilde
  have hbasis : IsTopologicalBasis ((fun s => qSub H hH '' s) '' B) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩; exact isOpenMap_qSub H hH s (hB.isOpen hs)
    · intro z V hzV hV
      obtain ⟨x, rfl⟩ := surjective_qSub H hH z
      obtain ⟨s, hsB, hxs, hsV⟩ := hB.exists_subset_of_mem_open hzV
        (hV.preimage (continuous_qSub H hH))
      exact ⟨qSub H hH '' s, ⟨s, hsB, rfl⟩, ⟨x, hxs, rfl⟩, image_subset_iff.mpr hsV⟩
  exact ⟨⟨_, hBc.image _, hbasis.eq_generateFrom⟩⟩

noncomputable def localSec (H : Set D5) (hH : IsSubgrp H) (x : XTilde) (z : SubQuot H hH) :
    XTilde :=
  open scoped Classical in
  if hz : z ∈ qSub H hH '' goodNhds x then hz.choose else x

lemma localSec_mem {H : Set D5} {hH : IsSubgrp H} {x : XTilde} {z : SubQuot H hH}
    (hz : z ∈ qSub H hH '' goodNhds x) : localSec H hH x z ∈ goodNhds x := by
  simp only [localSec, hz, ↓reduceDIte]; exact hz.choose_spec.1

lemma qSub_localSec {H : Set D5} {hH : IsSubgrp H} {x : XTilde} {z : SubQuot H hH}
    (hz : z ∈ qSub H hH '' goodNhds x) : qSub H hH (localSec H hH x z) = z := by
  simp only [localSec, hz, ↓reduceDIte]; exact hz.choose_spec.2

lemma localSec_qSub {H : Set D5} {hH : IsSubgrp H} {x y : XTilde} (hy : y ∈ goodNhds x) :
    localSec H hH x (qSub H hH y) = y :=
  injOn_qSub_goodNhds H hH x (localSec_mem ⟨y, hy, rfl⟩) hy (qSub_localSec ⟨y, hy, rfl⟩)

lemma continuousOn_localSec (H : Set D5) (hH : IsSubgrp H) (x : XTilde) :
    ContinuousOn (localSec H hH x) (qSub H hH '' goodNhds x) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  intro U hU
  obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.mp hU
  let O := qSub H hH '' (goodNhds x ∩ V)
  have hOo : IsOpen O := isOpenMap_qSub H hH _ ((isOpen_goodNhds x).inter hVo)
  have hzO : z ∈ O := ⟨localSec H hH x z, ⟨localSec_mem hz, hyV⟩, qSub_localSec hz⟩
  have hOnhds : O ∈ nhds z := hOo.mem_nhds hzO
  refine Filter.mem_map.mpr (Filter.mem_of_superset hOnhds ?_)
  rintro _ ⟨y, ⟨hyW, hyV'⟩, rfl⟩
  change localSec H hH x (qSub H hH y) ∈ U
  rw [localSec_qSub hyW]; exact hVU hyV'

noncomputable def subChart (H : Set D5) (hH : IsSubgrp H) (x : XTilde) :
    OpenPartialHomeomorph (SubQuot H hH) ℂ where
  toFun z := chartAt ℂ x (localSec H hH x z)
  invFun w := qSub H hH ((chartAt ℂ x).symm w)
  source := qSub H hH '' goodNhds x
  target := chartAt ℂ x '' goodNhds x
  map_source' z hz := ⟨localSec H hH x z, localSec_mem hz, rfl⟩
  map_target' := by
    rintro _ ⟨y, hy, rfl⟩
    rw [(chartAt ℂ x).left_inv (goodNhds_subset_chart x hy)]
    exact ⟨y, hy, rfl⟩
  left_inv' z hz := by
    rw [(chartAt ℂ x).left_inv (goodNhds_subset_chart x (localSec_mem hz)), qSub_localSec hz]
  right_inv' := by
    rintro _ ⟨y, hy, rfl⟩
    rw [(chartAt ℂ x).left_inv (goodNhds_subset_chart x hy), localSec_qSub hy]
  open_source := isOpenMap_qSub H hH _ (isOpen_goodNhds x)
  open_target := (chartAt ℂ x).isOpen_image_of_subset_source (isOpen_goodNhds x)
    (goodNhds_subset_chart x)
  continuousOn_toFun :=
    (chartAt ℂ x).continuousOn.comp (continuousOn_localSec H hH x)
      fun _ hz => goodNhds_subset_chart x (localSec_mem hz)
  continuousOn_invFun :=
    (continuous_qSub H hH).comp_continuousOn <|
      (chartAt ℂ x).continuousOn_symm.mono <|
        image_subset_iff.mpr ((goodNhds_subset_chart x).trans (chartAt ℂ x).mapsTo)

noncomputable instance instChartedSubQuot (H : Set D5) (hH : IsSubgrp H) :
    ChartedSpace ℂ (SubQuot H hH) where
  atlas := range (subChart H hH)
  chartAt z := subChart H hH (Quotient.out z)
  mem_chart_source z := ⟨Quotient.out z, self_mem_goodNhds _, Quotient.out_eq z⟩
  chart_mem_atlas z := ⟨Quotient.out z, rfl⟩

instance instManifoldSubQuot (H : Set D5) (hH : IsSubgrp H) :
    IsManifold 𝓘(ℂ, ℂ) ω (SubQuot H hH) := by
  have trans : ∀ x₁ x₂ : XTilde,
      ContDiffOn ℂ ω (subChart H hH x₂ ∘ (subChart H hH x₁).symm)
        ((subChart H hH x₁).symm ⁻¹' (subChart H hH x₂).source ∩ (subChart H hH x₁).target) := by
    intro x₁ x₂ w ⟨hw2, hw1⟩
    rcases hw1 with ⟨y₁, hy₁, rfl⟩
    have hy₁s := goodNhds_subset_chart x₁ hy₁
    have hq2 : qSub H hH y₁ ∈ qSub H hH '' goodNhds x₂ := by
      have h2' : qSub H hH ((chartAt ℂ x₁).symm (chartAt ℂ x₁ y₁)) ∈
          qSub H hH '' goodNhds x₂ := hw2
      rwa [(chartAt ℂ x₁).left_inv hy₁s] at h2'
    rcases hq2 with ⟨y₂, hy₂, hqeq⟩
    obtain ⟨g, hg, hgy⟩ := qSub_eq_iff.mp hqeq.symm
    let e₁ := chartAt ℂ x₁
    let e₂ := chartAt ℂ x₂
    let O : Set ℂ := e₁ '' (goodNhds x₁ ∩ act g ⁻¹' goodNhds x₂)
    have hOo : IsOpen O := e₁.isOpen_image_of_subset_source
      ((isOpen_goodNhds x₁).inter ((isOpen_goodNhds x₂).preimage (continuous_act g)))
      (inter_subset_left.trans (goodNhds_subset_chart x₁))
    have hwO : e₁ y₁ ∈ O := ⟨y₁, ⟨hy₁, by simpa [hgy] using hy₂⟩, rfl⟩
    have hcd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (e₂ ∘ act g ∘ e₁.symm) (e₁ y₁) := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e₁.symm (e₁ y₁) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x₁)).contMDiffAt
          (e₁.open_target.mem_nhds (e₁.map_source hy₁s))
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (act g) (e₁.symm (e₁ y₁)) :=
        (contMDiff_act g).contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e₂ (act g (e₁.symm (e₁ y₁))) := by
        rw [e₁.left_inv hy₁s, hgy]
        exact (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x₂)).contMDiffAt
          (e₂.open_source.mem_nhds (goodNhds_subset_chart x₂ hy₂))
      exact h3.comp (e₁ y₁) (h2.comp (e₁ y₁) h1)
    have hca : ContDiffAt ℂ ω (e₂ ∘ act g ∘ e₁.symm) (e₁ y₁) :=
      (contMDiffAt_iff_contDiffAt.mp hcd)
    refine (hca.congr_of_eventuallyEq ?_).contDiffWithinAt
    refine Filter.mem_of_superset (hOo.mem_nhds hwO) ?_
    rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩
    have hqa : qSub H hH a = qSub H hH (act g a) := qSub_eq_iff.mpr ⟨g, hg, rfl⟩
    change e₂ (localSec H hH x₂ (qSub H hH (e₁.symm (e₁ a)))) =
      e₂ (act g (e₁.symm (e₁ a)))
    rw [e₁.left_inv (goodNhds_subset_chart x₁ ha1), hqa, localSec_qSub ha2]
  refine @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ (@HasGroupoid.mk _ _ _ _ _ _ ?_)
  rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
  exact mem_groupoid_of_pregroupoid.mpr
    ⟨(trans x₁ x₂).mono fun _ hz => ⟨hz.1.2, hz.1.1⟩,
     (trans x₂ x₁).mono fun _ hz => ⟨hz.1.2, hz.1.1⟩⟩

lemma mdifferentiable_qSub (H : Set D5) (hH : IsSubgrp H) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (qSub H hH) := by
  intro x
  let z := qSub H hH x
  let x₀ := Quotient.out z
  have hq : qSub H hH x = qSub H hH x₀ := (Quotient.out_eq z).symm
  obtain ⟨g, hg, hgx⟩ := qSub_eq_iff.mp hq
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (act g) x :=
    ((contMDiff_act g).mdifferentiable (by simp)) x
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x₀) (act g x) := by
    rw [hgx]; exact ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x₀)).contMDiffAt
      ((chartAt ℂ x₀).open_source.mem_nhds
        (goodNhds_subset_chart x₀ (self_mem_goodNhds x₀)))).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ z).symm (chartAt ℂ x₀ (act g x)) := by
    have hzt : chartAt ℂ x₀ (act g x) ∈ (chartAt ℂ z).target := by
      rw [hgx]; exact ⟨x₀, self_mem_goodNhds x₀, rfl⟩
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := z)).contMDiffAt
      ((chartAt ℂ z).open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
  refine (h3.comp x (h2.comp x h1)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_goodNhds x₀).preimage (continuous_act g) |>.mem_nhds
    (by simpa [hgx] using self_mem_goodNhds x₀)] with y (hy : act g y ∈ goodNhds x₀)
  change qSub H hH y = qSub H hH ((chartAt ℂ x₀).symm (chartAt ℂ x₀ (act g y)))
  rw [(chartAt ℂ x₀).left_inv (goodNhds_subset_chart x₀ hy)]
  exact qSub_eq_iff.mpr ⟨g, hg, rfl⟩

lemma mdifferentiableAt_localSec (H : Set D5) (hH : IsSubgrp H) (x : XTilde)
    {z : SubQuot H hH} (hz : z ∈ qSub H hH '' goodNhds x) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (localSec H hH x) z := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (subChart H hH x) z :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω)
      (IsManifold.subset_maximalAtlas (show subChart H hH x ∈ atlas ℂ (SubQuot H hH)
        from ⟨x, rfl⟩))).contMDiffAt
      ((subChart H hH x).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x).symm (subChart H hH x z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)).contMDiffAt
      ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source
        (goodNhds_subset_chart x (localSec_mem hz))))).mdifferentiableAt (by simp)
  refine (h2.comp z h1).congr_of_eventuallyEq ?_
  filter_upwards [(isOpenMap_qSub H hH _ (isOpen_goodNhds x)).mem_nhds hz] with w hw
  exact ((chartAt ℂ x).left_inv (goodNhds_subset_chart x (localSec_mem hw))).symm

/-! ### 7. The holomorphic double cover `coverProj : SurfX → SurfY` with involution `coverInv` -/

def HX : Set D5 := { g | g.2 = false }
def HY : Set D5 := univ

lemma isSubgrp_HX : IsSubgrp HX where
  one_mem := rfl
  mul_mem {a b} ha hb := by rcases a with ⟨ma, false | true⟩; exact hb; cases ha
  inv_mem {a} ha := by rcases a with ⟨ma, false | true⟩; rfl; cases ha

lemma isSubgrp_HY : IsSubgrp HY where
  one_mem := trivial
  mul_mem _ _ := trivial
  inv_mem _ := trivial

abbrev SurfX : Type := SubQuot HX isSubgrp_HX
abbrev SurfY : Type := SubQuot HY isSubgrp_HY
abbrev qX : XTilde → SurfX := qSub HX isSubgrp_HX
abbrev qY : XTilde → SurfY := qSub HY isSubgrp_HY

def coverProj : SurfX → SurfY :=
  Quotient.lift qY fun _ _ ⟨g, _, hg⟩ =>
    (qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨g, trivial, hg⟩

noncomputable def coverInv : SurfX → SurfX :=
  Quotient.lift (fun x => qX (act (0, true) x)) fun a b ⟨g, (hg : g.2 = false), hab⟩ => by
    subst hab
    rcases g with ⟨m, false | true⟩
    · refine (qSub_eq_iff (H := HX) (hH := isSubgrp_HX)).mpr ⟨(-m, false), rfl, ?_⟩
      simp only [← act_mul, d5Mul]; simp
    · cases hg

lemma coverInv_involutive : Involutive coverInv := by
  intro z; obtain ⟨x, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  change qX (act (0, true) (act (0, true) x)) = qX x
  rw [← act_mul]; simp [d5Mul]

lemma coverProj_comp_inv (z : SurfX) : coverProj (coverInv z) = coverProj z := by
  obtain ⟨x, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  exact ((qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨(0, true), trivial, rfl⟩).symm

lemma coverInv_ne (z : SurfX) : coverInv z ≠ z := by
  obtain ⟨x, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  intro h
  obtain ⟨g, (hg : g.2 = false), heq⟩ := qSub_eq_iff.mp h
  have : act (d5Mul g (0, true)) x = x := by rw [act_mul, heq]
  have h1 := act_free _ x this
  rcases g with ⟨m, false | true⟩
  · simp [d5Mul] at h1
  · cases hg

lemma mdifferentiable_coverProj : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) coverProj := by
  intro z; obtain ⟨x, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  have hz : qX x ∈ qX '' goodNhds x := ⟨x, self_mem_goodNhds x, rfl⟩
  refine ((mdifferentiable_qSub HY isSubgrp_HY _).comp (qX x)
    (mdifferentiableAt_localSec HX isSubgrp_HX x hz)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpenMap_qSub HX isSubgrp_HX _ (isOpen_goodNhds x)).mem_nhds hz] with w hw
  conv_lhs => rw [← qSub_localSec hw]
  rfl

lemma mdifferentiable_coverInv : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) coverInv := by
  intro z; obtain ⟨x, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  have hz : qX x ∈ qX '' goodNhds x := ⟨x, self_mem_goodNhds x, rfl⟩
  have hact : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (act (0, true)) :=
    (contMDiff_act (0, true)).mdifferentiable (by simp)
  refine ((mdifferentiable_qSub HX isSubgrp_HX _).comp (qX x)
    ((hact _).comp (qX x)
      (mdifferentiableAt_localSec HX isSubgrp_HX x hz))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpenMap_qSub HX isSubgrp_HX _ (isOpen_goodNhds x)).mem_nhds hz] with w hw
  conv_lhs => rw [← qSub_localSec hw]
  rfl

lemma coverProj_fiber (y : SurfY) :
    ∃ z : SurfX, coverProj ⁻¹' {y} = {z, coverInv z} := by
  obtain ⟨x, rfl⟩ := surjective_qSub HY isSubgrp_HY y
  refine ⟨qX x, ?_⟩
  ext w; obtain ⟨a, rfl⟩ := surjective_qSub HX isSubgrp_HX w
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  change qY a = qY x ↔ qX a = qX x ∨ qX a = qX (act (0, true) x)
  constructor
  · intro h
    obtain ⟨⟨m, false | true⟩, _, rfl⟩ := qSub_eq_iff.mp h.symm
    · left; exact ((qSub_eq_iff (H := HX) (hH := isSubgrp_HX)).mpr ⟨(m, false), rfl, rfl⟩).symm
    · right; refine ((qSub_eq_iff (H := HX) (hH := isSubgrp_HX)).mpr ⟨(m, false), rfl, ?_⟩).symm
      rw [← act_mul]; simp [d5Mul]
  · rintro (h | h)
    · obtain ⟨g, _, rfl⟩ := qSub_eq_iff.mp h
      exact (qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨g, trivial, rfl⟩
    · obtain ⟨g, _, hg⟩ := qSub_eq_iff.mp h
      exact ((qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨d5Mul (d5Inv g) (0, true), trivial,
        by rw [act_mul, ← hg, ← act_mul, d5Inv_mul, act_one]⟩).symm

lemma coverProj_fiber_card (y : SurfY) : (coverProj ⁻¹' {y}).ncard = 2 := by
  obtain ⟨z, hz⟩ := coverProj_fiber y
  rw [hz, Set.ncard_pair (coverInv_ne z).symm]

lemma isCovering_coverProj : IsCoveringMap coverProj := by
  intro y
  obtain ⟨x, rfl⟩ := surjective_qSub HY isSubgrp_HY y
  let W := goodNhds x
  let V : Set SurfY := qY '' W
  let U₀ : Set SurfX := qX '' W
  let U₁ : Set SurfX := qX '' (act (0, true) '' W)
  have hVo : IsOpen V := isOpenMap_qSub HY isSubgrp_HY W (isOpen_goodNhds x)
  have hU₀o : IsOpen U₀ := isOpenMap_qSub HX isSubgrp_HX W (isOpen_goodNhds x)
  have hU₁o : IsOpen U₁ :=
    isOpenMap_qSub HX isSubgrp_HX _ (isOpenMap_act (0, true) W (isOpen_goodNhds x))
  have hdisj : Disjoint U₀ U₁ := disjoint_left.mpr <| by
    rintro _ ⟨a, ha, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, heq⟩
    obtain ⟨⟨m, false | true⟩, (hm : _ = false), hab⟩ := qSub_eq_iff.mp heq
    · have : act (m, true) b = a := by
        have h1 : d5Mul (m, false) (0, true) = (m, true) := by simp [d5Mul]
        rw [← h1, act_mul, hab]
      exact disjoint_left.mp (goodNhds_disjoint x (by simp : (m, true) ≠ (0, false)))
        ⟨b, hb, this⟩ ⟨a, ha, act_one a⟩
    · cases hm
  have hpre : coverProj ⁻¹' V = U₀ ∪ U₁ := by
    ext w; obtain ⟨a, rfl⟩ := surjective_qSub HX isSubgrp_HX w
    simp only [mem_preimage, mem_union]
    constructor
    · rintro ⟨b, hb, hab⟩
      obtain ⟨⟨m, false | true⟩, _, rfl⟩ := qSub_eq_iff.mp hab
      · left; exact ⟨b, hb, (qSub_eq_iff (H := HX) (hH := isSubgrp_HX)).mpr ⟨(m, false), rfl, rfl⟩⟩
      · right; refine ⟨act (0, true) b, ⟨b, hb, rfl⟩,
          (qSub_eq_iff (H := HX) (hH := isSubgrp_HX)).mpr ⟨(m, false), rfl, ?_⟩⟩
        rw [← act_mul]; simp [d5Mul]
    · rintro (⟨b, hb, hba⟩ | ⟨_, ⟨b, hb, rfl⟩, hba⟩)
      · rw [← hba]; exact ⟨b, hb, rfl⟩
      · rw [← hba]
        exact ⟨b, hb, (qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨(0, true), trivial, rfl⟩⟩
  let toF : SurfX → SurfY × Bool := fun w =>
    open scoped Classical in (coverProj w, if w ∈ U₀ then false else true)
  let invF : SurfY × Bool → SurfX := fun p =>
    if p.2 then qX (act (0, true) (localSec HY isSubgrp_HY x p.1))
    else qX (localSec HY isSubgrp_HY x p.1)
  let tBool : Trivialization Bool coverProj :=
    { toOpenPartialHomeomorph :=
        { toFun := toF
          invFun := invF
          source := coverProj ⁻¹' V
          target := V ×ˢ univ
          map_source' := fun w hw => ⟨hw, trivial⟩
          map_target' := by
            rintro ⟨v, false | true⟩ ⟨hv, _⟩ <;>
              simp only [invF, Bool.false_eq_true, ↓reduceIte, mem_preimage]
            · change qY (localSec HY isSubgrp_HY x v) ∈ V
              have hq2 : qY (localSec HY isSubgrp_HY x v) = v := qSub_localSec hv
              rwa [hq2]
            · change qY (act (0, true) (localSec HY isSubgrp_HY x v)) ∈ V
              have hq1 : qY (act (0, true) (localSec HY isSubgrp_HY x v)) =
                  qY (localSec HY isSubgrp_HY x v) :=
                ((qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨(0, true), trivial, rfl⟩).symm
              have hq2 : qY (localSec HY isSubgrp_HY x v) = v := qSub_localSec hv
              rw [hq1, hq2]; exact hv
          left_inv' := by
            intro w hw
            rw [hpre] at hw
            rcases hw with hw0 | hw1
            · rcases hw0 with ⟨a, ha, rfl⟩
              have hmem : qX a ∈ U₀ := ⟨a, ha, rfl⟩
              simp only [toF, invF, hmem, ↓reduceIte, Bool.false_eq_true]
              change qX (localSec HY isSubgrp_HY x (qY a)) = qX a
              rw [localSec_qSub ha]
            · have hn0 : w ∉ U₀ := disjoint_right.mp hdisj hw1
              rcases hw1 with ⟨_, ⟨a, ha, rfl⟩, rfl⟩
              simp only [toF, invF, hn0, ↓reduceIte]
              change qX (act (0, true) (localSec HY isSubgrp_HY x (qY (act (0, true) a)))) = _
              have hqa : qY (act (0, true) a) = qY a :=
                ((qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨(0, true), trivial, rfl⟩).symm
              rw [hqa, localSec_qSub ha]
          right_inv' := by
            rintro ⟨v, false | true⟩ ⟨hv, _⟩
            · have hmem : qX (localSec HY isSubgrp_HY x v) ∈ U₀ :=
                ⟨_, localSec_mem hv, rfl⟩
              simp only [invF, Bool.false_eq_true, ↓reduceIte, toF, hmem, Prod.mk.injEq, and_true]
              exact qSub_localSec hv
            · have hmem1 : qX (act (0, true) (localSec HY isSubgrp_HY x v)) ∈ U₁ :=
                ⟨_, ⟨_, localSec_mem hv, rfl⟩, rfl⟩
              have hn0 : qX (act (0, true) (localSec HY isSubgrp_HY x v)) ∉ U₀ :=
                disjoint_right.mp hdisj hmem1
              simp only [invF, ↓reduceIte, toF, hn0, Prod.mk.injEq, and_true]
              change qY (act (0, true) (localSec HY isSubgrp_HY x v)) = v
              have hq1 : qY (act (0, true) (localSec HY isSubgrp_HY x v)) =
                  qY (localSec HY isSubgrp_HY x v) :=
                ((qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨(0, true), trivial, rfl⟩).symm
              have hq2 : qY (localSec HY isSubgrp_HY x v) = v := qSub_localSec hv
              rw [hq1, hq2]
          open_source := hVo.preimage mdifferentiable_coverProj.continuous
          open_target := hVo.prod isOpen_univ
          continuousOn_toFun := by
            intro w hw
            rw [hpre] at hw
            refine mdifferentiable_coverProj.continuous.continuousWithinAt.prodMk ?_
            rcases hw with hw0 | hw1
            · open scoped Classical in
              have hc0 : ContinuousAt (fun u : SurfX => if u ∈ U₀ then false else true) w := by
                rw [ContinuousAt, if_pos hw0]
                exact tendsto_const_nhds.congr'
                  (Filter.mem_of_superset (hU₀o.mem_nhds hw0) fun u hu => (if_pos hu).symm)
              exact hc0.continuousWithinAt
            · open scoped Classical in
              have hc1 : ContinuousAt (fun u : SurfX => if u ∈ U₀ then false else true) w := by
                rw [ContinuousAt, if_neg (disjoint_right.mp hdisj hw1)]
                exact tendsto_const_nhds.congr'
                  (Filter.mem_of_superset (hU₁o.mem_nhds hw1) fun u hu =>
                    (if_neg (disjoint_right.mp hdisj hu)).symm)
              exact hc1.continuousWithinAt
          continuousOn_invFun := by
            rintro ⟨v, false | true⟩ ⟨hv, _⟩
            · have hc : ContinuousOn (fun p : SurfY × Bool =>
                  qX (localSec HY isSubgrp_HY x p.1)) (V ×ˢ {false}) :=
                (continuous_qSub HX isSubgrp_HX).comp_continuousOn
                  ((continuousOn_localSec HY isSubgrp_HY x).comp continuousOn_fst
                    fun p hp => hp.1)
              have ho : IsOpen (V ×ˢ ({false} : Set Bool)) := hVo.prod (isOpen_discrete _)
              exact ((hc.congr fun ⟨_, b⟩ ⟨_, (hb : b = false)⟩ => by simp [invF, hb]).continuousAt
                (ho.mem_nhds ⟨hv, rfl⟩)).continuousWithinAt
            · have hc : ContinuousOn (fun p : SurfY × Bool =>
                  qX (act (0, true) (localSec HY isSubgrp_HY x p.1))) (V ×ˢ {true}) :=
                (continuous_qSub HX isSubgrp_HX).comp_continuousOn
                  ((continuous_act (0, true)).comp_continuousOn
                    ((continuousOn_localSec HY isSubgrp_HY x).comp continuousOn_fst
                      fun p hp => hp.1))
              have ho : IsOpen (V ×ˢ ({true} : Set Bool)) := hVo.prod (isOpen_discrete _)
              exact (((hc.congr fun ⟨_, b⟩ ⟨_, (hb : b = true)⟩ => by simp [invF, hb]).continuousAt
                (ho.mem_nhds ⟨hv, rfl⟩)).continuousWithinAt) }
      baseSet := V
      open_baseSet := hVo
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  let Fib := ↥(coverProj ⁻¹' {qY x})
  have hfin : (coverProj ⁻¹' {qY x}).Finite := by
    obtain ⟨z, hz⟩ := coverProj_fiber (qY x); rw [hz]; exact (finite_singleton _).insert _
  have : Finite Fib := hfin.to_subtype
  have hdisc : DiscreteTopology Fib := Finite.instDiscreteTopology
  let pt0 : Fib := ⟨qX x, rfl⟩
  let pt1 : Fib := ⟨coverInv (qX x), coverProj_comp_inv (qX x)⟩
  have h01 : pt0 ≠ pt1 := fun h => coverInv_ne (qX x) (congrArg Subtype.val h).symm
  let eqv : Bool ≃ₜ Fib :=
    { toFun := fun b => if b then pt1 else pt0
      invFun := fun p => open scoped Classical in if p = pt0 then false else true
      left_inv := by rintro (false | true) <;> simp [h01.symm]
      right_inv := by
        rintro ⟨w, hw : coverProj w = qY x⟩
        obtain ⟨a, rfl⟩ := surjective_qSub HX isSubgrp_HX w
        obtain ⟨⟨m, false | true⟩, _, rfl⟩ := qSub_eq_iff.mp hw.symm
        · have hp : (⟨qX (act (m, false) x), hw⟩ : Fib) = pt0 :=
            Subtype.ext
              ((qSub_eq_iff (H := HX) (hH := isSubgrp_HX)).mpr ⟨(m, false), rfl, rfl⟩).symm
          dsimp only; rw [hp, if_pos rfl]; rfl
        · have hp : (⟨qX (act (m, true) x), hw⟩ : Fib) = pt1 := Subtype.ext (by
            refine ((qSub_eq_iff (H := HX) (hH := isSubgrp_HX)).mpr ⟨(m, false), rfl, ?_⟩).symm
            rw [← act_mul]; simp [d5Mul])
          dsimp only; rw [hp, if_neg h01.symm]; rfl
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let _ : DiscreteTopology Fib := hdisc
  exact IsEvenlyCovered.of_trivialization (t := tBool.transFiberHomeomorph eqv)
    ⟨x, self_mem_goodNhds x, rfl⟩

/-! ### 8. The flat holomorphic `SL₃`-bundle `E = L ⊕ L ⊕ L⁻²` on `SurfX` -/

open OMA.S_mo_207544

lemma hCover : IsHolomorphicDoubleCover coverProj coverInv where
  holo_proj := mdifferentiable_coverProj
  holo_inv := mdifferentiable_coverInv
  isCovering := isCovering_coverProj
  fiber_card := coverProj_fiber_card
  involutive := coverInv_involutive
  proj_comp_inv := coverProj_comp_inv
  inv_ne := coverInv_ne

def wt : Fin 3 → ZMod 5
  | 0 => 1
  | 1 => 1
  | 2 => -2

lemma wt_sum_zero : (∑ j : Fin 3, wt j) = 0 := by
  simp [Fin.sum_univ_three, wt]; ring

lemma zmod5_one_ne_zero : (1 : ZMod 5) ≠ 0 := by
  have : Fact (1 < 5) := ⟨by norm_num⟩; exact one_ne_zero

lemma wt_add_ne_zero (i j : Fin 3) : wt i + wt j ≠ 0 := by
  have h2 : (1 : ZMod 5) + 1 ≠ 0 := fun h => zmod5_one_ne_zero (by
    have h5 : (5 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 5
    calc (1 : ZMod 5) = 3 * (1 + 1) - 5 := by ring
      _ = 0 := by rw [h, h5]; ring)
  have hm1 : (1 : ZMod 5) + -2 ≠ 0 := fun h => zmod5_one_ne_zero (by linear_combination -h)
  have hm1' : (-2 : ZMod 5) + 1 ≠ 0 := fun h => zmod5_one_ne_zero (by linear_combination -h)
  have hm4 : (-2 : ZMod 5) + -2 ≠ 0 := fun h => zmod5_one_ne_zero (by
    have h5 : (5 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 5
    calc (1 : ZMod 5) = (-2 + -2) + 5 := by ring
      _ = 0 := by rw [h, h5]; ring)
  fin_cases i <;> fin_cases j <;> dsimp [wt] <;> assumption

noncomputable def diagAct (m : ZMod 5) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) where
  toLinearMap :=
    { toFun := fun v j => zpow5 (wt j * m) * v j
      map_add' := fun v w => funext fun j => mul_add _ _ _
      map_smul' := fun c v => funext fun j => by simp [mul_left_comm] }
  cont := continuous_pi fun j => continuous_const.mul (continuous_apply j)

@[simp] lemma diagAct_apply (m : ZMod 5) (v : Fin 3 → ℂ) (j : Fin 3) :
    diagAct m v j = zpow5 (wt j * m) * v j := rfl

@[simp] lemma diagAct_zero (v : Fin 3 → ℂ) : diagAct 0 v = v :=
  funext fun j => by simp

lemma diagAct_zero_eq : diagAct 0 = ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
  ext v j; simp

lemma diagAct_add (a b : ZMod 5) (v : Fin 3 → ℂ) :
    diagAct (a + b) v = diagAct a (diagAct b v) :=
  funext fun j => by simp [mul_add, zpow5_add, mul_assoc]

lemma diagAct_cancel (m : ZMod 5) {u v : Fin 3 → ℂ} (h : diagAct m u = diagAct m v) :
    u = v := by
  have h1 := congrArg (diagAct (-m)) h
  simpa only [← diagAct_add, neg_add_cancel, diagAct_zero] using h1

lemma exists_shiftX (y : XTilde) : ∃ m : ZMod 5, act (m, false) (Quotient.out (qX y)) = y := by
  have h : qX (Quotient.out (qX y)) = qX y := Quotient.out_eq (qX y)
  obtain ⟨⟨m, false | true⟩, (hm : _ = false), hmy⟩ := qSub_eq_iff.mp h
  · exact ⟨m, hmy⟩
  · cases hm

noncomputable def shiftX (y : XTilde) : ZMod 5 := (exists_shiftX y).choose

lemma act_shiftX (y : XTilde) : act (shiftX y, false) (Quotient.out (qX y)) = y :=
  (exists_shiftX y).choose_spec

lemma shiftX_unique {y : XTilde} {m : ZMod 5}
    (hm : act (m, false) (Quotient.out (qX y)) = y) : m = shiftX y := by
  have h1 : act (d5Mul (-shiftX y, false) (m, false)) (Quotient.out (qX y)) =
      Quotient.out (qX y) := by
    rw [act_mul, hm]
    have hsy := act_shiftX y
    have : act (-shiftX y, false) (act (shiftX y, false) (Quotient.out (qX y))) =
        Quotient.out (qX y) := by rw [← act_mul]; simp [d5Mul]
    rwa [hsy] at this
  have h2 := congrArg Prod.fst (act_free _ _ h1)
  simp only [d5Mul] at h2
  linear_combination h2

lemma qX_out (z : SurfX) : qX (Quotient.out z) = z := Quotient.out_eq z

lemma qX_act_rot (m : ZMod 5) (y : XTilde) : qX (act (m, false) y) = qX y :=
  ((qSub_eq_iff (H := HX) (hH := isSubgrp_HX)).mpr ⟨(m, false), rfl, rfl⟩).symm

lemma shiftX_act (m : ZMod 5) (y : XTilde) : shiftX (act (m, false) y) = m + shiftX y := by
  symm; apply shiftX_unique
  rw [qX_act_rot]
  calc act (m + shiftX y, false) (Quotient.out (qX y))
      = act (d5Mul (m, false) (shiftX y, false)) (Quotient.out (qX y)) := rfl
    _ = act (m, false) (act (shiftX y, false) (Quotient.out (qX y))) := act_mul _ _ _
    _ = act (m, false) y := by rw [act_shiftX]

lemma act_shiftX_sub {y₁ y₂ : XTilde} (hq : qX y₁ = qX y₂) :
    act (shiftX y₂ - shiftX y₁, false) y₁ = y₂ := by
  calc act (shiftX y₂ - shiftX y₁, false) y₁
      = act (shiftX y₂ - shiftX y₁, false) (act (shiftX y₁, false) (Quotient.out (qX y₁))) := by
          rw [act_shiftX]
    _ = act (shiftX y₂, false) (Quotient.out (qX y₂)) := by
          rw [← act_mul, hq]; congr 1; simp [d5Mul]
    _ = y₂ := act_shiftX y₂

noncomputable abbrev secX (i : SurfX) : SurfX → XTilde :=
  localSec HX isSubgrp_HX (Quotient.out i)

abbrev baseX (i : SurfX) : Set SurfX := qX '' goodNhds (Quotient.out i)

lemma mem_baseX_self (i : SurfX) : i ∈ baseX i :=
  ⟨Quotient.out i, self_mem_goodNhds _, Quotient.out_eq i⟩

lemma coordShift_locally_const (i j : SurfX) {z₀ : SurfX} (hz₀ : z₀ ∈ baseX i ∩ baseX j) :
    ∃ O : Set SurfX, IsOpen O ∧ z₀ ∈ O ∧
      ∀ z ∈ O, shiftX (secX j z) - shiftX (secX i z) =
        shiftX (secX j z₀) - shiftX (secX i z₀) := by
  let m₀ : ZMod 5 := shiftX (secX j z₀) - shiftX (secX i z₀)
  have hact₀ : act (m₀, false) (secX i z₀) = secX j z₀ :=
    act_shiftX_sub ((qSub_localSec hz₀.1).trans (qSub_localSec hz₀.2).symm)
  let W : Set XTilde :=
    goodNhds (Quotient.out i) ∩ act (m₀, false) ⁻¹' goodNhds (Quotient.out j)
  have hWo : IsOpen W := (isOpen_goodNhds _).inter
    ((isOpen_goodNhds _).preimage (continuous_act _))
  refine ⟨qX '' W, isOpenMap_qSub HX isSubgrp_HX W hWo,
    ⟨secX i z₀, ⟨localSec_mem hz₀.1, by simpa [hact₀] using localSec_mem hz₀.2⟩,
      qSub_localSec hz₀.1⟩, ?_⟩
  rintro _ ⟨y, ⟨hyi, hyj⟩, rfl⟩
  have hseci : secX i (qX y) = y := localSec_qSub hyi
  rw [hseci]
  have hsecj : secX j (qX y) = act (m₀, false) y := by
    rw [← qX_act_rot m₀ y]; exact localSec_qSub hyj
  rw [hsecj, shiftX_act]
  ring

noncomputable def vbCore : VectorBundleCore ℂ SurfX (Fin 3 → ℂ) SurfX where
  baseSet := baseX
  isOpen_baseSet i := isOpenMap_qSub HX isSubgrp_HX _ (isOpen_goodNhds _)
  indexAt := id
  mem_baseSet_at := mem_baseX_self
  coordChange i j z := diagAct (shiftX (secX j z) - shiftX (secX i z))
  coordChange_self i z _ v := by simp
  continuousOn_coordChange i j := by
    intro z₀ hz₀
    obtain ⟨O, hOo, hz₀O, hconst⟩ := coordShift_locally_const i j hz₀
    refine ContinuousAt.continuousWithinAt (continuousAt_const.congr' ?_)
    filter_upwards [hOo.mem_nhds hz₀O] with z hz
    simp [hconst z hz]
  coordChange_comp i j k z _ v := by
    rw [← diagAct_add]; congr 1; ring

instance instContMDiffVB :
    ContMDiffVectorBundle ω (Fin 3 → ℂ) vbCore.Fiber 𝓘(ℂ, ℂ) := by
  refine ContMDiffVectorBundle.mk fun e e' he he' => ?_
  rcases he.out with ⟨i, rfl⟩
  rcases he'.out with ⟨j, rfl⟩
  intro z₀ hz₀
  change z₀ ∈ baseX i ∩ baseX j at hz₀
  obtain ⟨O, hOo, hz₀O, hconst⟩ := coordShift_locally_const i j hz₀
  have hO' : IsOpen (O ∩ (baseX i ∩ baseX j)) :=
    hOo.inter ((vbCore.isOpen_baseSet i).inter (vbCore.isOpen_baseSet j))
  refine (contMDiffAt_const (c := diagAct (shiftX (secX j z₀) - shiftX (secX i z₀)))
    |>.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hO'.mem_nhds ⟨hz₀O, hz₀⟩] with z ⟨hzO, hzij⟩
  ext v k
  change (vbCore.localTriv i).coordChangeL ℂ (vbCore.localTriv j) z v k = _
  rw [vbCore.localTriv_coordChange_eq i j hzij]
  change diagAct (shiftX (secX j z) - shiftX (secX i z)) v k = _
  rw [hconst z hzO]

/-! ### 9. Lifting and descending holomorphic functions and sections along `qX` -/

lemma holoFun_ext {U : Opens SurfX}
    {f g : HoloFun SurfX U} (h : ∀ x : U, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma holoSec_ext {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {E : X → Type*} [TopologicalSpace (TotalSpace (Fin 3 → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin 3 → ℂ) E] {U : Opens X}
    {s t : HoloSection 3 E U} (h : ∀ x : U, s.toFun x = t.toFun x) : s = t := by
  cases s; cases t; congr; exact funext h

noncomputable def liftFun {U : Opens SurfX} (a : HoloFun SurfX U) (y : XTilde) : ℂ :=
  open scoped Classical in if hy : qX y ∈ (U : Set SurfX) then a.toFun ⟨qX y, hy⟩ else 0

lemma liftFun_rot {U : Opens SurfX} (a : HoloFun SurfX U) (m : ZMod 5) (y : XTilde) :
    liftFun a (act (m, false) y) = liftFun a y := by
  by_cases hy : qX y ∈ (U : Set SurfX)
  · have hym : qX (act (m, false) y) ∈ (U : Set SurfX) := (qX_act_rot m y).symm ▸ hy
    unfold liftFun; rw [dif_pos hym, dif_pos hy]; congr 1; exact Subtype.ext (qX_act_rot m y)
  · have hym : qX (act (m, false) y) ∉ (U : Set SurfX) := fun h => hy (qX_act_rot m y ▸ h)
    unfold liftFun; rw [dif_neg hym, dif_neg hy]

lemma liftFun_holo {U : Opens SurfX} (a : HoloFun SurfX U) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (liftFun a) (qX ⁻¹' (U : Set SurfX)) :=
  (a.holo'.comp (mdifferentiable_qSub HX isSubgrp_HX).mdifferentiableOn
    (fun _ hy => hy)).congr fun _ _ => rfl

noncomputable def descendFun (U : Opens SurfX) (f : XTilde → ℂ)
    (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (qX ⁻¹' (U : Set SurfX)))
    (hinv : ∀ y, qX y ∈ (U : Set SurfX) → ∀ m : ZMod 5, f (act (m, false) y) = f y) :
    HoloFun SurfX U where
  toFun z := f (Quotient.out z.1)
  holo' := by
    intro z hz
    have hmem : z ∈ baseX z := mem_baseX_self z
    have hqzz : qX (secX z z) = z := qSub_localSec (H := HX) (hH := isSubgrp_HX) hmem
    have hyU : secX z z ∈ qX ⁻¹' (U : Set SurfX) := by
      show qX (secX z z) ∈ (U : Set SurfX); rwa [hqzz]
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (secX z) z :=
      mdifferentiableAt_localSec HX isSubgrp_HX (Quotient.out z) hmem
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (secX z z) :=
      (hf (secX z z) hyU).mdifferentiableAt
        ((U.isOpen.preimage (continuous_qSub HX isSubgrp_HX)).mem_nhds hyU)
    refine ((h2.comp z h1).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    have hop : IsOpen (baseX z ∩ (U : Set SurfX)) := (vbCore.isOpen_baseSet z).inter U.isOpen
    filter_upwards [hop.mem_nhds ⟨hmem, hz⟩] with w ⟨hwB, hwU⟩
    simp only [extendByZero, hwU, ↓reduceDIte, Function.comp_apply]
    have hqw : qX (secX z w) = w := qSub_localSec (H := HX) (hH := isSubgrp_HX) hwB
    have hact : act (shiftX (secX z w), false) (Quotient.out w) = secX z w := by
      simpa [hqw] using act_shiftX (secX z w)
    have houtU : qX (Quotient.out w) ∈ (U : Set SurfX) := (qX_out w).symm ▸ hwU
    rw [← hact, hinv (Quotient.out w) houtU]

lemma descendFun_qX (U : Opens SurfX) (f : XTilde → ℂ)
    (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (qX ⁻¹' (U : Set SurfX)))
    (hinv : ∀ y, qX y ∈ (U : Set SurfX) → ∀ m : ZMod 5, f (act (m, false) y) = f y)
    {y : XTilde} (hy : qX y ∈ (U : Set SurfX)) :
    (descendFun U f hf hinv).toFun ⟨qX y, hy⟩ = f y := by
  change f (Quotient.out (qX y)) = f y
  have houtU : qX (Quotient.out (qX y)) ∈ (U : Set SurfX) := (qX_out (qX y)).symm ▸ hy
  exact (hinv _ houtU (shiftX y)).symm.trans (congrArg f (act_shiftX y))

lemma liftFun_descendFun (U : Opens SurfX) (f : XTilde → ℂ)
    (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (qX ⁻¹' (U : Set SurfX)))
    (hinv : ∀ y, qX y ∈ (U : Set SurfX) → ∀ m : ZMod 5, f (act (m, false) y) = f y)
    {y : XTilde} (hy : qX y ∈ (U : Set SurfX)) :
    liftFun (descendFun U f hf hinv) y = f y := by
  simp only [liftFun, hy, ↓reduceDIte]; exact descendFun_qX U f hf hinv hy

noncomputable def constHoloFun (U : Opens SurfX) (c : ℂ) : HoloFun SurfX U :=
  descendFun U (fun _ => c) (mdifferentiable_const.mdifferentiableOn) (fun _ _ _ => rfl)

lemma liftFun_const {U : Opens SurfX} (c : ℂ) {y : XTilde} (hy : qX y ∈ (U : Set SurfX)) :
    liftFun (constHoloFun U c) y = c :=
  liftFun_descendFun U (fun _ => c) mdifferentiable_const.mdifferentiableOn
    (fun _ _ _ => rfl) hy

noncomputable def liftVec (y : XTilde) (v : vbCore.Fiber (qX y)) : Fin 3 → ℂ :=
  diagAct (shiftX y - shiftX (secX (qX y) (qX y))) v

lemma liftVec_rot (m : ZMod 5) (y : XTilde) (v : Fin 3 → ℂ) :
    liftVec (act (m, false) y) v = diagAct m (liftVec y v) := by
  unfold liftVec
  rw [qX_act_rot, shiftX_act, ← diagAct_add]; congr 1; ring

lemma liftVec_eq_triv {i : SurfX} {y : XTilde} (hy : y ∈ goodNhds (Quotient.out i))
    (v : vbCore.Fiber (qX y)) :
    liftVec y v = (vbCore.localTriv i ⟨qX y, v⟩).2 := by
  unfold liftVec
  have hsec : secX i (qX y) = y := localSec_qSub hy
  have hmem : qX y ∈ baseX i := ⟨y, hy, rfl⟩
  rw [vbCore.localTriv_apply]
  change diagAct (shiftX y - shiftX (secX (qX y) (qX y))) v =
    diagAct (shiftX (secX i (qX y)) - shiftX (secX (qX y) (qX y))) v
  rw [hsec]

noncomputable def liftSec {U : Opens SurfX} (s : HoloSection 3 vbCore.Fiber U)
    (y : XTilde) : Fin 3 → ℂ :=
  open scoped Classical in
  if hy : qX y ∈ (U : Set SurfX) then liftVec y (s.toFun ⟨qX y, hy⟩) else 0

lemma liftSec_rot {U : Opens SurfX} (s : HoloSection 3 vbCore.Fiber U)
    (m : ZMod 5) (y : XTilde) :
    liftSec s (act (m, false) y) = diagAct m (liftSec s y) := by
  by_cases hy : qX y ∈ (U : Set SurfX)
  · have hym : qX (act (m, false) y) ∈ (U : Set SurfX) := by rwa [qX_act_rot]
    simp only [liftSec, hy, hym, ↓reduceDIte]
    have hsec : s.toFun ⟨qX (act (m, false) y), hym⟩ = s.toFun ⟨qX y, hy⟩ := by
      congr 1; exact Subtype.ext (qX_act_rot m y)
    rw [hsec]; exact liftVec_rot m y _
  · have hym : qX (act (m, false) y) ∉ (U : Set SurfX) := by rwa [qX_act_rot]
    simp [liftSec, hy, hym]

lemma liftSec_holo {U : Opens SurfX} (s : HoloSection 3 vbCore.Fiber U) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) (liftSec s) (qX ⁻¹' (U : Set SurfX)) := by
  intro y (hy : qX y ∈ (U : Set SurfX))
  let i : SurfX := qX y
  have hy_eq : qX (Quotient.out i) = qX y := Quotient.out_eq i
  obtain ⟨⟨m, false | true⟩, (hm : _ = false), hmy⟩ := qSub_eq_iff.mp hy_eq.symm
  · have hmyW : act (m, false) y ∈ goodNhds (Quotient.out i) := by
      rw [hmy]; exact self_mem_goodNhds _
    let secMap : SurfX → TotalSpace (Fin 3 → ℂ) vbCore.Fiber :=
      fun z => TotalSpace.mk' (Fin 3 → ℂ) z (extendByZero s.toFun z)
    have hsecAt : MDifferentiableAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ)) secMap (qX y) :=
      (s.holo' (qX y) hy).mdifferentiableAt (U.isOpen.mem_nhds hy)
    have he_mem : MemTrivializationAtlas (vbCore.localTriv i) := ⟨i, rfl⟩
    have htrivAt : MDifferentiableAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ))
        (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ)) (vbCore.localTriv i) (secMap (qX y)) := by
      have hsrc : secMap (qX y) ∈ (vbCore.localTriv i).source := by
        rw [(vbCore.localTriv i).source_eq]; exact mem_baseX_self i
      exact (((vbCore.localTriv i).contMDiffOn (n := ω) (IB := 𝓘(ℂ, ℂ))).mdifferentiableOn
        (by simp) _ hsrc).mdifferentiableAt ((vbCore.localTriv i).open_source.mem_nhds hsrc)
    have hsnd : MDifferentiable (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ)) 𝓘(ℂ, Fin 3 → ℂ)
        (Prod.snd : SurfX × (Fin 3 → ℂ) → Fin 3 → ℂ) :=
      (contMDiff_snd : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ)) 𝓘(ℂ, Fin 3 → ℂ) ω
        Prod.snd).mdifferentiable (by simp)
    have hcomp : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ)
        (fun w : XTilde => diagAct (-m) ((vbCore.localTriv i (secMap (qX (act (m, false) w)))).2))
        y := by
      have hqAt : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w => qX (act (m, false) w)) y :=
        (mdifferentiable_qSub HX isSubgrp_HX _).comp y
          (((contMDiff_act (m, false)).mdifferentiable (by simp)) y)
      have hqeq : qX (act (m, false) y) = qX y := qX_act_rot m y
      have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ)
          (fun w => (vbCore.localTriv i (secMap (qX (act (m, false) w)))).2) y :=
        (hsnd _).comp y ((hqeq.symm ▸ htrivAt).comp y ((hqeq.symm ▸ hsecAt).comp y hqAt))
      exact (((diagAct (-m)).contDiff.contMDiff (n := ω)).mdifferentiable (by simp) _).comp y h1
    refine (hcomp.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    have hop : IsOpen (act (m, false) ⁻¹' goodNhds (Quotient.out i) ∩ qX ⁻¹' (U : Set SurfX)) :=
      ((isOpen_goodNhds _).preimage (continuous_act _)).inter
        (U.isOpen.preimage (continuous_qSub HX isSubgrp_HX))
    filter_upwards [hop.mem_nhds ⟨hmyW, hy⟩] with w ⟨hwW, hwU⟩
    have hwmU : qX (act (m, false) w) ∈ (U : Set SurfX) := by rwa [qX_act_rot]
    simp only [secMap, extendByZero, hwmU, ↓reduceDIte]
    rw [← liftVec_eq_triv hwW]
    have hls : liftVec (act (m, false) w) (s.toFun ⟨qX (act (m, false) w), hwmU⟩) =
        liftSec s (act (m, false) w) := by simp [liftSec, hwmU]
    rw [hls, liftSec_rot, ← diagAct_add, neg_add_cancel, diagAct_zero]
  · cases hm

noncomputable def descendSec (U : Opens SurfX) (f : XTilde → Fin 3 → ℂ)
    (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) f (qX ⁻¹' (U : Set SurfX)))
    (heq : ∀ y, qX y ∈ (U : Set SurfX) → ∀ m : ZMod 5, f (act (m, false) y) = diagAct m (f y)) :
    HoloSection 3 vbCore.Fiber U where
  toFun z := diagAct (shiftX (secX z.1 z.1)) (f (Quotient.out z.1))
  holo' := by
    intro z hz
    let e := vbCore.localTriv z
    have he_mem : MemTrivializationAtlas e := ⟨z, rfl⟩
    have hzB : z ∈ baseX z := mem_baseX_self z
    have hqzz : qX (secX z z) = z := qSub_localSec (H := HX) (hH := isSubgrp_HX) hzB
    have hyU : secX z z ∈ qX ⁻¹' (U : Set SurfX) := by
      show qX (secX z z) ∈ (U : Set SurfX); rwa [hqzz]
    have hcoord : MDifferentiableAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ))
        (fun w : SurfX => (w, f (secX z w))) z := by
      have hfAt : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) (fun w => f (secX z w)) z :=
        ((hf _ hyU).mdifferentiableAt
          ((U.isOpen.preimage (continuous_qSub HX isSubgrp_HX)).mem_nhds hyU)).comp z
          (mdifferentiableAt_localSec HX isSubgrp_HX (Quotient.out z) hzB)
      exact mdifferentiableAt_id.prodMk hfAt
    have hsymm : MDifferentiableAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ))
        (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 3 → ℂ)) e.toOpenPartialHomeomorph.symm (z, f (secX z z)) := by
      have hmemT : (z, f (secX z z)) ∈ e.target := by
        rw [e.target_eq]; exact ⟨hzB, trivial⟩
      exact ((e.contMDiffOn_symm (n := ω) (IB := 𝓘(ℂ, ℂ))).mdifferentiableOn (by simp) _
        hmemT).mdifferentiableAt (e.open_target.mem_nhds hmemT)
    refine ((hsymm.comp z hcoord).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    have hop : IsOpen (baseX z ∩ (U : Set SurfX)) := (vbCore.isOpen_baseSet z).inter U.isOpen
    filter_upwards [hop.mem_nhds ⟨hzB, hz⟩] with w ⟨hwB, hwU⟩
    simp only [Function.comp_apply, extendByZero, hwU, ↓reduceDIte]
    have hsrc : TotalSpace.mk' (Fin 3 → ℂ) w
        (diagAct (shiftX (secX w w)) (f (Quotient.out w))) ∈ e.source := by
      rw [e.source_eq]; exact hwB
    suffices happ : e (TotalSpace.mk' (Fin 3 → ℂ) w
        (diagAct (shiftX (secX w w)) (f (Quotient.out w)))) = (w, f (secX z w)) by
      rw [← happ]; exact (e.left_inv hsrc).symm
    rw [vbCore.localTriv_apply]
    congr 1
    change diagAct (shiftX (secX z w) - shiftX (secX w w))
      (diagAct (shiftX (secX w w)) (f (Quotient.out w))) = f (secX z w)
    rw [← diagAct_add, sub_add_cancel]
    have hqw : qX (secX z w) = w := qSub_localSec (H := HX) (hH := isSubgrp_HX) hwB
    have hact : act (shiftX (secX z w), false) (Quotient.out w) = secX z w := by
      simpa [hqw] using act_shiftX (secX z w)
    have houtU : qX (Quotient.out w) ∈ (U : Set SurfX) := (qX_out w).symm ▸ hwU
    rw [← heq (Quotient.out w) houtU, hact]

lemma liftSec_descendSec (U : Opens SurfX) (f : XTilde → Fin 3 → ℂ)
    (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) f (qX ⁻¹' (U : Set SurfX)))
    (heq : ∀ y, qX y ∈ (U : Set SurfX) → ∀ m : ZMod 5, f (act (m, false) y) = diagAct m (f y))
    {y : XTilde} (hy : qX y ∈ (U : Set SurfX)) :
    liftSec (descendSec U f hf heq) y = f y := by
  simp only [liftSec, hy, ↓reduceDIte, descendSec, liftVec]
  have houtU : qX (Quotient.out (qX y)) ∈ (U : Set SurfX) := (qX_out (qX y)).symm ▸ hy
  rw [← diagAct_add, sub_add_cancel, ← heq _ houtU, act_shiftX]

lemma eq_of_liftSec_eq {U : Opens SurfX} {s t : HoloSection 3 vbCore.Fiber U}
    (h : ∀ y, qX y ∈ (U : Set SurfX) → liftSec s y = liftSec t y) : s = t := by
  refine holoSec_ext fun ⟨z, hz⟩ => ?_
  obtain ⟨y, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  have hy := h y hz
  have hl : ∀ r : HoloSection 3 vbCore.Fiber U, liftSec r y = liftVec y (r.toFun ⟨qX y, hz⟩) :=
    fun r => dif_pos hz
  rw [hl s, hl t] at hy; exact diagAct_cancel _ hy

lemma liftSec_restrict {V U : Opens SurfX} (hVU : V ≤ U) (s : HoloSection 3 vbCore.Fiber U)
    {y : XTilde} (hy : qX y ∈ (V : Set SurfX)) :
    liftSec (s.restrict hVU) y = liftSec s y := by
  simp [liftSec, hy, hVU hy, HoloSection.restrict]

lemma liftSec_isAdd {U : Opens SurfX} {s₁ s₂ s : HoloSection 3 vbCore.Fiber U}
    (h : HoloSection.IsAdd s₁ s₂ s) (y : XTilde) :
    liftSec s y = liftSec s₁ y + liftSec s₂ y := by
  by_cases hy : qX y ∈ (U : Set SurfX)
  · unfold liftSec; rw [dif_pos hy, dif_pos hy, dif_pos hy, h ⟨qX y, hy⟩]; exact map_add _ _ _
  · simp [liftSec, hy]

lemma liftSec_isSMul {U : Opens SurfX} {a : HoloFun SurfX U}
    {s as : HoloSection 3 vbCore.Fiber U} (h : HoloSection.IsSMul a s as) (y : XTilde) :
    liftSec as y = liftFun a y • liftSec s y := by
  by_cases hy : qX y ∈ (U : Set SurfX)
  · unfold liftSec liftFun; rw [dif_pos hy, dif_pos hy, dif_pos hy, h ⟨qX y, hy⟩]
    exact map_smul _ _ _
  · simp [liftSec, liftFun, hy]

noncomputable def zeroSec (U : Opens SurfX) : HoloSection 3 vbCore.Fiber U :=
  descendSec U (fun _ => 0) mdifferentiable_const.mdifferentiableOn (fun _ _ m => by simp)

lemma liftSec_zero {U : Opens SurfX} {y : XTilde} (hy : qX y ∈ (U : Set SurfX)) :
    liftSec (zeroSec U) y = 0 :=
  liftSec_descendSec U (fun _ => 0) mdifferentiable_const.mdifferentiableOn
    (fun _ _ m => by simp) hy

noncomputable def addSec {U : Opens SurfX} (s₁ s₂ : HoloSection 3 vbCore.Fiber U) :
    HoloSection 3 vbCore.Fiber U :=
  descendSec U (fun y => liftSec s₁ y + liftSec s₂ y)
    (fun y hy => by
      have h1 := (liftSec_holo s₁ y hy).prodMk_space (liftSec_holo s₂ y hy)
      exact ((differentiable_fst.add differentiable_snd : Differentiable ℂ
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 + p.2)).mdifferentiable
          _).comp_mdifferentiableWithinAt
        y h1)
    (fun y _ m => by simp [liftSec_rot])

lemma isAdd_addSec {U : Opens SurfX} (s₁ s₂ : HoloSection 3 vbCore.Fiber U) :
    HoloSection.IsAdd s₁ s₂ (addSec s₁ s₂) := by
  rintro ⟨z, hz⟩
  obtain ⟨y, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  have h : liftSec (addSec s₁ s₂) y = liftSec s₁ y + liftSec s₂ y :=
    liftSec_descendSec U _ _ _ hz
  have hl : ∀ t : HoloSection 3 vbCore.Fiber U, liftSec t y = liftVec y (t.toFun ⟨qX y, hz⟩) :=
    fun t => dif_pos hz
  rw [hl (addSec s₁ s₂), hl s₁, hl s₂] at h
  exact diagAct_cancel _ (h.trans (map_add _ _ _).symm)

noncomputable def smulSec {U : Opens SurfX} (a : HoloFun SurfX U)
    (s : HoloSection 3 vbCore.Fiber U) : HoloSection 3 vbCore.Fiber U :=
  descendSec U (fun y => liftFun a y • liftSec s y)
    (fun y hy => by
      have h1 := (liftFun_holo a y hy).prodMk_space (liftSec_holo s y hy)
      have hd : Differentiable ℂ (fun p : ℂ × (Fin 3 → ℂ) => p.1 • p.2) := by fun_prop
      exact (hd.mdifferentiable _).comp_mdifferentiableWithinAt y h1)
    (fun y _ m => by simp [liftFun_rot, liftSec_rot])

lemma isSMul_smulSec {U : Opens SurfX} (a : HoloFun SurfX U)
    (s : HoloSection 3 vbCore.Fiber U) :
    HoloSection.IsSMul a s (smulSec a s) := by
  rintro ⟨z, hz⟩
  obtain ⟨y, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  have h : liftSec (smulSec a s) y = liftFun a y • liftSec s y :=
    liftSec_descendSec U _ _ _ hz
  have hl : ∀ t : HoloSection 3 vbCore.Fiber U, liftSec t y = liftVec y (t.toFun ⟨qX y, hz⟩) :=
    fun t => dif_pos hz
  have hla : liftFun a y = a.toFun ⟨qX y, hz⟩ := dif_pos hz
  rw [hl (smulSec a s), hl s, hla] at h
  exact diagAct_cancel _ (h.trans (map_smul _ _ _).symm)

lemma det_diagAct (m : ZMod 5) (M : Fin 3 → Fin 3 → ℂ) :
    Matrix.det (fun k j => diagAct m (M k) j) = Matrix.det M := by
  have heq : (fun k j => diagAct m (M k) j) =
      Matrix.of M * Matrix.diagonal (fun j => zpow5 (wt j * m)) := by
    ext k j; simp [Matrix.mul_diagonal, mul_comm]
  rw [heq, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ j : Fin 3, zpow5 (wt j * m)) = 1 := by
    simp only [Fin.prod_univ_three, ← zpow5_add, ← add_mul]
    have hs : wt 0 + wt 1 + wt 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using wt_sum_zero
    rw [hs, zero_mul, zpow5_zero]
  rw [hprod, mul_one]; rfl

lemma mdifferentiableOn_pi_iff {U : Set XTilde} {f : XTilde → Fin 3 → ℂ} :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) f U ↔
      ∀ j : Fin 3, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => f y j) U := by
  refine ⟨fun hf j y hy => ?_, fun hf y hy => ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℂ) j).contDiff.contMDiff.mdifferentiable
      one_ne_zero _).comp_mdifferentiableWithinAt y (hf y hy)
  · have hsum : f = fun w => ∑ j : Fin 3, ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) j
        (f w j) := by
      ext w k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    have step : ∀ (S : Finset (Fin 3)),
        MDifferentiableWithinAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ)
          (fun w => ∑ j ∈ S, ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) j (f w j)) U y := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa using mdifferentiableWithinAt_const
      | insert j S hj ih =>
        simp only [Finset.sum_insert hj]
        have hj' := (((ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) j).contDiff
          ).contMDiff (n := ω) |>.mdifferentiable (by simp) _).comp_mdifferentiableWithinAt
          y (hf j y hy)
        exact ((differentiable_fst.add differentiable_snd : Differentiable ℂ
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 + p.2)).mdifferentiable
          _).comp_mdifferentiableWithinAt
          y (hj'.prodMk_space ih)
    exact step Finset.univ

lemma mdifferentiableOn_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) {U : Set XTilde}
    {f : ι → XTilde → ℂ}
    (hf : ∀ i ∈ S, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f i) U) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => ∑ i ∈ S, f i y) U := by
  induction S using Finset.induction_on with
  | empty => simpa using mdifferentiable_const.mdifferentiableOn
  | insert i S hi ih =>
    intro y hy
    simp only [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i S) y hy
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) y hy
    exact ((differentiable_fst.add differentiable_snd : Differentiable ℂ
        (fun p : ℂ × ℂ => p.1 + p.2)).mdifferentiable _).comp_mdifferentiableWithinAt
      y (h1.prodMk_space h2)

lemma mdifferentiableOn_mul {U : Set XTilde} {f g : XTilde → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f U)
    (hg : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g U) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => f y * g y) U := fun y hy =>
  ((differentiable_fst.mul differentiable_snd : Differentiable ℂ
      (fun p : ℂ × ℂ => p.1 * p.2)).mdifferentiable _).comp_mdifferentiableWithinAt
    y ((hf y hy).prodMk_space (hg y hy))

noncomputable def sl3Struct : HolomorphicSLStructure 3 vbCore.Fiber where
  vol _ := Matrix.detRowAlternating
  vol_ne_zero _ h := by
    have h1 : (Matrix.detRowAlternating : (Fin 3 → ℂ) [⋀^Fin 3]→ₗ[ℂ] ℂ)
        (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
      exact Matrix.det_one
    rw [h] at h1; exact one_ne_zero h1.symm
  vol_holo U s := by
    let F : XTilde → ℂ := fun y => Matrix.det (fun k j => liftSec (s k) y j)
    have hF_holo : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F (qX ⁻¹' (U : Set SurfX)) := by
      have hent : ∀ k j : Fin 3,
          MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => liftSec (s k) y j)
            (qX ⁻¹' (U : Set SurfX)) :=
        fun k j => mdifferentiableOn_pi_iff.mp (liftSec_holo (s k)) j
      have hdet : F = fun y =>
          liftSec (s 0) y 0 * (liftSec (s 1) y 1 * liftSec (s 2) y 2 +
            (-(1 : ℂ)) * (liftSec (s 1) y 2 * liftSec (s 2) y 1)) +
          ((-(1 : ℂ)) * (liftSec (s 0) y 1 * (liftSec (s 1) y 0 * liftSec (s 2) y 2 +
            (-(1 : ℂ)) * (liftSec (s 1) y 2 * liftSec (s 2) y 0))) +
          liftSec (s 0) y 2 * (liftSec (s 1) y 0 * liftSec (s 2) y 1 +
            (-(1 : ℂ)) * (liftSec (s 1) y 1 * liftSec (s 2) y 0))) := by
        ext y; change Matrix.det (Matrix.of fun k j => liftSec (s k) y j) = _
        rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]; ring
      rw [hdet]
      have neg1 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun _ : XTilde => -(1 : ℂ))
          (qX ⁻¹' (U : Set SurfX)) := mdifferentiable_const.mdifferentiableOn
      have add2 : ∀ {a b : XTilde → ℂ},
          MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) a (qX ⁻¹' (U : Set SurfX)) →
          MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) b (qX ⁻¹' (U : Set SurfX)) →
          MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => a y + b y) (qX ⁻¹' (U : Set SurfX)) :=
        fun ha hb y hy => ((differentiable_fst.add differentiable_snd : Differentiable ℂ
        (fun p : ℂ × ℂ => p.1 + p.2)).mdifferentiable _).comp_mdifferentiableWithinAt
          y ((ha y hy).prodMk_space (hb y hy))
      exact add2
        (mdifferentiableOn_mul (hent 0 0) (add2 (mdifferentiableOn_mul (hent 1 1) (hent 2 2))
          (mdifferentiableOn_mul neg1 (mdifferentiableOn_mul (hent 1 2) (hent 2 1)))))
        (add2
          (mdifferentiableOn_mul neg1 (mdifferentiableOn_mul (hent 0 1)
            (add2 (mdifferentiableOn_mul (hent 1 0) (hent 2 2))
              (mdifferentiableOn_mul neg1 (mdifferentiableOn_mul (hent 1 2) (hent 2 0))))))
          (mdifferentiableOn_mul (hent 0 2) (add2 (mdifferentiableOn_mul (hent 1 0) (hent 2 1))
            (mdifferentiableOn_mul neg1 (mdifferentiableOn_mul (hent 1 1) (hent 2 0))))))
    have hF_inv : ∀ y, qX y ∈ (U : Set SurfX) → ∀ m : ZMod 5, F (act (m, false) y) = F y := by
      intro y _ m; simp only [F, liftSec_rot]; exact det_diagAct m _
    refine (descendFun U F hF_holo hF_inv).holo'.congr fun z hz => ?_
    simp only [extendByZero, dif_pos hz]
    obtain ⟨y, rfl⟩ := surjective_qSub HX isSubgrp_HX z
    have hdq := descendFun_qX U F hF_holo hF_inv hz
    change Matrix.det (fun k j => (s k).toFun ⟨qX y, hz⟩ j) =
      (descendFun U F hF_holo hF_inv).toFun ⟨qX y, hz⟩
    rw [hdq]
    have hl : ∀ k, liftSec (s k) y = liftVec y ((s k).toFun ⟨qX y, hz⟩) :=
      fun k => dif_pos hz
    simp only [F, hl, liftVec]; exact (det_diagAct _ _).symm

/-! ### 10. Construction and perfectness of the pushforward pairing `ψ` -/

lemma qX_preimage_coverProj (U : Opens SurfY) :
    qX ⁻¹' (hCover.preimageOpen U : Set SurfX) = qY ⁻¹' (U : Set SurfY) := rfl

lemma qY_act (g : D5) (y : XTilde) : qY (act g y) = qY y :=
  ((qSub_eq_iff (H := HY) (hH := isSubgrp_HY)).mpr ⟨g, trivial, rfl⟩).symm

lemma act_inv_rot (m : ZMod 5) (y : XTilde) :
    act (0, true) (act (m, false) y) = act (-m, false) (act (0, true) y) := by
  simp only [← act_mul, d5Mul]; simp

lemma act_inv_inv (y : XTilde) : act (0, true) (act (0, true) y) = y := by
  rw [← act_mul]; simp [d5Mul]

noncomputable def psiRaw (U : Opens SurfY)
    (v w : HoloSection 3 vbCore.Fiber (hCover.preimageOpen U)) (y : XTilde) : ℂ :=
  ∑ j : Fin 3, liftSec v y j * liftSec w (act (0, true) y) j

lemma psiRaw_holo (U : Opens SurfY)
    (v w : HoloSection 3 vbCore.Fiber (hCover.preimageOpen U)) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (psiRaw U v w)
      (qX ⁻¹' (hCover.preimageOpen U : Set SurfX)) := by
  refine mdifferentiableOn_sum Finset.univ fun j _ =>
    mdifferentiableOn_mul (mdifferentiableOn_pi_iff.mp (liftSec_holo v) j) ?_
  exact (mdifferentiableOn_pi_iff.mp (liftSec_holo w) j).comp
    ((contMDiff_act (0, true)).mdifferentiable (by simp)).mdifferentiableOn
    fun y (hy : qY y ∈ (U : Set SurfY)) =>
      show qY (act (0, true) y) ∈ (U : Set SurfY) by rwa [qY_act]

lemma psiRaw_inv (U : Opens SurfY)
    (v w : HoloSection 3 vbCore.Fiber (hCover.preimageOpen U))
    (y : XTilde) (_ : qX y ∈ (hCover.preimageOpen U : Set SurfX)) (m : ZMod 5) :
    psiRaw U v w (act (m, false) y) = psiRaw U v w y := by
  simp only [psiRaw, act_inv_rot, liftSec_rot, diagAct_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (zpow5 (wt j * m) * liftSec v y j) * (zpow5 (wt j * -m) * liftSec w (act (0, true) y) j)
      = (zpow5 (wt j * m) * zpow5 (-(wt j * m))) *
          (liftSec v y j * liftSec w (act (0, true) y) j) := by
          rw [mul_neg]; ring
    _ = liftSec v y j * liftSec w (act (0, true) y) j := by
          rw [← zpow5_add, add_neg_cancel, zpow5_zero, one_mul]

lemma liftFun_invPull {U : Opens SurfY} (a : HoloFun SurfX (hCover.preimageOpen U))
    {y : XTilde} (hy : qY y ∈ (U : Set SurfY)) :
    liftFun (hCover.invPull a) y = liftFun a (act (0, true) y) := by
  have hy' : qY (act (0, true) y) ∈ (U : Set SurfY) := by rwa [qY_act]
  simp [liftFun, show qX y ∈ (hCover.preimageOpen U : Set SurfX) from hy,
    show qX (act (0, true) y) ∈ (hCover.preimageOpen U : Set SurfX) from hy',
    IsHolomorphicDoubleCover.invPull, HoloFun.pullback]; rfl

lemma liftFun_projPull {U : Opens SurfY} (f : HoloFun SurfY U)
    {y : XTilde} (hy : qY y ∈ (U : Set SurfY)) :
    liftFun (hCover.projPull f) (act (0, true) y) = liftFun (hCover.projPull f) y := by
  have hy' : qY (act (0, true) y) ∈ (U : Set SurfY) := by rwa [qY_act]
  simp only [liftFun, show qX y ∈ (hCover.preimageOpen U : Set SurfX) from hy,
    show qX (act (0, true) y) ∈ (hCover.preimageOpen U : Set SurfX) from hy', ↓reduceDIte,
    IsHolomorphicDoubleCover.projPull, HoloFun.pullback]
  congr 1; exact Subtype.ext (qY_act (0, true) y)

lemma eq_of_liftFun_eq {U : Opens SurfX} {a b : HoloFun SurfX U}
    (h : ∀ y, qX y ∈ (U : Set SurfX) → liftFun a y = liftFun b y) : a = b := by
  refine holoFun_ext fun ⟨z, hz⟩ => ?_
  obtain ⟨y, rfl⟩ := surjective_qSub HX isSubgrp_HX z
  have := h y hz; simpa [liftFun, hz] using this

lemma liftFun_add {U : Opens SurfX} (a b : HoloFun SurfX U) (y : XTilde) :
    liftFun (a + b) y = liftFun a y + liftFun b y := by
  by_cases hy : qX y ∈ (U : Set SurfX)
  · unfold liftFun; rw [dif_pos hy, dif_pos hy, dif_pos hy]; rfl
  · unfold liftFun; rw [dif_neg hy, dif_neg hy, dif_neg hy, add_zero]

lemma liftFun_mul {U : Opens SurfX} (a b : HoloFun SurfX U) {y : XTilde}
    (hy : qX y ∈ (U : Set SurfX)) :
    liftFun (a * b) y = liftFun a y * liftFun b y := by
  unfold liftFun; rw [dif_pos hy, dif_pos hy, dif_pos hy]; rfl

noncomputable def psiPairing : PushforwardPairing 3 hCover vbCore.Fiber where
  app U v w := descendFun (hCover.preimageOpen U) (psiRaw U v w)
    (psiRaw_holo U v w) (psiRaw_inv U v w)
  map_restrict V U hVU v w := eq_of_liftFun_eq fun y (hy : qY y ∈ (V : Set SurfY)) => by
    have hyU : qY y ∈ (U : Set SurfY) := hVU hy
    have hsy : qY (act (0, true) y) ∈ (V : Set SurfY) := by rwa [qY_act]
    have hyX : qX y ∈ (hCover.preimageOpen V : Set SurfX) := hy
    have hsyX : qX (act (0, true) y) ∈ (hCover.preimageOpen V : Set SurfX) := hsy
    rw [liftFun_descendFun _ _ _ _ hyX]
    have hr : liftFun (@HoloFun.restrict SurfX _ _ (hCover.preimageOpen V)
        (hCover.preimageOpen U) (@Set.preimage_mono SurfX SurfY coverProj V U hVU)
        (descendFun _ (psiRaw U v w) (psiRaw_holo U v w) (psiRaw_inv U v w))) y =
        psiRaw U v w y := by
      unfold liftFun; rw [dif_pos hyX]
      exact descendFun_qX (hCover.preimageOpen U) (psiRaw U v w)
        (psiRaw_holo U v w) (psiRaw_inv U v w) hyU
    rw [hr]
    have hrv := liftSec_restrict (@Set.preimage_mono SurfX SurfY coverProj V U hVU) v hyX
    have hrw := liftSec_restrict (@Set.preimage_mono SurfX SurfY coverProj V U hVU) w hsyX
    simp only [psiRaw, hrv, hrw]
  add_left U v₁ v₂ v w hv := eq_of_liftFun_eq fun y hy => by
    rw [liftFun_add]
    simp only [liftFun_descendFun _ _ _ _ hy, psiRaw, liftSec_isAdd hv, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
  add_right U v w₁ w₂ w hw := eq_of_liftFun_eq fun y hy => by
    rw [liftFun_add]
    simp only [liftFun_descendFun _ _ _ _ hy, psiRaw, liftSec_isAdd hw, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]
  smul_base_left U f v fv w hfv := eq_of_liftFun_eq fun y hy => by
    rw [liftFun_mul _ _ hy]
    simp only [liftFun_descendFun _ _ _ _ hy, psiRaw, liftSec_isSMul hfv, Pi.smul_apply,
      smul_eq_mul, mul_assoc, Finset.mul_sum]
  smul_base_right U f v w fw hfw := eq_of_liftFun_eq fun y (hy : qY y ∈ (U : Set SurfY)) => by
    have hyX : qX y ∈ (hCover.preimageOpen U : Set SurfX) := hy
    rw [liftFun_mul _ _ hyX, liftFun_descendFun _ _ _ _ hyX, liftFun_descendFun _ _ _ _ hyX]
    simp only [psiRaw, liftSec_isSMul hfw, Pi.smul_apply, smul_eq_mul,
      liftFun_projPull f hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  smul_left U a v av w hav := eq_of_liftFun_eq fun y hy => by
    rw [liftFun_mul _ _ hy]
    simp only [liftFun_descendFun _ _ _ _ hy, psiRaw, liftSec_isSMul hav, Pi.smul_apply,
      smul_eq_mul, mul_assoc, Finset.mul_sum]
  smul_right U a v w aw haw := eq_of_liftFun_eq fun y (hy : qY y ∈ (U : Set SurfY)) => by
    have hyX : qX y ∈ (hCover.preimageOpen U : Set SurfX) := hy
    rw [liftFun_mul _ _ hyX, liftFun_descendFun _ _ _ _ hyX, liftFun_descendFun _ _ _ _ hyX]
    simp only [psiRaw, liftSec_isSMul haw, Pi.smul_apply, smul_eq_mul,
      liftFun_invPull a hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  shift U a v av w saw hav hsaw := eq_of_liftFun_eq fun y (hy : qY y ∈ (U : Set SurfY)) => by
    have hsy : qY (act (0, true) y) ∈ (U : Set SurfY) := by rwa [qY_act]
    rw [liftFun_descendFun _ _ _ _ hy, liftFun_descendFun _ _ _ _ hy]
    simp only [psiRaw, liftSec_isSMul hav, liftSec_isSMul hsaw,
      Pi.smul_apply, smul_eq_mul, liftFun_invPull a hsy, act_inv_inv]
    exact Finset.sum_congr rfl fun j _ => by ring
  symm_inv U v w := eq_of_liftFun_eq fun y (hy : qY y ∈ (U : Set SurfY)) => by
    have hsy : qY (act (0, true) y) ∈ (U : Set SurfY) := by rwa [qY_act]
    rw [liftFun_invPull _ hy, liftFun_descendFun _ _ _ _ hy, liftFun_descendFun _ _ _ _ hsy]
    simp only [psiRaw, act_inv_inv]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma liftFun_psiApp (U : Opens SurfY)
    (v w : HoloSection 3 vbCore.Fiber (hCover.preimageOpen U))
    {y : XTilde} (hy : qY y ∈ (U : Set SurfY)) :
    liftFun (psiPairing.app U v w) y = psiRaw U v w y :=
  liftFun_descendFun (hCover.preimageOpen U) (psiRaw U v w)
    (psiRaw_holo U v w) (psiRaw_inv U v w) hy

/- Disjoint `D₅`-slice helpers for perfectness of `ψ` and nonexistence of perfect `β`. -/
structure D5Slice (U : Opens SurfY) where
  base : XTilde
  set : Set XTilde
  isOpen : IsOpen set
  sub_good : set ⊆ goodNhds base
  sub_open : qY '' set ⊆ (U : Set SurfY)

def D5Slice.openY {U : Opens SurfY} (S : D5Slice U) : Opens SurfY :=
  ⟨qY '' S.set, isOpenMap_qSub HY isSubgrp_HY S.set S.isOpen⟩

lemma D5Slice.le {U : Opens SurfY} (S : D5Slice U) : S.openY ≤ U := S.sub_open

lemma D5Slice.disjoint {U : Opens SurfY} (S : D5Slice U) {g₁ g₂ : D5} (h : g₁ ≠ g₂) :
    Disjoint (act g₁ '' S.set) (act g₂ '' S.set) :=
  (goodNhds_disjoint S.base h).mono (image_mono S.sub_good) (image_mono S.sub_good)

lemma D5Slice.decomp_ex {U : Opens SurfY} (S : D5Slice U) {y : XTilde}
    (hy : qY y ∈ (S.openY : Set SurfY)) :
    ∃ (g : D5) (x : XTilde), x ∈ S.set ∧ act g x = y := by
  rcases hy with ⟨x, hx, hxy⟩
  obtain ⟨g, _, hgy⟩ := qSub_eq_iff.mp hxy
  exact ⟨g, x, hx, hgy⟩

lemma D5Slice.decomp {U : Opens SurfY} (S : D5Slice U) {y : XTilde}
    (hy : qY y ∈ (S.openY : Set SurfY)) :
    ∃! p : D5 × XTilde, p.2 ∈ S.set ∧ act p.1 p.2 = y := by
  obtain ⟨g, x, hx, hgy⟩ := S.decomp_ex hy
  rw [← hgy]
  refine ⟨(g, x), ⟨hx, rfl⟩, ?_⟩
  rintro ⟨g', x'⟩ ⟨hx', heq⟩
  have hg : g' = g := by
    by_contra hne
    exact disjoint_left.mp (S.disjoint hne) ⟨x', hx', heq⟩ ⟨x, hx, rfl⟩
  rw [hg] at heq ⊢
  have hx_eq : x' = x := by
    calc x' = act (d5Inv g) (act g x') := by rw [← act_mul, d5Inv_mul, act_one]
      _ = act (d5Inv g) (act g x) := by rw [heq]
      _ = x := by rw [← act_mul, d5Inv_mul, act_one]
  exact Prod.ext rfl hx_eq

lemma mkSlice {U : Opens SurfY} (x : XTilde) (hx : qY x ∈ (U : Set SurfY)) :
    ∃ S : D5Slice U, x ∈ S.set :=
  ⟨{ base := x
     set := goodNhds x ∩ qY ⁻¹' (U : Set SurfY)
     isOpen := (isOpen_goodNhds x).inter (U.isOpen.preimage (continuous_qSub HY isSubgrp_HY))
     sub_good := inter_subset_left
     sub_open := by rintro _ ⟨y, ⟨_, hy⟩, rfl⟩; exact hy },
    ⟨self_mem_goodNhds x, hx⟩⟩

noncomputable def sheetVec (b : Bool) (j : Fin 3) (g : D5) : Fin 3 → ℂ :=
  if g.2 = b then diagAct g.1 (Pi.single j 1) else 0

noncomputable def sheetRaw {U : Opens SurfY} (S : D5Slice U) (b : Bool) (j : Fin 3)
    (y : XTilde) : Fin 3 → ℂ :=
  open scoped Classical in
  if hy : qY y ∈ (S.openY : Set SurfY) then sheetVec b j (S.decomp hy).choose.1 else 0

lemma sheetRaw_on {U : Opens SurfY} (S : D5Slice U) (b : Bool) (j : Fin 3)
    (g : D5) {x : XTilde} (hx : x ∈ S.set) :
    sheetRaw S b j (act g x) = sheetVec b j g := by
  have hy : qY (act g x) ∈ (S.openY : Set SurfY) := ⟨x, hx, (qY_act g x).symm⟩
  simp only [sheetRaw, hy, ↓reduceDIte]
  have huniq := (S.decomp hy).choose_spec.2 (g, x) ⟨hx, rfl⟩
  rw [← congrArg Prod.fst huniq]

noncomputable def sheetSec {U : Opens SurfY} (S : D5Slice U) (b : Bool) (j : Fin 3) :
    HoloSection 3 vbCore.Fiber (hCover.preimageOpen S.openY) :=
  descendSec (hCover.preimageOpen S.openY) (sheetRaw S b j)
    (by
      intro y (hy : qY y ∈ (S.openY : Set SurfY))
      obtain ⟨g, x, hx, rfl⟩ := S.decomp_ex hy
      refine (mdifferentiableAt_const (c := sheetVec b j g)
        |>.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
      refine Filter.mem_of_superset ((isOpenMap_act g S.set S.isOpen).mem_nhds ⟨x, hx, rfl⟩) ?_
      rintro _ ⟨x', hx', rfl⟩; exact sheetRaw_on S b j g hx')
    (by
      intro y (hy : qY y ∈ (S.openY : Set SurfY)) m
      obtain ⟨g, x, hx, rfl⟩ := S.decomp_ex hy
      rw [← act_mul, sheetRaw_on S b j _ hx, sheetRaw_on S b j g hx]
      rcases g with ⟨mg, gb⟩
      simp only [d5Mul, sheetVec]
      by_cases hgb : gb = b
      · simp [hgb, diagAct_add]
      · simp [hgb])

lemma liftSec_sheet {U : Opens SurfY} (S : D5Slice U) (b : Bool) (j : Fin 3)
    (g : D5) {x : XTilde} (hx : x ∈ S.set) :
    liftSec (sheetSec S b j) (act g x) = sheetVec b j g := by
  have hy : qX (act g x) ∈ (hCover.preimageOpen S.openY : Set SurfX) :=
    ⟨x, hx, (qY_act g x).symm⟩
  exact (liftSec_descendSec _ _ _ _ hy).trans (sheetRaw_on S b j g hx)

lemma sheetCoeff_holo {U : Opens SurfY} (S : D5Slice U) (b : Bool) (j : Fin 3)
    (w : HoloSection 3 vbCore.Fiber (hCover.preimageOpen S.openY)) :
    ∃ a : HoloFun SurfX (hCover.preimageOpen S.openY),
      (∀ x ∈ S.set, ∀ m : ZMod 5,
        liftFun a (act (m, false) x) = if b then 0 else liftSec w x j) ∧
      (∀ x ∈ S.set, ∀ m : ZMod 5,
        liftFun a (act (m, true) x) = if b then liftSec w (act (0, true) x) j else 0) := by
  let f : XTilde → ℂ := fun y =>
    open scoped Classical in
    if hy : qY y ∈ (S.openY : Set SurfY) then
      let p := (S.decomp hy).choose
      if p.1.2 = b then
        liftSec w (if b then act (0, true) p.2 else p.2) j
      else 0
    else 0
  have hf_on : ∀ (g : D5) {x : XTilde}, x ∈ S.set →
      f (act g x) = if g.2 = b then liftSec w (if b then act (0, true) x else x) j else 0 := by
    intro g x hx
    have hy : qY (act g x) ∈ (S.openY : Set SurfY) := ⟨x, hx, (qY_act g x).symm⟩
    simp only [f, hy, ↓reduceDIte]
    have huniq := (S.decomp hy).choose_spec.2 (g, x) ⟨hx, rfl⟩
    rw [← huniq]
  have hf_holo : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f
      (qX ⁻¹' (hCover.preimageOpen S.openY : Set SurfX)) := by
    intro y (hy : qY y ∈ (S.openY : Set SurfY))
    obtain ⟨g, x, hx, rfl⟩ := S.decomp_ex hy
    have hop : IsOpen (act g '' S.set) := isOpenMap_act g S.set S.isOpen
    by_cases hgb : g.2 = b
    · let sh : D5 := if b then d5Mul (0, true) (d5Inv g) else d5Inv g
      have hsh_mem : qY (act sh (act g x)) ∈ (S.openY : Set SurfY) := by
        rw [qY_act]; exact hy
      have hwj := ((mdifferentiableOn_pi_iff.mp (liftSec_holo w) j) _ hsh_mem).mdifferentiableAt
        (((S.openY.isOpen).preimage (continuous_qSub HY isSubgrp_HY)).mem_nhds hsh_mem)
      have hcomp := hwj.comp (act g x)
        (((contMDiff_act sh).mdifferentiable (by simp)) (act g x))
      refine (hcomp.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
      refine Filter.mem_of_superset (hop.mem_nhds ⟨x, hx, rfl⟩) ?_
      rintro _ ⟨x', hx', rfl⟩
      change f (act g x') = liftSec w (act sh (act g x')) j
      rw [hf_on g hx', if_pos hgb]
      cases b <;> simp [sh, act_mul, ← act_mul (d5Inv g), d5Inv_mul]
    · refine (mdifferentiableAt_const (c := (0 : ℂ))
        |>.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
      refine Filter.mem_of_superset (hop.mem_nhds ⟨x, hx, rfl⟩) ?_
      rintro _ ⟨x', hx', rfl⟩; change f (act g x') = 0; rw [hf_on g hx', if_neg hgb]
  have hf_inv : ∀ y, qX y ∈ (hCover.preimageOpen S.openY : Set SurfX) →
      ∀ m : ZMod 5, f (act (m, false) y) = f y := by
    intro y (hy : qY y ∈ (S.openY : Set SurfY)) m
    obtain ⟨⟨mg, gb⟩, x, hx, rfl⟩ := S.decomp_ex hy
    rw [← act_mul, hf_on _ hx, hf_on _ hx]; rfl
  refine ⟨descendFun _ f hf_holo hf_inv, ?_, ?_⟩
  · intro x hx m
    have hy : qY (act (m, false) x) ∈ (S.openY : Set SurfY) := ⟨x, hx, (qY_act _ x).symm⟩
    rw [liftFun_descendFun _ f hf_holo hf_inv hy, hf_on (m, false) hx]
    cases b <;> simp
  · intro x hx m
    have hy : qY (act (m, true) x) ∈ (S.openY : Set SurfY) := ⟨x, hx, (qY_act _ x).symm⟩
    rw [liftFun_descendFun _ f hf_holo hf_inv hy, hf_on (m, true) hx]
    cases b <;> simp

lemma sigmaHom_add3 {U V : Opens SurfY} (η : SigmaSemilinearHom 3 hCover vbCore.Fiber U)
    (hVU : V ≤ U) (s₀ s₁ s₂ : HoloSection 3 vbCore.Fiber (hCover.preimageOpen V)) :
    η.app hVU (addSec (addSec s₀ s₁) s₂) = η.app hVU s₀ + η.app hVU s₁ + η.app hVU s₂ := by
  rw [η.map_add hVU _ _ _ (isAdd_addSec _ _), η.map_add hVU _ _ _ (isAdd_addSec _ _)]

lemma psiPairing_isPerfect : psiPairing.IsPerfect := by
  intro U
  refine ⟨?_, ?_⟩
  · -- Injectivity of `psiPairing.adjoint U`.
    intro v₁ v₂ h12
    refine eq_of_liftSec_eq fun y (hy : qY y ∈ (U : Set SurfY)) => ?_
    ext j
    obtain ⟨S, hyS⟩ := mkSlice y hy
    have happ : psiPairing.app S.openY
        (v₁.restrict (@Set.preimage_mono SurfX SurfY coverProj _ _ S.le))
        (sheetSec S true j) =
      psiPairing.app S.openY (v₂.restrict (@Set.preimage_mono SurfX SurfY coverProj _ _ S.le))
        (sheetSec S true j) :=
      congrFun (congrArg (fun η => η.app S.le) h12) (sheetSec S true j)
    have heval := congrArg (fun a => liftFun a y) happ
    have hyV : qY y ∈ (S.openY : Set SurfY) := ⟨y, hyS, rfl⟩
    have hsyV : qY (act (0, true) y) ∈ (S.openY : Set SurfY) := by rwa [qY_act]
    have eval_one : ∀ v : HoloSection 3 vbCore.Fiber (hCover.preimageOpen U),
        liftFun (psiPairing.app S.openY
          (v.restrict (@Set.preimage_mono SurfX SurfY coverProj _ _ S.le)) (sheetSec S true j)) y =
          liftSec v y j := by
      intro v
      rw [liftFun_psiApp _ _ _ hyV]
      have hyX : qX y ∈ (hCover.preimageOpen S.openY : Set SurfX) := hyV
      have hr := liftSec_restrict (@Set.preimage_mono SurfX SurfY coverProj _ _ S.le) v hyX
      have hs := liftSec_sheet S true j (0, true) hyS
      simp only [psiRaw, hr, hs, sheetVec, ↓reduceIte, diagAct_zero, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    rwa [eval_one v₁, eval_one v₂] at heval
  · -- Surjectivity of `psiPairing.adjoint U`.
    intro η
    let f : XTilde → Fin 3 → ℂ := fun y j =>
      open scoped Classical in
      if hy : qY y ∈ (U : Set SurfY) then
        let S := (mkSlice y hy).choose
        liftFun (η.app S.le (sheetSec S true j)) y
      else 0
    have f_indep : ∀ (S : D5Slice U) {x : XTilde}, x ∈ S.set → ∀ j : Fin 3,
        f x j = liftFun (η.app S.le (sheetSec S true j)) x := by
      intro S x hx j
      have hxU : qY x ∈ (U : Set SurfY) := S.sub_open ⟨x, hx, rfl⟩
      simp only [f, hxU, ↓reduceDIte]
      let S₀ := (mkSlice x hxU).choose
      have hx₀ : x ∈ S₀.set := (mkSlice x hxU).choose_spec
      let T : D5Slice U :=
        { base := S.base
          set := S.set ∩ S₀.set
          isOpen := S.isOpen.inter S₀.isOpen
          sub_good := inter_subset_left.trans S.sub_good
          sub_open := (image_mono inter_subset_left).trans S.sub_open }
      have hTS : T.openY ≤ S.openY := image_mono inter_subset_left
      have hTS₀ : T.openY ≤ S₀.openY := image_mono inter_subset_right
      have hsec_eq : ∀ (A : D5Slice U) (hTA : T.openY ≤ A.openY) (hsub : T.set ⊆ A.set),
          (sheetSec A true j).restrict (@Set.preimage_mono SurfX SurfY coverProj _ _ hTA) =
            sheetSec T true j := by
        intro A hTA hsub
        refine eq_of_liftSec_eq fun w (hw : qY w ∈ (T.openY : Set SurfY)) => ?_
        obtain ⟨g, a, ha, rfl⟩ := T.decomp_ex hw
        have hwX : qX (act g a) ∈ (hCover.preimageOpen T.openY : Set SurfX) := hw
        rw [liftSec_restrict (@Set.preimage_mono SurfX SurfY coverProj T.openY A.openY hTA) _ hwX,
          liftSec_sheet A true j g (hsub ha), liftSec_sheet T true j g ha]
      have hxT : qY x ∈ (T.openY : Set SurfY) := ⟨x, ⟨hx, hx₀⟩, rfl⟩
      have r1 := congrArg (fun a => liftFun a x) (η.map_restrict hTS₀ S₀.le (sheetSec S₀ true j))
      have r2 := congrArg (fun a => liftFun a x) (η.map_restrict hTS S.le (sheetSec S true j))
      rw [hsec_eq S₀ hTS₀ inter_subset_right] at r1
      rw [hsec_eq S hTS inter_subset_left] at r2
      have hres : ∀ (A : D5Slice U) (hTA : T.openY ≤ A.openY)
          (a : HoloFun SurfX (hCover.preimageOpen A.openY)),
          liftFun (@HoloFun.restrict SurfX _ _ (hCover.preimageOpen T.openY)
            (hCover.preimageOpen A.openY) (@Set.preimage_mono SurfX SurfY coverProj _ _ hTA) a) x =
            liftFun a x := by
        intro A hTA a
        simp [liftFun, show qX x ∈ (hCover.preimageOpen T.openY : Set SurfX) from hxT,
          show qX x ∈ (hCover.preimageOpen A.openY : Set SurfX) from hTA hxT, HoloFun.restrict]
      rw [hres S₀ hTS₀] at r1; rw [hres S hTS] at r2
      exact r1.symm.trans r2
    have hf_holo : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) f
        (qX ⁻¹' (hCover.preimageOpen U : Set SurfX)) := by
      rw [mdifferentiableOn_pi_iff]
      intro j y (hy : qY y ∈ (U : Set SurfY))
      obtain ⟨S, hyS⟩ := mkSlice y hy
      have hyV : qY y ∈ (S.openY : Set SurfY) := ⟨y, hyS, rfl⟩
      have ha := ((liftFun_holo (η.app S.le (sheetSec S true j))) y hyV).mdifferentiableAt
        ((S.openY.isOpen.preimage (continuous_qSub HY isSubgrp_HY)).mem_nhds hyV)
      exact (ha.congr_of_eventuallyEq (Filter.mem_of_superset (S.isOpen.mem_nhds hyS)
        fun w hw => f_indep S hw j)).mdifferentiableWithinAt
    have hf_eq : ∀ y, qX y ∈ (hCover.preimageOpen U : Set SurfX) →
        ∀ m : ZMod 5, f (act (m, false) y) = diagAct m (f y) := by
      intro y (hy : qY y ∈ (U : Set SurfY)) m
      ext j
      obtain ⟨S, hyS⟩ := mkSlice y hy
      -- Refine `S` first so `act (m, false) '' S'.set ⊆ goodNhds (act (m, false) y)`.
      let S' : D5Slice U :=
        { base := S.base
          set := S.set ∩ act (m, false) ⁻¹' goodNhds (act (m, false) y)
          isOpen := S.isOpen.inter ((isOpen_goodNhds _).preimage (continuous_act _))
          sub_good := inter_subset_left.trans S.sub_good
          sub_open := (image_mono inter_subset_left).trans S.sub_open }
      have hyS' : y ∈ S'.set := ⟨hyS, self_mem_goodNhds _⟩
      let S'm : D5Slice U :=
        { base := act (m, false) y
          set := act (m, false) '' S'.set
          isOpen := isOpenMap_act (m, false) S'.set S'.isOpen
          sub_good := by rintro _ ⟨w, ⟨_, hw⟩, rfl⟩; exact hw
          sub_open := by
            rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rw [qY_act]; exact S'.sub_open ⟨w, hw, rfl⟩ }
      have hopen_eq : S'm.openY = S'.openY := by
        apply Opens.ext; ext z
        exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, (qY_act _ w).symm⟩,
          by rintro ⟨w, hw, rfl⟩; exact ⟨act (m, false) w, ⟨w, hw, rfl⟩, qY_act _ w⟩⟩
      rw [f_indep S'm ⟨y, hyS', rfl⟩ j, diagAct_apply, f_indep S' hyS' j]
      let c := zpow5 (wt j * m)
      have hle_m : hCover.preimageOpen S'.openY ≤ hCover.preimageOpen S'm.openY :=
        @Set.preimage_mono SurfX SurfY coverProj S'.openY S'm.openY
          (le_of_eq (congrArg Opens.carrier hopen_eq.symm))
      let smRes : HoloSection 3 vbCore.Fiber (hCover.preimageOpen S'.openY) :=
        HoloSection.restrict (V := hCover.preimageOpen S'.openY) hle_m (sheetSec S'm true j)
      have hsmul : HoloSection.IsSMul (constHoloFun (hCover.preimageOpen S'.openY) c)
          (sheetSec S' true j) smRes := by
        have heq_sec : smRes =
            smulSec (constHoloFun (hCover.preimageOpen S'.openY) c) (sheetSec S' true j) := by
          refine eq_of_liftSec_eq fun w (hw : qY w ∈ (S'.openY : Set SurfY)) => ?_
          have hwX : qX w ∈ (hCover.preimageOpen S'.openY : Set SurfX) := hw
          rw [show liftSec smRes w = liftSec (sheetSec S'm true j) w from
              liftSec_restrict hle_m _ hwX,
            liftSec_isSMul (isSMul_smulSec _ _), liftFun_const c hwX]
          obtain ⟨⟨k, b⟩, a, ha, rfl⟩ := S'.decomp_ex hw
          have ham : act (m, false) a ∈ S'm.set := ⟨a, ha, rfl⟩
          have hrew : act (k, b) a = act (d5Mul (k, b) (-m, false)) (act (m, false) a) := by
            rw [← act_mul, d5Mul_assoc]; cases b <;> simp [d5Mul]
          conv_lhs => rw [hrew]
          rw [liftSec_sheet S'm true j _ ham, liftSec_sheet S' true j (k, b) ha]
          cases b
          · simp [d5Mul, sheetVec]
          · simp only [d5Mul, sheetVec, ↓reduceIte, sub_neg_eq_add]
            ext l
            simp only [diagAct_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            by_cases hlj : l = j
            · subst hlj; simp [c, mul_add, zpow5_add, mul_comm]
            · simp [hlj]
        rw [heq_sec]; exact isSMul_smulSec _ _
      have hm_res := η.map_restrict (le_of_eq hopen_eq.symm) S'm.le (sheetSec S'm true j)
      have hm_sm := η.map_smul S'.le _ _ _ hsmul
      have hyV : qY y ∈ (S'.openY : Set SurfY) := ⟨y, hyS', rfl⟩
      have hymV : qY (act (m, false) y) ∈ (S'.openY : Set SurfY) := by rwa [qY_act]
      have hymVm : qY (act (m, false) y) ∈ (S'm.openY : Set SurfY) := hopen_eq.symm ▸ hymV
      have h1 : liftFun (η.app S'm.le (sheetSec S'm true j)) (act (m, false) y) =
          liftFun (η.app S'.le smRes) (act (m, false) y) := by
        have hmr := congrArg (fun a => liftFun a (act (m, false) y)) hm_res
        have hx1 : qX (act (m, false) y) ∈ (hCover.preimageOpen S'.openY : Set SurfX) := hymV
        have hx2 : qX (act (m, false) y) ∈ (hCover.preimageOpen S'm.openY : Set SurfX) := hymVm
        unfold liftFun at hmr ⊢; rw [dif_pos hx2, dif_pos hx1]
        rw [dif_pos hx1, dif_pos hx1] at hmr
        exact hmr.symm
      rw [h1, hm_sm, liftFun_rot]
      rw [liftFun_mul _ _ hyV]
      rw [liftFun_invPull _ hyV]
      have hsyV : qY (act (0, true) y) ∈ (S'.openY : Set SurfY) := by rwa [qY_act]
      rw [liftFun_const c hsyV]
    let v := descendSec (hCover.preimageOpen U) f hf_holo hf_eq
    refine ⟨v, ?_⟩
    -- Prove `psiPairing.adjoint U v = η` by checking locally on every `D5Slice`.
    cases η with
    | mk app mres madd msmul =>
      let η' : SigmaSemilinearHom 3 hCover vbCore.Fiber U := ⟨app, mres, madd, msmul⟩
      suffices happ_eq : ∀ ⦃V : Opens SurfY⦄ (hVU : V ≤ U) w,
          (psiPairing.adjoint U v).app hVU w = η'.app hVU w by
        dsimp [PushforwardPairing.adjoint, η'] at happ_eq ⊢
        congr; funext V hVU w; exact happ_eq hVU w
      intro V hVU w
      refine eq_of_liftFun_eq fun y (hy : qY y ∈ (V : Set SurfY)) => ?_
      obtain ⟨SV, hyS⟩ := mkSlice (U := V) y hy
      let S : D5Slice U := ⟨SV.base, SV.set, SV.isOpen, SV.sub_good, SV.sub_open.trans hVU⟩
      have hSV : S.openY ≤ V := SV.sub_open
      have hySO : qY y ∈ (S.openY : Set SurfY) := ⟨y, hyS, rfl⟩
      have hsySO : qY (act (0, true) y) ∈ (S.openY : Set SurfY) := by rwa [qY_act]
      let wS : HoloSection 3 vbCore.Fiber (hCover.preimageOpen S.openY) :=
        HoloSection.restrict (V := hCover.preimageOpen S.openY)
          (@Set.preimage_mono SurfX SurfY coverProj S.openY V hSV) w
      -- Decompose `wS` into the 6 sheet frame sections on `S.openY`.
      choose aT haT0 haT1 using fun j => sheetCoeff_holo S true j wS
      choose aF haF0 haF1 using fun j => sheetCoeff_holo S false j wS
      let tT := fun j => smulSec (aT j) (sheetSec S true j)
      let tF := fun j => smulSec (aF j) (sheetSec S false j)
      have hwS_eq : wS = addSec (addSec (addSec (tT 0) (tT 1)) (tT 2))
          (addSec (addSec (tF 0) (tF 1)) (tF 2)) := by
        refine eq_of_liftSec_eq fun u (hu : qY u ∈ (S.openY : Set SurfY)) => ?_
        obtain ⟨⟨m, false | true⟩, x, hx, rfl⟩ := S.decomp_ex hu
        · ext l
          simp only [liftSec_isAdd (isAdd_addSec _ _), Pi.add_apply,
            tT, tF, liftSec_isSMul (isSMul_smulSec _ _), Pi.smul_apply, smul_eq_mul,
            haT0 _ x hx m, haF0 _ x hx m, ↓reduceIte, Bool.false_eq_true, zero_mul, add_zero,
            zero_add, liftSec_sheet S false _ (m, false) hx,
            sheetVec, diagAct_apply, liftSec_rot]
          fin_cases l <;> simp <;> ring
        · ext l
          simp only [liftSec_isAdd (isAdd_addSec _ _), Pi.add_apply,
            tT, tF, liftSec_isSMul (isSMul_smulSec _ _), Pi.smul_apply, smul_eq_mul,
            haT1 _ x hx m, haF1 _ x hx m, ↓reduceIte, Bool.false_eq_true, zero_mul, add_zero,
            liftSec_sheet S true _ (m, true) hx,
            sheetVec, diagAct_apply]
          have hrew : act (m, true) x = act (m, false) (act (0, true) x) := by
            rw [← act_mul]; simp [d5Mul]
          rw [hrew, liftSec_rot, diagAct_apply]
          fin_cases l <;> simp <;> ring
      -- Evaluate `η'.app hVU w` at `y` via restriction to `S.openY`.
      have hη_res : liftFun (η'.app hVU w) y = liftFun (η'.app S.le wS) y := by
        have hmr := congrArg (fun a => liftFun a y) (η'.map_restrict hSV hVU w)
        have hx1 : qX y ∈ (hCover.preimageOpen S.openY : Set SurfX) := hySO
        have hx2 : qX y ∈ (hCover.preimageOpen V : Set SurfX) := hy
        unfold liftFun at hmr ⊢; rw [dif_pos hx2, dif_pos hx1]
        rw [dif_pos hx1, dif_pos hx1] at hmr
        exact hmr.symm
      have hη_eval : liftFun (η'.app S.le wS) y =
          ∑ j : Fin 3, f y j * liftSec w (act (0, true) y) j := by
        rw [hwS_eq, η'.map_add S.le _ _ _ (isAdd_addSec _ _),
          sigmaHom_add3 η' S.le, sigmaHom_add3 η' S.le]
        simp only [tT, tF, η'.map_smul S.le _ _ _ (isSMul_smulSec _ _)]
        have hySOX : qX y ∈ (hCover.preimageOpen S.openY : Set SurfX) := hySO
        have hsySOX : qX (act (0, true) y) ∈ (hCover.preimageOpen S.openY : Set SurfX) := hsySO
        simp only [liftFun_add, liftFun_mul _ _ hySOX, liftFun_invPull _ hySO]
        have hT : ∀ j : Fin 3, liftFun (aT j) (act (0, true) y) =
            liftSec w (act (0, true) y) j := fun j => by
          have h1 := haT1 j y hyS 0
          rw [if_pos rfl] at h1
          exact h1.trans (congrFun (liftSec_restrict
            (@Set.preimage_mono SurfX SurfY coverProj S.openY V hSV) w hsySOX) j)
        have hF : ∀ j : Fin 3, liftFun (aF j) (act (0, true) y) = 0 := fun j => by
          simpa using haF1 j y hyS 0
        have hfy : ∀ j : Fin 3, liftFun (η'.app S.le (sheetSec S true j)) y = f y j := by
          intro j
          have h1 : f y j = liftFun (η'.app S.le (sheetSec S true j)) y := f_indep S hyS j
          exact h1.symm
        simp only [hT, hF, hfy, zero_mul, add_zero, Fin.sum_univ_three]
        ring
      -- Evaluate `(psiPairing.adjoint U v).app hVU w` at `y`.
      have hψ_eval : liftFun ((psiPairing.adjoint U v).app hVU w) y =
          ∑ j : Fin 3, f y j * liftSec w (act (0, true) y) j := by
        change liftFun (psiPairing.app V _ w) y = _
        rw [liftFun_psiApp V _ w hy]
        have hyX : qX y ∈ (hCover.preimageOpen V : Set SurfX) := hy
        have hrv := liftSec_restrict
          (@Set.preimage_mono SurfX SurfY coverProj V U hVU) v hyX
        have hfv : liftSec v y = f y := liftSec_descendSec _ f hf_holo hf_eq (hVU hy)
        simp only [psiRaw, hrv, hfv]
      rw [hψ_eval, hη_res, hη_eval]

/-! ### 11. Nonexistence of any perfect holomorphic bilinear form on `E` -/

noncomputable def flatFrameRaw (x : XTilde) (j : Fin 3) (y : XTilde) : Fin 3 → ℂ :=
  open scoped Classical in
  if qX y ∈ (qX '' goodNhds x : Set SurfX) then
    diagAct (shiftX y - shiftX (localSec HX isSubgrp_HX x (qX y))) (Pi.single j 1)
  else 0

lemma flatFrameRaw_on (x : XTilde) (j : Fin 3) (m : ZMod 5) {w : XTilde}
    (hw : w ∈ goodNhds x) :
    flatFrameRaw x j (act (m, false) w) = diagAct m (Pi.single j 1) := by
  have hy : qX (act (m, false) w) ∈ qX '' goodNhds x :=
    ⟨w, hw, (qX_act_rot m w).symm⟩
  unfold flatFrameRaw; rw [if_pos hy, qX_act_rot, localSec_qSub hw, shiftX_act]
  congr 1; ring

def flatOpen (x : XTilde) : Opens SurfX :=
  ⟨qX '' goodNhds x, isOpenMap_qSub HX isSubgrp_HX _ (isOpen_goodNhds x)⟩

noncomputable def flatFrame (x : XTilde) (j : Fin 3) :
    HoloSection 3 vbCore.Fiber (flatOpen x) :=
  descendSec (flatOpen x) (flatFrameRaw x j)
    (by
      intro y (hy : qX y ∈ qX '' goodNhds x)
      rcases hy with ⟨w, hw, hwy⟩
      obtain ⟨⟨m, false | true⟩, (hm : _ = false), rfl⟩ := qSub_eq_iff.mp hwy
      · refine (mdifferentiableAt_const (c := diagAct m (Pi.single j 1))
          |>.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
        refine Filter.mem_of_superset
          ((isOpenMap_act (m, false) _ (isOpen_goodNhds x)).mem_nhds ⟨w, hw, rfl⟩) ?_
        rintro _ ⟨w', hw', rfl⟩; exact flatFrameRaw_on x j m hw'
      · cases hm)
    (by
      intro y (hy : qX y ∈ qX '' goodNhds x) k
      rcases hy with ⟨w, hw, hwy⟩
      obtain ⟨⟨m, false | true⟩, (hm : _ = false), rfl⟩ := qSub_eq_iff.mp hwy
      · have hmul : act (k, false) (act (m, false) w) = act (k + m, false) w := by
          rw [← act_mul]; rfl
        rw [hmul, flatFrameRaw_on x j _ hw, flatFrameRaw_on x j m hw, diagAct_add]
      · cases hm)

lemma liftSec_flat (x : XTilde) (j : Fin 3) (m : ZMod 5) {w : XTilde}
    (hw : w ∈ goodNhds x) :
    liftSec (flatFrame x j) (act (m, false) w) = diagAct m (Pi.single j 1) := by
  have hy : qX (act (m, false) w) ∈ (flatOpen x : Set SurfX) :=
    ⟨w, hw, (qX_act_rot m w).symm⟩
  exact (liftSec_descendSec _ _ _ _ hy).trans (flatFrameRaw_on x j m hw)

lemma not_exists_perfect_bilinear :
    ¬ ∃ β : HoloBilinearForm 3 vbCore.Fiber, β.IsPerfect := by
  rintro ⟨β, hβ⟩
  let B : Fin 3 → Fin 3 → XTilde → ℂ := fun i j x =>
    liftFun (β.app (flatOpen x) (flatFrame x i) (flatFrame x j)) x
  have B_on : ∀ (i j : Fin 3) (x w : XTilde), w ∈ goodNhds x →
      B i j w = liftFun (β.app (flatOpen x) (flatFrame x i) (flatFrame x j)) w := by
    intro i j x w hw
    let O : Opens SurfX :=
      ⟨qX '' (goodNhds x ∩ goodNhds w),
        isOpenMap_qSub HX isSubgrp_HX _ ((isOpen_goodNhds x).inter (isOpen_goodNhds w))⟩
    have hOx : O ≤ flatOpen x := image_mono inter_subset_left
    have hOw : O ≤ flatOpen w := image_mono inter_subset_right
    have hfr : ∀ k : Fin 3,
        (flatFrame x k).restrict hOx = (flatFrame w k).restrict hOw := fun k => by
      refine eq_of_liftSec_eq fun u (hu : qX u ∈ (O : Set SurfX)) => ?_
      rcases hu with ⟨a, ⟨hax, haw⟩, hau⟩
      obtain ⟨⟨m, false | true⟩, (hm : _ = false), rfl⟩ := qSub_eq_iff.mp hau
      · have hu1 : qX (act (m, false) a) ∈ (O : Set SurfX) :=
          ⟨a, ⟨hax, haw⟩, (qX_act_rot m a).symm⟩
        rw [liftSec_restrict hOx _ hu1, liftSec_restrict hOw _ hu1,
          liftSec_flat x k m hax, liftSec_flat w k m haw]
      · cases hm
    have hwO : qX w ∈ (O : Set SurfX) := ⟨w, ⟨hw, self_mem_goodNhds w⟩, rfl⟩
    have rx := congrArg (fun a => liftFun a w)
      (β.map_restrict hOx (flatFrame x i) (flatFrame x j))
    have rw' := congrArg (fun a => liftFun a w)
      (β.map_restrict hOw (flatFrame w i) (flatFrame w j))
    rw [hfr i, hfr j] at rx
    have h1 := rw'.symm.trans rx
    simpa [B, liftFun, show qX w ∈ _ from hwO, show qX w ∈ _ from hOx hwO,
      show qX w ∈ _ from hOw hwO, HoloFun.restrict] using h1
  have B_holo : ∀ i j : Fin 3, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (B i j) := by
    intro i j x
    have hxO : qX x ∈ (flatOpen x : Set SurfX) := ⟨x, self_mem_goodNhds x, rfl⟩
    have ha := ((liftFun_holo (β.app (flatOpen x) (flatFrame x i) (flatFrame x j))) x hxO)
      |>.mdifferentiableAt
      (((flatOpen x).isOpen.preimage (continuous_qSub HX isSubgrp_HX)).mem_nhds hxO)
    exact ha.congr_of_eventuallyEq (Filter.mem_of_superset
      ((isOpen_goodNhds x).mem_nhds (self_mem_goodNhds x)) fun w hw => B_on i j x w hw)
  have B_zero : ∀ i j : Fin 3, ∀ x : XTilde, B i j x = 0 := by
    intro i j x
    let y := act (1, false) x
    have hconst : B i j y = B i j x := holo_const_on_compact (B_holo i j) y x
    -- Compare `flatFrame x k` and `flatFrame y k` on a small common open `O`.
    let W : Set XTilde := goodNhds x ∩ act (1, false) ⁻¹' goodNhds y
    let O : Opens SurfX :=
      ⟨qX '' W, isOpenMap_qSub HX isSubgrp_HX W
        ((isOpen_goodNhds x).inter ((isOpen_goodNhds y).preimage (continuous_act _)))⟩
    have hOx : O ≤ flatOpen x := image_mono inter_subset_left
    have hOy : O ≤ flatOpen y := by
      rintro _ ⟨w, ⟨_, hwy⟩, rfl⟩; exact ⟨act (1, false) w, hwy, qX_act_rot 1 w⟩
    have hsm : ∀ k : Fin 3,
        HoloSection.IsSMul (constHoloFun O (zpow5 (wt k)))
          ((flatFrame y k).restrict hOy) ((flatFrame x k).restrict hOx) := fun k => by
      have heq : (flatFrame x k).restrict hOx =
          smulSec (constHoloFun O (zpow5 (wt k))) ((flatFrame y k).restrict hOy) := by
        refine eq_of_liftSec_eq fun u (hu : qX u ∈ (O : Set SurfX)) => ?_
        rcases hu with ⟨a, ⟨hax, hay⟩, hau⟩
        obtain ⟨⟨m, false | true⟩, (hm : _ = false), rfl⟩ := qSub_eq_iff.mp hau
        · have hu1 : qX (act (m, false) a) ∈ (O : Set SurfX) :=
            ⟨a, ⟨hax, hay⟩, (qX_act_rot m a).symm⟩
          rw [liftSec_restrict hOx _ hu1, liftSec_isSMul (isSMul_smulSec _ _),
            liftFun_const _ hu1, liftSec_restrict hOy _ hu1]
          have hrew : act (m, false) a = act (m - 1, false) (act (1, false) a) := by
            rw [← act_mul]; congr 1; simp [d5Mul]
          rw [liftSec_flat x k m hax, hrew, liftSec_flat y k (m - 1) hay]
          ext l
          simp only [diagAct_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hlk : l = k
          · subst hlk
            simp only [↓reduceIte, mul_one]
            rw [← zpow5_add]; congr 1; ring
          · simp [hlk]
        · cases hm
      rw [heq]; exact isSMul_smulSec _ _
    have hxO : qX x ∈ (O : Set SurfX) := ⟨x, ⟨self_mem_goodNhds x, self_mem_goodNhds y⟩, rfl⟩
    have hyO : qX y ∈ (O : Set SurfX) := by rwa [qX_act_rot]
    have hbx : B i j x =
        liftFun (β.app O ((flatFrame x i).restrict hOx) ((flatFrame x j).restrict hOx)) x := by
      have := congrArg (fun a => liftFun a x)
        (β.map_restrict hOx (flatFrame x i) (flatFrame x j))
      simpa [B, liftFun, show qX x ∈ _ from hxO, show qX x ∈ _ from hOx hxO, HoloFun.restrict]
        using this.symm
    have hby : B i j y =
        liftFun (β.app O ((flatFrame y i).restrict hOy) ((flatFrame y j).restrict hOy)) x := by
      rw [← liftFun_rot _ 1 x]
      have hr := congrArg (fun a => liftFun a y)
        (β.map_restrict hOy (flatFrame y i) (flatFrame y j))
      change B i j y = liftFun _ y
      simpa [B, liftFun, show qX y ∈ _ from hyO, show qX y ∈ _ from hOy hyO, HoloFun.restrict]
        using hr.symm
    have hscale : B i j x = zpow5 (wt i + wt j) * B i j y := by
      rw [hbx, β.smul_left O _ _ _ _ (hsm i), β.smul_right O _ _ _ _ (hsm j), hby]
      have hmul_lf : ∀ p q : HoloFun SurfX O,
          liftFun (p * q) x = liftFun p x * liftFun q x := fun _ _ => by
        simp [liftFun, show qX x ∈ _ from hxO]; rfl
      rw [hmul_lf, hmul_lf,
        liftFun_const _ hxO, liftFun_const _ hxO,
        zpow5_add, mul_assoc]
    rw [hconst] at hscale
    have hdiff : (zpow5 (wt i + wt j) - 1) * B i j x = 0 := by linear_combination -hscale
    have hne1 : zpow5 (wt i + wt j) ≠ 1 :=
      fun h1 => wt_add_ne_zero i j ((zpow5_eq_one_iff _).mp h1)
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne1)
  -- Contradict injectivity of `β.adjoint (flatOpen basePt)` on `flatFrame basePt 0 ≠ zeroSec _`.
  let U₀ := flatOpen basePt
  have hadj : β.adjoint U₀ (flatFrame basePt 0) = β.adjoint U₀ (zeroSec U₀) := by
    change HoloDualSection.mk _ _ _ _ = HoloDualSection.mk _ _ _ _
    congr; funext V hVU t
    -- Express `t` in the flat frame on `V ≤ flatOpen basePt`.
    have coeff : ∀ j : Fin 3, ∃ a : HoloFun SurfX V,
        ∀ w ∈ goodNhds basePt, qX w ∈ (V : Set SurfX) → liftFun a w = liftSec t w j := by
      intro j
      let c : XTilde → ℂ := fun u =>
        diagAct (-(shiftX u - shiftX (localSec HX isSubgrp_HX basePt (qX u)))) (liftSec t u) j
      have hc_on : ∀ (m : ZMod 5) {w : XTilde}, w ∈ goodNhds basePt →
          c (act (m, false) w) = liftSec t w j := by
        intro m w hw
        simp only [c, qX_act_rot, localSec_qSub hw, shiftX_act, liftSec_rot, ← diagAct_add]
        have hm : -(m + shiftX w - shiftX w) + m = 0 := by ring
        rw [hm, diagAct_zero]
      have hc_holo : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c (qX ⁻¹' (V : Set SurfX)) := by
        intro u (hu : qX u ∈ (V : Set SurfX))
        rcases hVU hu with ⟨w, hw, hwu⟩
        obtain ⟨⟨m, false | true⟩, (hm : _ = false), rfl⟩ := qSub_eq_iff.mp hwu
        · have hwV : qX w ∈ (V : Set SurfX) := by rwa [qX_act_rot] at hu
          have htj := ((mdifferentiableOn_pi_iff.mp (liftSec_holo t) j) w hwV).mdifferentiableAt
            ((V.isOpen.preimage (continuous_qSub HX isSubgrp_HX)).mem_nhds hwV)
          have hmw : act (-m, false) (act (m, false) w) = w := by
            rw [← act_mul]; simp [d5Mul]
          have htj' : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => liftSec t z j)
              (act (-m, false) (act (m, false) w)) := hmw.symm ▸ htj
          have hcomp := MDifferentiableAt.comp (act (m, false) w) htj'
            (((contMDiff_act (-m, false)).mdifferentiable (by simp)) _)
          refine (hcomp.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
          refine Filter.mem_of_superset
            ((isOpenMap_act (m, false) _ (isOpen_goodNhds basePt)).mem_nhds ⟨w, hw, rfl⟩) ?_
          rintro _ ⟨w', hw', rfl⟩
          change c (act (m, false) w') = liftSec t (act (-m, false) (act (m, false) w')) j
          rw [hc_on m hw']
          rw [← act_mul]; simp [d5Mul]
        · cases hm
      have hc_inv : ∀ u, qX u ∈ (V : Set SurfX) → ∀ k : ZMod 5, c (act (k, false) u) = c u := by
        intro u hu k
        rcases hVU hu with ⟨w, hw, hwu⟩
        obtain ⟨⟨m, false | true⟩, (hm : _ = false), rfl⟩ := qSub_eq_iff.mp hwu
        · have : act (k, false) (act (m, false) w) = act (k + m, false) w := by
            rw [← act_mul]; rfl
          rw [this, hc_on _ hw, hc_on _ hw]
        · cases hm
      exact ⟨descendFun V c hc_holo hc_inv, fun w hw hwV => by
        rw [liftFun_descendFun V c hc_holo hc_inv hwV]
        simpa using hc_on 0 hw⟩
    choose a ha using coeff
    let e := fun j => (flatFrame basePt j).restrict hVU
    have ht_eq : t = addSec (addSec (smulSec (a 0) (e 0)) (smulSec (a 1) (e 1)))
        (smulSec (a 2) (e 2)) := by
      refine eq_of_liftSec_eq fun u (hu : qX u ∈ (V : Set SurfX)) => ?_
      rcases hVU hu with ⟨w, hw, hwu⟩
      obtain ⟨⟨m, false | true⟩, (hm : _ = false), rfl⟩ := qSub_eq_iff.mp hwu
      · have hwV : qX w ∈ (V : Set SurfX) := by rwa [qX_act_rot] at hu
        ext l
        simp only [liftSec_isAdd (isAdd_addSec _ _), Pi.add_apply,
          liftSec_isSMul (isSMul_smulSec _ _), Pi.smul_apply, smul_eq_mul, liftFun_rot,
          ha _ w hw hwV, e, liftSec_restrict hVU _ hu,
          liftSec_flat basePt _ m hw, diagAct_apply, liftSec_rot]
        fin_cases l <;> simp <;> ring
      · cases hm
    have hzero_pair : ∀ s : HoloSection 3 vbCore.Fiber V,
        β.app V ((zeroSec U₀).restrict hVU) s = constHoloFun V 0 := fun s => by
      have h0 : HoloSection.IsSMul (constHoloFun V 0) s ((zeroSec U₀).restrict hVU) := by
        have heq : (zeroSec U₀).restrict hVU = smulSec (constHoloFun V 0) s := by
          refine eq_of_liftSec_eq fun u hu => ?_
          rw [liftSec_restrict hVU _ hu, liftSec_zero (hVU hu),
            liftSec_isSMul (isSMul_smulSec _ _), liftFun_const 0 hu, zero_smul]
        rw [heq]; exact isSMul_smulSec _ _
      rw [β.smul_left V _ _ _ _ h0]
      exact eq_of_liftFun_eq fun u hu => by
        rw [liftFun_mul _ _ hu, liftFun_const 0 hu, zero_mul]
    have he_pair : ∀ j : Fin 3, β.app V (e 0) (e j) = constHoloFun V 0 := fun j => by
      refine eq_of_liftFun_eq fun u (hu : qX u ∈ (V : Set SurfX)) => ?_
      rcases hVU hu with ⟨w, hw, hwu⟩
      obtain ⟨⟨m, false | true⟩, (hm : _ = false), rfl⟩ := qSub_eq_iff.mp hwu
      · have hwV : qX w ∈ (V : Set SurfX) := by rwa [qX_act_rot] at hu
        rw [liftFun_rot, liftFun_const 0 hu]
        have := congrArg (fun f => liftFun f w)
          (β.map_restrict hVU (flatFrame basePt 0) (flatFrame basePt j))
        have h1 : liftFun (β.app V (e 0) (e j)) w = B 0 j w := by
          rw [B_on 0 j basePt w hw]
          have hwU₀ : qX w ∈ (U₀ : Set SurfX) := hVU hwV
          unfold liftFun; rw [dif_pos hwV, dif_pos hwU₀]
          simpa [e, liftFun, dif_pos hwV, HoloFun.restrict] using this
        rw [h1, B_zero 0 j w]
      · cases hm
    change β.app V (e 0) t = β.app V ((zeroSec U₀).restrict hVU) t
    rw [hzero_pair t]
    conv_lhs => rw [ht_eq]
    rw [β.add_right V _ _ _ _ (isAdd_addSec _ _), β.add_right V _ _ _ _ (isAdd_addSec _ _),
      β.smul_right V _ _ _ _ (isSMul_smulSec _ _), β.smul_right V _ _ _ _ (isSMul_smulSec _ _),
      β.smul_right V _ _ _ _ (isSMul_smulSec _ _), he_pair 0, he_pair 1, he_pair 2]
    refine eq_of_liftFun_eq fun u hu => ?_
    have hadd_lf : ∀ p q : HoloFun SurfX V, liftFun (p + q) u = liftFun p u + liftFun q u :=
      fun _ _ => by simp [liftFun, show qX u ∈ _ from hu]; rfl
    have hmul_lf : ∀ p q : HoloFun SurfX V, liftFun (p * q) u = liftFun p u * liftFun q u :=
      fun _ _ => by simp [liftFun, show qX u ∈ _ from hu]; rfl
    simp only [hadd_lf, hmul_lf,
      liftFun_const 0 hu,
      mul_zero, add_zero]
  have heq := (hβ U₀).1 hadj
  have hbU : qX basePt ∈ (U₀ : Set SurfX) := ⟨basePt, self_mem_goodNhds basePt, rfl⟩
  have hev := congrFun (congrArg (fun s => liftSec s basePt) heq) 0
  have h1 := liftSec_flat basePt 0 0 (self_mem_goodNhds basePt)
  rw [act_one] at h1
  rw [h1, liftSec_zero hbU] at hev
  simp at hev

end MO207544Proof

/-- Disproof of MathOverflow 207544: on the unramified holomorphic double cover
`coverProj : SurfX → SurfY` of compact Riemann surfaces (quotients of a smooth curve in
`ℂℙ¹ × ℂℙ¹` by `ℤ/5ℤ ◁ D₅`), the flat holomorphic `SL₃`-bundle `E` with diagonal monodromy
weights `(1, 1, -2)` mod `5` admits a perfect `σ`-Hermitian pushforward pairing
`ψ : π_* E × π_* E → π_* 𝒪_X`, yet admits no perfect holomorphic bilinear form on `E`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207544.main) := by
  intro hmain
  have hiff := hmain 3 (by norm_num) MO207544Proof.SurfX MO207544Proof.SurfY
    MO207544Proof.coverProj MO207544Proof.coverInv MO207544Proof.hCover
    MO207544Proof.vbCore.Fiber ⟨MO207544Proof.sl3Struct⟩
  exact MO207544Proof.not_exists_perfect_bilinear
    (hiff.mp ⟨MO207544Proof.psiPairing, MO207544Proof.psiPairing_isPerfect⟩)
