import OMAStatements.S_mo_345798

namespace OMA.X_mo_345798

open Set Filter
open scoped Topology TensorProduct

abbrev I := Icc (0 : ℝ) 1
abbrev Raw := ℕ → C(I, ℝ)

def e0 : I := ⟨0, by norm_num⟩
def e1 : I := ⟨1, by norm_num⟩

def bounded (f : Raw) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, |f n t| ≤ C
def periodic (f : Raw) : Prop := ∀ n, f n e0 = f n e1

def B₀ : Subring Raw where
  carrier := {f | bounded f ∧ periodic f}
  zero_mem' := ⟨⟨0, le_rfl, by simp⟩, by intro; rfl⟩
  one_mem' := ⟨⟨1, zero_le_one, by simp⟩, by intro; rfl⟩
  add_mem' := by
    rintro f g ⟨⟨C, hC, hf⟩, pf⟩ ⟨⟨D, hD, hg⟩, pg⟩
    refine ⟨⟨C + D, add_nonneg hC hD, fun n t => ?_⟩, fun n => ?_⟩
    · change |f n t + g n t| ≤ C + D
      exact (abs_add_le _ _).trans (add_le_add (hf n t) (hg n t))
    · change f n e0 + g n e0 = f n e1 + g n e1
      rw [pf n, pg n]
  mul_mem' := by
    rintro f g ⟨⟨C, hC, hf⟩, pf⟩ ⟨⟨D, hD, hg⟩, pg⟩
    refine ⟨⟨C * D, mul_nonneg hC hD, fun n t => ?_⟩, fun n => ?_⟩
    · change |f n t * g n t| ≤ C * D
      rw [abs_mul]
      exact mul_le_mul (hf n t) (hg n t) (abs_nonneg _) hC
    · change f n e0 * g n e0 = f n e1 * g n e1
      rw [pf n, pg n]
  neg_mem' := by
    rintro f ⟨⟨C, hC, hf⟩, pf⟩
    refine ⟨⟨C, hC, fun n t => ?_⟩, fun n => ?_⟩
    · change |-f n t| ≤ C
      simpa using hf n t
    · change -f n e0 = -f n e1
      rw [pf n]

abbrev B := ↥B₀

def eval (n : ℕ) (t : I) : B →+* ℝ where
  toFun f := f.val n t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem endpoint (f : B) (n : ℕ) : eval n e0 f = eval n e1 f := f.property.2 n

private theorem continuous_eval (f : B) (n : ℕ) : Continuous (fun t : I => eval n t f) :=
  (f.val n).continuous

private theorem ext_eval {f g : B} (h : ∀ n t, eval n t f = eval n t g) : f = g := by
  apply Subtype.ext
  funext n
  exact ContinuousMap.ext (h n)

def family (f : ℕ → I → ℝ) (hc : ∀ n, Continuous (f n))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, |f n t| ≤ C)
    (hp : ∀ n, f n e0 = f n e1) : B :=
  ⟨fun n => ⟨f n, hc n⟩, hb, hp⟩

@[simp] private theorem eval_family (f : ℕ → I → ℝ) (hc hb hp) (n : ℕ) (t : I) :
    eval n t (family f hc hb hp) = f n t := rfl

def decay : Ideal B where
  carrier := {f | ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : I, |eval n t f| ≤ ε}
  zero_mem' := by
    intro ε hε
    exact Eventually.of_forall fun n t => by simpa using hε.le
  add_mem' := by
    intro f g hf hg ε hε
    filter_upwards [hf (ε / 2) (by positivity), hg (ε / 2) (by positivity)] with n hn hgn
    intro t
    rw [map_add]
    exact (abs_add_le _ _).trans (by linarith [hn t, hgn t])
  smul_mem' := by
    intro a f hf ε hε
    obtain ⟨C, hC, hC'⟩ := a.property.1
    have hp : 0 < C + 1 := by positivity
    filter_upwards [hf (ε / (C + 1)) (by positivity)] with n hn
    intro t
    rw [smul_eq_mul, map_mul, abs_mul]
    change |a.val n t| * |eval n t f| ≤ ε
    calc
      _ ≤ (C + 1) * (ε / (C + 1)) :=
        mul_le_mul ((hC' n t).trans (by linarith)) (hn t) (abs_nonneg _) hp.le
      _ = _ := by field_simp

abbrev Ring := B ⧸ decay
abbrev q : B →+* Ring := Ideal.Quotient.mk decay

private theorem decay_quot {f g : B} (h : f - g ∈ decay) : q f = q g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

private theorem quot_decay {f g : B} (h : q f = q g) : f - g ∈ decay := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, h, sub_self]

noncomputable def δ (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹

private theorem δ_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

private theorem δ_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, δ n ≤ ε := by
  have ht : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  exact (ht.eventually (eventually_lt_nhds hε)).mono fun _ h => h.le

private theorem abs_le_hyp (x y : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))

private theorem normalized (x h d : ℝ) (hx : |x| ≤ h) (hd : 0 < d) :
    |x / (h + d)| ≤ 1 := by
  have hh : 0 ≤ h := (abs_nonneg x).trans hx
  have hpos : 0 < h + d := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  linarith

private theorem approximation (x h d : ℝ) (hx : |x| ≤ h) (hd : 0 < d) :
    |x - h * (x / (h + d))| ≤ d := by
  have hh : 0 ≤ h := (abs_nonneg x).trans hx
  have hd' : h + d ≠ 0 := by positivity
  have he : x - h * (x / (h + d)) = (x / (h + d)) * d := by
    field_simp
    ring
  calc
    _ = |x / (h + d)| * d := by rw [he, abs_mul, abs_of_pos hd]
    _ ≤ 1 * d := mul_le_mul_of_nonneg_right (normalized x h d hx hd) hd.le
    _ = d := one_mul _

private theorem pair_generator (f g : B) :
    ∃ h u v : B, q f = q h * q u ∧ q g = q h * q v ∧
      q h = q f * q u + q g * q v := by
  obtain ⟨C, hC, hf⟩ := f.property.1
  obtain ⟨D, hD, hg⟩ := g.property.1
  let hF := fun n t => Real.sqrt ((eval n t f) ^ 2 + (eval n t g) ^ 2)
  have hh (n t) : 0 ≤ hF n t := Real.sqrt_nonneg _
  have hff (n t) : |eval n t f| ≤ hF n t := abs_le_hyp _ _
  have hgg (n t) : |eval n t g| ≤ hF n t := by
    unfold hF
    rw [add_comm]
    exact abs_le_hyp _ _
  let h : B := family hF (fun n =>
    Real.continuous_sqrt.comp (((continuous_eval f n).pow 2).add ((continuous_eval g n).pow 2)))
    ⟨C + D, by positivity, fun n t => by
      rw [abs_of_nonneg (hh n t), ← Real.sqrt_sq (show 0 ≤ C + D by positivity)]
      apply Real.sqrt_le_sqrt
      have h1 : |eval n t f| ≤ C := hf n t
      have h2 : |eval n t g| ≤ D := hg n t
      have h3 : |eval n t f| ^ 2 ≤ C ^ 2 := by gcongr
      have h4 : |eval n t g| ^ 2 ≤ D ^ 2 := by gcongr
      rw [sq_abs] at h3 h4
      nlinarith [mul_nonneg hC hD]⟩ (by intro n; dsimp [hF]; rw [endpoint f, endpoint g])
  let U (a : B) := fun n t => eval n t a / (hF n t + δ n)
  let hU (a : B) (ha : ∀ n t, |eval n t a| ≤ hF n t) : B :=
    family (U a) (fun n =>
      (continuous_eval a n).div
        ((Real.continuous_sqrt.comp (((continuous_eval f n).pow 2).add ((continuous_eval g n).pow 2))).add continuous_const)
        (fun t => (add_pos_of_nonneg_of_pos (hh n t) (δ_pos n)).ne'))
      ⟨1, zero_le_one, fun n t => normalized _ _ _ (ha n t) (δ_pos n)⟩
      (by intro n; unfold U hF; rw [endpoint a, endpoint f, endpoint g])
  let u := hU f hff
  let v := hU g hgg
  refine ⟨h, u, v, ?_, ?_, ?_⟩
  · rw [← map_mul]
    apply decay_quot
    intro ε hε
    filter_upwards [δ_small hε] with n hn
    intro t
    simp only [map_sub, map_mul, h, u, hU, eval_family]
    change |eval n t f - hF n t * U f n t| ≤ ε
    exact (approximation _ _ _ (hff n t) (δ_pos n)).trans hn
  · rw [← map_mul]
    apply decay_quot
    intro ε hε
    filter_upwards [δ_small hε] with n hn
    intro t
    simp only [map_sub, map_mul, h, v, hU, eval_family]
    change |eval n t g - hF n t * U g n t| ≤ ε
    exact (approximation _ _ _ (hgg n t) (δ_pos n)).trans hn
  · rw [← map_mul, ← map_mul, ← map_add]
    apply decay_quot
    intro ε hε
    filter_upwards [δ_small hε] with n hn
    intro t
    simp only [map_sub, map_add, map_mul, h, u, v, hU, eval_family]
    change |hF n t - (eval n t f * U f n t + eval n t g * U g n t)| ≤ ε
    have he : eval n t f * U f n t + eval n t g * U g n t =
        hF n t * (hF n t / (hF n t + δ n)) := by
      have hs : (hF n t) ^ 2 = (eval n t f) ^ 2 + (eval n t g) ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hpos : 0 < hF n t + δ n := add_pos_of_nonneg_of_pos (hh n t) (δ_pos n)
      dsimp only [U]
      field_simp
      nlinarith
    rw [he]
    exact (approximation _ _ _ (abs_of_nonneg (hh n t)).le (δ_pos n)).trans hn

private theorem ring_bezout : IsBezout Ring := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨h, u, v, hf, hg, hh⟩ := pair_generator f g
  refine ⟨q h, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨q u, hf⟩
    · exact Ideal.mem_span_singleton.mpr ⟨q v, hg⟩
  · apply Ideal.span_le.mpr
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    rw [hh]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))


noncomputable def phaseCos (t : I) : ℝ := Real.cos (Real.pi * t.val)
noncomputable def phaseSin (t : I) : ℝ := Real.sin (Real.pi * t.val)

private theorem phaseCos_cont : Continuous phaseCos :=
  Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)

private theorem phaseSin_cont : Continuous phaseSin :=
  Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)

noncomputable def cosSq : B := family (fun _ t => phaseCos t ^ 2)
  (fun _ => phaseCos_cont.pow 2)
  ⟨1, zero_le_one, fun _ t => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)⟩
  (by intro n; norm_num [phaseCos, e0, e1, Real.cos_pi])

noncomputable def mixed : B := family (fun _ t => phaseCos t * phaseSin t)
  (fun _ => phaseCos_cont.mul phaseSin_cont)
  ⟨1, zero_le_one, fun _ t => by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)⟩
  (by intro n; norm_num [phaseCos, phaseSin, e0, e1, Real.sin_pi])

noncomputable def sinSq : B := family (fun _ t => phaseSin t ^ 2)
  (fun _ => phaseSin_cont.pow 2)
  ⟨1, zero_le_one, fun _ t => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)⟩
  (by intro n; norm_num [phaseSin, e0, e1, Real.sin_pi])

noncomputable abbrev qc := q cosSq
noncomputable abbrev qm := q mixed
noncomputable abbrev qs := q sinSq

private theorem proj_trace : qc + qs = 1 := by
  rw [← map_add, ← map_one q]
  apply congrArg q
  apply ext_eval
  intro n t
  rw [map_add, map_one]
  change phaseCos t ^ 2 + phaseSin t ^ 2 = 1
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq _

private theorem proj_det : qc * qs = qm ^ 2 := by
  rw [← map_mul, ← map_pow]
  apply congrArg q
  apply ext_eval
  intro n t
  rw [map_mul, map_pow]
  change phaseCos t ^ 2 * phaseSin t ^ 2 = (phaseCos t * phaseSin t) ^ 2
  ring

noncomputable def line : Submodule Ring (Ring × Ring) where
  carrier := {v | qc * v.1 + qm * v.2 = v.1 ∧ qm * v.1 + qs * v.2 = v.2}
  zero_mem' := by change qc * 0 + qm * 0 = 0 ∧ qm * 0 + qs * 0 = 0; simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    change qc * (x.1 + y.1) + qm * (x.2 + y.2) = x.1 + y.1 ∧
      qm * (x.1 + y.1) + qs * (x.2 + y.2) = x.2 + y.2
    constructor
    · linear_combination hx + hy
    · linear_combination hx' + hy'
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    change qc * (a * x.1) + qm * (a * x.2) = a * x.1 ∧
      qm * (a * x.1) + qs * (a * x.2) = a * x.2
    constructor
    · linear_combination a * hx
    · linear_combination a * hx'

abbrev Line := ↥line

private theorem row₀ (v : Line) : qc * v.val.1 + qm * v.val.2 = v.val.1 := v.property.1
private theorem row₁ (v : Line) : qm * v.val.1 + qs * v.val.2 = v.val.2 := v.property.2

noncomputable def frame₀ : Line := ⟨(qc, qm), by
  change qc * qc + qm * qm = qc ∧ qm * qc + qs * qm = qm
  constructor
  · linear_combination qc * proj_trace - proj_det
  · linear_combination qm * proj_trace⟩

noncomputable def frame₁ : Line := ⟨(qm, qs), by
  change qc * qm + qm * qs = qm ∧ qm * qm + qs * qs = qs
  constructor
  · linear_combination qm * proj_trace
  · linear_combination qs * proj_trace - proj_det⟩

private theorem frame_decompose (x : Line) : x.val.1 • frame₀ + x.val.2 • frame₁ = x := by
  apply Subtype.ext
  apply Prod.ext
  · change x.val.1 * qc + x.val.2 * qm = x.val.1
    linear_combination row₀ x
  · change x.val.1 * qm + x.val.2 * qs = x.val.2
    linear_combination row₁ x

noncomputable def pairing : Line →ₗ[Ring] Line →ₗ[Ring] Ring where
  toFun x :=
    { toFun y := x.val.1 * y.val.1 + x.val.2 * y.val.2
      map_add' y z := by
        change x.val.1 * (y.val.1 + z.val.1) + x.val.2 * (y.val.2 + z.val.2) =
          (x.val.1 * y.val.1 + x.val.2 * y.val.2) + (x.val.1 * z.val.1 + x.val.2 * z.val.2)
        ring
      map_smul' a y := by
        change x.val.1 * (a * y.val.1) + x.val.2 * (a * y.val.2) =
          a * (x.val.1 * y.val.1 + x.val.2 * y.val.2)
        ring }
  map_add' x y := by
    ext z
    change (x.val.1 + y.val.1) * z.val.1 + (x.val.2 + y.val.2) * z.val.2 =
      (x.val.1 * z.val.1 + x.val.2 * z.val.2) + (y.val.1 * z.val.1 + y.val.2 * z.val.2)
    ring
  map_smul' a x := by
    ext z
    change (a * x.val.1) * z.val.1 + (a * x.val.2) * z.val.2 =
      a * (x.val.1 * z.val.1 + x.val.2 * z.val.2)
    ring

private theorem pairing_apply (x y : Line) :
    pairing x y = x.val.1 * y.val.1 + x.val.2 * y.val.2 := rfl

private theorem pairing_frame₀ : pairing frame₀ frame₀ = qc := row₀ frame₀
private theorem pairing_frame₁ : pairing frame₁ frame₁ = qs := row₁ frame₁

private theorem mixed₀ (y : Line) : qm * y.val.1 = qc * y.val.2 := by
  linear_combination qc * row₁ y - qm * row₀ y - y.val.2 * proj_det

private theorem mixed₁ (y : Line) : qs * y.val.1 = qm * y.val.2 := by
  linear_combination qm * row₁ y - qs * row₀ y + y.val.1 * proj_det

private theorem frame_move₀ (x y : Line) : y.val.1 • x = pairing x y • frame₀ := by
  apply Subtype.ext
  apply Prod.ext
  · change y.val.1 * x.val.1 = (x.val.1 * y.val.1 + x.val.2 * y.val.2) * qc
    linear_combination x.val.2 * mixed₀ y - y.val.1 * row₀ x
  · change y.val.1 * x.val.2 = (x.val.1 * y.val.1 + x.val.2 * y.val.2) * qm
    linear_combination x.val.2 * mixed₁ y - y.val.1 * row₁ x

private theorem frame_move₁ (x y : Line) : y.val.2 • x = pairing x y • frame₁ := by
  apply Subtype.ext
  apply Prod.ext
  · change y.val.2 * x.val.1 = (x.val.1 * y.val.1 + x.val.2 * y.val.2) * qm
    linear_combination -x.val.1 * mixed₀ y - y.val.2 * row₀ x
  · change y.val.2 * x.val.2 = (x.val.1 * y.val.1 + x.val.2 * y.val.2) * qs
    linear_combination -x.val.1 * mixed₁ y - y.val.2 * row₁ x

noncomputable def contraction : Line ⊗[Ring] Line →ₗ[Ring] Ring := TensorProduct.lift pairing

noncomputable def generator : Line ⊗[Ring] Line := frame₀ ⊗ₜ[Ring] frame₀ + frame₁ ⊗ₜ[Ring] frame₁

private theorem generator_norm : contraction generator = 1 := by
  rw [generator, map_add]
  change pairing frame₀ frame₀ + pairing frame₁ frame₁ = 1
  rw [pairing_frame₀, pairing_frame₁, proj_trace]

noncomputable def inverseMap : Ring →ₗ[Ring] Line ⊗[Ring] Line :=
  LinearMap.toSpanSingleton Ring _ generator

private theorem tensor_cancel (x y : Line) :
    inverseMap (contraction (x ⊗ₜ[Ring] y)) = x ⊗ₜ[Ring] y := by
  change pairing x y • generator = x ⊗ₜ[Ring] y
  calc
    _ = (pairing x y • frame₀) ⊗ₜ[Ring] frame₀ + (pairing x y • frame₁) ⊗ₜ[Ring] frame₁ := by
      rw [generator, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    _ = _ := by
      rw [← frame_move₀ x y, ← frame_move₁ x y, TensorProduct.smul_tmul,
        TensorProduct.smul_tmul, ← TensorProduct.tmul_add, frame_decompose]

set_option maxHeartbeats 1000000 in
noncomputable def line_tensor : Line ⊗[Ring] Line ≃ₗ[Ring] Ring :=
  LinearEquiv.ofLinearMap contraction inverseMap
    (by
      apply LinearMap.ext
      intro r
      change contraction (r • generator) = r
      rw [map_smul, generator_norm, smul_eq_mul, mul_one])
    (by
      apply LinearMap.ext
      intro t
      change inverseMap (contraction t) = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact tensor_cancel x y
      | add x y hx hy => simp only [map_add, hx, hy])

private theorem phase_zero (f g : B) (n : ℕ) :
    ∃ t : I, phaseCos t * eval n t f + phaseSin t * eval n t g = 0 := by
  let F := fun t : I => phaseCos t * eval n t f + phaseSin t * eval n t g
  have hcont : Continuous F :=
    (phaseCos_cont.mul (continuous_eval f n)).add (phaseSin_cont.mul (continuous_eval g n))
  have h₀ : F e0 = eval n e0 f := by
    simp [F, phaseCos, phaseSin, e0]
  have h₁ : F e1 = -eval n e0 f := by
    calc
      F e1 = -eval n e1 f := by simp [F, phaseCos, phaseSin, e1, Real.cos_pi, Real.sin_pi]
      _ = -eval n e0 f := by rw [endpoint f n]
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  have hz : 0 ∈ Set.range F := by
    by_cases hp : 0 ≤ F e0
    · apply intermediate_value_univ e1 e0 hcont
      rw [h₀] at hp
      constructor
      · rw [h₁]; linarith
      · rw [h₀]; exact hp
    · apply intermediate_value_univ e0 e1 hcont
      rw [h₀] at hp
      constructor
      · rw [h₀]; linarith
      · rw [h₁]; linarith
  exact hz

private theorem line_nonfree : ¬ Nonempty (Line ≃ₗ[Ring] Ring) := by
  rintro ⟨e⟩
  let m := e.symm 1
  have hgen (v : Line) : v = e v • m := by
    apply e.injective
    simp [m]
  let r := (e frame₀) ^ 2 + (e frame₁) ^ 2
  have hn : r * pairing m m = 1 := by
    rw [← generator_norm, generator, map_add]
    change r * pairing m m = pairing frame₀ frame₀ + pairing frame₁ frame₁
    have hf₀ : pairing frame₀ frame₀ = e frame₀ ^ 2 * pairing m m := by
      conv_lhs =>
        arg 1
        rw [hgen frame₀]
      conv_lhs =>
        arg 2
        rw [hgen frame₀]
      simp only [pairing_apply]
      change (e frame₀ * m.val.1) * (e frame₀ * m.val.1) +
        (e frame₀ * m.val.2) * (e frame₀ * m.val.2) =
        e frame₀ ^ 2 * (m.val.1 * m.val.1 + m.val.2 * m.val.2)
      ring
    have hf₁ : pairing frame₁ frame₁ = e frame₁ ^ 2 * pairing m m := by
      conv_lhs =>
        arg 1
        rw [hgen frame₁]
      conv_lhs =>
        arg 2
        rw [hgen frame₁]
      simp only [pairing_apply]
      change (e frame₁ * m.val.1) * (e frame₁ * m.val.1) +
        (e frame₁ * m.val.2) * (e frame₁ * m.val.2) =
        e frame₁ ^ 2 * (m.val.1 * m.val.1 + m.val.2 * m.val.2)
      ring
    rw [hf₀, hf₁]
    dsimp [r]
    ring
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective m.val.1
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective m.val.2
  change q c = r at hc
  change q f = m.val.1 at hf
  change q g = m.val.2 at hg
  let p := f * (cosSq * f + mixed * g) + g * (mixed * f + sinSq * g)
  have hp : q p = pairing m m := by
    simp only [p, map_add, map_mul, hf, hg, row₀, row₁, pairing_apply]
  have he : c * p - 1 ∈ decay := quot_decay (by rw [map_mul, map_one, hc, hp, hn])
  have hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t : I, |eval n t (c * p - 1)| ≤ ε := he
  obtain ⟨n, hn⟩ := (hb (1 / 2) (by norm_num)).exists
  obtain ⟨t, ht⟩ := phase_zero f g n
  have hp' : eval n t p = 0 := by
    simp only [p, map_add, map_mul]
    change eval n t f * (phaseCos t ^ 2 * eval n t f + phaseCos t * phaseSin t * eval n t g) +
      eval n t g * (phaseCos t * phaseSin t * eval n t f + phaseSin t ^ 2 * eval n t g) = 0
    calc
      _ = (phaseCos t * eval n t f + phaseSin t * eval n t g) ^ 2 := by ring
      _ = 0 := by rw [ht, zero_pow (by decide)]
  have hh := hn t
  rw [map_sub, map_one, map_mul, hp', mul_zero] at hh
  norm_num at hh

end OMA.X_mo_345798

open OMA.X_mo_345798

theorem OMA.solution : type_of% @OMA.S_mo_345798.main := by
  exact ⟨Ring, inferInstance, ring_bezout, Line, inferInstance, inferInstance, Line, inferInstance,
    inferInstance, ⟨line_tensor⟩, line_nonfree⟩

