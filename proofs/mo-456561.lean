import OMAStatements.S_mo_456561
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

open Bundle Filter Function Metric Set OMA.S_mo_456561
open scoped Manifold Topology RealInnerProductSpace

/-!
# Disproof of MathOverflow 456561

We construct a connected, Hausdorff, second-countable smooth `4`-dimensional globally hyperbolic
time-oriented Lorentzian manifold `(Spacetime, gLor, τLor)` (`Spacetime ≅ ℝ × ℝ × S¹ × S¹`) with
Brinkmann metric
`g = -2 du ds + 2 (1 + cos x) du^2 + dx^2 + dy^2`,
time orientation `τ = ∂_u + 5 ∂_s`, global smooth Cauchy hypersurface `{5 u + s = 0}`, and global
smooth optical function `uOpt(u, s, x, y) = -u` (`∇uOpt = ∂_s`, nowhere zero and null) on
`U = Set.univ`, and prove that no conjugate optical function `v` exists on `Set.univ`.

For any hypothetical smooth conjugate optical function `v`, `w = -v` satisfies `∂_s w > 0` and
`2 (∂_u w) (∂_s w) + 2 (1 + cos x) (∂_s w)^2 = (∂_x w)^2 + (∂_y w)^2`. Periodicity in `x` yields
a critical point `x₀ ∈ (-π, π)` of `x ↦ w(0, 0, x, 0)`. Transporting `p = ∂_x w / ∂_s w`,
`q = ∂_y w / ∂_s w`, and `r = ∂_x p - p ∂_s p` along the null characteristic over the pendulum
orbit `X''(t) = -sin(X(t))`, `X(0) = x₀`, `X'(0) = 0` yields the Riccati inequality
`r'(t) ≥ r(t)^2 + cos(X(t))`, which blows up in finite time (directly via `arctan` when `x₀ = 0`,
and via the Sturm comparison functional `Φ = (X')^2 r - X' sin X` before a positive turning point
`X'(t₁) = 0` when `x₀ ≠ 0`).
-/

namespace OMA.P_mo_456561

noncomputable section

/-! ### 1. The smooth 4-manifold `ℝ × ℝ × S¹ × S¹` -/

abbrev E4 : Type := EuclideanSpace ℝ (Fin (3 + 1))

def vec4 (a b c d : ℝ) : E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![a, b, c, d]

lemma vec4_apply_0 (a b c d : ℝ) : (vec4 a b c d).ofLp 0 = a := rfl
lemma vec4_apply_1 (a b c d : ℝ) : (vec4 a b c d).ofLp 1 = b := rfl
lemma vec4_apply_2 (a b c d : ℝ) : (vec4 a b c d).ofLp 2 = c := rfl
lemma vec4_apply_3 (a b c d : ℝ) : (vec4 a b c d).ofLp 3 = d := rfl

lemma e4_ext {x y : E4} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1)
    (h2 : x.ofLp 2 = y.ofLp 2) (h3 : x.ofLp 3 = y.ofLp 3) : x = y := by
  ext i; fin_cases i <;> assumption

def basis4 (i : Fin 4) : E4 :=
  match i with
  | 0 => vec4 1 0 0 0
  | 1 => vec4 0 1 0 0
  | 2 => vec4 0 0 1 0
  | 3 => vec4 0 0 0 1

lemma e4_decomp (v : E4) :
    v = v.ofLp 0 • basis4 0 + v.ofLp 1 • basis4 1 +
        v.ofLp 2 • basis4 2 + v.ofLp 3 • basis4 3 := by
  apply e4_ext <;> simp [basis4, vec4]

def coordCLM (i : Fin 4) : E4 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

lemma coordCLM_apply (i : Fin 4) (x : E4) : coordCLM i x = x.ofLp i := rfl

lemma norm_sq_e4 (x : E4) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_four, dotProduct, sq]

lemma abs_coord_le_norm (x : E4) (i : Fin (3 + 1)) : |x.ofLp i| ≤ ‖x‖ := by
  have h := norm_sq_e4 x
  have hn := norm_nonneg x
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    fin_cases i
    · change (x.ofLp 0) ^ 2 ≤ ‖x‖ ^ 2
      linarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2), sq_nonneg (x.ofLp 3)]
    · change (x.ofLp 1) ^ 2 ≤ ‖x‖ ^ 2
      linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 2), sq_nonneg (x.ofLp 3)]
    · change (x.ofLp 2) ^ 2 ≤ ‖x‖ ^ 2
      linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 3)]
    · change (x.ofLp 3) ^ 2 ≤ ‖x‖ ^ 2
      linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
  nlinarith [sq_abs (x.ofLp i), abs_nonneg (x.ofLp i)]

lemma contDiff_vec4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : WithTop ℕ∞}
    {f0 f1 f2 f3 : E → ℝ} (h0 : ContDiff ℝ m f0) (h1 : ContDiff ℝ m f1)
    (h2 : ContDiff ℝ m f2) (h3 : ContDiff ℝ m f3) :
    ContDiff ℝ m (fun x => vec4 (f0 x) (f1 x) (f2 x) (f3 x)) := by
  have heq : (fun x => vec4 (f0 x) (f1 x) (f2 x) (f3 x)) =
      fun x => f0 x • basis4 0 + f1 x • basis4 1 + f2 x • basis4 2 + f3 x • basis4 3 := by
    ext x i; fin_cases i <;> simp [basis4, vec4]
  rw [heq]
  exact (((h0.smul contDiff_const).add (h1.smul contDiff_const)).add
    (h2.smul contDiff_const)).add (h3.smul contDiff_const)

lemma hasDerivAt_lin (c t : ℝ) : HasDerivAt (fun s : ℝ => c * s) c t := by
  have h : HasDerivAt (fun s : ℝ => c * s) (c * 1) t := (hasDerivAt_id' t).const_mul c
  rwa [mul_one] at h

lemma hasDerivAt_sq_comp {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun s : ℝ => f s ^ 2) (2 * f t * d) t := by
  have h : HasDerivAt (fun s : ℝ => f s * f s) (d * f t + f t * d) t := hf.mul hf
  have heq : (fun s : ℝ => f s * f s) = fun s : ℝ => f s ^ 2 := funext fun s => (sq (f s)).symm
  rw [heq, show d * f t + f t * d = 2 * f t * d by ring] at h
  exact h

lemma hasDerivAt_vec4 {f0 f1 f2 f3 : ℝ → ℝ} {a0 a1 a2 a3 t : ℝ}
    (h0 : HasDerivAt f0 a0 t) (h1 : HasDerivAt f1 a1 t)
    (h2 : HasDerivAt f2 a2 t) (h3 : HasDerivAt f3 a3 t) :
    HasDerivAt (fun s => vec4 (f0 s) (f1 s) (f2 s) (f3 s)) (vec4 a0 a1 a2 a3) t := by
  have heq : (fun s => vec4 (f0 s) (f1 s) (f2 s) (f3 s)) =
      fun s => f0 s • basis4 0 + f1 s • basis4 1 + f2 s • basis4 2 + f3 s • basis4 3 := by
    ext s i; fin_cases i <;> simp [basis4, vec4]
  have hveq : vec4 a0 a1 a2 a3 =
      a0 • basis4 0 + a1 • basis4 1 + a2 • basis4 2 + a3 • basis4 3 := by
    apply e4_ext <;> simp [basis4, vec4]
  rw [heq, hveq]
  exact (((h0.smul_const (basis4 0)).add (h1.smul_const (basis4 1))).add
    (h2.smul_const (basis4 2))).add (h3.smul_const (basis4 3))

def latVec (k m : ℤ) : E4 :=
  vec4 0 0 ((k : ℝ) * (2 * Real.pi)) ((m : ℝ) * (2 * Real.pi))

lemma latVec_zero : latVec 0 0 = 0 := by
  apply e4_ext <;> simp [latVec, vec4]

lemma latVec_neg (k m : ℤ) : latVec (-k) (-m) = -latVec k m := by
  apply e4_ext <;> simp [latVec, vec4]

lemma latVec_add (k₁ m₁ k₂ m₂ : ℤ) :
    latVec (k₁ + k₂) (m₁ + m₂) = latVec k₁ m₁ + latVec k₂ m₂ := by
  apply e4_ext <;> simp [latVec, vec4, add_mul]

lemma latVec_eq_zero_of_norm_lt {k m : ℤ} (h : ‖latVec k m‖ < 2 * Real.pi) :
    k = 0 ∧ m = 0 := by
  have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hint : ∀ n : ℤ, |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi → n = 0 := by
    intro n hn
    rw [abs_mul, abs_of_pos hpi] at hn
    have hlt : |(n : ℝ)| < 1 := by nlinarith
    have hltZ : |n| < 1 := by exact_mod_cast hlt
    exact abs_eq_zero.mp (le_antisymm (Int.le_of_lt_add_one hltZ) (abs_nonneg n))
  refine ⟨hint k ?_, hint m ?_⟩
  · exact (abs_coord_le_norm (latVec k m) 2).trans_lt h
  · exact (abs_coord_le_norm (latVec k m) 3).trans_lt h

def latSetoid : Setoid E4 where
  r x y := ∃ k m : ℤ, y = x + latVec k m
  iseqv :=
    { refl := fun x => ⟨0, 0, by rw [latVec_zero, add_zero]⟩
      symm := fun ⟨k, m, h⟩ => ⟨-k, -m, by rw [h, latVec_neg, add_neg_cancel_right]⟩
      trans := fun ⟨k₁, m₁, h₁⟩ ⟨k₂, m₂, h₂⟩ =>
        ⟨k₁ + k₂, m₁ + m₂, by rw [h₂, h₁, latVec_add, add_assoc]⟩ }

abbrev Spacetime : Type := Quotient latSetoid

def proj : E4 → Spacetime := Quotient.mk latSetoid

lemma continuous_proj : Continuous proj := continuous_quot_mk

lemma surjective_proj : Surjective proj := Quotient.mk_surjective

lemma proj_eq_iff {x y : E4} : proj x = proj y ↔ ∃ k m : ℤ, y = x + latVec k m :=
  Quotient.eq

lemma proj_add_latVec (x : E4) (k m : ℤ) : proj (x + latVec k m) = proj x :=
  (proj_eq_iff.mpr ⟨k, m, rfl⟩).symm

lemma isOpenMap_proj : IsOpenMap proj := by
  intro U hU
  rw [isOpen_coinduced]
  change IsOpen (proj ⁻¹' (proj '' U))
  have heq : proj ⁻¹' (proj '' U) = ⋃ p : ℤ × ℤ, (fun x : E4 => x + latVec p.1 p.2) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion, proj_eq_iff]
    constructor
    · rintro ⟨y, hy, k, m, rfl⟩
      exact ⟨(-k, -m), by simpa [latVec_neg] using hy⟩
    · rintro ⟨⟨k, m⟩, hx⟩
      exact ⟨x + latVec k m, hx, -k, -m, by simp [latVec_neg]⟩
  rw [heq]
  exact isOpen_iUnion fun p => hU.preimage (continuous_id.add continuous_const)

lemma three_lt_pi : (3 : ℝ) < Real.pi := by
  have h : Real.sin (Real.pi / 6) < Real.pi / 6 := Real.sin_lt (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_six] at h
  linarith

lemma injOn_proj_ball (c : E4) : InjOn proj (ball c 2) := by
  intro x hx y hy hxy
  rcases proj_eq_iff.mp hxy with ⟨k, m, rfl⟩
  have hnorm : ‖latVec k m‖ < 2 * Real.pi := by
    have h1 : ‖(x + latVec k m) - x‖ ≤ dist (x + latVec k m) c + dist x c := by
      rw [← dist_eq_norm]; exact dist_triangle_right _ _ c
    rw [add_sub_cancel_left] at h1
    rw [mem_ball] at hx hy
    linarith [three_lt_pi]
  rcases latVec_eq_zero_of_norm_lt hnorm with ⟨rfl, rfl⟩
  rw [latVec_zero, add_zero]

instance instConnectedSpacetime : ConnectedSpace Spacetime :=
  connectedSpace_iff_univ.mpr <| by
    rw [← surjective_proj.range_eq, ← image_univ]
    exact isConnected_univ.image proj continuous_proj.continuousOn

instance instSecondCountableSpacetime : SecondCountableTopology Spacetime := by
  rcases TopologicalSpace.exists_countable_basis E4 with ⟨B, hBc, hBn, hBb⟩
  refine ⟨⟨(fun U => proj '' U) '' B, hBc.image _, ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · rintro _ ⟨U, hUB, rfl⟩
    exact isOpenMap_proj U (hBb.isOpen hUB)
  · intro p W hpW hW
    rcases surjective_proj p with ⟨x, rfl⟩
    rcases hBb.exists_subset_of_mem_open hpW (hW.preimage continuous_proj) with ⟨U, hUB, hxU, hUW⟩
    exact ⟨proj '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, image_subset_iff.mpr hUW⟩

/-! ### 2. Closed embedding into `ℝ⁶` and completeness for causal curves -/

abbrev EmbSpace : Type := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

def embedRaw (x : E4) : EmbSpace :=
  ((x.ofLp 0, x.ofLp 1),
   ((Real.cos (x.ofLp 2), Real.sin (x.ofLp 2)),
    (Real.cos (x.ofLp 3), Real.sin (x.ofLp 3))))

lemma embedRaw_add_latVec (x : E4) (k m : ℤ) : embedRaw (x + latVec k m) = embedRaw x := by
  simp [embedRaw, latVec, vec4, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma cos_sin_eq_iff {a b : ℝ} :
    Real.cos a = Real.cos b ∧ Real.sin a = Real.sin b ↔
      ∃ k : ℤ, b = a + (k : ℝ) * (2 * Real.pi) := by
  constructor
  · rintro ⟨hc, hs⟩
    have h1 : Real.cos (b - a) = 1 := by
      rw [Real.cos_sub, hc, hs]; simpa only [sq] using Real.cos_sq_add_sin_sq b
    rcases (Real.cos_eq_one_iff (b - a)).mp h1 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(Real.cos_add_int_mul_two_pi a k).symm, (Real.sin_add_int_mul_two_pi a k).symm⟩

def embed : Spacetime → EmbSpace :=
  Quotient.lift embedRaw fun x y ⟨k, m, h⟩ => by rw [h, embedRaw_add_latVec]

lemma continuous_embedRaw : Continuous embedRaw :=
  ((coordCLM 0).continuous.prodMk (coordCLM 1).continuous).prodMk
    (((Real.continuous_cos.comp (coordCLM 2).continuous).prodMk
      (Real.continuous_sin.comp (coordCLM 2).continuous)).prodMk
     ((Real.continuous_cos.comp (coordCLM 3).continuous).prodMk
      (Real.continuous_sin.comp (coordCLM 3).continuous)))

lemma continuous_embed : Continuous embed :=
  continuous_embedRaw.quotient_lift _

lemma embed_injective : Injective embed := by
  intro p q hpq
  rcases surjective_proj p with ⟨x, rfl⟩
  rcases surjective_proj q with ⟨y, rfl⟩
  change embedRaw x = embedRaw y at hpq
  simp only [embedRaw, Prod.mk.injEq] at hpq
  rcases hpq with ⟨⟨h0, h1⟩, ⟨hc2, hs2⟩, ⟨hc3, hs3⟩⟩
  rcases cos_sin_eq_iff.mp ⟨hc2, hs2⟩ with ⟨k, hk⟩
  rcases cos_sin_eq_iff.mp ⟨hc3, hs3⟩ with ⟨m, hm⟩
  exact proj_eq_iff.mpr ⟨k, m, e4_ext (by simpa [latVec, vec4] using h0.symm)
    (by simpa [latVec, vec4] using h1.symm) (by simpa [latVec, vec4] using hk)
    (by simpa [latVec, vec4] using hm)⟩

instance instT2Spacetime : T2Space Spacetime where
  t2 p q hpq := by
    rcases t2_separation (embed_injective.ne hpq) with ⟨U, V, hU, hV, hpU, hqV, hdisj⟩
    exact ⟨embed ⁻¹' U, embed ⁻¹' V, hU.preimage continuous_embed, hV.preimage continuous_embed,
      hpU, hqV, hdisj.preimage embed⟩

lemma exists_angle_of_unit {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc : c ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  have hsin_sq : Real.sin (Real.arccos c) ^ 2 = s ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq (Real.arccos c)
    rw [Real.cos_arccos hc.1 hc.2] at h1
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hs | hs
  · exact ⟨Real.arccos c, Real.cos_arccos hc.1 hc.2, hs⟩
  · exact ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc.1 hc.2],
      by rw [Real.sin_neg, hs, neg_neg]⟩

lemma circle_nhds_pullback (θ₀ ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ : ℝ,
      |(Real.cos θ) - Real.cos θ₀| < δ → |(Real.sin θ) - Real.sin θ₀| < δ →
      ∃ k : ℤ, |θ - (k : ℝ) * (2 * Real.pi) - θ₀| < ε := by
  have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let K : Set ℝ := {t ∈ Icc (θ₀ - Real.pi) (θ₀ + Real.pi) | ε ≤ |t - θ₀|}
  have hKc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  let φ : ℝ → ℝ := fun t => max |Real.cos t - Real.cos θ₀| |Real.sin t - Real.sin θ₀|
  have hφc : Continuous φ :=
    ((Real.continuous_cos.sub continuous_const).abs).max
      ((Real.continuous_sin.sub continuous_const).abs)
  have hφpos : ∀ t ∈ K, 0 < φ t := by
    intro t ⟨htI, htε⟩
    by_contra hnot
    have hle : φ t ≤ 0 := not_lt.mp hnot
    have hc : Real.cos t = Real.cos θ₀ :=
      sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left _ _).trans hle))
    have hs : Real.sin t = Real.sin θ₀ :=
      sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans hle))
    rcases cos_sin_eq_iff.mp ⟨hc.symm, hs.symm⟩ with ⟨k, hk⟩
    have habs : |(k : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
      rw [abs_le]; exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
    rw [abs_mul, abs_of_pos hpi] at habs
    have hk1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hkZ : |k| < 1 := by exact_mod_cast hk1
    have hk0 : k = 0 := abs_eq_zero.mp (le_antisymm (Int.le_of_lt_add_one hkZ) (abs_nonneg k))
    subst hk0
    simp at hk
    subst hk
    simp at htε
    linarith
  have hδ : ∃ δ > 0, ∀ t ∈ K, δ ≤ φ t := by
    rcases K.eq_empty_or_nonempty with hE | hN
    · exact ⟨1, zero_lt_one, fun t ht => by rw [hE] at ht; exact ht.elim⟩
    · rcases hKc.exists_isMinOn hN hφc.continuousOn with ⟨t₀, ht₀, hmin⟩
      exact ⟨φ t₀, hφpos t₀ ht₀, fun t ht => hmin ht⟩
  rcases hδ with ⟨δ, hδ0, hδK⟩
  refine ⟨δ, hδ0, fun θ hc hs => ?_⟩
  let k : ℤ := ⌊(θ - θ₀ + Real.pi) / (2 * Real.pi)⌋
  have hfl1 : (k : ℝ) ≤ (θ - θ₀ + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hfl2 : (θ - θ₀ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hpi] at hfl1
  rw [div_lt_iff₀ hpi] at hfl2
  let t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have htI : t ∈ Icc (θ₀ - Real.pi) (θ₀ + Real.pi) := ⟨by linarith, by linarith⟩
  have hφt : φ t < δ := by
    have hct : Real.cos t = Real.cos θ := by
      simpa [t, sub_eq_add_neg] using Real.cos_add_int_mul_two_pi θ (-k)
    have hst : Real.sin t = Real.sin θ := by
      simpa [t, sub_eq_add_neg] using Real.sin_add_int_mul_two_pi θ (-k)
    dsimp only [φ]; rw [hct, hst]; exact max_lt hc hs
  refine ⟨k, ?_⟩
  by_contra hge
  exact not_le_of_gt hφt (hδK t ⟨htI, not_lt.mp hge⟩)

lemma tendsto_of_tendsto_embed {α : Type*} {l : Filter α} [l.NeBot]
    {γ : α → Spacetime} {z : EmbSpace} (hz : Tendsto (embed ∘ γ) l (nhds z)) :
    ∃ p : Spacetime, Tendsto γ l (nhds p) := by
  have hunit1 : z.2.1.1 ^ 2 + z.2.1.2 ^ 2 = 1 := by
    have hfun : Tendsto (fun a => ((embed (γ a)).2.1.1) ^ 2 + ((embed (γ a)).2.1.2) ^ 2)
        l (nhds (z.2.1.1 ^ 2 + z.2.1.2 ^ 2)) := by
      have hc1 : Continuous (fun w : EmbSpace => w.2.1.1 ^ 2 + w.2.1.2 ^ 2) :=
        ((continuous_fst.comp (continuous_fst.comp continuous_snd)).pow 2).add
          ((continuous_snd.comp (continuous_fst.comp continuous_snd)).pow 2)
      exact (hc1.tendsto z).comp hz
    have hconst : (fun a => ((embed (γ a)).2.1.1) ^ 2 + ((embed (γ a)).2.1.2) ^ 2) =
        fun _ => (1 : ℝ) := by
      ext a; rcases surjective_proj (γ a) with ⟨x, hx⟩
      rw [← hx]; exact Real.cos_sq_add_sin_sq (x.ofLp 2)
    rw [hconst] at hfun
    exact tendsto_nhds_unique hfun tendsto_const_nhds
  have hunit2 : z.2.2.1 ^ 2 + z.2.2.2 ^ 2 = 1 := by
    have hfun : Tendsto (fun a => ((embed (γ a)).2.2.1) ^ 2 + ((embed (γ a)).2.2.2) ^ 2)
        l (nhds (z.2.2.1 ^ 2 + z.2.2.2 ^ 2)) := by
      have hc2 : Continuous (fun w : EmbSpace => w.2.2.1 ^ 2 + w.2.2.2 ^ 2) :=
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).pow 2).add
          ((continuous_snd.comp (continuous_snd.comp continuous_snd)).pow 2)
      exact (hc2.tendsto z).comp hz
    have hconst : (fun a => ((embed (γ a)).2.2.1) ^ 2 + ((embed (γ a)).2.2.2) ^ 2) =
        fun _ => (1 : ℝ) := by
      ext a; rcases surjective_proj (γ a) with ⟨x, hx⟩
      rw [← hx]; exact Real.cos_sq_add_sin_sq (x.ofLp 3)
    rw [hconst] at hfun
    exact tendsto_nhds_unique hfun tendsto_const_nhds
  rcases exists_angle_of_unit hunit1 with ⟨θ₂, hc₂, hs₂⟩
  rcases exists_angle_of_unit hunit2 with ⟨θ₃, hc₃, hs₃⟩
  let x₀ : E4 := vec4 z.1.1 z.1.2 θ₂ θ₃
  refine ⟨proj x₀, ?_⟩
  rw [_root_.tendsto_nhds]
  intro U hU hpU
  rcases Metric.isOpen_iff.mp (hU.preimage continuous_proj) x₀ hpU with ⟨ε, hε, hball⟩
  rcases circle_nhds_pullback θ₂ (ε / 4) (by linarith) with ⟨δ₂, hδ₂, hpb₂⟩
  rcases circle_nhds_pullback θ₃ (ε / 4) (by linarith) with ⟨δ₃, hδ₃, hpb₃⟩
  let η : ℝ := min (ε / 4) (min δ₂ δ₃)
  have hη : 0 < η := lt_min (by linarith) (lt_min hδ₂ hδ₃)
  filter_upwards [hz.eventually (Metric.ball_mem_nhds z hη)] with a ha
  rcases surjective_proj (γ a) with ⟨x, hx⟩
  change γ a ∈ U; rw [← hx]
  have hdist : dist (embedRaw x) z < η := by
    have ha' : dist (embed (γ a)) z < η := ha
    rw [← hx] at ha'; exact ha'
  have hle1 : dist (embedRaw x).1 z.1 < η :=
    (le_max_left _ _).trans_lt hdist
  have hle2 : dist (embedRaw x).2 z.2 < η :=
    (le_max_right _ _).trans_lt hdist
  have hd0 : |x.ofLp 0 - z.1.1| < ε / 4 :=
    ((le_max_left _ _).trans_lt hle1).trans_le (min_le_left _ _)
  have hd1 : |x.ofLp 1 - z.1.2| < ε / 4 :=
    ((le_max_right _ _).trans_lt hle1).trans_le (min_le_left _ _)
  have hδ2le : η ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3le : η ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hle21 : dist (embedRaw x).2.1 z.2.1 < δ₂ :=
    ((le_max_left _ _).trans_lt hle2).trans_le hδ2le
  have hle22 : dist (embedRaw x).2.2 z.2.2 < δ₃ :=
    ((le_max_right _ _).trans_lt hle2).trans_le hδ3le
  rcases hpb₂ (x.ofLp 2) (by simpa [embedRaw, Real.dist_eq, hc₂] using (le_max_left _ _).trans_lt hle21)
    (by simpa [embedRaw, Real.dist_eq, hs₂] using (le_max_right _ _).trans_lt hle21) with ⟨k, hk⟩
  rcases hpb₃ (x.ofLp 3) (by simpa [embedRaw, Real.dist_eq, hc₃] using (le_max_left _ _).trans_lt hle22)
    (by simpa [embedRaw, Real.dist_eq, hs₃] using (le_max_right _ _).trans_lt hle22) with ⟨m, hm⟩
  let y : E4 := x + latVec (-k) (-m)
  have hpy : proj y = proj x := proj_add_latVec x (-k) (-m)
  rw [← hpy]
  apply hball
  rw [mem_ball, dist_eq_norm]
  have hnsq := norm_sq_e4 (y - x₀)
  have hy0 : |(y - x₀).ofLp 0| < ε / 4 := by simpa [y, x₀, latVec, vec4] using hd0
  have hy1 : |(y - x₀).ofLp 1| < ε / 4 := by simpa [y, x₀, latVec, vec4] using hd1
  have hy2 : |(y - x₀).ofLp 2| < ε / 4 := by simpa [y, x₀, latVec, vec4, sub_eq_add_neg, add_assoc] using hk
  have hy3 : |(y - x₀).ofLp 3| < ε / 4 := by simpa [y, x₀, latVec, vec4, sub_eq_add_neg, add_assoc] using hm
  have hsq_lt : ‖y - x₀‖ ^ 2 < ε ^ 2 := by
    nlinarith [sq_abs ((y - x₀).ofLp 0), sq_abs ((y - x₀).ofLp 1),
      sq_abs ((y - x₀).ofLp 2), sq_abs ((y - x₀).ofLp 3),
      abs_nonneg ((y - x₀).ofLp 0), abs_nonneg ((y - x₀).ofLp 1),
      abs_nonneg ((y - x₀).ofLp 2), abs_nonneg ((y - x₀).ofLp 3)]
  nlinarith [norm_nonneg (y - x₀)]

/-! ### 3. Smooth atlas and tangent bundle trivialization -/

open Classical in
def localInv (c : E4) (p : Spacetime) : E4 :=
  if h : ∃ x ∈ ball c 2, proj x = p then Classical.choose h else c

lemma localInv_spec {c : E4} {p : Spacetime} (h : p ∈ proj '' ball c 2) :
    localInv c p ∈ ball c 2 ∧ proj (localInv c p) = p := by
  have hex : ∃ x ∈ ball c 2, proj x = p := h
  dsimp only [localInv]; rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma localInv_proj {c x : E4} (hx : x ∈ ball c 2) : localInv c (proj x) = x :=
  injOn_proj_ball c (localInv_spec ⟨x, hx, rfl⟩).1 hx (localInv_spec ⟨x, hx, rfl⟩).2

def localChart (c : E4) : OpenPartialHomeomorph Spacetime E4 where
  toFun := localInv c
  invFun := proj
  source := proj '' ball c 2
  target := ball c 2
  map_source' _ hp := (localInv_spec hp).1
  map_target' x hx := ⟨x, hx, rfl⟩
  left_inv' _ hp := (localInv_spec hp).2
  right_inv' _ hx := localInv_proj hx
  open_source := isOpenMap_proj _ isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpenMap_proj _ isOpen_ball)]
    intro U hU
    have heq : proj '' ball c 2 ∩ localInv c ⁻¹' U = proj '' (ball c 2 ∩ U) := by
      ext p; constructor
      · rintro ⟨hp, hpU⟩
        exact ⟨localInv c p, ⟨(localInv_spec hp).1, hpU⟩, (localInv_spec hp).2⟩
      · rintro ⟨x, ⟨hxB, hxU⟩, rfl⟩
        exact ⟨⟨x, hxB, rfl⟩, by simpa only [mem_preimage, localInv_proj hxB] using hxU⟩
    rw [heq]
    exact isOpenMap_proj _ (isOpen_ball.inter hU)
  continuousOn_invFun := continuous_proj.continuousOn

def rep (p : Spacetime) : E4 := Quotient.out p

lemma proj_rep (p : Spacetime) : proj (rep p) = p := Quotient.out_eq p

instance instChartedSpacetime : ChartedSpace E4 Spacetime where
  atlas := range localChart
  chartAt p := localChart (rep p)
  mem_chart_source p := ⟨rep p, mem_ball_self (by norm_num), proj_rep p⟩
  chart_mem_atlas p := ⟨rep p, rfl⟩

lemma transition_locally_add (c₁ c₂ x : E4)
    (hx : x ∈ (localChart c₁).target ∩ (localChart c₁).symm ⁻¹' (localChart c₂).source) :
    ∃ (k m : ℤ) (δ : ℝ), 0 < δ ∧
      ∀ y ∈ ball x δ, y ∈ ball c₁ 2 ∧ y + latVec k m ∈ ball c₂ 2 ∧
        localChart c₂ (proj y) = y + latVec k m := by
  have hx1 : x ∈ ball c₁ 2 := hx.1
  have hx2 : proj x ∈ proj '' ball c₂ 2 := hx.2
  have hsp := localInv_spec hx2
  rcases proj_eq_iff.mp hsp.2.symm with ⟨k, m, hkm⟩
  rcases Metric.isOpen_iff.mp isOpen_ball x hx1 with ⟨δ₁, hδ₁, hb₁⟩
  rcases Metric.isOpen_iff.mp isOpen_ball (x + latVec k m) (hkm ▸ hsp.1) with ⟨δ₂, hδ₂, hb₂⟩
  refine ⟨k, m, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
  have hyd : dist y x < min δ₁ δ₂ := mem_ball.mp hy
  have hy1 : y ∈ ball c₁ 2 := hb₁ (mem_ball.mpr (lt_of_lt_of_le hyd (min_le_left _ _)))
  have hy2 : y + latVec k m ∈ ball c₂ 2 := by
    apply hb₂; rw [mem_ball]
    have : dist (y + latVec k m) (x + latVec k m) = dist y x := by simp [dist_eq_norm]
    rw [this]; exact lt_of_lt_of_le hyd (min_le_right _ _)
  refine ⟨hy1, hy2, ?_⟩
  change localInv c₂ (proj y) = y + latVec k m
  rw [← proj_add_latVec y k m]
  exact localInv_proj hy2

instance instIsManifoldSpacetime : IsManifold (𝓡 (3 + 1)) (⊤ : ℕ∞) Spacetime := by
  let _instG : HasGroupoid Spacetime (contDiffGroupoid (⊤ : ℕ∞) (𝓡 (3 + 1))) := by
    apply hasGroupoid_of_pregroupoid (contDiffPregroupoid (⊤ : ℕ∞) (𝓡 (3 + 1)))
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩ x hx
    rcases transition_locally_add c₁ c₂ x hx.1 with ⟨k, m, δ, hδ, hloc⟩
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E4 => y + latVec k m) x :=
      contDiffAt_id.add contDiffAt_const
    have hca' : ContDiffAt ℝ (⊤ : ℕ∞) ((localChart c₁).symm ≫ₕ localChart c₂) x :=
      hca.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x hδ) fun y hy => (hloc y hy).2.2)
    exact hca'.contDiffWithinAt
  exact @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ _instG

lemma chart_proj_eventually_add (x : E4) :
    ∃ (k m : ℤ) (δ : ℝ), 0 < δ ∧
      ∀ y ∈ ball x δ, y + latVec k m ∈ ball (rep (proj x)) 2 ∧
        chartAt E4 (proj x) (proj y) = y + latVec k m := by
  have hx : x ∈ (localChart x).target ∩
      (localChart x).symm ⁻¹' (localChart (rep (proj x))).source :=
    ⟨mem_ball_self (by norm_num), ⟨rep (proj x), mem_ball_self (by norm_num), proj_rep (proj x)⟩⟩
  rcases transition_locally_add x (rep (proj x)) x hx with ⟨k, m, δ, hδ, hloc⟩
  exact ⟨k, m, δ, hδ, fun y hy => ⟨(hloc y hy).2.1, (hloc y hy).2.2⟩⟩

lemma contMDiff_proj : ContMDiff (𝓡 (3 + 1)) (𝓡 (3 + 1)) (⊤ : ℕ∞) proj := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj.continuousAt, ?_⟩
  rcases chart_proj_eventually_add x with ⟨k, m, δ, hδ, hloc⟩
  have hca : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E4 => y + latVec k m) x :=
    contDiffAt_id.add contDiffAt_const
  refine (hca.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  exact (hloc y hy).2

lemma contMDiffOn_iff_comp_proj {V : Set Spacetime} (hV : IsOpen V) {f : Spacetime → ℝ} :
    ContMDiffOn (𝓡 (3 + 1)) 𝓘(ℝ) (⊤ : ℕ∞) f V ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ proj) (proj ⁻¹' V) := by
  have hVo : IsOpen (proj ⁻¹' V) := hV.preimage continuous_proj
  constructor
  · intro hf x hx
    have hma : ContMDiffAt (𝓡 (3 + 1)) 𝓘(ℝ) (⊤ : ℕ∞) (f ∘ proj) x :=
      (hf.contMDiffAt (hV.mem_nhds hx)).comp x contMDiff_proj.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hma).contDiffWithinAt
  · intro hf p hp
    refine (contMDiffAt_iff.mpr ⟨?_, ?_⟩).contMDiffWithinAt
    · rcases surjective_proj p with ⟨x, rfl⟩
      have hfc : ContinuousAt (f ∘ proj) x := (hf.contDiffAt (hVo.mem_nhds hp)).continuousAt
      have hch : ContinuousAt (chartAt E4 (proj x)) (proj x) :=
        (chartAt E4 (proj x)).continuousAt (mem_chart_source E4 (proj x))
      have heq : f =ᶠ[nhds (proj x)] (f ∘ proj) ∘ chartAt E4 (proj x) := by
        filter_upwards [(chartAt E4 (proj x)).open_source.mem_nhds (mem_chart_source E4 (proj x))]
          with q hq
        change f q = f (proj (localInv (rep (proj x)) q))
        rw [(localInv_spec hq).2]
      have hxin : chartAt E4 (proj x) (proj x) ∈ proj ⁻¹' V := by
        change localInv (rep (proj x)) (proj x) ∈ proj ⁻¹' V
        simp only [mem_preimage,
          (localInv_spec (mem_chart_source E4 (proj x))).2]
        exact hp
      exact ((hf.contDiffAt (hVo.mem_nhds hxin)).continuousAt.comp hch).congr heq.symm
    · have hxin : extChartAt (𝓡 (3 + 1)) p p ∈ proj ⁻¹' V := by
        change localInv (rep p) p ∈ proj ⁻¹' V
        rw [mem_preimage, (localInv_spec (mem_chart_source E4 p)).2]
        exact hp
      exact (hf.contDiffAt (hVo.mem_nhds hxin)).contDiffWithinAt

lemma contMDiffOn_vec_of_comp_proj {V : Set Spacetime} (hV : IsOpen V) {g : Spacetime → E4}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ proj) (proj ⁻¹' V)) :
    ContMDiffOn (𝓡 (3 + 1)) 𝓘(ℝ, E4) (⊤ : ℕ∞) g V := by
  have hVo : IsOpen (proj ⁻¹' V) := hV.preimage continuous_proj
  intro p hp
  have hxin : localInv (rep p) p ∈ proj ⁻¹' V := by
    rw [mem_preimage, (localInv_spec (mem_chart_source E4 p)).2]; exact hp
  have hga : ContDiffAt ℝ (⊤ : ℕ∞) (g ∘ proj) (localInv (rep p) p) :=
    hg.contDiffAt (hVo.mem_nhds hxin)
  refine (contMDiffAt_iff.mpr ⟨?_, hga.contDiffWithinAt⟩).contMDiffWithinAt
  have hch : ContinuousAt (chartAt E4 p) p :=
    (chartAt E4 p).continuousAt (mem_chart_source E4 p)
  have heq : g =ᶠ[nhds p] (g ∘ proj) ∘ chartAt E4 p := by
    filter_upwards [(chartAt E4 p).open_source.mem_nhds (mem_chart_source E4 p)] with q hq
    change g q = g (proj (localInv (rep p) q))
    rw [(localInv_spec hq).2]
  exact (hga.continuousAt.comp hch).congr heq.symm

lemma trivialization_snd_eq (p₀ q : Spacetime) (hq : q ∈ (chartAt E4 p₀).source) (v : E4) :
    (trivializationAt E4 (TangentSpace (𝓡 (3 + 1))) p₀ ⟨q, v⟩).2 = v := by
  let x : E4 := chartAt E4 q q
  have hsrc : q ∈ (localChart (rep q)).source := mem_chart_source E4 q
  have hx : x ∈ (localChart (rep q)).target ∩
      (localChart (rep q)).symm ⁻¹' (localChart (rep p₀)).source :=
    ⟨(chartAt E4 q).map_source hsrc, by
      change proj (localInv (rep q) q) ∈ (chartAt E4 p₀).source
      rw [(localInv_spec hsrc).2]; exact hq⟩
  rcases transition_locally_add (rep q) (rep p₀) x hx with ⟨k, m, δ, hδ, hloc⟩
  have hfda : HasFDerivAt (fun y : E4 => localChart (rep p₀) (proj y))
      (ContinuousLinearMap.id ℝ E4) x :=
    ((hasFDerivAt_id x).add_const (latVec k m)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x hδ) fun y hy => (hloc y hy).2.2)
  change (tangentBundleCore (𝓡 (3 + 1)) Spacetime).coordChange
    (achart E4 q) (achart E4 p₀) q v = v
  simp only [tangentBundleCore_coordChange, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change fderiv ℝ (fun y : E4 => localChart (rep p₀) (proj y)) x v = v
  rw [hfda.fderiv]; rfl

lemma isSmoothVectorFieldOn_iff {V : Set Spacetime} (hV : IsOpen V)
    (X : VectorField (3 + 1) Spacetime) :
    IsSmoothVectorFieldOn (3 + 1) Spacetime V X ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E4 => X (proj x)) (proj ⁻¹' V) := by
  have hVo : IsOpen (proj ⁻¹' V) := hV.preimage continuous_proj
  constructor
  · intro hX x hx
    have hma : ContMDiffAt (𝓡 (3 + 1)) (𝓡 (3 + 1)).tangent (⊤ : ℕ∞)
        (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 (3 + 1)) Spacetime)) (proj x) :=
      hX.contMDiffAt (hV.mem_nhds hx)
    have hsec : ContMDiffAt (𝓡 (3 + 1)) 𝓘(ℝ, E4) (⊤ : ℕ∞)
        (fun q => (trivializationAt E4 (TangentSpace (𝓡 (3 + 1))) (proj x) ⟨q, X q⟩).2) (proj x) :=
      (contMDiffAt_section (proj x)).mp hma
    have hsec' : ContMDiffAt (𝓡 (3 + 1)) 𝓘(ℝ, E4) (⊤ : ℕ∞) X (proj x) := by
      refine hsec.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt E4 (proj x)).open_source.mem_nhds
        (mem_chart_source E4 (proj x))] with q hq
      exact (trivialization_snd_eq (proj x) q hq (X q)).symm
    have hcomp : ContMDiffAt (𝓡 (3 + 1)) 𝓘(ℝ, E4) (⊤ : ℕ∞) (fun y : E4 => X (proj y)) x :=
      hsec'.comp x contMDiff_proj.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
  · intro hX p hp
    have hvec : ContMDiffAt (𝓡 (3 + 1)) 𝓘(ℝ, E4) (⊤ : ℕ∞) X p :=
      (contMDiffOn_vec_of_comp_proj hV hX).contMDiffAt (hV.mem_nhds hp)
    have hsec : ContMDiffAt (𝓡 (3 + 1)) 𝓘(ℝ, E4) (⊤ : ℕ∞)
        (fun q => (trivializationAt E4 (TangentSpace (𝓡 (3 + 1))) p ⟨q, X q⟩).2) p := by
      refine hvec.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt E4 p).open_source.mem_nhds (mem_chart_source E4 p)] with q hq
      exact trivialization_snd_eq p q hq (X q)
    exact ((contMDiffAt_section p).mpr hsec).contMDiffWithinAt

lemma mfderiv_proj_eq_id (x : E4) :
    mfderiv (𝓡 (3 + 1)) (𝓡 (3 + 1)) proj x = ContinuousLinearMap.id ℝ E4 := by
  have hmd : MDifferentiableAt (𝓡 (3 + 1)) (𝓡 (3 + 1)) proj x :=
    (contMDiff_proj.contMDiffAt).mdifferentiableAt (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))
  rw [hmd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rcases chart_proj_eventually_add x with ⟨k, m, δ, hδ, hloc⟩
  have hfda : HasFDerivAt (fun y : E4 => y + latVec k m) (ContinuousLinearMap.id ℝ E4) x :=
    (hasFDerivAt_id x).add_const (latVec k m)
  refine (hfda.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  exact (hloc y hy).2

lemma mfderiv_eq_fderiv_comp_proj {f : Spacetime → ℝ} {x : E4}
    (hf : MDifferentiableAt (𝓡 (3 + 1)) 𝓘(ℝ) f (proj x)) (v : E4) :
    mfderiv (𝓡 (3 + 1)) 𝓘(ℝ) f (proj x) v = fderiv ℝ (f ∘ proj) x v := by
  have hmp : MDifferentiableAt (𝓡 (3 + 1)) (𝓡 (3 + 1)) proj x :=
    (contMDiff_proj.contMDiffAt).mdifferentiableAt (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))
  have hcomp : mfderiv (𝓡 (3 + 1)) 𝓘(ℝ) (f ∘ proj) x =
      (mfderiv (𝓡 (3 + 1)) 𝓘(ℝ) f (proj x)).comp (mfderiv (𝓡 (3 + 1)) (𝓡 (3 + 1)) proj x) :=
    mfderiv_comp x hf hmp
  have hcompv : mfderiv (𝓡 (3 + 1)) 𝓘(ℝ) (f ∘ proj) x v =
      mfderiv (𝓡 (3 + 1)) 𝓘(ℝ) f (proj x) v := by
    rw [hcomp, mfderiv_proj_eq_id x]; rfl
  rw [← hcompv]
  have hm : MDifferentiableAt (𝓡 (3 + 1)) 𝓘(ℝ) (f ∘ proj) x := hf.comp x hmp
  rw [hm.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

lemma curve_chart_hasDerivAt {γ : ℝ → Spacetime} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 (3 + 1)) γ t) :
    HasDerivAt (chartAt E4 (γ t) ∘ γ) (mfderiv 𝓘(ℝ) (𝓡 (3 + 1)) γ t (1 : ℝ)) t := by
  have h1 := hγ.mfderiv
  have h2 : DifferentiableAt ℝ (chartAt E4 (γ t) ∘ γ) t := by
    have hdw := hγ.differentiableWithinAt_writtenInExtChartAt
    rw [show range (𝓘(ℝ, ℝ) : ℝ → ℝ) = univ from range_id, differentiableWithinAt_univ] at hdw
    exact hdw
  have hfd : fderiv ℝ (chartAt E4 (γ t) ∘ γ) t (1 : ℝ) =
      mfderiv 𝓘(ℝ) (𝓡 (3 + 1)) γ t (1 : ℝ) := by
    rw [h1]; simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]; rfl
  rw [← hfd]
  exact h2.hasFDerivAt.hasDerivAt

/-! ### 4. Brinkmann Lorentzian metric, time orientation, and global hyperbolicity -/

def potH (a : ℝ) : ℝ := 2 * (1 + Real.cos a)

lemma potH_nonneg (a : ℝ) : 0 ≤ potH a := by
  have := Real.neg_one_le_cos a; unfold potH; linarith

lemma potH_le_four (a : ℝ) : potH a ≤ 4 := by
  have := Real.cos_le_one a; unfold potH; linarith

lemma potH_periodic (a : ℝ) (k : ℤ) : potH (a + (k : ℝ) * (2 * Real.pi)) = potH a := by
  simp [potH, Real.cos_add_int_mul_two_pi]

lemma contDiff_potH : ContDiff ℝ (⊤ : ℕ∞) potH :=
  contDiff_const.mul (contDiff_const.add Real.contDiff_cos)

lemma hasDerivAt_potH (a : ℝ) : HasDerivAt potH (-2 * Real.sin a) a := by
  have h : HasDerivAt potH (2 * -Real.sin a) a :=
    ((Real.hasDerivAt_cos a).const_add 1).const_mul 2
  rwa [show (2 : ℝ) * -Real.sin a = -2 * Real.sin a by ring] at h

def gForm (a : ℝ) : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w =>
        -(v.ofLp 0 * w.ofLp 1) - v.ofLp 1 * w.ofLp 0 +
        potH a * (v.ofLp 0 * w.ofLp 0) + v.ofLp 2 * w.ofLp 2 + v.ofLp 3 * w.ofLp 3
      map_add' := fun w₁ w₂ => by simp; ring
      map_smul' := fun r w => by simp; ring }
  map_add' v₁ v₂ := by ext w; simp; ring
  map_smul' r v := by ext w; simp; ring

lemma gForm_apply (a : ℝ) (v w : E4) :
    gForm a v w = -(v.ofLp 0 * w.ofLp 1) - v.ofLp 1 * w.ofLp 0 +
      potH a * (v.ofLp 0 * w.ofLp 0) + v.ofLp 2 * w.ofLp 2 + v.ofLp 3 * w.ofLp 3 := rfl

def gLor : TensorField02 (3 + 1) Spacetime :=
  fun p => gForm ((rep p).ofLp 2)

lemma gLor_proj (x : E4) : gLor (proj x) = gForm (x.ofLp 2) := by
  dsimp only [gLor]
  rcases proj_eq_iff.mp (proj_rep (proj x)).symm with ⟨k, m, hkm⟩
  have h2 : (rep (proj x)).ofLp 2 = x.ofLp 2 + (k : ℝ) * (2 * Real.pi) := by
    rw [hkm]; simp [latVec, vec4]
  ext v w
  simp [gForm_apply, h2, potH_periodic]

lemma gForm_signature (a : ℝ) :
    ∃ e : E4 ≃ₗ[ℝ] (Fin 4 → ℝ),
      ∀ v : E4, gForm a v v = -(e v 0) ^ 2 + ∑ i : Fin 3, (e v i.succ) ^ 2 := by
  let e : E4 ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v =>
        ![v.ofLp 0 + (v.ofLp 1 / 2 - potH a * v.ofLp 0 / 4),
          v.ofLp 0 - (v.ofLp 1 / 2 - potH a * v.ofLp 0 / 4),
          v.ofLp 2,
          v.ofLp 3]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun y =>
        vec4 ((y 0 + y 1) / 2) ((y 0 - y 1) + potH a * (y 0 + y 1) / 4) (y 2) (y 3)
      left_inv := fun v => by apply e4_ext <;> (simp [vec4]; try ring)
      right_inv := fun y => by ext i; fin_cases i <;> simp [vec4] <;> ring }
  refine ⟨e, fun v => ?_⟩
  simp [e, gForm_apply, Fin.sum_univ_three]
  ring

lemma isLorentzian_gLor : IsLorentzianMetric 3 Spacetime gLor := by
  refine ⟨?_, ?_, ?_⟩
  · intro V hV X Y hX hY
    rw [contMDiffOn_iff_comp_proj hV]
    have hXc := (isSmoothVectorFieldOn_iff hV X).mp hX
    have hYc := (isSmoothVectorFieldOn_iff hV Y).mp hY
    have hXi : ∀ i : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E4 => (X (proj x)).ofLp i) (proj ⁻¹' V) :=
      fun i => (coordCLM i).contDiff.comp_contDiffOn hXc
    have hYi : ∀ i : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E4 => (Y (proj x)).ofLp i) (proj ⁻¹' V) :=
      fun i => (coordCLM i).contDiff.comp_contDiffOn hYc
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E4 => potH (x.ofLp 2)) (proj ⁻¹' V) :=
      (contDiff_potH.comp (coordCLM 2).contDiff).contDiffOn
    have heq : ((fun p => gLor p (X p) (Y p)) ∘ proj) = fun x : E4 =>
        -((X (proj x)).ofLp 0 * (Y (proj x)).ofLp 1) -
        (X (proj x)).ofLp 1 * (Y (proj x)).ofLp 0 +
        potH (x.ofLp 2) * ((X (proj x)).ofLp 0 * (Y (proj x)).ofLp 0) +
        (X (proj x)).ofLp 2 * (Y (proj x)).ofLp 2 +
        (X (proj x)).ofLp 3 * (Y (proj x)).ofLp 3 := by
      ext x; simp only [Function.comp_apply, gLor_proj]; rfl
    rw [heq]
    exact (((((hXi 0).mul (hYi 1)).neg.sub ((hXi 1).mul (hYi 0))).add
      (hH.mul ((hXi 0).mul (hYi 0)))).add ((hXi 2).mul (hYi 2))).add ((hXi 3).mul (hYi 3))
  · intro p v w
    let v' : E4 := v; let w' : E4 := w
    change gForm ((rep p).ofLp 2) v' w' = gForm ((rep p).ofLp 2) w' v'
    rw [gForm_apply, gForm_apply]; ring
  · intro p
    exact gForm_signature ((rep p).ofLp 2)

def τLor : VectorField (3 + 1) Spacetime :=
  fun _ => vec4 1 5 0 0

lemma isTimeOrientation_τLor : IsTimeOrientation (3 + 1) Spacetime gLor τLor := by
  refine ⟨?_, ?_⟩
  · rw [isSmoothVectorFieldOn_iff isOpen_univ]
    exact contDiffOn_const
  · intro p
    have hle := potH_le_four ((rep p).ofLp 2)
    change gForm ((rep p).ofLp 2) (vec4 1 5 0 0) (vec4 1 5 0 0) < 0
    rw [gForm_apply, vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3]
    linarith

def tempRaw (x : E4) : ℝ := 5 * x.ofLp 0 + x.ofLp 1

def tempT : Spacetime → ℝ :=
  Quotient.lift tempRaw fun x y ⟨k, m, h⟩ => by rw [h]; simp [tempRaw, latVec, vec4]

lemma continuous_tempT : Continuous tempT :=
  ((continuous_const.mul (coordCLM 0).continuous).add (coordCLM 1).continuous).quotient_lift _

lemma futureCausal_estimates {x v : E4}
    (hv : IsFutureCausalVector (3 + 1) Spacetime gLor τLor (proj x) v) :
    0 < 5 * v.ofLp 0 + v.ofLp 1 ∧
      |v.ofLp 0| ≤ 2 * (5 * v.ofLp 0 + v.ofLp 1) ∧
      |v.ofLp 1| ≤ 2 * (5 * v.ofLp 0 + v.ofLp 1) ∧
      |v.ofLp 2| ≤ 2 * (5 * v.ofLp 0 + v.ofLp 1) ∧
      |v.ofLp 3| ≤ 2 * (5 * v.ofLp 0 + v.ofLp 1) := by
  rcases hv with ⟨_, hnull, hfut⟩
  rw [gLor_proj] at hnull hfut
  change gForm (x.ofLp 2) v v ≤ 0 at hnull
  change gForm (x.ofLp 2) v (vec4 1 5 0 0) < 0 at hfut
  rw [gForm_apply] at hnull
  rw [gForm_apply, vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3] at hfut
  have hH0 : 0 ≤ potH (x.ofLp 2) := potH_nonneg (x.ofLp 2)
  have hH4 : potH (x.ofLp 2) ≤ 4 := potH_le_four (x.ofLp 2)
  have hprod : 0 ≤ v.ofLp 0 * v.ofLp 1 := by
    nlinarith [mul_nonneg hH0 (sq_nonneg (v.ofLp 0)), sq_nonneg (v.ofLp 2), sq_nonneg (v.ofLp 3)]
  have hlin : 0 < (5 - potH (x.ofLp 2)) * v.ofLp 0 + v.ofLp 1 := by linarith
  have hv0 : 0 ≤ v.ofLp 0 := by
    by_contra hnot; have hlt := lt_of_not_ge hnot
    have hv1 : v.ofLp 1 ≤ 0 := by nlinarith
    nlinarith
  have hv1 : 0 ≤ v.ofLp 1 := by
    by_contra hnot; have hlt := lt_of_not_ge hnot
    have hv0' : v.ofLp 0 ≤ 0 := by nlinarith
    nlinarith
  set δ : ℝ := 5 * v.ofLp 0 + v.ofLp 1
  have hδ : 0 < δ := by nlinarith
  have h23 : (v.ofLp 2) ^ 2 + (v.ofLp 3) ^ 2 ≤ 2 * v.ofLp 0 * v.ofLp 1 := by
    nlinarith [mul_nonneg hH0 (sq_nonneg (v.ofLp 0))]
  have h23' : (v.ofLp 2) ^ 2 + (v.ofLp 3) ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith
  refine ⟨hδ, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg hv0]; linarith
  · rw [abs_of_nonneg hv1]; linarith
  · nlinarith [sq_abs (v.ofLp 2), sq_nonneg (v.ofLp 3), abs_nonneg (v.ofLp 2)]
  · nlinarith [sq_abs (v.ofLp 3), sq_nonneg (v.ofLp 2), abs_nonneg (v.ofLp 3)]

lemma strictMonoOn_of_finset_exc (F : Finset ℝ) :
    ∀ {a b : ℝ} {f : ℝ → ℝ}, a < b → ContinuousOn f (Icc a b) →
      (∀ t ∈ Ioo a b \ (F : Set ℝ), ∃ d > 0, HasDerivAt f d t) →
      f a < f b := by
  induction F using Finset.cons_induction with
  | empty =>
    intro a b f hab hfc hfd
    have hsm : StrictMonoOn f (Icc a b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a b) hfc ?_
      intro t ht
      rw [interior_Icc] at ht
      rcases hfd t ⟨ht, by simp⟩ with ⟨d, hd, hdt⟩
      rwa [hdt.deriv]
    exact hsm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  | cons c G hc ih =>
    intro a b f hab hfc hfd
    by_cases hcab : c ∈ Ioo a b
    · have h1 : f a < f c := ih hcab.1 (hfc.mono (Icc_subset_Icc_right hcab.2.le))
        fun t ⟨ht, htG⟩ => hfd t ⟨⟨ht.1, ht.2.trans hcab.2⟩,
          by simp [htG, ne_of_lt ht.2]⟩
      have h2 : f c < f b := ih hcab.2 (hfc.mono (Icc_subset_Icc_left hcab.1.le))
        fun t ⟨ht, htG⟩ => hfd t ⟨⟨hcab.1.trans ht.1, ht.2⟩,
          by simp [htG, ne_of_gt ht.1]⟩
      exact h1.trans h2
    · refine ih hab hfc fun t ⟨ht, htG⟩ => hfd t ⟨ht, ?_⟩
      simp only [Finset.coe_cons, mem_insert_iff, Finset.mem_coe, not_or]
      exact ⟨fun htc => hcab (htc ▸ ht), htG⟩

lemma real_abs_sub_le_of_deriv_le {a b C : ℝ} {g f : ℝ → ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hfc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ wg d : ℝ,
      HasDerivAt g wg t ∧ HasDerivAt f d t ∧ |wg| ≤ C * d) :
    |g b - g a| ≤ C * (f b - f a) := by
  have h1 : C * f a - g a ≤ C * f b - g b := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((continuousOn_const.mul hfc).sub hgc)
      (fun t ht => by
        rw [interior_Icc] at ht
        rcases hd t ht with ⟨wg, d, hgw, hfd, _⟩
        exact ((hfd.const_mul C).sub hgw).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rcases hd t ht with ⟨wg, d, hgw, hfd, hle⟩
        have hd' : HasDerivAt (fun y => C * f y - g y) (C * d - wg) t :=
          (hfd.const_mul C).sub hgw
        change 0 ≤ deriv (fun y => C * f y - g y) t; rw [hd'.deriv]
        linarith [(abs_le.mp hle).2])
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have h2 : C * f a + g a ≤ C * f b + g b := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((continuousOn_const.mul hfc).add hgc)
      (fun t ht => by
        rw [interior_Icc] at ht
        rcases hd t ht with ⟨wg, d, hgw, hfd, _⟩
        exact ((hfd.const_mul C).add hgw).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rcases hd t ht with ⟨wg, d, hgw, hfd, hle⟩
        have hd' : HasDerivAt (fun y => C * f y + g y) (C * d + wg) t :=
          (hfd.const_mul C).add hgw
        change 0 ≤ deriv (fun y => C * f y + g y) t; rw [hd'.deriv]
        linarith [(abs_le.mp hle).1])
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

def embProj (j : Fin 6) : EmbSpace →L[ℝ] ℝ :=
  match j with
  | 0 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) _)
  | 1 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) _)
  | 2 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) _))
  | 3 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) _))
  | 4 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) _))
  | 5 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) _))

lemma abs_embProj_le_norm (j : Fin 6) (w : EmbSpace) : |embProj j w| ≤ ‖w‖ := by
  fin_cases j <;> simp only [embProj, Prod.norm_def, Real.norm_eq_abs]
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

lemma norm_le_of_embProj (w : EmbSpace) (B : ℝ) (h : ∀ j : Fin 6, |embProj j w| ≤ B) :
    ‖w‖ ≤ B := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (max_le (h 0) (h 1)) (max_le (max_le (h 2) (h 3)) (max_le (h 4) (h 5)))

lemma norm_sub_le_of_finset_exc (F : Finset ℝ) :
    ∀ {a b C : ℝ} {g : ℝ → EmbSpace} {f : ℝ → ℝ}, a ≤ b →
      ContinuousOn g (Icc a b) → ContinuousOn f (Icc a b) →
      (∀ t ∈ Ioo a b \ (F : Set ℝ), ∃ (w : EmbSpace) (d : ℝ),
        HasDerivAt g w t ∧ HasDerivAt f d t ∧ ‖w‖ ≤ C * d) →
      ‖g b - g a‖ ≤ C * (f b - f a) := by
  induction F using Finset.cons_induction with
  | empty =>
    intro a b C g f hab hgc hfc hderiv
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · refine norm_le_of_embProj (g b - g a) (C * (f b - f a)) fun j => ?_
      rw [map_sub]
      refine real_abs_sub_le_of_deriv_le hlt ((embProj j).continuous.comp_continuousOn hgc) hfc
        fun t ht => ?_
      rcases hderiv t ⟨ht, by simp⟩ with ⟨w, d, hgw, hfd, hle⟩
      exact ⟨embProj j w, d, (embProj j).hasFDerivAt.comp_hasDerivAt t hgw, hfd,
        (abs_embProj_le_norm j w).trans hle⟩
  | cons c G hc ih =>
    intro a b C g f hab hgc hfc hderiv
    by_cases hcab : c ∈ Ioo a b
    · have h1 := ih hcab.1.le (hgc.mono (Icc_subset_Icc_right hcab.2.le))
        (hfc.mono (Icc_subset_Icc_right hcab.2.le))
        fun t ⟨ht, htG⟩ => hderiv t ⟨⟨ht.1, ht.2.trans hcab.2⟩, by simp [htG, ne_of_lt ht.2]⟩
      have h2 := ih hcab.2.le (hgc.mono (Icc_subset_Icc_left hcab.1.le))
        (hfc.mono (Icc_subset_Icc_left hcab.1.le))
        fun t ⟨ht, htG⟩ => hderiv t ⟨⟨hcab.1.trans ht.1, ht.2⟩, by simp [htG, ne_of_gt ht.1]⟩
      calc ‖g b - g a‖ = ‖(g b - g c) + (g c - g a)‖ := by abel_nf
        _ ≤ ‖g b - g c‖ + ‖g c - g a‖ := norm_add_le _ _
        _ ≤ C * (f b - f c) + C * (f c - f a) := add_le_add h2 h1
        _ = C * (f b - f a) := by ring
    · refine ih hab hgc hfc fun t ⟨ht, htG⟩ => hderiv t ⟨ht, ?_⟩
      simp only [Finset.coe_cons, mem_insert_iff, Finset.mem_coe, not_or]
      exact ⟨fun htc => hcab (htc ▸ ht), htG⟩

lemma curve_step_derivs {γ : ℝ → Spacetime} {t : ℝ}
    (hmd : MDifferentiableAt 𝓘(ℝ) (𝓡 (3 + 1)) γ t)
    (hfc : IsFutureCausalVector (3 + 1) Spacetime gLor τLor (γ t) (mfderiv 𝓘(ℝ) (𝓡 (3 + 1)) γ t (1 : ℝ))) :
    ∃ (w : EmbSpace) (d : ℝ),
      0 < d ∧ HasDerivAt (embed ∘ γ) w t ∧ HasDerivAt (tempT ∘ γ) d t ∧ ‖w‖ ≤ 2 * d := by
  set v : E4 := mfderiv 𝓘(ℝ) (𝓡 (3 + 1)) γ t (1 : ℝ)
  let η : ℝ → E4 := chartAt E4 (γ t) ∘ γ
  have hη : HasDerivAt η v t := curve_chart_hasDerivAt hmd
  have hproj_eq : proj ∘ η =ᶠ[nhds t] γ := by
    have hcont : ContinuousAt γ t := hmd.continuousAt
    filter_upwards [hcont.eventually ((chartAt E4 (γ t)).open_source.mem_nhds
      (mem_chart_source E4 (γ t)))] with s hs
    exact (localInv_spec hs).2
  have hpt : proj (η t) = γ t := (localInv_spec (mem_chart_source E4 (γ t))).2
  rcases futureCausal_estimates (x := η t) (v := v) (by rwa [hpt]) with
    ⟨hd, hv0, hv1, hv2, hv3⟩
  have hηi : ∀ i : Fin 4, HasDerivAt (fun s => (η s).ofLp i) (v.ofLp i) t :=
    fun i => (coordCLM i).hasFDerivAt.comp_hasDerivAt t hη
  have hT_raw : HasDerivAt (tempRaw ∘ η) (5 * v.ofLp 0 + v.ofLp 1) t :=
    ((hηi 0).const_mul 5).add (hηi 1)
  have hT : HasDerivAt (tempT ∘ γ) (5 * v.ofLp 0 + v.ofLp 1) t :=
    hT_raw.congr_of_eventuallyEq (hproj_eq.mono fun s hs => by
      have hs' : proj (η s) = γ s := hs
      change tempT (γ s) = tempT (proj (η s)); rw [hs'])
  have hc2 : HasDerivAt (fun s => Real.cos ((η s).ofLp 2))
      (-Real.sin ((η t).ofLp 2) * v.ofLp 2) t :=
    HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos ((η t).ofLp 2)) (hηi 2)
  have hs2 : HasDerivAt (fun s => Real.sin ((η s).ofLp 2))
      (Real.cos ((η t).ofLp 2) * v.ofLp 2) t :=
    HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin ((η t).ofLp 2)) (hηi 2)
  have hc3 : HasDerivAt (fun s => Real.cos ((η s).ofLp 3))
      (-Real.sin ((η t).ofLp 3) * v.ofLp 3) t :=
    HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos ((η t).ofLp 3)) (hηi 3)
  have hs3 : HasDerivAt (fun s => Real.sin ((η s).ofLp 3))
      (Real.cos ((η t).ofLp 3) * v.ofLp 3) t :=
    HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin ((η t).ofLp 3)) (hηi 3)
  let w : EmbSpace :=
    ((v.ofLp 0, v.ofLp 1),
     ((-Real.sin ((η t).ofLp 2) * v.ofLp 2, Real.cos ((η t).ofLp 2) * v.ofLp 2),
      (-Real.sin ((η t).ofLp 3) * v.ofLp 3, Real.cos ((η t).ofLp 3) * v.ofLp 3)))
  have hE_raw : HasDerivAt (embedRaw ∘ η) w t :=
    ((hηi 0).prodMk (hηi 1)).prodMk ((hc2.prodMk hs2).prodMk (hc3.prodMk hs3))
  have hE : HasDerivAt (embed ∘ γ) w t :=
    hE_raw.congr_of_eventuallyEq (hproj_eq.mono fun s hs => by
      have hs' : proj (η s) = γ s := hs
      change embed (γ s) = embed (proj (η s)); rw [hs'])
  refine ⟨w, 5 * v.ofLp 0 + v.ofLp 1, hd, hE, hT, ?_⟩
  have hle : ∀ r a : ℝ, |r| ≤ 1 → |r * a| ≤ |a| := fun r a hr => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg a) hr
  have hsc1 : |-Real.sin ((η t).ofLp 2) * v.ofLp 2| ≤ 2 * (5 * v.ofLp 0 + v.ofLp 1) :=
    (hle _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one _)).trans hv2
  have hsc2 : |Real.cos ((η t).ofLp 2) * v.ofLp 2| ≤ 2 * (5 * v.ofLp 0 + v.ofLp 1) :=
    (hle _ _ (Real.abs_cos_le_one _)).trans hv2
  have hsc3 : |-Real.sin ((η t).ofLp 3) * v.ofLp 3| ≤ 2 * (5 * v.ofLp 0 + v.ofLp 1) :=
    (hle _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one _)).trans hv3
  have hsc4 : |Real.cos ((η t).ofLp 3) * v.ofLp 3| ≤ 2 * (5 * v.ofLp 0 + v.ofLp 1) :=
    (hle _ _ (Real.abs_cos_le_one _)).trans hv3
  simp only [w, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (max_le hv0 hv1) (max_le (max_le hsc1 hsc2) (max_le hsc3 hsc4))

lemma isGloballyHyperbolic_gLor : IsGloballyHyperbolic (3 + 1) Spacetime gLor τLor := by
  refine ⟨{p : Spacetime | tempT p = 0}, isClosed_eq continuous_tempT continuous_const, ?_⟩
  intro γ ⟨hγc, hγd⟩ ⟨hnoTop, hnoBot⟩
  have hmd_on : ∀ a b : ℝ, a < b → ∃ F : Finset ℝ,
      ∀ t ∈ Ioo a b \ (F : Set ℝ),
        ∃ (w : EmbSpace) (d : ℝ),
          0 < d ∧ HasDerivAt (embed ∘ γ) w t ∧ HasDerivAt (tempT ∘ γ) d t ∧ ‖w‖ ≤ 2 * d := by
    intro a b hab
    rcases hγd a b hab with ⟨F, hcm, hfc⟩
    refine ⟨F, fun t ht => ?_⟩
    have ho : IsOpen (Ioo a b \ (F : Set ℝ)) := isOpen_Ioo.sdiff F.finite_toSet.isClosed
    have hma : MDifferentiableAt 𝓘(ℝ) (𝓡 (3 + 1)) γ t :=
      (hcm.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt one_ne_zero
    exact curve_step_derivs hma (hfc t ht)
  have hmono : StrictMono (tempT ∘ γ) := by
    intro a b hab
    rcases hmd_on a b hab with ⟨F, hF⟩
    exact strictMonoOn_of_finset_exc F hab (continuous_tempT.comp hγc).continuousOn
      fun t ht => by rcases hF t ht with ⟨_, d, hd, _, hT, _⟩; exact ⟨d, hd, hT⟩
  have hlip : ∀ a b : ℝ, a ≤ b →
      ‖embed (γ b) - embed (γ a)‖ ≤ 2 * (tempT (γ b) - tempT (γ a)) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rcases hmd_on a b hlt with ⟨F, hF⟩
      exact norm_sub_le_of_finset_exc F hab
        (continuous_embed.comp hγc).continuousOn (continuous_tempT.comp hγc).continuousOn
        fun t ht => by rcases hF t ht with ⟨w, d, _, hE, hT, hle⟩; exact ⟨w, d, hE, hT, hle⟩
  have hdist_le : ∀ s t : ℝ,
      dist (embed (γ s)) (embed (γ t)) ≤ 2 * |tempT (γ s) - tempT (γ t)| := by
    intro s t
    rw [dist_eq_norm]
    rcases le_total t s with hts | hst
    · have hle : tempT (γ t) ≤ tempT (γ s) := hmono.monotone hts
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hlip t s hts
    · have hle : tempT (γ s) ≤ tempT (γ t) := hmono.monotone hst
      rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hlip s t hst
  have hunb_top : ∃ b : ℝ, 0 < tempT (γ b) := by
    by_contra hnot
    have hbdd : ∀ b : ℝ, tempT (γ b) ≤ 0 := fun b => not_lt.mp fun hb => hnot ⟨b, hb⟩
    have hbddA : BddAbove (range (tempT ∘ γ)) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hbdd t⟩
    have htT : Tendsto (tempT ∘ γ) atTop (nhds (⨆ t, tempT (γ t))) :=
      tendsto_atTop_ciSup hmono.monotone hbddA
    have hcau : Cauchy (Filter.map (embed ∘ γ) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      rcases Metric.tendsto_atTop.mp htT (ε / 6) (by linarith) with ⟨N, hN⟩
      refine ⟨embed ∘ γ '' Ici N, Filter.image_mem_map (Filter.mem_atTop N), ?_⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      have hs1 : |tempT (γ s) - ⨆ r, tempT (γ r)| < ε / 6 := by
        simpa [Real.dist_eq, Function.comp_apply] using hN s hs
      have ht1 : |tempT (γ t) - ⨆ r, tempT (γ r)| < ε / 6 := by
        simpa [Real.dist_eq, Function.comp_apply] using hN t ht
      have hsub : |tempT (γ s) - tempT (γ t)| < ε / 3 := by
        rw [abs_lt] at hs1 ht1 ⊢; constructor <;> linarith
      change dist (embed (γ s)) (embed (γ t)) < ε; linarith [hdist_le s t]
    rcases CompleteSpace.complete hcau with ⟨z, hz⟩
    rcases tendsto_of_tendsto_embed hz with ⟨p, hp⟩
    exact hnoTop p hp
  have hunb_bot : ∃ a : ℝ, tempT (γ a) < 0 := by
    by_contra hnot
    have hbdd : ∀ a : ℝ, 0 ≤ tempT (γ a) := fun a => not_lt.mp fun ha => hnot ⟨a, ha⟩
    have hbddB : BddBelow (range (tempT ∘ γ)) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hbdd t⟩
    have htT : Tendsto (tempT ∘ γ) atBot (nhds (⨅ t, tempT (γ t))) :=
      tendsto_atBot_ciInf hmono.monotone hbddB
    have hcau : Cauchy (Filter.map (embed ∘ γ) atBot) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      have htneg : Tendsto (fun r : ℝ => tempT (γ (-r))) atTop (nhds (⨅ r, tempT (γ r))) :=
        htT.comp tendsto_neg_atTop_atBot
      rcases Metric.tendsto_atTop.mp htneg (ε / 6) (by linarith) with ⟨N, hN⟩
      refine ⟨embed ∘ γ '' Iic (-N), Filter.image_mem_map (Filter.mem_atBot (-N)), ?_⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      have hs1 : |tempT (γ s) - ⨅ r, tempT (γ r)| < ε / 6 := by
        simpa [Real.dist_eq] using hN (-s) (by linarith [show s ≤ -N from hs])
      have ht1 : |tempT (γ t) - ⨅ r, tempT (γ r)| < ε / 6 := by
        simpa [Real.dist_eq] using hN (-t) (by linarith [show t ≤ -N from ht])
      have hsub : |tempT (γ s) - tempT (γ t)| < ε / 3 := by
        rw [abs_lt] at hs1 ht1 ⊢; constructor <;> linarith
      change dist (embed (γ s)) (embed (γ t)) < ε; linarith [hdist_le s t]
    rcases CompleteSpace.complete hcau with ⟨z, hz⟩
    rcases tendsto_of_tendsto_embed hz with ⟨p, hp⟩
    exact hnoBot p hp
  rcases hunb_bot with ⟨a, ha⟩
  rcases hunb_top with ⟨b, hb⟩
  have hab : a ≤ b := le_of_lt (hmono.lt_iff_lt.mp (ha.trans hb))
  have hmem0 : (0 : ℝ) ∈ Icc (tempT (γ a)) (tempT (γ b)) := ⟨ha.le, hb.le⟩
  rcases intermediate_value_Icc (f := tempT ∘ γ) hab (continuous_tempT.comp hγc).continuousOn hmem0 with
    ⟨t₀, _, ht₀⟩
  exact ⟨t₀, ht₀, fun t ht => hmono.injective (ht.trans ht₀.symm)⟩

/-! ### 5. The global optical function `uOpt(u, s, x, y) = -u` -/

def uOpt : Spacetime → ℝ :=
  Quotient.lift (fun x : E4 => -x.ofLp 0) fun x y ⟨k, m, h⟩ => by
    rw [h]; simp [latVec, vec4]

lemma uOpt_comp_proj : uOpt ∘ proj = fun x : E4 => -(coordCLM 0 x) := rfl

lemma isGradientAt_uOpt (x : E4) :
    IsGradientAt (3 + 1) Spacetime gLor uOpt (proj x) (vec4 0 1 0 0) := by
  intro v
  have hsmooth : ContMDiffOn (𝓡 (3 + 1)) 𝓘(ℝ) (⊤ : ℕ∞) uOpt Set.univ := by
    rw [contMDiffOn_iff_comp_proj isOpen_univ, uOpt_comp_proj]
    exact (coordCLM 0).contDiff.neg.contDiffOn
  have hmd : MDifferentiableAt (𝓡 (3 + 1)) 𝓘(ℝ) uOpt (proj x) :=
    (hsmooth.contMDiffAt Filter.univ_mem).mdifferentiableAt (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))
  rw [mfderiv_eq_fderiv_comp_proj hmd v, gLor_proj, uOpt_comp_proj]
  have hfd : HasFDerivAt (fun y : E4 => -(coordCLM 0 y)) (-(coordCLM 0)) x :=
    (coordCLM 0).hasFDerivAt.neg
  rw [hfd.fderiv]
  let v' : E4 := v
  change gForm (x.ofLp 2) (vec4 0 1 0 0) v' = -(coordCLM 0 v')
  rw [gForm_apply, coordCLM_apply]
  simp [vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3]

lemma isOptical_uOpt : IsOpticalFunction (3 + 1) Spacetime gLor Set.univ uOpt := by
  refine ⟨?_, ?_⟩
  · rw [contMDiffOn_iff_comp_proj isOpen_univ, uOpt_comp_proj]
    exact (coordCLM 0).contDiff.neg.contDiffOn
  · intro p _
    rcases surjective_proj p with ⟨x, rfl⟩
    refine ⟨vec4 0 1 0 0, isGradientAt_uOpt x, ?_, ?_⟩
    · intro h0
      have : (vec4 0 1 0 0).ofLp 1 = (0 : E4).ofLp 1 := congrArg (fun z : E4 => z.ofLp 1) h0
      norm_num [vec4] at this
    · rw [gLor_proj]; change gForm (x.ofLp 2) (vec4 0 1 0 0) (vec4 0 1 0 0) = 0
      rw [gForm_apply]; norm_num [vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3]

/-! ### 6. Partial derivatives and Sturm-Riccati transport identities -/

def pderiv (i : Fin 4) (f : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ f x (basis4 i)

lemma contDiff_pderiv (i : Fin 4) {f : E4 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (pderiv i f) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
    hf.fderiv_right (le_of_eq (by exact_mod_cast (top_add (1 : ℕ∞))))
  exact (ContinuousLinearMap.apply ℝ ℝ (basis4 i)).contDiff.comp h1

lemma pderiv_comm (i j : Fin 4) {f : E4 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E4) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hff : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (le_of_eq (by exact_mod_cast (top_add (1 : ℕ∞))))
  have hdd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hff.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
  have heval : ∀ a b : Fin 4,
      pderiv a (pderiv b f) x = (fderiv ℝ (fderiv ℝ f) x (basis4 a)) (basis4 b) := by
    intro a b
    let ev : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis4 b)
    have hcomp : HasFDerivAt (pderiv b f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hdd.hasFDerivAt
    change fderiv ℝ (pderiv b f) x (basis4 a) = _
    rw [hcomp.fderiv]; rfl
  rw [heval i j, heval j i]
  exact second_derivative_symmetric_of_eventually
    (f' := fderiv ℝ f) (f'' := fderiv ℝ (fderiv ℝ f) x)
    (Filter.Eventually.of_forall fun y =>
      (hf.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt.hasFDerivAt)
    hdd.hasFDerivAt (basis4 i) (basis4 j)

lemma pderiv_add (i : Fin 4) {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  exact congrArg (fun L : E4 →L[ℝ] ℝ => L (basis4 i))
    (show HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x from
      hf.hasFDerivAt.add hg.hasFDerivAt).fderiv

lemma pderiv_sub (i : Fin 4) {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  exact congrArg (fun L : E4 →L[ℝ] ℝ => L (basis4 i))
    (show HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x from
      hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv

lemma pderiv_mul (i : Fin 4) {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h := congrArg (fun L : E4 →L[ℝ] ℝ => L (basis4 i))
    (show HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x from
      hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  dsimp only [pderiv] at h ⊢; rw [h]; simp; ring

lemma pderiv_div (i : Fin 4) {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    pderiv i (fun y => f y / g y) x =
      (pderiv i f x * g x - f x * pderiv i g x) / (g x) ^ 2 := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x := by
    have h1 := (hasDerivAt_inv hg0).comp_hasFDerivAt x hg.hasFDerivAt
    exact h1
  have hmul : HasFDerivAt (fun y => f y * (g y)⁻¹)
      (f x • ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hinv
  have hmul' : HasFDerivAt (fun y => f y / g y)
      (f x • ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x) x := by
    simpa only [div_eq_mul_inv] using hmul
  have h := congrArg (fun L : E4 →L[ℝ] ℝ => L (basis4 i)) hmul'.fderiv
  dsimp only [pderiv]; rw [h]
  change f x * (-(g x ^ 2)⁻¹ * pderiv i g x) + (g x)⁻¹ * pderiv i f x = _
  field_simp [hg0]; dsimp only [pderiv]; ring

lemma pderiv_const_div (i : Fin 4) {f : E4 → ℝ} (c : ℝ) {x : E4}
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => f y / c) x = pderiv i f x / c := by
  dsimp only [pderiv]
  have h1 : HasFDerivAt (fun y => c⁻¹ * f y) (c⁻¹ • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c⁻¹
  have heq : (fun y => f y / c) = fun y => c⁻¹ * f y := by ext y; ring
  rw [heq, h1.fderiv]; simp; ring

lemma pderiv_potH (i : Fin 4) (x : E4) :
    pderiv i (fun y : E4 => potH (y.ofLp 2)) x =
      if i = 2 then -2 * Real.sin (x.ofLp 2) else 0 := by
  dsimp only [pderiv]
  have h : HasFDerivAt (potH ∘ coordCLM 2)
      ((-2 * Real.sin (x.ofLp 2)) • coordCLM 2) x :=
    HasDerivAt.comp_hasFDerivAt (f := coordCLM 2) x (hasDerivAt_potH (x.ofLp 2))
      (coordCLM 2).hasFDerivAt
  change fderiv ℝ (potH ∘ coordCLM 2) x (basis4 i) = _
  rw [h.fderiv]
  fin_cases i <;> simp [coordCLM_apply, basis4, vec4]

lemma hasDerivAt_comp_e4 {f : E4 → ℝ} {γ : ℝ → E4} {γ' : E4} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (f ∘ γ)
      (γ'.ofLp 0 * pderiv 0 f (γ t) + γ'.ofLp 1 * pderiv 1 f (γ t) +
       γ'.ofLp 2 * pderiv 2 f (γ t) + γ'.ofLp 3 * pderiv 3 f (γ t)) t := by
  have h : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) γ') t :=
    hf.hasFDerivAt.comp_hasDerivAt t hγ
  have heq : fderiv ℝ f (γ t) γ' =
      γ'.ofLp 0 * pderiv 0 f (γ t) + γ'.ofLp 1 * pderiv 1 f (γ t) +
      γ'.ofLp 2 * pderiv 2 f (γ t) + γ'.ofLp 3 * pderiv 3 f (γ t) := by
    conv_lhs => rw [e4_decomp γ']
    simp [pderiv, map_add, map_smul]
  rwa [heq] at h

lemma eikonal_transport {w : E4 → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hws : ∀ x : E4, 0 < pderiv 1 w x)
    (heik : ∀ x : E4,
      2 * pderiv 0 w x * pderiv 1 w x + potH (x.ofLp 2) * (pderiv 1 w x) ^ 2 =
        (pderiv 2 w x) ^ 2 + (pderiv 3 w x) ^ 2) :
    ∃ pf qf rf : E4 → ℝ,
      (∀ x : E4, pderiv 2 w x = 0 → pf x = 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) pf ∧ ContDiff ℝ (⊤ : ℕ∞) qf ∧ ContDiff ℝ (⊤ : ℕ∞) rf ∧
      (∀ x : E4, pderiv 0 pf x + ((pf x ^ 2 + qf x ^ 2 + potH (x.ofLp 2)) / 2) * pderiv 1 pf x -
        pf x * pderiv 2 pf x - qf x * pderiv 3 pf x = Real.sin (x.ofLp 2)) ∧
      (∀ x : E4, pderiv 0 qf x + ((pf x ^ 2 + qf x ^ 2 + potH (x.ofLp 2)) / 2) * pderiv 1 qf x -
        pf x * pderiv 2 qf x - qf x * pderiv 3 qf x = 0) ∧
      (∀ x : E4, rf x ^ 2 + Real.cos (x.ofLp 2) ≤
        pderiv 0 rf x + ((pf x ^ 2 + qf x ^ 2 + potH (x.ofLp 2)) / 2) * pderiv 1 rf x -
          pf x * pderiv 2 rf x - qf x * pderiv 3 rf x) := by
  let pf : E4 → ℝ := fun x => pderiv 2 w x / pderiv 1 w x
  let qf : E4 → ℝ := fun x => pderiv 3 w x / pderiv 1 w x
  let sf : E4 → ℝ := fun x => (pf x ^ 2 + qf x ^ 2 + potH (x.ofLp 2)) / 2
  let rf : E4 → ℝ := fun x => pderiv 2 pf x - pf x * pderiv 1 pf x
  let dirW : (E4 → ℝ) → E4 → ℝ := fun f x =>
    pderiv 0 f x + sf x * pderiv 1 f x - pf x * pderiv 2 f x - qf x * pderiv 3 f x
  have hwi : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (pderiv i w) := fun i => contDiff_pderiv i hw
  have hws_ne : ∀ x : E4, pderiv 1 w x ≠ 0 := fun x => ne_of_gt (hws x)
  have hpf : ContDiff ℝ (⊤ : ℕ∞) pf := (hwi 2).mul ((hwi 1).inv hws_ne)
  have hqf : ContDiff ℝ (⊤ : ℕ∞) qf := (hwi 3).mul ((hwi 1).inv hws_ne)
  have hpfi : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (pderiv i pf) := fun i => contDiff_pderiv i hpf
  have hqfi : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (pderiv i qf) := fun i => contDiff_pderiv i hqf
  have hrf : ContDiff ℝ (⊤ : ℕ∞) rf := (hpfi 2).sub (hpf.mul (hpfi 1))
  have hpd : ∀ x : E4, DifferentiableAt ℝ pf x := fun x => (hpf.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
  have hqd : ∀ x : E4, DifferentiableAt ℝ qf x := fun x => (hqf.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
  have hwd : ∀ (i : Fin 4) (x : E4), DifferentiableAt ℝ (pderiv i w) x :=
    fun i x => ((hwi i).differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
  have hpfd : ∀ (i : Fin 4) (x : E4), DifferentiableAt ℝ (pderiv i pf) x :=
    fun i x => ((hpfi i).differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
  let kf : E4 → ℝ := fun x => (pf x ^ 2 + qf x ^ 2 - potH (x.ofLp 2)) / 2
  have hkf_diff : ∀ x : E4, DifferentiableAt ℝ kf x := fun x => by
    have h1 : DifferentiableAt ℝ (fun y : E4 => pf y * pf y) x := (hpd x).mul (hpd x)
    have h2 : DifferentiableAt ℝ (fun y : E4 => qf y * qf y) x := (hqd x).mul (hqd x)
    have hH : DifferentiableAt ℝ (fun y : E4 => potH (y.ofLp 2)) x :=
      ((contDiff_potH.comp (coordCLM 2).contDiff).differentiable
        (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
    have hnum : DifferentiableAt ℝ (fun y : E4 => (pf y * pf y + qf y * qf y - potH (y.ofLp 2)) * (1 / 2 : ℝ)) x :=
      ((h1.add h2).sub hH).mul_const (1 / 2 : ℝ)
    exact hnum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by dsimp only [kf]; ring)
  have hwu : pderiv 0 w = fun x => kf x * pderiv 1 w x := by
    ext x
    have hs0 := hws_ne x
    have he := heik x
    dsimp only [kf, pf, qf]
    field_simp [hs0] at he ⊢
    linarith
  have hpk : ∀ (i : Fin 4) (x : E4),
      pderiv i kf x = pf x * pderiv i pf x + qf x * pderiv i qf x -
        (if i = 2 then -Real.sin (x.ofLp 2) else 0) := by
    intro i x
    have hH : DifferentiableAt ℝ (fun y : E4 => potH (y.ofLp 2)) x :=
      ((contDiff_potH.comp (coordCLM 2).contDiff).differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
    have hpp : pderiv i (fun y => pf y ^ 2) x = 2 * pf x * pderiv i pf x := by
      have := pderiv_mul i (hpd x) (hpd x)
      simpa [sq] using (show pderiv i (fun y => pf y * pf y) x = 2 * pf x * pderiv i pf x by
        rw [this]; ring)
    have hqq : pderiv i (fun y => qf y ^ 2) x = 2 * qf x * pderiv i qf x := by
      have := pderiv_mul i (hqd x) (hqd x)
      simpa [sq] using (show pderiv i (fun y => qf y * qf y) x = 2 * qf x * pderiv i qf x by
        rw [this]; ring)
    have hp2 : DifferentiableAt ℝ (fun y : E4 => pf y ^ 2) x := by
      exact ((hpd x).mul (hpd x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (pf y))
    have hq2 : DifferentiableAt ℝ (fun y : E4 => qf y ^ 2) x := by
      exact ((hqd x).mul (hqd x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (qf y))
    have hpq2 : DifferentiableAt ℝ (fun y : E4 => pf y ^ 2 + qf y ^ 2) x := hp2.add hq2
    have hsub2 : DifferentiableAt ℝ (fun y : E4 => (pf y ^ 2 + qf y ^ 2) - potH (y.ofLp 2)) x :=
      hpq2.sub hH
    change pderiv i (fun y => ((pf y ^ 2 + qf y ^ 2) - potH (y.ofLp 2)) / 2) x = _
    rw [pderiv_const_div i 2 hsub2, pderiv_sub i hpq2 hH, pderiv_add i hp2 hq2,
      hpp, hqq, pderiv_potH i x]
    split_ifs <;> ring
  have hsym : ∀ x : E4,
      pderiv 2 qf x - pf x * pderiv 1 qf x = pderiv 3 pf x - qf x * pderiv 1 pf x := by
    intro x
    have hs0 := hws_ne x
    have hq2 := pderiv_div 2 (hwd 3 x) (hwd 1 x) hs0
    have hq1 := pderiv_div 1 (hwd 3 x) (hwd 1 x) hs0
    have hp3 := pderiv_div 3 (hwd 2 x) (hwd 1 x) hs0
    have hp1 := pderiv_div 1 (hwd 2 x) (hwd 1 x) hs0
    change pderiv 2 (fun y => pderiv 3 w y / pderiv 1 w y) x -
        pf x * pderiv 1 (fun y => pderiv 3 w y / pderiv 1 w y) x =
      pderiv 3 (fun y => pderiv 2 w y / pderiv 1 w y) x -
        qf x * pderiv 1 (fun y => pderiv 2 w y / pderiv 1 w y) x
    rw [hq2, hq1, hp3, hp1, pderiv_comm 2 3 hw x, pderiv_comm 1 3 hw x, pderiv_comm 1 2 hw x]
    dsimp only [pf, qf]
    field_simp [hs0]
    ring
  have hpu : ∀ x : E4, pderiv 0 pf x = pderiv 2 kf x - pf x * pderiv 1 kf x + kf x * pderiv 1 pf x := by
    intro x
    have hs0 := hws_ne x
    have hp0 := pderiv_div 0 (hwd 2 x) (hwd 1 x) hs0
    have hp1 := pderiv_div 1 (hwd 2 x) (hwd 1 x) hs0
    have hc20 : pderiv 0 (pderiv 2 w) x = pderiv 2 kf x * pderiv 1 w x + kf x * pderiv 2 (pderiv 1 w) x := by
      rw [pderiv_comm 0 2 hw x, hwu]; exact pderiv_mul 2 (hkf_diff x) (hwd 1 x)
    have hc10 : pderiv 0 (pderiv 1 w) x = pderiv 1 kf x * pderiv 1 w x + kf x * pderiv 1 (pderiv 1 w) x := by
      rw [pderiv_comm 0 1 hw x, hwu]; exact pderiv_mul 1 (hkf_diff x) (hwd 1 x)
    have hc12 : pderiv 1 (pderiv 2 w) x = pderiv 2 (pderiv 1 w) x := pderiv_comm 1 2 hw x
    change pderiv 0 (fun y => pderiv 2 w y / pderiv 1 w y) x = _
    have hp1' : pderiv 1 pf x =
        (pderiv 2 (pderiv 1 w) x * pderiv 1 w x - pderiv 2 w x * pderiv 1 (pderiv 1 w) x) /
          (pderiv 1 w x) ^ 2 := by
      rw [← hc12]; exact hp1
    rw [hp0, hc20, hc10, hp1']
    dsimp only [pf]
    field_simp [hs0]
    ring
  have hqu : ∀ x : E4, pderiv 0 qf x = pderiv 3 kf x - qf x * pderiv 1 kf x + kf x * pderiv 1 qf x := by
    intro x
    have hs0 := hws_ne x
    have hq0 := pderiv_div 0 (hwd 3 x) (hwd 1 x) hs0
    have hq1 := pderiv_div 1 (hwd 3 x) (hwd 1 x) hs0
    have hc30 : pderiv 0 (pderiv 3 w) x = pderiv 3 kf x * pderiv 1 w x + kf x * pderiv 3 (pderiv 1 w) x := by
      rw [pderiv_comm 0 3 hw x, hwu]; exact pderiv_mul 3 (hkf_diff x) (hwd 1 x)
    have hc10 : pderiv 0 (pderiv 1 w) x = pderiv 1 kf x * pderiv 1 w x + kf x * pderiv 1 (pderiv 1 w) x := by
      rw [pderiv_comm 0 1 hw x, hwu]; exact pderiv_mul 1 (hkf_diff x) (hwd 1 x)
    have hc13 : pderiv 1 (pderiv 3 w) x = pderiv 3 (pderiv 1 w) x := pderiv_comm 1 3 hw x
    change pderiv 0 (fun y => pderiv 3 w y / pderiv 1 w y) x = _
    have hq1' : pderiv 1 qf x =
        (pderiv 3 (pderiv 1 w) x * pderiv 1 w x - pderiv 3 w x * pderiv 1 (pderiv 1 w) x) /
          (pderiv 1 w x) ^ 2 := by
      rw [← hc13]; exact hq1
    rw [hq0, hc30, hc10, hq1']
    dsimp only [qf]
    field_simp [hs0]
    ring
  have hWp : ∀ x : E4, dirW pf x = Real.sin (x.ofLp 2) := by
    intro x
    dsimp only [dirW, sf, kf] at hpu ⊢
    rw [hpu x, hpk 2 x, hpk 1 x]
    have hs := hsym x
    simp only [↓reduceIte, show (1 : Fin 4) ≠ 2 from Fin.ne_of_val_ne (by norm_num)]
    linarith [show qf x * (pderiv 2 qf x - pf x * pderiv 1 qf x) =
      qf x * (pderiv 3 pf x - qf x * pderiv 1 pf x) by rw [hs]]
  have hWq : ∀ x : E4, dirW qf x = 0 := by
    intro x
    dsimp only [dirW, sf]
    rw [hqu x, hpk 3 x, hpk 1 x]
    have hs := hsym x
    have h32 : (3 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
    have h12 : (1 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
    simp only [h32, h12, ↓reduceIte, kf]
    have hmul : pf x * (pderiv 3 pf x - qf x * pderiv 1 pf x) =
        pf x * (pderiv 2 qf x - pf x * pderiv 1 qf x) := by rw [hs]
    linarith
  have hWr : ∀ x : E4, rf x ^ 2 + Real.cos (x.ofLp 2) ≤ dirW rf x := by
    intro x
    -- Differentiate `dirW pf y = Real.sin (y.ofLp 2)` along `D_x = pderiv 2 - pf x * pderiv 1`.
    have hsf_diff : ∀ y : E4, DifferentiableAt ℝ sf y := fun y => by
      have h1 : DifferentiableAt ℝ (fun z : E4 => pf z * pf z) y := (hpd y).mul (hpd y)
      have h2 : DifferentiableAt ℝ (fun z : E4 => qf z * qf z) y := (hqd y).mul (hqd y)
      have hH : DifferentiableAt ℝ (fun z : E4 => potH (z.ofLp 2)) y :=
        ((contDiff_potH.comp (coordCLM 2).contDiff).differentiable
          (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
      have hnum : DifferentiableAt ℝ (fun z : E4 => (pf z * pf z + qf z * qf z + potH (z.ofLp 2)) * (1 / 2 : ℝ)) y :=
        ((h1.add h2).add hH).mul_const (1 / 2 : ℝ)
      exact hnum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by dsimp only [sf]; ring)
    have hpsf : ∀ i : Fin 4,
        pderiv i sf x = pf x * pderiv i pf x + qf x * pderiv i qf x +
          (if i = 2 then -Real.sin (x.ofLp 2) else 0) := by
      intro i
      have hH : DifferentiableAt ℝ (fun y : E4 => potH (y.ofLp 2)) x :=
        ((contDiff_potH.comp (coordCLM 2).contDiff).differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt
      have hpp : pderiv i (fun y => pf y ^ 2) x = 2 * pf x * pderiv i pf x := by
        simpa [sq] using (show pderiv i (fun y => pf y * pf y) x = 2 * pf x * pderiv i pf x by
          rw [pderiv_mul i (hpd x) (hpd x)]; ring)
      have hqq : pderiv i (fun y => qf y ^ 2) x = 2 * qf x * pderiv i qf x := by
        simpa [sq] using (show pderiv i (fun y => qf y * qf y) x = 2 * qf x * pderiv i qf x by
          rw [pderiv_mul i (hqd x) (hqd x)]; ring)
      have hp2 : DifferentiableAt ℝ (fun y : E4 => pf y ^ 2) x := by
        exact ((hpd x).mul (hpd x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (pf y))
      have hq2 : DifferentiableAt ℝ (fun y : E4 => qf y ^ 2) x := by
        exact ((hqd x).mul (hqd x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (qf y))
      have hpq2 : DifferentiableAt ℝ (fun y : E4 => pf y ^ 2 + qf y ^ 2) x := hp2.add hq2
      have hadd2 : DifferentiableAt ℝ (fun y : E4 => (pf y ^ 2 + qf y ^ 2) + potH (y.ofLp 2)) x :=
        hpq2.add hH
      change pderiv i (fun y => ((pf y ^ 2 + qf y ^ 2) + potH (y.ofLp 2)) / 2) x = _
      rw [pderiv_const_div i 2 hadd2, pderiv_add i hpq2 hH, pderiv_add i hp2 hq2,
        hpp, hqq, pderiv_potH i x]
      split_ifs <;> ring
    have hsin_d : ∀ i : Fin 4,
        pderiv i (dirW pf) x = if i = 2 then Real.cos (x.ofLp 2) else 0 := by
      intro i
      have heq : dirW pf = fun y : E4 => Real.sin (coordCLM 2 y) := funext hWp
      rw [heq]; dsimp only [pderiv]
      have h : HasFDerivAt (Real.sin ∘ coordCLM 2)
          (Real.cos (x.ofLp 2) • coordCLM 2) x :=
        HasDerivAt.comp_hasFDerivAt (f := coordCLM 2) x (Real.hasDerivAt_sin (x.ofLp 2))
          (coordCLM 2).hasFDerivAt
      change fderiv ℝ (Real.sin ∘ coordCLM 2) x (basis4 i) = _
      rw [h.fderiv]
      fin_cases i <;> simp [coordCLM_apply, basis4, vec4]
    have hexp : ∀ i : Fin 4,
        pderiv i (dirW pf) x =
          pderiv 0 (pderiv i pf) x +
          pderiv i sf x * pderiv 1 pf x + sf x * pderiv 1 (pderiv i pf) x -
          (pderiv i pf x * pderiv 2 pf x + pf x * pderiv 2 (pderiv i pf) x) -
          (pderiv i qf x * pderiv 3 pf x + qf x * pderiv 3 (pderiv i pf) x) := by
      intro i
      change pderiv i (fun y => ((pderiv 0 pf y + sf y * pderiv 1 pf y) -
        pf y * pderiv 2 pf y) - qf y * pderiv 3 pf y) x = _
      have hm1 : DifferentiableAt ℝ (fun y => sf y * pderiv 1 pf y) x := (hsf_diff x).mul (hpfd 1 x)
      have hm2 : DifferentiableAt ℝ (fun y => pf y * pderiv 2 pf y) x := (hpd x).mul (hpfd 2 x)
      have hm3 : DifferentiableAt ℝ (fun y => qf y * pderiv 3 pf y) x := (hqd x).mul (hpfd 3 x)
      have ha1 : DifferentiableAt ℝ (fun y => pderiv 0 pf y + sf y * pderiv 1 pf y) x := (hpfd 0 x).add hm1
      have hs1 : DifferentiableAt ℝ (fun y => (pderiv 0 pf y + sf y * pderiv 1 pf y) - pf y * pderiv 2 pf y) x := ha1.sub hm2
      rw [pderiv_sub i hs1 hm3, pderiv_sub i ha1 hm2, pderiv_add i (hpfd 0 x) hm1,
          pderiv_mul i (hsf_diff x) (hpfd 1 x), pderiv_mul i (hpd x) (hpfd 2 x),
          pderiv_mul i (hqd x) (hpfd 3 x),
          pderiv_comm i 0 hpf x, pderiv_comm i 1 hpf x,
          pderiv_comm i 2 hpf x, pderiv_comm i 3 hpf x]; ring
    have hri : ∀ i : Fin 4,
        pderiv i rf x = pderiv i (pderiv 2 pf) x -
          (pderiv i pf x * pderiv 1 pf x + pf x * pderiv i (pderiv 1 pf) x) :=
      fun i => by
        change pderiv i (fun y => pderiv 2 pf y - pf y * pderiv 1 pf y) x = _
        have hm : DifferentiableAt ℝ (fun y => pf y * pderiv 1 pf y) x := (hpd x).mul (hpfd 1 x)
        rw [pderiv_sub i (hpfd 2 x) hm, pderiv_mul i (hpd x) (hpfd 1 x)]
    have hd2 := (hsin_d 2).symm.trans (hexp 2)
    have hd1 := (hsin_d 1).symm.trans (hexp 1)
    have h12 : (1 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
    simp only [↓reduceIte] at hd2
    simp only [h12, ↓reduceIte] at hd1
    rw [hpsf 2] at hd2; rw [hpsf 1] at hd1
    simp only [↓reduceIte] at hd2
    simp only [h12, ↓reduceIte] at hd1
    have hwp_x : pderiv 0 pf x + sf x * pderiv 1 pf x -
        pf x * pderiv 2 pf x - qf x * pderiv 3 pf x = Real.sin (x.ofLp 2) := hWp x
    have hident :
        dirW rf x = rf x ^ 2 +
          (pderiv 2 qf x - pf x * pderiv 1 qf x) * (pderiv 3 pf x - qf x * pderiv 1 pf x) +
          Real.cos (x.ofLp 2) := by
      change pderiv 0 rf x + sf x * pderiv 1 rf x - pf x * pderiv 2 rf x - qf x * pderiv 3 rf x =
        (pderiv 2 pf x - pf x * pderiv 1 pf x) ^ 2 +
        (pderiv 2 qf x - pf x * pderiv 1 qf x) * (pderiv 3 pf x - qf x * pderiv 1 pf x) +
        Real.cos (x.ofLp 2)
      rw [hri 0, hri 1, hri 2, hri 3]
      have hcomm12 : pderiv 2 (pderiv 1 pf) x = pderiv 1 (pderiv 2 pf) x := pderiv_comm 2 1 hpf x
      rw [hcomm12] at hd1 ⊢
      linear_combination -hd2 + pf x * hd1 - pderiv 1 pf x * hwp_x
    rw [hsym x] at hident
    have hnn : 0 ≤ (pderiv 3 pf x - qf x * pderiv 1 pf x) ^ 2 := sq_nonneg _
    rw [hident]; nlinarith
  exact ⟨pf, qf, rf, fun x h0 => by simp [pf, h0], hpf, hqf, hrf, hWp, hWq, hWr⟩

/-! ### 7. Global 1D pendulum solution via Banach contraction on steps of length `1 / 2` -/

abbrev StepDom : Type := Icc (0 : ℝ) (1 / 2)
abbrev StepSpace : Type := BoundedContinuousFunction StepDom (ℝ × ℝ)

def picardStep (a b : ℝ) (u : StepSpace) : StepSpace :=
  BoundedContinuousFunction.mkOfCompact
    { toFun := fun t =>
        (a + ∫ s in (0 : ℝ)..t.1, (u ⟨min (max s 0) (1 / 2),
            ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩⟩).2,
         b + ∫ s in (0 : ℝ)..t.1, -Real.sin (u ⟨min (max s 0) (1 / 2),
            ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩⟩).1)
      continuous_toFun := by
        let cl : ℝ → StepDom := fun s =>
          ⟨min (max s 0) (1 / 2), ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩⟩
        have hcl : Continuous cl :=
          ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
        have hg1 : Continuous (fun s : ℝ => (u (cl s)).2) :=
          continuous_snd.comp (u.continuous.comp hcl)
        have hg2 : Continuous (fun s : ℝ => -Real.sin (u (cl s)).1) :=
          (Real.continuous_sin.comp (continuous_fst.comp (u.continuous.comp hcl))).neg
        have hi1 : Continuous (fun r : ℝ => ∫ s in (0 : ℝ)..r, (u (cl s)).2) :=
          intervalIntegral.continuous_primitive (fun a b => hg1.intervalIntegrable a b) 0
        have hi2 : Continuous (fun r : ℝ => ∫ s in (0 : ℝ)..r, -Real.sin (u (cl s)).1) :=
          intervalIntegral.continuous_primitive (fun a b => hg2.intervalIntegrable a b) 0
        exact ((continuous_const.add (hi1.comp continuous_subtype_val)).prodMk
          (continuous_const.add (hi2.comp continuous_subtype_val))) }

lemma pendulum_step (a b : ℝ) :
    ∃ f : ℝ → ℝ × ℝ,
      f 0 = (a, b) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt (fun s => (f s).1) (f t).2 (Icc 0 (1 / 2)) t ∧
        HasDerivWithinAt (fun s => (f s).2) (-Real.sin (f t).1) (Icc 0 (1 / 2)) t) := by
  let cl : ℝ → StepDom := fun s =>
    ⟨min (max s 0) (1 / 2), ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩⟩
  have hcl_cont : Continuous cl :=
    ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
  have hcl_id : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)), cl s = ⟨s, hs⟩ := fun s hs =>
    Subtype.ext (by change min (max s 0) (1 / 2) = s; rw [max_eq_left hs.1, min_eq_left hs.2])
  have hcontr : ContractingWith (1 / 2) (picardStep a b) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 / 2 := t.2.2
    have hg1u : Continuous (fun s : ℝ => (u (cl s)).2) :=
      continuous_snd.comp (u.continuous.comp hcl_cont)
    have hg1v : Continuous (fun s : ℝ => (v (cl s)).2) :=
      continuous_snd.comp (v.continuous.comp hcl_cont)
    have hg2u : Continuous (fun s : ℝ => -Real.sin (u (cl s)).1) :=
      (Real.continuous_sin.comp (continuous_fst.comp (u.continuous.comp hcl_cont))).neg
    have hg2v : Continuous (fun s : ℝ => -Real.sin (v (cl s)).1) :=
      (Real.continuous_sin.comp (continuous_fst.comp (v.continuous.comp hcl_cont))).neg
    have hb1 : ‖(∫ s in (0 : ℝ)..t.1, (u (cl s)).2) - (∫ s in (0 : ℝ)..t.1, (v (cl s)).2)‖ ≤
        (1 / 2 : ℝ) * dist u v := by
      rw [← intervalIntegral.integral_sub (hg1u.intervalIntegrable 0 t.1)
        (hg1v.intervalIntegrable 0 t.1)]
      have h1 : ‖∫ s in (0 : ℝ)..t.1, ((u (cl s)).2 - (v (cl s)).2)‖ ≤ dist u v * |t.1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
        exact (le_max_right _ _).trans (BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) (cl s))
      rw [sub_zero, abs_of_nonneg ht0] at h1
      nlinarith [dist_nonneg (x := u) (y := v)]
    have hb2 : ‖(∫ s in (0 : ℝ)..t.1, -Real.sin (u (cl s)).1) -
        (∫ s in (0 : ℝ)..t.1, -Real.sin (v (cl s)).1)‖ ≤ (1 / 2 : ℝ) * dist u v := by
      rw [← intervalIntegral.integral_sub (hg2u.intervalIntegrable 0 t.1)
        (hg2v.intervalIntegrable 0 t.1)]
      have h2 : ‖∫ s in (0 : ℝ)..t.1, (-Real.sin (u (cl s)).1 - -Real.sin (v (cl s)).1)‖ ≤
          dist u v * |t.1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
        have hsin : |Real.sin (v (cl s)).1 - Real.sin (u (cl s)).1| ≤
            |(v (cl s)).1 - (u (cl s)).1| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (v (cl s)).1 (u (cl s)).1
        have hfst : |(u (cl s)).1 - (v (cl s)).1| ≤ dist u v :=
          (le_max_left _ _).trans (BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) (cl s))
        rw [Real.norm_eq_abs, show -Real.sin (u (cl s)).1 - -Real.sin (v (cl s)).1 =
          Real.sin (v (cl s)).1 - Real.sin (u (cl s)).1 by ring]
        rw [abs_sub_comm] at hfst
        exact hsin.trans hfst
      rw [sub_zero, abs_of_nonneg ht0] at h2
      nlinarith [dist_nonneg (x := u) (y := v)]
    change max ‖(picardStep a b u t).1 - (picardStep a b v t).1‖
      ‖(picardStep a b u t).2 - (picardStep a b v t).2‖ ≤ ((1 / 2 : NNReal) : ℝ) * dist u v
    have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe]
    refine max_le ?_ ?_
    · change ‖(a + ∫ s in (0 : ℝ)..t.1, (u (cl s)).2) -
        (a + ∫ s in (0 : ℝ)..t.1, (v (cl s)).2)‖ ≤ (1 / 2 : ℝ) * dist u v
      rw [add_sub_add_left_eq_sub]; exact hb1
    · change ‖(b + ∫ s in (0 : ℝ)..t.1, -Real.sin (u (cl s)).1) -
        (b + ∫ s in (0 : ℝ)..t.1, -Real.sin (v (cl s)).1)‖ ≤ (1 / 2 : ℝ) * dist u v
      rw [add_sub_add_left_eq_sub]; exact hb2
  let u0 : StepSpace := BoundedContinuousFunction.const StepDom (a, b)
  rcases hcontr.exists_fixedPoint u0 (edist_ne_top _ _) with ⟨u, hfix, _, _⟩
  let g1 : ℝ → ℝ := fun s => (u (cl s)).2
  let g2 : ℝ → ℝ := fun s => -Real.sin (u (cl s)).1
  have hg1 : Continuous g1 := continuous_snd.comp (u.continuous.comp hcl_cont)
  have hg2 : Continuous g2 :=
    (Real.continuous_sin.comp (continuous_fst.comp (u.continuous.comp hcl_cont))).neg
  let f : ℝ → ℝ × ℝ := fun r =>
    (a + ∫ s in (0 : ℝ)..r, g1 s, b + ∫ s in (0 : ℝ)..r, g2 s)
  have hfeq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)), f t = u ⟨t, ht⟩ := fun t ht => by
    have := congrArg (fun w : StepSpace => w ⟨t, ht⟩) hfix
    exact this
  refine ⟨f, by simp [f], fun t ht => ?_⟩
  have hd1 : HasDerivAt (fun r => (f r).1) (g1 t) t := by
    simpa [f] using (intervalIntegral.integral_hasDerivAt_right
      (hg1.intervalIntegrable 0 t) (hg1.stronglyMeasurableAtFilter _ _) hg1.continuousAt).const_add a
  have hd2 : HasDerivAt (fun r => (f r).2) (g2 t) t := by
    simpa [f] using (intervalIntegral.integral_hasDerivAt_right
      (hg2.intervalIntegrable 0 t) (hg2.stronglyMeasurableAtFilter _ _) hg2.continuousAt).const_add b
  have hg1t : g1 t = (f t).2 := by dsimp only [g1]; rw [hcl_id t ht, hfeq t ht]
  have hg2t : g2 t = -Real.sin (f t).1 := by dsimp only [g2]; rw [hcl_id t ht, hfeq t ht]
  rw [hg1t] at hd1; rw [hg2t] at hd2
  exact ⟨hd1.hasDerivWithinAt, hd2.hasDerivWithinAt⟩

def pendChain (x₀ : ℝ) : ℕ → (ℝ → ℝ × ℝ)
  | 0 => Classical.choose (pendulum_step x₀ 0)
  | n + 1 => Classical.choose (pendulum_step (pendChain x₀ n (1 / 2)).1 (pendChain x₀ n (1 / 2)).2)

lemma pendChain_spec (x₀ : ℝ) (n : ℕ) :
    (pendChain x₀ n 0 = if n = 0 then (x₀, 0) else pendChain x₀ (n - 1) (1 / 2)) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun s => (pendChain x₀ n s).1) (pendChain x₀ n t).2 (Icc 0 (1 / 2)) t ∧
      HasDerivWithinAt (fun s => (pendChain x₀ n s).2)
        (-Real.sin (pendChain x₀ n t).1) (Icc 0 (1 / 2)) t) := by
  cases n with
  | zero =>
    simpa [pendChain] using Classical.choose_spec (pendulum_step x₀ 0)
  | succ m =>
    simpa [pendChain] using Classical.choose_spec
      (pendulum_step (pendChain x₀ m (1 / 2)).1 (pendChain x₀ m (1 / 2)).2)

lemma hasDerivWithinAt_glue {f : ℝ → ℝ} {d t a b : ℝ} (ha : a < t) (hb : t < b)
    (hL : HasDerivWithinAt f d (Icc a t) t) (hR : HasDerivWithinAt f d (Icc t b) t) :
    HasDerivAt f d t := by
  have hu : HasDerivWithinAt f d (Icc a t ∪ Icc t b) t := hL.union hR
  rw [Icc_union_Icc_eq_Icc ha.le hb.le] at hu
  exact hu.hasDerivAt (Icc_mem_nhds ha hb)

lemma pendulum_global (x₀ : ℝ) :
    ∃ X V : ℝ → ℝ,
      X 0 = x₀ ∧ V 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt X (V t) t ∧ HasDerivAt V (-Real.sin (X t)) t := by
  let st : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 0 then (x₀, 0)
    else
      let n : ℕ := ⌊2 * t⌋₊
      pendChain x₀ n (t - (n : ℝ) / 2)
  have hpiece : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2) →
      st t = pendChain x₀ n (t - (n : ℝ) / 2) := by
    intro n t ⟨ht1, ht2⟩
    rcases eq_or_lt_of_le ht2 with rfl | hlt
    · have hpos : ¬ (((n : ℝ) + 1) / 2 ≤ 0) := not_le_of_gt (by positivity)
      have hfl : ⌊2 * (((n : ℝ) + 1) / 2)⌋₊ = n + 1 := by
        rw [show 2 * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Nat.floor_natCast (n + 1)
      dsimp only [st]; rw [if_neg hpos, hfl]
      have hsub1 : ((n : ℝ) + 1) / 2 - ((n + 1 : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
      have hsub2 : ((n : ℝ) + 1) / 2 - (n : ℝ) / 2 = 1 / 2 := by ring
      rw [hsub1, hsub2, (pendChain_spec x₀ (n + 1)).1]
      simp
    · by_cases ht0 : t ≤ 0
      · have hn0 : n = 0 := by
          have : (n : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
        subst hn0
        have hteq : t = 0 := by simp at ht1; linarith
        subst hteq
        simp [st, (pendChain_spec x₀ 0).1]
      · replace ht0 : 0 < t := lt_of_not_ge ht0
        have hfl : ⌊2 * t⌋₊ = n :=
          (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
        dsimp only [st]; rw [if_neg (not_le_of_gt ht0), hfl]
  have hon_piece : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2) →
      HasDerivWithinAt (fun s => (st s).1) (st t).2 (Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2)) t ∧
      HasDerivWithinAt (fun s => (st s).2) (-Real.sin (st t).1)
        (Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2)) t := by
    intro n t ht
    have htau : t - (n : ℝ) / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases (pendChain_spec x₀ n).2 (t - (n : ℝ) / 2) htau with ⟨hd1, hd2⟩
    have hsh : HasDerivWithinAt (fun s : ℝ => s - (n : ℝ) / 2) 1
        (Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2)) t :=
      ((hasDerivAt_id t).sub_const ((n : ℝ) / 2)).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ => s - (n : ℝ) / 2)
        (Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2)) (Icc 0 (1 / 2)) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc1 := by simpa using hd1.comp t hsh hmaps
    have hc2 := by simpa using hd2.comp t hsh hmaps
    rw [← hpiece n t ht] at hc1 hc2
    exact ⟨hc1.congr (fun s hs => congrArg Prod.fst (hpiece n s hs))
             (congrArg Prod.fst (hpiece n t ht)),
           hc2.congr (fun s hs => congrArg Prod.snd (hpiece n s hs))
             (congrArg Prod.snd (hpiece n t ht))⟩
  -- Extend left of `0` by `x₀` and `-sin x₀ * t` so `HasDerivAt` holds at `t = 0` as well.
  let X : ℝ → ℝ := fun t => if t ≤ 0 then x₀ else (st t).1
  let V : ℝ → ℝ := fun t => if t ≤ 0 then -Real.sin x₀ * t else (st t).2
  have hXeq : ∀ t : ℝ, 0 ≤ t → X t = (st t).1 := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [X, st]
    · simp [X, not_le_of_gt hlt]
  have hVeq : ∀ t : ℝ, 0 ≤ t → V t = (st t).2 := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [V, st]
    · simp [V, not_le_of_gt hlt]
  refine ⟨X, V, by simp [X], by simp [V], fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hR := hon_piece 0 0 (by norm_num)
    have hX0 : (st 0).1 = x₀ := by simp [st]
    have hV0 : (st 0).2 = 0 := by simp [st]
    have hXR : HasDerivWithinAt X 0 (Icc 0 (1 / 2)) 0 := by
      have := hR.1; simp only [Nat.cast_zero, zero_div, zero_add, hV0] at this
      exact this.congr (fun s hs => hXeq s hs.1) (hXeq 0 le_rfl)
    have hXL : HasDerivWithinAt X 0 (Icc (-1) 0) 0 :=
      (hasDerivAt_const (0 : ℝ) x₀).hasDerivWithinAt.congr
        (fun s hs => if_pos hs.2) (if_pos le_rfl)
    have hVR : HasDerivWithinAt V (-Real.sin x₀) (Icc 0 (1 / 2)) 0 := by
      have := hR.2; simp only [Nat.cast_zero, zero_div, zero_add, hX0] at this
      exact this.congr (fun s hs => hVeq s hs.1) (hVeq 0 le_rfl)
    have hVL : HasDerivWithinAt V (-Real.sin x₀) (Icc (-1) 0) 0 := by
      have hd : HasDerivAt (fun s : ℝ => -Real.sin x₀ * s) (-Real.sin x₀) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-Real.sin x₀)
      exact hd.hasDerivWithinAt.congr (fun s hs => if_pos hs.2) (if_pos le_rfl)
    rw [show V 0 = 0 by simp [V], show X 0 = x₀ by simp [X]]
    exact ⟨hasDerivWithinAt_glue (by norm_num) (by norm_num) hXL hXR,
           hasDerivWithinAt_glue (by norm_num) (by norm_num) hVL hVR⟩
  · let n : ℕ := ⌊2 * t⌋₊
    have hn1 : (n : ℝ) / 2 ≤ t := by
      have := Nat.floor_le (show 0 ≤ 2 * t by linarith); linarith
    have hn2 : t < ((n : ℝ) + 1) / 2 := by
      have := Nat.lt_floor_add_one (2 * t); linarith
    rcases eq_or_lt_of_le hn1 with heq | hgt
    · have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        rw [hn0] at heq; norm_num at heq; linarith
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos) with ⟨m, hnm⟩
      rw [hnm] at heq hn2
      have hteq : t = ((m : ℝ) + 1) / 2 := by push_cast at heq; linarith
      have hL := hon_piece m t ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], hteq.le⟩
      have hR := hon_piece (m + 1) t ⟨by push_cast; linarith, by push_cast at hn2 ⊢; linarith⟩
      have hXL : HasDerivWithinAt X (V t) (Icc ((m : ℝ) / 2) t) t := by
        have h1 := hL.1; rw [← hteq, ← hVeq t hpos.le] at h1
        exact h1.congr (fun s hs => hXeq s (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]))
          (hXeq t hpos.le)
      have hXR' : HasDerivWithinAt X (V t) (Icc t ((((m + 1 : ℕ) : ℝ) + 1) / 2)) t := by
        have h1 := hR.1
        rw [show ((m + 1 : ℕ) : ℝ) / 2 = t by push_cast; linarith, ← hVeq t hpos.le] at h1
        exact h1.congr (fun s hs => hXeq s (hpos.le.trans hs.1)) (hXeq t hpos.le)
      have hVL : HasDerivWithinAt V (-Real.sin (X t)) (Icc ((m : ℝ) / 2) t) t := by
        have h1 := hL.2
        rw [← hteq, ← hXeq t hpos.le] at h1
        exact h1.congr (fun s hs => hVeq s (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]))
          (hVeq t hpos.le)
      have hVR : HasDerivWithinAt V (-Real.sin (X t))
          (Icc t ((((m + 1 : ℕ) : ℝ) + 1) / 2)) t := by
        have h1 := hR.2
        rw [show ((m + 1 : ℕ) : ℝ) / 2 = t by push_cast; linarith, ← hXeq t hpos.le] at h1
        exact h1.congr (fun s hs => hVeq s (hpos.le.trans hs.1)) (hVeq t hpos.le)
      exact ⟨hasDerivWithinAt_glue (by linarith) hn2 hXL hXR',
             hasDerivWithinAt_glue (by linarith) hn2 hVL hVR⟩
    · have hM := hon_piece n t ⟨hgt.le, hn2.le⟩
      have hnhds : Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2) ∈ nhds t := Icc_mem_nhds hgt hn2
      have hXM : HasDerivWithinAt X (V t) (Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2)) t := by
        have h1 := hM.1; rw [← hVeq t hpos.le] at h1
        exact h1.congr (fun s hs => hXeq s (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) n]))
          (hXeq t hpos.le)
      have hVM : HasDerivWithinAt V (-Real.sin (X t))
          (Icc ((n : ℝ) / 2) (((n : ℝ) + 1) / 2)) t := by
        have h1 := hM.2; rw [← hXeq t hpos.le] at h1
        exact h1.congr (fun s hs => hVeq s (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) n]))
          (hVeq t hpos.le)
      exact ⟨hXM.hasDerivAt hnhds, hVM.hasDerivAt hnhds⟩

/-! ### 8. Positive turning point of the pendulum and Sturm-Riccati contradiction -/

lemma mono_on_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Icc a b, 0 ≤ f' t) :
    f a ≤ f b := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hfc
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : t ∈ Icc a b := interior_subset ht
        rw [(hd t ht').deriv]; exact hnn t ht')
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma pendulum_turning_point_pos {x₀ : ℝ} (hx0 : 0 < x₀) (hxpi : x₀ < Real.pi)
    {X V : ℝ → ℝ} (hX0 : X 0 = x₀) (hV0 : V 0 = 0)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (V t) t ∧ HasDerivAt V (-Real.sin (X t)) t) :
    ∃ t₁ > 0, V t₁ = 0 := by
  have hXc : ContinuousOn X (Ici 0) := fun t ht => (hode t ht).1.continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Ici 0) := fun t ht => (hode t ht).2.continuousAt.continuousWithinAt
  have henergy : ∀ t : ℝ, 0 ≤ t → V t ^ 2 / 2 - Real.cos (X t) = -Real.cos x₀ := by
    intro t ht
    let E : ℝ → ℝ := fun s => V s ^ 2 / 2 - Real.cos (X s)
    have hEd : ∀ s ∈ Icc 0 t, HasDerivAt E 0 s := by
      intro s hs
      rcases hode s hs.1 with ⟨hXs, hVs⟩
      have h1 : HasDerivAt (fun r => V r ^ 2 / 2) (2 * V s ^ (2 - 1) * (-Real.sin (X s)) / 2) s :=
        (hVs.pow 2).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun r => Real.cos (X r)) (-Real.sin (X s) * V s) s :=
        HasDerivAt.comp (h₂ := Real.cos) s (Real.hasDerivAt_cos (X s)) hXs
      have h3 := h1.sub h2
      rwa [show 2 * V s ^ (2 - 1) * (-Real.sin (X s)) / 2 - -Real.sin (X s) * V s = 0 by ring] at h3
    have hle1 : E 0 ≤ E t := mono_on_of_hasDerivAt_nonneg (f := E) (f' := fun _ => 0) ht hEd fun _ _ => le_rfl
    have hle2 : -E 0 ≤ -E t :=
      mono_on_of_hasDerivAt_nonneg (f := fun s => -E s) (f' := fun _ => -(0 : ℝ)) ht
        (fun s hs => (hEd s hs).neg) fun _ _ => by norm_num
    have hE0 : E 0 = -Real.cos x₀ := by simp [E, hX0, hV0]
    change E t = -Real.cos x₀; linarith
  have hsin0 : 0 < Real.sin x₀ := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  by_contra hnot
  have hno : ∀ t₁ > 0, V t₁ ≠ 0 := fun t₁ ht₁ hv => hnot ⟨t₁, ht₁, hv⟩
  -- Since `V 0 = 0` and `V' 0 = -sin x₀ < 0`, `V t < 0` for small `t > 0`, hence for all `t > 0`.
  have hVsmall : ∃ t₀ > 0, V t₀ < 0 := by
    have hd0 := ((hode 0 le_rfl).2).tendsto_slope_zero_right
    have hlt0 : -Real.sin (X 0) < 0 := by rw [hX0]; linarith
    have hev := (hd0.eventually (Iio_mem_nhds hlt0)).and self_mem_nhdsWithin
    rcases hev.exists with ⟨t₀, hsl, ht₀⟩
    change 0 < t₀ at ht₀
    simp only [zero_add, hV0, sub_zero, smul_eq_mul] at hsl
    have hinv : 0 < t₀⁻¹ := inv_pos.mpr ht₀
    exact ⟨t₀, ht₀, by nlinarith⟩
  rcases hVsmall with ⟨t₀, ht₀, hVt₀⟩
  have hVneg : ∀ t > 0, V t < 0 := by
    intro t ht
    by_contra hnot'; have hge : 0 ≤ V t := not_lt.mp hnot'
    have hgt : 0 < V t := lt_of_le_of_ne hge (hno t ht).symm
    rcases le_total t₀ t with hle | hle
    · rcases intermediate_value_Icc hle (hVc.mono (fun s hs => (ht₀.trans_le hs.1).le))
        ⟨hVt₀.le, hgt.le⟩ with ⟨s, hs, hVs⟩
      exact hno s (ht₀.trans_le hs.1) hVs
    · rcases intermediate_value_Icc' hle (hVc.mono (fun s hs => (ht.trans_le hs.1).le))
        ⟨hVt₀.le, hgt.le⟩ with ⟨s, hs, hVs⟩
      exact hno s (ht.trans_le hs.1) hVs
  have hXanti : AntitoneOn X (Ici 0) := by
    intro a ha b hb hab
    have := mono_on_of_hasDerivAt_nonneg (f := fun s => -X s) (f' := fun s => -V s) hab
      (fun s hs => ((hode s (le_trans ha hs.1)).1).neg)
      (fun s hs => by
        have hs0 : 0 ≤ s := le_trans ha hs.1
        rcases eq_or_lt_of_le hs0 with rfl | hsp
        · simp [hV0]
        · linarith [hVneg s hsp])
    linarith
  have hXge : ∀ t : ℝ, 0 ≤ t → -x₀ ≤ X t := by
    intro t ht
    by_contra hnot'; have hlt : X t < -x₀ := lt_of_not_ge hnot'
    let target : ℝ := max (X t) (-(x₀ + Real.pi) / 2)
    have ht1 : X t ≤ target := le_max_left _ _
    have ht2 : target ≤ X 0 := by rw [hX0]; exact max_le (by linarith) (by linarith)
    rcases intermediate_value_Icc' ht (hXc.mono fun s hs => hs.1) ⟨ht1, ht2⟩ with ⟨s, hs, hXs⟩
    have htar_lt : target < -x₀ := max_lt hlt (by linarith)
    have htar_gt : -Real.pi < target := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hcos_lt : Real.cos target < Real.cos x₀ := by
      rw [← Real.cos_neg target]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hx0.le (by linarith) (by linarith)
    have hen := henergy s hs.1
    rw [hXs] at hen
    nlinarith [sq_nonneg (V s)]
  let g : Ici (0 : ℝ) → ℝ := fun t => X t.1
  have hgbdd : BddBelow (range g) := ⟨-x₀, by rintro _ ⟨t, rfl⟩; exact hXge t.1 t.2⟩
  let L : ℝ := ⨅ t : Ici (0 : ℝ), g t
  have hLge : -x₀ ≤ L := le_ciInf fun t => hXge t.1 t.2
  have hLle : ∀ t : ℝ, 0 ≤ t → L ≤ X t := fun t ht => ciInf_le hgbdd ⟨t, ht⟩
  have hLlt : L ≤ x₀ := by simpa [hX0] using hLle 0 le_rfl
  have hXtend : Tendsto X atTop (nhds L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_lt_of_ciInf_lt (show L < L + ε by linarith) with ⟨⟨N, hN⟩, hlt⟩
    refine ⟨N, fun t ht => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hLle t (hN.trans ht)))]
    have hle : X t ≤ X N := hXanti hN (hN.trans ht) ht
    change X N < L + ε at hlt
    linarith
  rcases eq_or_lt_of_le hLge with hLeq | hLgt
  · -- `L = -x₀`: `-sin (X t) → sin x₀ > 0`, forcing `V t → +∞`, contradicting `V t < 0`.
    have hst : Tendsto (fun t => -Real.sin (X t)) atTop (nhds (Real.sin x₀)) := by
      have h1 : Tendsto (fun t => -Real.sin (X t)) atTop (nhds (-Real.sin L)) :=
        (Real.continuous_sin.tendsto L |>.comp hXtend).neg
      rwa [← hLeq, Real.sin_neg, neg_neg] at h1
    rcases (Filter.eventually_atTop.mp
      (hst.eventually (Ioi_mem_nhds (by linarith : Real.sin x₀ / 2 < Real.sin x₀)))) with ⟨N, hN⟩
    let N' : ℝ := max N 1
    let T : ℝ := N' + 2 * (-V N' + 1) / Real.sin x₀
    have hN'0 : 0 < N' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hVN' : V N' < 0 := hVneg N' hN'0
    have hNT : N' ≤ T := by
      have : 0 ≤ 2 * (-V N' + 1) / Real.sin x₀ := div_nonneg (by linarith) hsin0.le
      linarith
    have hinc := mono_on_of_hasDerivAt_nonneg
      (f := fun s => V s - (Real.sin x₀ / 2) * s)
      (f' := fun s => -Real.sin (X s) - Real.sin x₀ / 2) hNT
      (fun s hs => ((hode s (hN'0.le.trans hs.1)).2).sub
        (hasDerivAt_lin (Real.sin x₀ / 2) s))
      (fun s hs => by linarith [hN s ((le_max_left _ _).trans hs.1)])
    have hdiff : (Real.sin x₀ / 2) * (T - N') = -V N' + 1 := by
      dsimp only [T]; field_simp [ne_of_gt hsin0]; ring
    have hVT_pos : 0 < V T := by linarith
    exact not_lt_of_ge hVT_pos.le (hVneg T (hN'0.trans_le hNT))
  · -- `-x₀ < L`: pick `N ≥ 1` with `X N < x₀`, so `|L| < x₀` and `cos L > cos x₀`, forcing `V t ≤ -c`.
    have hX1 : X 1 < x₀ := by
      have hXhalf : X (1 / 2) ≤ x₀ := by rw [← hX0]; exact hXanti (show (0 : ℝ) ≤ 0 from le_rfl) (show (1 / 2 : ℝ) ∈ Ici 0 by norm_num) (by norm_num)
      have hlt_strict : X 1 < X (1 / 2) := by
        by_contra hnot''; have hge : X (1 / 2) ≤ X 1 := not_lt.mp hnot''
        have heq : X (1 / 2) = X 1 := le_antisymm hge (hXanti (show (1 / 2 : ℝ) ∈ Ici 0 by norm_num) (show (1 : ℝ) ∈ Ici 0 by norm_num) (by norm_num))
        rcases exists_hasDerivAt_eq_slope X V (by norm_num : (1 / 2 : ℝ) < 1)
          (fun s hs => (hode s (by linarith [hs.1])).1.continuousAt.continuousWithinAt)
          (fun s hs => (hode s (by linarith [hs.1])).1) with ⟨ξ, hξ, hVξ⟩
        rw [heq, sub_self, zero_div] at hVξ
        exact ne_of_lt (hVneg ξ (by linarith [hξ.1])) hVξ
      linarith
    have hLabs : |L| < x₀ := abs_lt.mpr ⟨hLgt, (hLle 1 zero_le_one).trans_lt hX1⟩
    have hcosL : Real.cos x₀ < Real.cos L := by
      rw [← Real.cos_abs L]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg L) hxpi.le hLabs
    set δ : ℝ := Real.cos L - Real.cos x₀
    have hδ : 0 < δ := sub_pos.mpr hcosL
    have hct : Tendsto (fun t => Real.cos (X t) - Real.cos x₀) atTop (nhds δ) :=
      ((Real.continuous_cos.tendsto L).comp hXtend).sub_const _
    rcases Filter.eventually_atTop.mp (hct.eventually (Ioi_mem_nhds (half_lt_self hδ))) with ⟨N, hN⟩
    let c : ℝ := Real.sqrt δ
    have hc : 0 < c := Real.sqrt_pos.mpr hδ
    let N' : ℝ := max N 1
    have hN'0 : 0 < N' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hVle : ∀ s ≥ N', V s ≤ -c := by
      intro s hs
      have hen := henergy s (hN'0.le.trans hs)
      have hgt := hN s ((le_max_left _ _).trans hs)
      have hsq : c ^ 2 ≤ V s ^ 2 := by
        rw [Real.sq_sqrt hδ.le]; linarith
      have hVn : V s < 0 := hVneg s (hN'0.trans_le hs)
      nlinarith
    let T : ℝ := N' + (X N' + x₀ + 1) / c
    have hnum : 0 < X N' + x₀ + 1 := by linarith [hXge N' hN'0.le]
    have hNT : N' ≤ T := le_add_of_nonneg_right (div_nonneg hnum.le hc.le)
    have hdec := mono_on_of_hasDerivAt_nonneg
      (f := fun s => -X s - c * s) (f' := fun s => -V s - c) hNT
      (fun s hs => ((hode s (hN'0.le.trans hs.1)).1).neg.sub
        (hasDerivAt_lin c s))
      (fun s hs => by have := hVle s hs.1; linarith)
    have hcd : c * (T - N') = X N' + x₀ + 1 := by
      dsimp only [T]; field_simp [ne_of_gt hc]; ring
    have hXT : X T ≤ -x₀ - 1 := by linarith
    linarith [hXge T (hN'0.le.trans hNT)]

lemma pendulum_turning_point {x₀ : ℝ} (habs : |x₀| < Real.pi) (hne : x₀ ≠ 0)
    {X V : ℝ → ℝ} (hX0 : X 0 = x₀) (hV0 : V 0 = 0)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (V t) t ∧ HasDerivAt V (-Real.sin (X t)) t) :
    ∃ t₁ > 0, V t₁ = 0 := by
  rw [abs_lt] at habs
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rcases pendulum_turning_point_pos (x₀ := -x₀) (by linarith) (by linarith)
      (X := fun t => -X t) (V := fun t => -V t) (by simp [hX0]) (by simp [hV0])
      (fun t ht => ⟨(hode t ht).1.neg, by have h : HasDerivAt (fun s => -V s) (-(-Real.sin (X t))) t := (hode t ht).2.neg; rwa [show -(-Real.sin (X t)) = -Real.sin (-X t) by rw [Real.sin_neg, neg_neg]] at h⟩)
      with ⟨t₁, ht₁, hVt₁⟩
    exact ⟨t₁, ht₁, neg_eq_zero.mp hVt₁⟩
  · exact pendulum_turning_point_pos hpos habs.2 hX0 hV0 hode

lemma riccati_contradiction {x₀ : ℝ} (habs : |x₀| < Real.pi)
    {X V r r' : ℝ → ℝ} (hX0 : X 0 = x₀) (hV0 : V 0 = 0)
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (V t) t ∧ HasDerivAt V (-Real.sin (X t)) t)
    (hrd : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hrineq : ∀ t : ℝ, 0 ≤ t → r t ^ 2 + Real.cos (X t) ≤ r' t) : False := by
  by_cases hx0 : x₀ = 0
  · -- When `X ≡ 0`, `r' ≥ r^2 + 1`; differentiate `(X^2 + V^2)` first to see `X t = 0` for `t ≥ 0`.
    have hXzero : ∀ t : ℝ, 0 ≤ t → X t = 0 := by
      intro t ht
      let Q : ℝ → ℝ := fun s => Real.exp (-2 * s) * (X s ^ 2 + V s ^ 2)
      have hQd : ∀ s ∈ Icc 0 t, HasDerivAt Q
          (Real.exp (-2 * s) * (-2 * (X s ^ 2 + V s ^ 2) +
            2 * X s * V s + 2 * V s * (-Real.sin (X s)))) s := by
        intro s hs
        rcases hode s hs.1 with ⟨hXs, hVs⟩
        have he : HasDerivAt (fun τ => Real.exp (-2 * τ)) (Real.exp (-2 * s) * (-2)) s := by
          exact (hasDerivAt_lin (-2) s).exp
        have hq : HasDerivAt (fun τ => X τ ^ 2 + V τ ^ 2)
            (2 * X s * V s + 2 * V s * (-Real.sin (X s))) s := by
          exact (hasDerivAt_sq_comp hXs).add (hasDerivAt_sq_comp hVs)
        have hm := he.mul hq
        rwa [show Real.exp (-2 * s) * -2 * (X s ^ 2 + V s ^ 2) +
            Real.exp (-2 * s) * (2 * X s * V s + 2 * V s * -Real.sin (X s)) =
          Real.exp (-2 * s) * (-2 * (X s ^ 2 + V s ^ 2) +
            2 * X s * V s + 2 * V s * (-Real.sin (X s))) by ring] at hm
      have hQle : -Q 0 ≤ -Q t :=
        mono_on_of_hasDerivAt_nonneg (f := fun s => -Q s) ht (fun s hs => (hQd s hs).neg) fun s hs => by
          have hsin : |Real.sin (X s)| ≤ |X s| := Real.abs_sin_le_abs
          have hmul : |V s * (-Real.sin (X s))| ≤ |V s| * |X s| := by
            rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
          have h1 : V s * (-Real.sin (X s)) ≤ (V s ^ 2 + X s ^ 2) / 2 := by
            have := le_abs_self (V s * (-Real.sin (X s)))
            nlinarith [sq_abs (V s), sq_abs (X s), sq_nonneg (|V s| - |X s|)]
          have h2 : X s * V s ≤ (X s ^ 2 + V s ^ 2) / 2 := by nlinarith [sq_nonneg (X s - V s)]
          have hexp : 0 < Real.exp (-2 * s) := Real.exp_pos _
          nlinarith
      have hQ0 : Q 0 = 0 := by simp [Q, hX0, hx0, hV0]
      have hQt : 0 ≤ Q t := mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hQt0 : Q t = 0 := by linarith
      have hsum : X t ^ 2 + V t ^ 2 = 0 :=
        (mul_eq_zero.mp hQt0).resolve_left (ne_of_gt (Real.exp_pos _))
      nlinarith [sq_nonneg (X t), sq_nonneg (V t)]
    let A : ℝ → ℝ := fun t => Real.arctan (r t) - t
    have hAd : ∀ t ∈ Icc (0 : ℝ) 4, HasDerivAt A (r' t / (1 + r t ^ 2) - 1) t := fun t ht => by
      have h1 : HasDerivAt (fun s => Real.arctan (r s)) (1 / (1 + r t ^ 2) * r' t) t :=
        HasDerivAt.comp (h₂ := Real.arctan) t (Real.hasDerivAt_arctan (r t)) (hrd t ht.1)
      rw [one_div_mul_eq_div] at h1
      exact h1.sub (hasDerivAt_id t)
    have hAnn : ∀ t ∈ Icc (0 : ℝ) 4, 0 ≤ r' t / (1 + r t ^ 2) - 1 := fun t ht => by
      have hr1 := hrineq t ht.1
      rw [hXzero t ht.1, Real.cos_zero] at hr1
      have hden : 0 < 1 + r t ^ 2 := by positivity
      rw [sub_nonneg, le_div_iff₀ hden]; linarith
    have hAle : A 0 ≤ A 4 := mono_on_of_hasDerivAt_nonneg (by norm_num) hAd hAnn
    have hhi : Real.arctan (r 4) < Real.pi / 2 := Real.arctan_lt_pi_div_two (r 4)
    have hlo : -(Real.pi / 2) < Real.arctan (r 0) := Real.neg_pi_div_two_lt_arctan (r 0)
    dsimp only [A] at hAle
    linarith [Real.pi_le_four]
  · -- When `x₀ ≠ 0`, compare against `V = X'` on `[0, t₁]` via `Φ = V^2 r - V sin X`.
    rcases pendulum_turning_point habs hx0 hX0 hV0 hode with ⟨t₁, ht₁, hVt₁⟩
    let Φ : ℝ → ℝ := fun t => V t ^ 2 * r t + V t * (-Real.sin (X t))
    let Φ' : ℝ → ℝ := fun t =>
      V t ^ 2 * (r' t - Real.cos (X t)) + 2 * V t * (-Real.sin (X t)) * r t +
        (-Real.sin (X t)) ^ 2
    have hΦd : ∀ t : ℝ, 0 ≤ t → HasDerivAt Φ (Φ' t) t := by
      intro t ht
      rcases hode t ht with ⟨hXs, hVs⟩
      have hVp : HasDerivAt (fun s => V s ^ 2) (2 * V t * (-Real.sin (X t))) t := by
        exact hasDerivAt_sq_comp hVs
      have h1 : HasDerivAt (fun s => V s ^ 2 * r s)
          (2 * V t * (-Real.sin (X t)) * r t + V t ^ 2 * r' t) t := hVp.mul (hrd t ht)
      have hnsin : HasDerivAt (fun s => -Real.sin (X s)) (-Real.cos (X t) * V t) t := by
        have h0 : HasDerivAt (fun s => -Real.sin (X s)) (-(Real.cos (X t) * V t)) t :=
          (HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (X t)) hXs).neg
        rwa [show -(Real.cos (X t) * V t) = -Real.cos (X t) * V t by ring] at h0
      have h2 : HasDerivAt (fun s => V s * (-Real.sin (X s)))
          ((-Real.sin (X t)) * (-Real.sin (X t)) + V t * (-Real.cos (X t) * V t)) t :=
        hVs.mul hnsin
      have h3 := h1.add h2
      have heq' : 2 * V t * -Real.sin (X t) * r t + V t ^ 2 * r' t +
          (-Real.sin (X t) * -Real.sin (X t) + V t * (-Real.cos (X t) * V t)) = Φ' t := by
        dsimp only [Φ']; ring
      rwa [heq'] at h3
    have hΦnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Φ' t := by
      intro t ht
      have hri : r t ^ 2 ≤ r' t - Real.cos (X t) := by linarith [hrineq t ht]
      dsimp only [Φ']
      nlinarith [mul_le_mul_of_nonneg_left hri (sq_nonneg (V t)),
        sq_nonneg (V t * r t + (-Real.sin (X t)))]
    have hsin_ne : Real.sin x₀ ≠ 0 := by
      rw [abs_lt] at habs
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · have : 0 < Real.sin (-x₀) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at this; linarith
      · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos habs.2)
    have hΦ'0 : 0 < Φ' 0 := by
      have hsqp : 0 < Real.sin x₀ ^ 2 := sq_pos_of_ne_zero hsin_ne
      dsimp only [Φ']; rw [hV0, hX0]; linarith
    have hΦ0 : Φ 0 = 0 := by simp [Φ, hV0]
    have hΦ1 : Φ t₁ = 0 := by simp [Φ, hVt₁]
    have hpos_near : ∃ t₀ ∈ Ioo 0 t₁, 0 < Φ t₀ := by
      have hsl := (hΦd 0 le_rfl).tendsto_slope_zero_right
      have hev := (hsl.eventually (Ioi_mem_nhds hΦ'0)).and (Ioo_mem_nhdsGT ht₁)
      rcases hev.exists with ⟨t₀, hst, ht₀⟩
      simp only [zero_add, hΦ0, sub_zero, smul_eq_mul] at hst
      have hinv : 0 < t₀⁻¹ := inv_pos.mpr ht₀.1
      exact ⟨t₀, ht₀, by nlinarith⟩
    rcases hpos_near with ⟨t₀, ht₀, hΦt₀⟩
    have hle : Φ t₀ ≤ Φ t₁ :=
      mono_on_of_hasDerivAt_nonneg ht₀.2.le (fun t ht => hΦd t (ht₀.1.le.trans ht.1))
        (fun t ht => hΦnn t (ht₀.1.le.trans ht.1))
    linarith

/-! ### 9. Characteristic matching and nonexistence of a conjugate optical function -/

lemma exists_non_pi_crit {h : ℝ → ℝ} (hper : ∀ a : ℝ, h (a + 2 * Real.pi) = h a)
    (hd : ∀ a : ℝ, DifferentiableAt ℝ h a) :
    ∃ x₀ : ℝ, |x₀| < Real.pi ∧ deriv h x₀ = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun a => (hd a).continuousAt
  have hperZ : ∀ (a : ℝ) (k : ℤ), h (a + (k : ℝ) * (2 * Real.pi)) = h a := by
    intro a k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have he : a + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (a + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [he, hper, ih]
    | pred n ih =>
      have he : a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          a + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper, he, ih]
  have hglob : ∀ a : ℝ, ∃ b ∈ Icc 0 (2 * Real.pi), h b = h a := by
    intro a
    let k : ℤ := ⌊a / (2 * Real.pi)⌋
    have h1 := (le_div_iff₀ (by linarith : 0 < 2 * Real.pi)).mp (Int.floor_le (a / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ (by linarith : 0 < 2 * Real.pi)).mp
      (Int.lt_floor_add_one (a / (2 * Real.pi)))
    refine ⟨a + ((-k : ℤ) : ℝ) * (2 * Real.pi), ⟨by push_cast; linarith, by push_cast; linarith⟩,
      hperZ a (-k)⟩
  have hneI : (Icc 0 (2 * Real.pi)).Nonempty := ⟨0, ⟨le_rfl, by linarith⟩⟩
  rcases isCompact_Icc.exists_isMaxOn hneI hc.continuousOn with ⟨a₁, ha₁, hmax⟩
  rcases isCompact_Icc.exists_isMinOn hneI hc.continuousOn with ⟨a₂, ha₂, hmin⟩
  have hd1 : deriv h a₁ = 0 := by
    refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun a => ?_)
    rcases hglob a with ⟨b, hb, hba⟩; rw [← hba]; exact hmax hb
  have hd2 : deriv h a₂ = 0 := by
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun a => ?_)
    rcases hglob a with ⟨b, hb, hba⟩; rw [← hba]; exact hmin hb
  have hshift : ∀ a ∈ Icc 0 (2 * Real.pi), a ≠ Real.pi → deriv h a = 0 →
      ∃ x₀ : ℝ, |x₀| < Real.pi ∧ deriv h x₀ = 0 := by
    intro a ha hne hda
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, abs_lt.mpr ⟨by linarith [ha.1], hlt⟩, hda⟩
    · refine ⟨a - 2 * Real.pi, abs_lt.mpr ⟨by linarith, by linarith [ha.2]⟩, ?_⟩
      have hfd : HasDerivAt h (deriv h a) a := (hd a).hasDerivAt
      have hcomp : HasDerivAt (fun s => h (s + 2 * Real.pi)) (deriv h a) (a - 2 * Real.pi) := by
        have hsh : HasDerivAt (fun s : ℝ => s + 2 * Real.pi) 1 (a - 2 * Real.pi) :=
          (hasDerivAt_id (a - 2 * Real.pi)).add_const (2 * Real.pi)
        have hfda : HasDerivAt h (deriv h a) ((a - 2 * Real.pi) + 2 * Real.pi) := by
          simpa only [sub_add_cancel] using hfd
        have hc0 : HasDerivAt (fun s => h (s + 2 * Real.pi)) (deriv h a * 1) (a - 2 * Real.pi) :=
          HasDerivAt.comp (h₂ := h) (a - 2 * Real.pi) hfda hsh
        rwa [mul_one] at hc0
      have heq : (fun s => h (s + 2 * Real.pi)) = h := funext hper
      rw [heq] at hcomp
      rw [hcomp.deriv, hda]
  by_cases heq : h a₁ = h a₂
  · have hconst : ∀ a : ℝ, h a = h a₁ := fun a => by
      rcases hglob a with ⟨b, hb, hba⟩
      rw [← hba]; exact le_antisymm (hmax hb) (heq ▸ hmin hb)
    exact ⟨0, by simpa using hpi, by rw [show h = fun _ => h a₁ from funext hconst]; simp⟩
  · by_cases h1 : a₁ ≠ Real.pi
    · exact hshift a₁ ha₁ h1 hd1
    · replace h1 : a₁ = Real.pi := not_ne_iff.mp h1
      have h2 : a₂ ≠ Real.pi := fun h2 => heq (by rw [h1, h2])
      exact hshift a₂ ha₂ h2 hd2

lemma gronwall_pair_zero {T M : ℝ} (hT : 0 ≤ T)
    {a b a' b' : ℝ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (had : ∀ t ∈ Icc 0 T, HasDerivAt a (a' t) t)
    (hbd : ∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t)
    (habnd : ∀ t ∈ Icc 0 T, |a' t| ≤ 2 * M ^ 2 * (|a t| + |b t|))
    (hbbnd : ∀ t ∈ Icc 0 T, |b' t| ≤ 2 * M ^ 2 * (|a t| + |b t|)) :
    a T = 0 ∧ b T = 0 := by
  let K : ℝ := 8 * M ^ 2
  let G : ℝ → ℝ := fun t => Real.exp (-K * t) * (a t ^ 2 + b t ^ 2)
  let G' : ℝ → ℝ := fun t =>
    Real.exp (-K * t) * (-K * (a t ^ 2 + b t ^ 2) + 2 * a t * a' t + 2 * b t * b' t)
  have hGd : ∀ t ∈ Icc 0 T, HasDerivAt G (G' t) t := fun t ht => by
    have he : HasDerivAt (fun s => Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t :=
      (hasDerivAt_lin (-K) t).exp
    have hq : HasDerivAt (fun s => a s ^ 2 + b s ^ 2) (2 * a t * a' t + 2 * b t * b' t) t :=
      (hasDerivAt_sq_comp (had t ht)).add (hasDerivAt_sq_comp (hbd t ht))
    have hm := he.mul hq
    have heq' : Real.exp (-K * t) * -K * (a t ^ 2 + b t ^ 2) +
        Real.exp (-K * t) * (2 * a t * a' t + 2 * b t * b' t) = G' t := by
      dsimp only [G']; ring
    rwa [heq'] at hm
  have hGle : -G 0 ≤ -G T :=
    mono_on_of_hasDerivAt_nonneg (f := fun t => -G t) hT (fun t ht => (hGd t ht).neg) fun t ht => by
      have h1 : a t * a' t ≤ |a t| * |a' t| := by rw [← abs_mul]; exact le_abs_self _
      have h2 : b t * b' t ≤ |b t| * |b' t| := by rw [← abs_mul]; exact le_abs_self _
      have h3 : |a t| * |a' t| ≤ |a t| * (2 * M ^ 2 * (|a t| + |b t|)) :=
        mul_le_mul_of_nonneg_left (habnd t ht) (abs_nonneg _)
      have h4 : |b t| * |b' t| ≤ |b t| * (2 * M ^ 2 * (|a t| + |b t|)) :=
        mul_le_mul_of_nonneg_left (hbbnd t ht) (abs_nonneg _)
      have h5 : (|a t| + |b t|) ^ 2 ≤ 2 * (a t ^ 2 + b t ^ 2) := by
        nlinarith [sq_abs (a t), sq_abs (b t), sq_nonneg (|a t| - |b t|)]
      have hsum : 2 * a t * a' t + 2 * b t * b' t ≤ K * (a t ^ 2 + b t ^ 2) := by
        dsimp only [K]; nlinarith [sq_nonneg M]
      have hexp : 0 < Real.exp (-K * t) := Real.exp_pos _
      dsimp only [G']; nlinarith
  have hG0 : G 0 = 0 := by simp [G, ha0, hb0]
  have hGT : 0 ≤ G T := mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hGT0 : G T = 0 := by linarith
  have hab0 : a T ^ 2 + b T ^ 2 = 0 :=
    (mul_eq_zero.mp hGT0).resolve_left (ne_of_gt (Real.exp_pos _))
  exact ⟨by nlinarith [sq_nonneg (a T), sq_nonneg (b T)],
         by nlinarith [sq_nonneg (a T), sq_nonneg (b T)]⟩

lemma quad_step_bound {M v p q0 q a b c1 c2 c3 : ℝ} (hM : 1 ≤ M)
    (ha : a = p + v) (hb : b = q - q0)
    (hvp : |v - p| ≤ M) (hqq : |q0 + q| ≤ M)
    (hc1 : |c1| ≤ M) (hc2 : |c2| ≤ M) (hc3 : |c3| ≤ M) :
    |((v ^ 2 - p ^ 2 + q0 ^ 2 - q ^ 2) / 2) * c1 + a * c2 + b * c3| ≤
      2 * M ^ 2 * (|a| + |b|) := by
  have hfac : (v ^ 2 - p ^ 2 + q0 ^ 2 - q ^ 2) / 2 = (a * (v - p) - b * (q0 + q)) / 2 := by
    rw [ha, hb]; ring
  have hd : |(v ^ 2 - p ^ 2 + q0 ^ 2 - q ^ 2) / 2| ≤ M * (|a| + |b|) := by
    rw [hfac, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have h1 : |a * (v - p) - b * (q0 + q)| ≤ |a| * |v - p| + |b| * |q0 + q| := by
      simpa only [abs_mul] using abs_sub (a * (v - p)) (b * (q0 + q))
    have h2 : |a| * |v - p| ≤ |a| * M := mul_le_mul_of_nonneg_left hvp (abs_nonneg _)
    have h3 : |b| * |q0 + q| ≤ |b| * M := mul_le_mul_of_nonneg_left hqq (abs_nonneg _)
    nlinarith [abs_nonneg a, abs_nonneg b]
  have ht1 := abs_add_le (((v ^ 2 - p ^ 2 + q0 ^ 2 - q ^ 2) / 2) * c1 + a * c2) (b * c3)
  have ht2 := abs_add_le (((v ^ 2 - p ^ 2 + q0 ^ 2 - q ^ 2) / 2) * c1) (a * c2)
  rw [abs_mul] at ht1 ht2
  rw [abs_mul] at ht2
  have hm1 : |(v ^ 2 - p ^ 2 + q0 ^ 2 - q ^ 2) / 2| * |c1| ≤ M ^ 2 * (|a| + |b|) := by
    calc _ ≤ (M * (|a| + |b|)) * M := mul_le_mul hd hc1 (abs_nonneg _) (mul_nonneg (by linarith) (add_nonneg (abs_nonneg a) (abs_nonneg b)))
      _ = M ^ 2 * (|a| + |b|) := by ring
  have hm2 : |a| * |c2| ≤ |a| * M := mul_le_mul_of_nonneg_left hc2 (abs_nonneg _)
  have hm3 : |b| * |c3| ≤ |b| * M := mul_le_mul_of_nonneg_left hc3 (abs_nonneg _)
  have hMsq : M ≤ M ^ 2 := by nlinarith
  nlinarith [abs_nonneg a, abs_nonneg b]

lemma no_conjugate_optical :
    ¬ ∃ v : Spacetime → ℝ, IsConjugateOpticalFunction (3 + 1) Spacetime gLor Set.univ uOpt v := by
  rintro ⟨v, ⟨hvs, hvnull⟩, hvconj⟩
  let w : E4 → ℝ := fun x => -v (proj x)
  have hvc : ContDiff ℝ (⊤ : ℕ∞) (v ∘ proj) :=
    contDiffOn_univ.mp ((contMDiffOn_iff_comp_proj isOpen_univ).mp hvs)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hvc.neg
  have hws_and_eik : ∀ x : E4,
      0 < pderiv 1 w x ∧
      2 * pderiv 0 w x * pderiv 1 w x + potH (x.ofLp 2) * (pderiv 1 w x) ^ 2 =
        (pderiv 2 w x) ^ 2 + (pderiv 3 w x) ^ 2 := by
    intro x
    rcases hvnull (proj x) trivial with ⟨wv, hwvg, _, hwv0⟩
    have hmd : MDifferentiableAt (𝓡 (3 + 1)) 𝓘(ℝ) v (proj x) :=
      (hvs.contMDiffAt Filter.univ_mem).mdifferentiableAt (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))
    have hgrad : ∀ i : Fin 4, gForm (x.ofLp 2) wv (basis4 i) = -pderiv i w x := by
      intro i
      have hg := hwvg (basis4 i)
      rw [gLor_proj, mfderiv_eq_fderiv_comp_proj hmd] at hg
      have hneg : fderiv ℝ w x = -fderiv ℝ (v ∘ proj) x :=
        ((hvc.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt.hasFDerivAt.neg).fderiv
      have hn : pderiv i w x = -(fderiv ℝ (v ∘ proj) x (basis4 i)) := by
        dsimp only [pderiv]; rw [hneg]; rfl
      rw [hn, ← hg, neg_neg]; rfl
    let z : E4 := wv
    have hg0 : gForm (x.ofLp 2) z (basis4 0) = -pderiv 0 w x := hgrad 0
    have hg1 : gForm (x.ofLp 2) z (basis4 1) = -pderiv 1 w x := hgrad 1
    have hg2 : gForm (x.ofLp 2) z (basis4 2) = -pderiv 2 w x := hgrad 2
    have hg3 : gForm (x.ofLp 2) z (basis4 3) = -pderiv 3 w x := hgrad 3
    dsimp only [basis4] at hg0 hg1 hg2 hg3
    rw [gForm_apply] at hg0 hg1 hg2 hg3
    simp only [vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3] at hg0 hg1 hg2 hg3
    have hlt : gLor (proj x) wv (vec4 0 1 0 0) < 0 :=
      hvconj (proj x) trivial (vec4 0 1 0 0) wv (isGradientAt_uOpt x) hwvg
    rw [gLor_proj] at hlt hwv0
    change gForm (x.ofLp 2) z (vec4 0 1 0 0) < 0 at hlt
    change gForm (x.ofLp 2) z z = 0 at hwv0
    rw [gForm_apply] at hlt hwv0
    simp only [vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3] at hlt
    have hwv_0 : z.ofLp 0 = pderiv 1 w x := by linarith
    have hwv_1 : z.ofLp 1 = pderiv 0 w x + potH (x.ofLp 2) * pderiv 1 w x := by rw [hwv_0] at hg0; linarith
    have hwv_2 : z.ofLp 2 = -pderiv 2 w x := by linarith
    have hwv_3 : z.ofLp 3 = -pderiv 3 w x := by linarith
    refine ⟨by linarith, ?_⟩
    rw [hwv_0, hwv_1, hwv_2, hwv_3] at hwv0
    linarith
  have hws : ∀ x : E4, 0 < pderiv 1 w x := fun x => (hws_and_eik x).1
  have heik : ∀ x : E4,
      2 * pderiv 0 w x * pderiv 1 w x + potH (x.ofLp 2) * (pderiv 1 w x) ^ 2 =
        (pderiv 2 w x) ^ 2 + (pderiv 3 w x) ^ 2 := fun x => (hws_and_eik x).2
  rcases eikonal_transport hw hws heik with
    ⟨pf, qf, rf, hpf_zero, hpf, hqf, hrf, hWp, hWq, hWr⟩
  let dirW : (E4 → ℝ) → E4 → ℝ := fun f x =>
    pderiv 0 f x + ((pf x ^ 2 + qf x ^ 2 + potH (x.ofLp 2)) / 2) * pderiv 1 f x -
      pf x * pderiv 2 f x - qf x * pderiv 3 f x
  -- Find `x₀ ∈ (-π, π)` with `pf (vec4 0 0 x₀ 0) = 0`.
  let hslice : ℝ → ℝ := fun a => w (vec4 0 0 a 0)
  have hslice_der : ∀ a : ℝ, HasDerivAt hslice (pderiv 2 w (vec4 0 0 a 0)) a := fun a => by
    have hγ : HasDerivAt (fun s : ℝ => vec4 0 0 s 0) (vec4 0 0 1 0) a :=
      hasDerivAt_vec4 (hasDerivAt_const a 0) (hasDerivAt_const a 0)
        (hasDerivAt_id a) (hasDerivAt_const a 0)
    have hc := hasDerivAt_comp_e4 ((hw.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt) hγ
    simp only [vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3, zero_mul, one_mul, zero_add, add_zero] at hc
    exact hc
  have hslice_per : ∀ a : ℝ, hslice (a + 2 * Real.pi) = hslice a := fun a => by
    dsimp only [hslice, w]
    have heq : vec4 0 0 (a + 2 * Real.pi) 0 = vec4 0 0 a 0 + latVec 1 0 := by
      apply e4_ext <;> simp [latVec, vec4]
    rw [heq, proj_add_latVec]
  rcases exists_non_pi_crit hslice_per (fun a => (hslice_der a).differentiableAt) with
    ⟨x₀, hx₀, hdx₀⟩
  have hpf0 : pf (vec4 0 0 x₀ 0) = 0 := by
    rw [(hslice_der x₀).deriv] at hdx₀
    exact hpf_zero _ hdx₀
  rcases pendulum_global x₀ with ⟨X, V, hX0, hV0, hode⟩
  have hXc : ContinuousOn X (Ici 0) := fun t ht => (hode t ht).1.continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Ici 0) := fun t ht => (hode t ht).2.continuousAt.continuousWithinAt
  let q₀ : ℝ := qf (vec4 0 0 x₀ 0)
  let σ : ℝ → ℝ := fun τ =>
    if 0 ≤ τ then (V τ ^ 2 + q₀ ^ 2 + potH (X τ)) / 2 else (q₀ ^ 2 + potH x₀) / 2
  have hσc : Continuous σ := by
    have hR : ContinuousOn σ (Ici 0) :=
      ((((hVc.pow 2).add continuousOn_const).add
        (contDiff_potH.continuous.comp_continuousOn hXc)).div_const (2 : ℝ)).congr
        fun τ hτ => if_pos (show 0 ≤ τ from hτ)
    have hL : ContinuousOn σ (Iic 0) :=
      (continuousOn_const (c := (q₀ ^ 2 + potH x₀) / 2)).congr fun τ hτ => by
        rcases eq_or_lt_of_le (show τ ≤ 0 from hτ) with rfl | hlt
        · simp [σ, hX0, hV0]
        · exact if_neg (not_le_of_gt hlt)
    rw [continuous_iff_isClosed]
    intro K hK
    rcases continuousOn_iff_isClosed.mp hR K hK with ⟨C₁, hC₁, he₁⟩
    rcases continuousOn_iff_isClosed.mp hL K hK with ⟨C₂, hC₂, he₂⟩
    have heq : σ ⁻¹' K = (C₁ ∩ Ici 0) ∪ (C₂ ∩ Iic 0) := by
      ext τ; rcases le_total 0 τ with h0 | h0
      · have h1 := Set.ext_iff.mp he₁ τ
        simp only [mem_inter_iff, mem_preimage, mem_union, mem_Ici, mem_Iic] at h1 ⊢
        refine ⟨fun hk => Or.inl (h1.mp ⟨hk, h0⟩), ?_⟩
        rintro (hc | hc)
        · exact (h1.mpr hc).1
        · have h2 := Set.ext_iff.mp he₂ τ; exact (h2.mpr hc).1
      · have h2 := Set.ext_iff.mp he₂ τ
        simp only [mem_inter_iff, mem_preimage, mem_union, mem_Ici, mem_Iic] at h2 ⊢
        refine ⟨fun hk => Or.inr (h2.mp ⟨hk, h0⟩), ?_⟩
        rintro (hc | hc)
        · have h1 := Set.ext_iff.mp he₁ τ; exact (h1.mpr hc).1
        · exact (h2.mpr hc).1
    rw [heq]
    exact (hC₁.inter isClosed_Ici).union (hC₂.inter isClosed_Iic)
  let S : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, σ τ
  have hSd : ∀ t : ℝ, 0 ≤ t → HasDerivAt S ((V t ^ 2 + q₀ ^ 2 + potH (X t)) / 2) t := by
    intro t ht
    have h := intervalIntegral.integral_hasDerivAt_right
      (hσc.intervalIntegrable 0 t) (hσc.stronglyMeasurableAtFilter _ _) hσc.continuousAt
    simpa [σ, if_pos ht] using h
  let Γ : ℝ → E4 := fun t => vec4 t (S t) (X t) (-q₀ * t)
  have hΓ0 : Γ 0 = vec4 0 0 x₀ 0 := by simp [Γ, S, hX0]
  let Γ' : ℝ → E4 := fun t => vec4 1 ((V t ^ 2 + q₀ ^ 2 + potH (X t)) / 2) (V t) (-q₀)
  have hΓd : ∀ t : ℝ, 0 ≤ t → HasDerivAt Γ (Γ' t) t := fun t ht =>
    hasDerivAt_vec4 (hasDerivAt_id t) (hSd t ht) (hode t ht).1
      (hasDerivAt_lin (-q₀) t)
  -- Grönwall uniqueness on `[0, T]` gives `pf (Γ t) = -V t` and `qf (Γ t) = q₀` for all `t ≥ 0`.
  have hmatch : ∀ T : ℝ, 0 ≤ T → pf (Γ T) = -V T ∧ qf (Γ T) = q₀ := by
    intro T hT
    let a : ℝ → ℝ := fun t => pf (Γ t) + V t
    let b : ℝ → ℝ := fun t => qf (Γ t) - q₀
    have hΓc : ContinuousOn Γ (Icc 0 T) :=
      fun t ht => (hΓd t ht.1).continuousAt.continuousWithinAt
    let Bfn : ℝ → ℝ := fun t =>
      1 + |V t| + |pf (Γ t)| + |q₀| + |qf (Γ t)| +
      |pderiv 1 pf (Γ t)| + |pderiv 2 pf (Γ t)| + |pderiv 3 pf (Γ t)| +
      |pderiv 1 qf (Γ t)| + |pderiv 2 qf (Γ t)| + |pderiv 3 qf (Γ t)|
    have hBc : ContinuousOn Bfn (Icc 0 T) := by
      have hp1 := (contDiff_pderiv 1 hpf).continuous.comp_continuousOn hΓc
      have hp2 := (contDiff_pderiv 2 hpf).continuous.comp_continuousOn hΓc
      have hp3 := (contDiff_pderiv 3 hpf).continuous.comp_continuousOn hΓc
      have hq1 := (contDiff_pderiv 1 hqf).continuous.comp_continuousOn hΓc
      have hq2 := (contDiff_pderiv 2 hqf).continuous.comp_continuousOn hΓc
      have hq3 := (contDiff_pderiv 3 hqf).continuous.comp_continuousOn hΓc
      exact ((((((((((continuousOn_const.add (hVc.mono fun s hs => hs.1).abs).add
        (hpf.continuous.comp_continuousOn hΓc).abs).add continuousOn_const).add
        (hqf.continuous.comp_continuousOn hΓc).abs).add hp1.abs).add hp2.abs).add hp3.abs).add
        hq1.abs).add hq2.abs).add hq3.abs)
    rcases isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hT⟩⟩ hBc with ⟨tm, htm, hBmax⟩
    let M : ℝ := Bfn tm
    have hMpos : 1 ≤ M := by
      have hle : Bfn 0 ≤ M := hBmax ⟨le_rfl, hT⟩
      have hge : 1 ≤ Bfn 0 := by
        dsimp only [Bfn]
        linarith [abs_nonneg (V 0), abs_nonneg (pf (Γ 0)), abs_nonneg q₀, abs_nonneg (qf (Γ 0)),
          abs_nonneg (pderiv 1 pf (Γ 0)), abs_nonneg (pderiv 2 pf (Γ 0)),
          abs_nonneg (pderiv 3 pf (Γ 0)), abs_nonneg (pderiv 1 qf (Γ 0)),
          abs_nonneg (pderiv 2 qf (Γ 0)), abs_nonneg (pderiv 3 qf (Γ 0))]
      exact hge.trans hle
    let a' : ℝ → ℝ := fun t =>
      ((V t ^ 2 - pf (Γ t) ^ 2 + q₀ ^ 2 - qf (Γ t) ^ 2) / 2) * pderiv 1 pf (Γ t) +
        a t * pderiv 2 pf (Γ t) + b t * pderiv 3 pf (Γ t)
    let b' : ℝ → ℝ := fun t =>
      ((V t ^ 2 - pf (Γ t) ^ 2 + q₀ ^ 2 - qf (Γ t) ^ 2) / 2) * pderiv 1 qf (Γ t) +
        a t * pderiv 2 qf (Γ t) + b t * pderiv 3 qf (Γ t)
    have had : ∀ t ∈ Icc 0 T, HasDerivAt a (a' t) t := fun t ht => by
      have hp := hasDerivAt_comp_e4 ((hpf.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt) (hΓd t ht.1)
      have hv := (hode t ht.1).2
      have hwp : pderiv 0 pf (Γ t) + ((pf (Γ t) ^ 2 + qf (Γ t) ^ 2 + potH (X t)) / 2) *
          pderiv 1 pf (Γ t) - pf (Γ t) * pderiv 2 pf (Γ t) - qf (Γ t) * pderiv 3 pf (Γ t) =
          Real.sin (X t) := hWp (Γ t)
      have hsum := hp.add hv
      have heq' : (Γ' t).ofLp 0 * pderiv 0 pf (Γ t) + (Γ' t).ofLp 1 * pderiv 1 pf (Γ t) +
          (Γ' t).ofLp 2 * pderiv 2 pf (Γ t) + (Γ' t).ofLp 3 * pderiv 3 pf (Γ t) +
          -Real.sin (X t) = a' t := by
        change 1 * pderiv 0 pf (Γ t) + ((V t ^ 2 + q₀ ^ 2 + potH (X t)) / 2) * pderiv 1 pf (Γ t) +
          V t * pderiv 2 pf (Γ t) + (-q₀) * pderiv 3 pf (Γ t) + -Real.sin (X t) =
          ((V t ^ 2 - pf (Γ t) ^ 2 + q₀ ^ 2 - qf (Γ t) ^ 2) / 2) * pderiv 1 pf (Γ t) +
          (pf (Γ t) + V t) * pderiv 2 pf (Γ t) + (qf (Γ t) - q₀) * pderiv 3 pf (Γ t)
        linarith
      rwa [heq'] at hsum
    have hbd : ∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t := fun t ht => by
      have hq := hasDerivAt_comp_e4 ((hqf.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt) (hΓd t ht.1)
      have hwq : pderiv 0 qf (Γ t) + ((pf (Γ t) ^ 2 + qf (Γ t) ^ 2 + potH (X t)) / 2) *
          pderiv 1 qf (Γ t) - pf (Γ t) * pderiv 2 qf (Γ t) - qf (Γ t) * pderiv 3 qf (Γ t) = 0 :=
        hWq (Γ t)
      have hsum := hq.sub_const q₀
      have heq' : (Γ' t).ofLp 0 * pderiv 0 qf (Γ t) + (Γ' t).ofLp 1 * pderiv 1 qf (Γ t) +
          (Γ' t).ofLp 2 * pderiv 2 qf (Γ t) + (Γ' t).ofLp 3 * pderiv 3 qf (Γ t) = b' t := by
        change 1 * pderiv 0 qf (Γ t) + ((V t ^ 2 + q₀ ^ 2 + potH (X t)) / 2) * pderiv 1 qf (Γ t) +
          V t * pderiv 2 qf (Γ t) + (-q₀) * pderiv 3 qf (Γ t) =
          ((V t ^ 2 - pf (Γ t) ^ 2 + q₀ ^ 2 - qf (Γ t) ^ 2) / 2) * pderiv 1 qf (Γ t) +
          (pf (Γ t) + V t) * pderiv 2 qf (Γ t) + (qf (Γ t) - q₀) * pderiv 3 qf (Γ t)
        linarith
      rwa [heq'] at hsum
    have hbounds : ∀ t ∈ Icc 0 T,
        |a' t| ≤ 2 * M ^ 2 * (|a t| + |b t|) ∧ |b' t| ≤ 2 * M ^ 2 * (|a t| + |b t|) := by
      intro t ht
      have hBt : Bfn t ≤ M := hBmax ht
      have h0 := abs_nonneg (V t); have h1 := abs_nonneg (pf (Γ t))
      have h2 := abs_nonneg q₀; have h3 := abs_nonneg (qf (Γ t))
      have h4 := abs_nonneg (pderiv 1 pf (Γ t)); have h5 := abs_nonneg (pderiv 2 pf (Γ t))
      have h6 := abs_nonneg (pderiv 3 pf (Γ t)); have h7 := abs_nonneg (pderiv 1 qf (Γ t))
      have h8 := abs_nonneg (pderiv 2 qf (Γ t)); have h9 := abs_nonneg (pderiv 3 qf (Γ t))
      have hvp : |V t - pf (Γ t)| ≤ M := by
        have := abs_sub (V t) (pf (Γ t)); dsimp only [Bfn] at hBt; linarith
      have hqq : |q₀ + qf (Γ t)| ≤ M := by
        have := abs_add_le q₀ (qf (Γ t)); dsimp only [Bfn] at hBt; linarith
      dsimp only [Bfn] at hBt
      exact ⟨quad_step_bound hMpos rfl rfl hvp hqq (by linarith) (by linarith) (by linarith),
             quad_step_bound hMpos rfl rfl hvp hqq (by linarith) (by linarith) (by linarith)⟩
    have ha00 : a 0 = 0 := by change pf (Γ 0) + V 0 = 0; rw [hΓ0, hpf0, hV0, add_zero]
    have hb00 : b 0 = 0 := by change qf (Γ 0) - q₀ = 0; rw [hΓ0, sub_self]
    rcases gronwall_pair_zero hT ha00 hb00 had hbd
      (fun t ht => (hbounds t ht).1) (fun t ht => (hbounds t ht).2) with ⟨haT, hbT⟩
    exact ⟨by change pf (Γ T) + V T = 0 at haT; linarith,
           by change qf (Γ T) - q₀ = 0 at hbT; linarith⟩
  -- Along `Γ`, `r(t) = rf (Γ t)` obeys `r'(t) = dirW rf (Γ t) ≥ r(t)^2 + cos (X t)`.
  have hrd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => rf (Γ s)) (dirW rf (Γ t)) t := by
    intro t ht
    rcases hmatch t ht with ⟨hp, hq⟩
    have hc := hasDerivAt_comp_e4 ((hrf.differentiable (by intro h; exact ENat.top_ne_zero (WithTop.coe_eq_zero.mp h))).differentiableAt) (hΓd t ht)
    have heq' : (Γ' t).ofLp 0 * pderiv 0 rf (Γ t) + (Γ' t).ofLp 1 * pderiv 1 rf (Γ t) +
        (Γ' t).ofLp 2 * pderiv 2 rf (Γ t) + (Γ' t).ofLp 3 * pderiv 3 rf (Γ t) = dirW rf (Γ t) := by
      change 1 * pderiv 0 rf (Γ t) + ((V t ^ 2 + q₀ ^ 2 + potH (X t)) / 2) * pderiv 1 rf (Γ t) +
        V t * pderiv 2 rf (Γ t) + (-q₀) * pderiv 3 rf (Γ t) =
        pderiv 0 rf (Γ t) + ((pf (Γ t) ^ 2 + qf (Γ t) ^ 2 + potH (X t)) / 2) * pderiv 1 rf (Γ t) -
        pf (Γ t) * pderiv 2 rf (Γ t) - qf (Γ t) * pderiv 3 rf (Γ t)
      rw [hp, hq]; ring
    rwa [heq'] at hc
  have hrineq : ∀ t : ℝ, 0 ≤ t → (rf (Γ t)) ^ 2 + Real.cos (X t) ≤ dirW rf (Γ t) := by
    intro t ht
    exact hWr (Γ t)
  exact riccati_contradiction hx₀ hX0 hV0 hode hrd hrineq

end

end OMA.P_mo_456561

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456561.main) := by
  intro hmain
  exact OMA.P_mo_456561.no_conjugate_optical
    (hmain 3 (by norm_num) OMA.P_mo_456561.Spacetime
      OMA.P_mo_456561.gLor OMA.P_mo_456561.τLor
      OMA.P_mo_456561.isLorentzian_gLor
      OMA.P_mo_456561.isTimeOrientation_τLor
      OMA.P_mo_456561.isGloballyHyperbolic_gLor
      Set.univ isOpen_univ Set.univ_nonempty
      OMA.P_mo_456561.uOpt OMA.P_mo_456561.isOptical_uOpt)
