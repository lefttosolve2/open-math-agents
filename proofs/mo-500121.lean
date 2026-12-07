import OMAStatements.S_mo_500121
import Mathlib

/-!
# Proof of mo-500121

Disproves the claim in dimension `d = 3`. Given any countable set `D` of unit
vectors in `ℝ³`, picks a real `t` so `e₂ = (1, t, t^2) / √(1 + t^2 + t^4)` is
non-orthogonal to every vector in `D`, extends `e₂` explicitly to an orthonormal
basis `(e₁, e₂, e₃)`, and considers the strictly convex compact body
`K = {p | √(x^2 + y^4) + x^2 + y^2 + (z - 1/2)^2 ≤ 1/4}` in `(e₁, e₂, e₃)`
coordinates. Every direction in `D` exposes a point with `(x, y) ≠ (0, 0)`,
where `K` has a unique supporting plane; yet `-e₃` exposes `0`, which is also
supported by `(e₁ - e₃) / √2`.
-/

namespace OMA.P_mo_500121

open OMA.S_mo_500121

abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def mkE3 (a b c : ℝ) : E3 :=
  a • EuclideanSpace.single 0 (1 : ℝ) +
    b • EuclideanSpace.single 1 (1 : ℝ) +
    c • EuclideanSpace.single 2 (1 : ℝ)

@[simp]
private lemma mkE3_apply_0 (a b c : ℝ) : mkE3 a b c 0 = a := by
  simp [mkE3]

@[simp]
private lemma mkE3_apply_1 (a b c : ℝ) : mkE3 a b c 1 = b := by
  simp [mkE3]

@[simp]
private lemma mkE3_apply_2 (a b c : ℝ) : mkE3 a b c 2 = c := by
  simp [mkE3]

private lemma inner_E3 (p q : E3) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_eq_sum (p q : E3) : (∑ i : Fin 3, p i * q i) = inner ℝ p q := by
  rw [inner_E3, Fin.sum_univ_three]

noncomputable def e1 (t : ℝ) : E3 :=
  (1 / Real.sqrt (1 + t ^ 2)) • mkE3 (-t) 1 0

noncomputable def e2 (t : ℝ) : E3 :=
  (1 / Real.sqrt (1 + t ^ 2 + t ^ 4)) • mkE3 1 t (t ^ 2)

noncomputable def e3 (t : ℝ) : E3 :=
  (1 / Real.sqrt ((1 + t ^ 2) * (1 + t ^ 2 + t ^ 4))) • mkE3 (t ^ 2) (t ^ 3) (-(1 + t ^ 2))

private lemma pos_1_t2 (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
private lemma pos_1_t2_t4 (t : ℝ) : 0 < 1 + t ^ 2 + t ^ 4 := by positivity

lemma inner_e1_e1 (t : ℝ) : inner ℝ (e1 t) (e1 t) = 1 := by
  have h1 : 0 < 1 + t ^ 2 := pos_1_t2 t
  rw [inner_E3]
  simp only [e1, PiLp.smul_apply, smul_eq_mul, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1.le
  field_simp
  nlinarith

private lemma inner_e2_e2 (t : ℝ) : inner ℝ (e2 t) (e2 t) = 1 := by
  have h2 : 0 < 1 + t ^ 2 + t ^ 4 := pos_1_t2_t4 t
  rw [inner_E3]
  simp only [e2, PiLp.smul_apply, smul_eq_mul, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  have hs : Real.sqrt (1 + t ^ 2 + t ^ 4) ^ 2 = 1 + t ^ 2 + t ^ 4 := Real.sq_sqrt h2.le
  field_simp
  nlinarith

lemma inner_e3_e3 (t : ℝ) : inner ℝ (e3 t) (e3 t) = 1 := by
  have h1 : 0 < 1 + t ^ 2 := pos_1_t2 t
  have h2 : 0 < 1 + t ^ 2 + t ^ 4 := pos_1_t2_t4 t
  have h12 : 0 < (1 + t ^ 2) * (1 + t ^ 2 + t ^ 4) := mul_pos h1 h2
  rw [inner_E3]
  simp only [e3, PiLp.smul_apply, smul_eq_mul, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  have hs : Real.sqrt ((1 + t ^ 2) * (1 + t ^ 2 + t ^ 4)) ^ 2 = (1 + t ^ 2) * (1 + t ^ 2 + t ^ 4) :=
    Real.sq_sqrt h12.le
  field_simp
  nlinarith

lemma inner_e1_e2 (t : ℝ) : inner ℝ (e1 t) (e2 t) = 0 := by
  rw [inner_E3]
  simp only [e1, e2, PiLp.smul_apply, smul_eq_mul, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  ring

lemma inner_e1_e3 (t : ℝ) : inner ℝ (e1 t) (e3 t) = 0 := by
  rw [inner_E3]
  simp only [e1, e3, PiLp.smul_apply, smul_eq_mul, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  ring

lemma inner_e2_e3 (t : ℝ) : inner ℝ (e2 t) (e3 t) = 0 := by
  rw [inner_E3]
  simp only [e2, e3, PiLp.smul_apply, smul_eq_mul, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  ring

lemma norm_e1 (t : ℝ) : ‖e1 t‖ = 1 := by
  have hsq : ‖e1 t‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_e1_e1]
  nlinarith [norm_nonneg (e1 t)]

private lemma norm_e2 (t : ℝ) : ‖e2 t‖ = 1 := by
  have hsq : ‖e2 t‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_e2_e2]
  nlinarith [norm_nonneg (e2 t)]

lemma norm_e3 (t : ℝ) : ‖e3 t‖ = 1 := by
  have hsq : ‖e3 t‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_e3_e3]
  nlinarith [norm_nonneg (e3 t)]

lemma inner_frame (t : ℝ) (p q : E3) :
    inner ℝ p q =
      inner ℝ (e1 t) p * inner ℝ (e1 t) q +
      inner ℝ (e2 t) p * inner ℝ (e2 t) q +
      inner ℝ (e3 t) p * inner ℝ (e3 t) q := by
  have h1 : ∀ i j : Fin 3,
      e1 t i * e1 t j + e2 t i * e2 t j + e3 t i * e3 t j = if i = j then 1 else 0 := by
    intro i j
    have hs1 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (pos_1_t2 t).le
    have hs2 : Real.sqrt (1 + t ^ 2 + t ^ 4) ^ 2 = 1 + t ^ 2 + t ^ 4 :=
      Real.sq_sqrt (pos_1_t2_t4 t).le
    have hs12 : Real.sqrt ((1 + t ^ 2) * (1 + t ^ 2 + t ^ 4)) ^ 2 =
        (1 + t ^ 2) * (1 + t ^ 2 + t ^ 4) :=
      Real.sq_sqrt (mul_pos (pos_1_t2 t) (pos_1_t2_t4 t)).le
    have hne1 : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (pos_1_t2 t)).ne'
    have hne2 : Real.sqrt (1 + t ^ 2 + t ^ 4) ≠ 0 := (Real.sqrt_pos.mpr (pos_1_t2_t4 t)).ne'
    have hne12 : Real.sqrt ((1 + t ^ 2) * (1 + t ^ 2 + t ^ 4)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (pos_1_t2 t) (pos_1_t2_t4 t))).ne'
    fin_cases i <;> fin_cases j <;>
      · simp only [e1, e2, e3, mkE3, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          smul_eq_mul, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        field_simp [hne1, hne2, hne12]
        (try rw [hs1])
        (try rw [hs2])
        (try rw [hs12])
        ring
  rw [inner_E3]
  simp only [inner_E3]
  calc
    p 0 * q 0 + p 1 * q 1 + p 2 * q 2
        = ∑ i : Fin 3, ∑ j : Fin 3, p i * q j * (if i = j then 1 else 0) := by
          simp [Fin.sum_univ_three]
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          p i * q j * (e1 t i * e1 t j + e2 t i * e2 t j + e3 t i * e3 t j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [h1 i j]
    _ = (e1 t 0 * p 0 + e1 t 1 * p 1 + e1 t 2 * p 2) *
          (e1 t 0 * q 0 + e1 t 1 * q 1 + e1 t 2 * q 2) +
        (e2 t 0 * p 0 + e2 t 1 * p 1 + e2 t 2 * p 2) *
          (e2 t 0 * q 0 + e2 t 1 * q 1 + e2 t 2 * q 2) +
        (e3 t 0 * p 0 + e3 t 1 * p 1 + e3 t 2 * p 2) *
          (e3 t 0 * q 0 + e3 t 1 * q 1 + e3 t 2 * q 2) := by
          simp only [Fin.sum_univ_three]
          ring

private lemma norm_sq_frame (t : ℝ) (p : E3) :
    ‖p‖ ^ 2 = inner ℝ (e1 t) p ^ 2 + inner ℝ (e2 t) p ^ 2 + inner ℝ (e3 t) p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_frame t p p]
  ring

noncomputable def sqrtPart (t : ℝ) (p : E3) : ℝ :=
  Real.sqrt (inner ℝ (e1 t) p ^ 2 + inner ℝ (e2 t) p ^ 4)

noncomputable def quadPart (t : ℝ) (p : E3) : ℝ :=
  inner ℝ (e1 t) p ^ 2 + inner ℝ (e2 t) p ^ 2 + (inner ℝ (e3 t) p - 1 / 2) ^ 2

noncomputable def g (t : ℝ) (p : E3) : ℝ :=
  sqrtPart t p + quadPart t p

def K (t : ℝ) : Set E3 := {p | g t p ≤ 1 / 4}

lemma zero_mem_K (t : ℝ) : (0 : E3) ∈ K t := by
  simp [K, g, sqrtPart, quadPart]
  norm_num

private lemma continuous_g (t : ℝ) : Continuous (g t) := by
  unfold g sqrtPart quadPart
  fun_prop

lemma K_compact (t : ℝ) : IsCompact (K t) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_g t) continuous_const) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, fun p hp => ?_⟩
  simp only [K, Set.mem_ofPred_eq, g, sqrtPart, quadPart] at hp
  have hsq : 0 ≤ Real.sqrt (inner ℝ (e1 t) p ^ 2 + inner ℝ (e2 t) p ^ 4) := Real.sqrt_nonneg _
  have hx : inner ℝ (e1 t) p ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (inner ℝ (e2 t) p), sq_nonneg (inner ℝ (e3 t) p - 1 / 2)]
  have hy : inner ℝ (e2 t) p ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (inner ℝ (e1 t) p), sq_nonneg (inner ℝ (e3 t) p - 1 / 2)]
  have hz1 : (inner ℝ (e3 t) p - 1 / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (inner ℝ (e1 t) p), sq_nonneg (inner ℝ (e2 t) p)]
  have hz : inner ℝ (e3 t) p ^ 2 ≤ 1 := by nlinarith
  have hnorm : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_frame t p]
    linarith
  nlinarith [norm_nonneg p]

private lemma sqrtPart_convex (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (p q : E3) :
    sqrtPart t (a • p + b • q) ≤ a * sqrtPart t p + b * sqrtPart t q := by
  unfold sqrtPart
  simp only [inner_add_right, inner_smul_right]
  set x1 := inner ℝ (e1 t) p
  set x2 := inner ℝ (e1 t) q
  set y1 := inner ℝ (e2 t) p
  set y2 := inner ℝ (e2 t) q
  have hy_conv : (a * y1 + b * y2) ^ 2 ≤ a * y1 ^ 2 + b * y2 ^ 2 := by
    have hdiff : a * y1 ^ 2 + b * y2 ^ 2 - (a * y1 + b * y2) ^ 2 = a * b * (y1 - y2) ^ 2 := by
      calc a * y1 ^ 2 + b * y2 ^ 2 - (a * y1 + b * y2) ^ 2
          = (a + b) * (a * y1 ^ 2 + b * y2 ^ 2) - (a * y1 + b * y2) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (y1 - y2) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y1 - y2))]
  have hpow4 : (a * y1 + b * y2) ^ 4 ≤ (a * y1 ^ 2 + b * y2 ^ 2) ^ 2 := by
    have h4 : (a * y1 + b * y2) ^ 4 = ((a * y1 + b * y2) ^ 2) ^ 2 := by ring
    rw [h4]
    have h0 : 0 ≤ (a * y1 + b * y2) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (a * y1 ^ 2 + b * y2 ^ 2 - (a * y1 + b * y2) ^ 2)]
  have hrhs : 0 ≤ a * Real.sqrt (x1 ^ 2 + y1 ^ 4) + b * Real.sqrt (x2 ^ 2 + y2 ^ 4) := by
    positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs, ?_⟩
  set r1 := Real.sqrt (x1 ^ 2 + y1 ^ 4)
  set r2 := Real.sqrt (x2 ^ 2 + y2 ^ 4)
  have hr1_sq : r1 ^ 2 = x1 ^ 2 + y1 ^ 4 := Real.sq_sqrt (by positivity)
  have hr2_sq : r2 ^ 2 = x2 ^ 2 + y2 ^ 4 := Real.sq_sqrt (by positivity)
  have hprod_sq : (x1 * x2 + y1 ^ 2 * y2 ^ 2) ^ 2 ≤ (r1 * r2) ^ 2 := by
    rw [mul_pow, hr1_sq, hr2_sq]
    nlinarith [sq_nonneg (x1 * y2 ^ 2 - x2 * y1 ^ 2)]
  have hprod : x1 * x2 + y1 ^ 2 * y2 ^ 2 ≤ r1 * r2 := by
    by_cases hle : x1 * x2 + y1 ^ 2 * y2 ^ 2 ≤ 0
    · exact hle.trans (by positivity)
    · have hpos : 0 ≤ x1 * x2 + y1 ^ 2 * y2 ^ 2 := le_of_not_ge hle
      nlinarith [mul_nonneg (Real.sqrt_nonneg (x1 ^ 2 + y1 ^ 4)) (Real.sqrt_nonneg (x2 ^ 2 + y2 ^ 4))]
  have hmain : (a * x1 + b * x2) ^ 2 + (a * y1 ^ 2 + b * y2 ^ 2) ^ 2 ≤ (a * r1 + b * r2) ^ 2 := by
    have hsq_exp : (a * r1 + b * r2) ^ 2 - ((a * x1 + b * x2) ^ 2 + (a * y1 ^ 2 + b * y2 ^ 2) ^ 2) =
        a ^ 2 * (r1 ^ 2 - (x1 ^ 2 + y1 ^ 4)) + b ^ 2 * (r2 ^ 2 - (x2 ^ 2 + y2 ^ 4)) +
          2 * a * b * (r1 * r2 - (x1 * x2 + y1 ^ 2 * y2 ^ 2)) := by ring
    rw [hr1_sq, hr2_sq] at hsq_exp
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hprod)]
  linarith

private lemma quadPart_combo (t : ℝ) {a b : ℝ} (hab : a + b = 1) (p q : E3) :
    quadPart t (a • p + b • q) = a * quadPart t p + b * quadPart t q - a * b * ‖p - q‖ ^ 2 := by
  unfold quadPart
  rw [norm_sq_frame t (p - q)]
  simp only [inner_add_right, inner_smul_right, inner_sub_right]
  have hhalf : a * inner ℝ (e3 t) p + b * inner ℝ (e3 t) q - 1 / 2 =
      a * (inner ℝ (e3 t) p - 1 / 2) + b * (inner ℝ (e3 t) q - 1 / 2) := by
    calc a * inner ℝ (e3 t) p + b * inner ℝ (e3 t) q - 1 / 2
        = a * inner ℝ (e3 t) p + b * inner ℝ (e3 t) q - (a + b) * (1 / 2) := by rw [hab, one_mul]
      _ = a * (inner ℝ (e3 t) p - 1 / 2) + b * (inner ℝ (e3 t) q - 1 / 2) := by ring
  rw [hhalf]
  have hab2 : a * (1 - a) = a * b := by
    have hb : b = 1 - a := by linarith
    rw [hb]
  have h1 : ∀ u v : ℝ, (a * u + b * v) ^ 2 = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by
    intro u v
    have hb : b = 1 - a := by linarith
    rw [hb]
    ring
  rw [h1 (inner ℝ (e1 t) p) (inner ℝ (e1 t) q),
      h1 (inner ℝ (e2 t) p) (inner ℝ (e2 t) q),
      h1 (inner ℝ (e3 t) p - 1 / 2) (inner ℝ (e3 t) q - 1 / 2)]
  ring

lemma K_convex (t : ℝ) : Convex ℝ (K t) := by
  intro p hp q hq a b ha hb hab
  simp only [K, Set.mem_ofPred_eq] at hp hq ⊢
  have hs := sqrtPart_convex t ha hb hab p q
  have hq_eq := quadPart_combo t hab p q
  have hnonneg : 0 ≤ a * b * ‖p - q‖ ^ 2 := by positivity
  unfold g at hp hq ⊢
  nlinarith

private lemma g_midpoint_lt (t : ℝ) {p q : E3} (hp : p ∈ K t) (hq : q ∈ K t) (hpq : p ≠ q) :
    g t ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) < 1 / 4 := by
  have hs := sqrtPart_convex t (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) p q
  have hq_eq := quadPart_combo t (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) p q
  have hpos : 0 < ‖p - q‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]
    exact hpq
  simp only [K, Set.mem_ofPred_eq, g] at hp hq ⊢
  nlinarith

lemma mem_directionalFace_iff {S : Set E3} {u p : E3} :
    p ∈ directionalFace S u ↔ p ∈ S ∧ ∀ q ∈ S, inner ℝ u q ≤ inner ℝ u p := by
  simp only [directionalFace, Set.mem_ofPred_eq, inner_eq_sum]

private lemma g_eq_quarter_of_mem_face (t : ℝ) {u p : E3} (hu : ‖u‖ = 1)
    (hp : p ∈ directionalFace (K t) u) : g t p = 1 / 4 := by
  rcases mem_directionalFace_iff.mp hp with ⟨hpK, hpmax⟩
  have hp_le : g t p ≤ 1 / 4 := hpK
  by_contra hne
  have hlt : g t p < 1 / 4 := lt_of_le_of_ne hp_le hne
  have htend : Filter.Tendsto (fun s : ℝ => g t (p + s • u)) (nhds 0) (nhds (g t p)) := by
    have hc : Continuous (fun s : ℝ => g t (p + s • u)) :=
      (continuous_g t).comp (continuous_const.add (continuous_id.smul continuous_const))
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hev : ∀ᶠ s : ℝ in nhds 0, g t (p + s • u) < 1 / 4 := htend.eventually (Iio_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let δ := ε / 2
  have hδpos : 0 < δ := half_pos hε
  have hδball : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
    dsimp [δ]
    linarith
  have hmem : p + δ • u ∈ K t := le_of_lt (hball hδball)
  have hle := hpmax (p + δ • u) hmem
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hle
  linarith

lemma directionalFace_exists_unique (t : ℝ) (u : E3) (hu : ‖u‖ = 1) :
    ∃ p, directionalFace (K t) u = {p} := by
  have hne : (K t).Nonempty := ⟨0, zero_mem_K t⟩
  have hcont : ContinuousOn (fun q : E3 => inner ℝ u q) (K t) :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨p, hpK, hpmax⟩ := (K_compact t).exists_isMaxOn hne hcont
  refine ⟨p, ?_⟩
  ext q
  rw [Set.mem_singleton_iff, mem_directionalFace_iff]
  constructor
  · rintro ⟨hqK, hqmax⟩
    by_contra hne_pq
    let m : E3 := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
    have hm_lt : g t m < 1 / 4 := g_midpoint_lt t hpK hqK (Ne.symm hne_pq)
    have htend : Filter.Tendsto (fun s : ℝ => g t (m + s • u)) (nhds 0) (nhds (g t m)) := by
      have hc : Continuous (fun s : ℝ => g t (m + s • u)) :=
        (continuous_g t).comp (continuous_const.add (continuous_id.smul continuous_const))
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    have hev : ∀ᶠ s : ℝ in nhds 0, g t (m + s • u) < 1 / 4 := htend.eventually (Iio_mem_nhds hm_lt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    let δ := ε / 2
    have hδpos : 0 < δ := half_pos hε
    have hδball : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
      dsimp [δ]
      linarith
    have hmK : m + δ • u ∈ K t := le_of_lt (hball hδball)
    have hle1 : inner ℝ u (m + δ • u) ≤ inner ℝ u p := hpmax hmK
    have hle2 : inner ℝ u p ≤ inner ℝ u q := hqmax p hpK
    have hle3 : inner ℝ u q ≤ inner ℝ u p := hpmax hqK
    have heq : inner ℝ u q = inner ℝ u p := le_antisymm hle3 hle2
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hle1
    simp only [m, inner_add_right, inner_smul_right, heq] at hle1
    linarith
  · rintro rfl
    exact ⟨hpK, fun r hr => hpmax hr⟩

lemma not_smooth_implies_orth_e2 (t : ℝ) {u p : E3} (hu : ‖u‖ = 1)
    (hp : p ∈ directionalFace (K t) u)
    (hx : inner ℝ (e1 t) p = 0) (hy : inner ℝ (e2 t) p = 0) :
    inner ℝ (e2 t) u = 0 := by
  have hg := g_eq_quarter_of_mem_face t hu hp
  rcases mem_directionalFace_iff.mp hp with ⟨_, hpmax⟩
  have hz_sq : (inner ℝ (e3 t) p - 1 / 2) ^ 2 = 1 / 4 := by
    simp only [g, sqrtPart, quadPart, hx, hy] at hg
    norm_num at hg
    exact hg
  have hz_cases : inner ℝ (e3 t) p = 0 ∨ inner ℝ (e3 t) p = 1 := by
    have : (inner ℝ (e3 t) p - 1 / 2) ^ 2 = (1 / 2) ^ 2 := by norm_num; exact hz_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h <;> [right; left] <;> linarith
  have hp_eq : ∀ q : E3, inner ℝ u q - inner ℝ u p =
      inner ℝ (e1 t) u * inner ℝ (e1 t) q +
      inner ℝ (e2 t) u * inner ℝ (e2 t) q +
      inner ℝ (e3 t) u * (inner ℝ (e3 t) q - inner ℝ (e3 t) p) := by
    intro q
    rw [inner_frame t u q, inner_frame t u p, hx, hy]
    ring
  by_contra hne0
  let s : ℝ := min (1 / 3) (|inner ℝ (e2 t) u| / (6 * (|inner ℝ (e3 t) u| + 1)))
  have hs_pos : 0 < s := by
    refine lt_min (by norm_num) ?_
    exact div_pos (abs_pos.mpr hne0) (by positivity)
  have hs_le : s ≤ 1 / 3 := min_le_left _ _
  have hs_bound : s ≤ |inner ℝ (e2 t) u| / (6 * (|inner ℝ (e3 t) u| + 1)) := min_le_right _ _
  let zq : ℝ := if inner ℝ (e3 t) p = 0 then 3 * s ^ 2 else 1 - 3 * s ^ 2
  have he32 : inner ℝ (e3 t) (e2 t) = 0 := by rw [real_inner_comm]; exact inner_e2_e3 t
  have hmem_K : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      (sign * s) • e2 t + zq • e3 t ∈ K t := by
    intro sign hsign
    have hsign2 : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
    have hsign4 : sign ^ 4 = 1 := by rcases hsign with rfl | rfl <;> norm_num
    have he1_q : inner ℝ (e1 t) ((sign * s) • e2 t + zq • e3 t) = 0 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_e1_e2, inner_e1_e3]
      ring
    have he2_q : inner ℝ (e2 t) ((sign * s) • e2 t + zq • e3 t) = sign * s := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_e2_e2, inner_e2_e3]
      ring
    have he3_q : inner ℝ (e3 t) ((sign * s) • e2 t + zq • e3 t) = zq := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, he32, inner_e3_e3]
      ring
    simp only [K, Set.mem_ofPred_eq, g, sqrtPart, quadPart, he1_q, he2_q, he3_q]
    have hpow : (sign * s) ^ 4 = s ^ 4 := by rw [mul_pow, hsign4, one_mul]
    have hpow2 : (sign * s) ^ 2 = s ^ 2 := by rw [mul_pow, hsign2, one_mul]
    have hsqrt_s : Real.sqrt (0 ^ 2 + (sign * s) ^ 4) = s ^ 2 := by
      rw [zero_pow (by norm_num), zero_add, hpow, show s ^ 4 = (s ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg s)]
    have hz_diff : (zq - 1 / 2) ^ 2 = (1 / 2 - 3 * s ^ 2) ^ 2 := by
      dsimp [zq]
      split_ifs <;> ring
    rw [hsqrt_s, hpow2, hz_diff]
    have h9 : 9 * s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg s]
  have hle_sign : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      sign * s * inner ℝ (e2 t) u + (zq - inner ℝ (e3 t) p) * inner ℝ (e3 t) u ≤ 0 := by
    intro sign hsign
    have hqK := hmem_K sign hsign
    have hle := sub_nonpos.mpr (hpmax ((sign * s) • e2 t + zq • e3 t) hqK)
    rw [hp_eq] at hle
    have he1_q : inner ℝ (e1 t) ((sign * s) • e2 t + zq • e3 t) = 0 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_e1_e2, inner_e1_e3]
      ring
    have he2_q : inner ℝ (e2 t) ((sign * s) • e2 t + zq • e3 t) = sign * s := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_e2_e2, inner_e2_e3]
      ring
    have he3_q : inner ℝ (e3 t) ((sign * s) • e2 t + zq • e3 t) = zq := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, he32, inner_e3_e3]
      ring
    rw [he1_q, he2_q, he3_q] at hle
    linarith
  have hdz : |zq - inner ℝ (e3 t) p| = 3 * s ^ 2 := by
    dsimp [zq]
    rcases hz_cases with hz0 | hz1
    · simp only [hz0, ↓reduceIte, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 3 * s ^ 2)]
    · simp only [hz1, show (1 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      rw [show 1 - 3 * s ^ 2 - 1 = -(3 * s ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 3 * s ^ 2)]
  have hpos1 := hle_sign 1 (Or.inl rfl)
  have hneg1 := hle_sign (-1) (Or.inr rfl)
  have habs_ineq : s * |inner ℝ (e2 t) u| ≤ 3 * s ^ 2 * |inner ℝ (e3 t) u| := by
    have hbound : |(zq - inner ℝ (e3 t) p) * inner ℝ (e3 t) u| = 3 * s ^ 2 * |inner ℝ (e3 t) u| := by
      rw [abs_mul, hdz]
    have h1 : s * inner ℝ (e2 t) u ≤ 3 * s ^ 2 * |inner ℝ (e3 t) u| := by
      linarith [neg_le_abs ((zq - inner ℝ (e3 t) p) * inner ℝ (e3 t) u)]
    have h2 : -(s * inner ℝ (e2 t) u) ≤ 3 * s ^ 2 * |inner ℝ (e3 t) u| := by
      linarith [neg_le_abs ((zq - inner ℝ (e3 t) p) * inner ℝ (e3 t) u)]
    have habs : |s * inner ℝ (e2 t) u| ≤ 3 * s ^ 2 * |inner ℝ (e3 t) u| :=
      abs_le.mpr ⟨by linarith, h1⟩
    rwa [abs_mul, abs_of_pos hs_pos] at habs
  have hle_div : |inner ℝ (e2 t) u| ≤ 3 * s * |inner ℝ (e3 t) u| := by
    nlinarith
  have hlt_div : 3 * s * |inner ℝ (e3 t) u| < |inner ℝ (e2 t) u| := by
    have hden : 0 < 6 * (|inner ℝ (e3 t) u| + 1) := by positivity
    have h1 : s * (6 * (|inner ℝ (e3 t) u| + 1)) ≤ |inner ℝ (e2 t) u| :=
      (le_div_iff₀ hden).mp hs_bound
    have h2 : 3 * s * |inner ℝ (e3 t) u| < 6 * s * (|inner ℝ (e3 t) u| + 1) := by
      nlinarith [abs_nonneg (inner ℝ (e3 t) u)]
    linarith
  linarith

private lemma hasDerivAt_g_line (t : ℝ) (p w : E3)
    (hsmooth : inner ℝ (e1 t) p ≠ 0 ∨ inner ℝ (e2 t) p ≠ 0) :
    let x0 := inner ℝ (e1 t) p
    let y0 := inner ℝ (e2 t) p
    let z0 := inner ℝ (e3 t) p
    let r := Real.sqrt (x0 ^ 2 + y0 ^ 4)
    let grad := (x0 / r + 2 * x0) • e1 t + (2 * y0 ^ 3 / r + 2 * y0) • e2 t +
      (2 * (z0 - 1 / 2)) • e3 t
    HasDerivAt (fun s : ℝ => g t (p + s • w)) (inner ℝ grad w) 0 := by
  intro x0 y0 z0 r grad
  have hr2_pos : 0 < x0 ^ 2 + y0 ^ 4 := by
    rcases hsmooth with hx | hy
    · have : 0 < x0 ^ 2 := sq_pos_iff.mpr hx
      linarith [sq_nonneg (y0 ^ 2), show y0 ^ 4 = (y0 ^ 2) ^ 2 by ring]
    · have hy2 : 0 < y0 ^ 2 := sq_pos_iff.mpr hy
      have : 0 < y0 ^ 4 := by rw [show y0 ^ 4 = (y0 ^ 2) ^ 2 by ring]; positivity
      linarith [sq_nonneg x0]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hx_deriv : HasDerivAt (fun s : ℝ => inner ℝ (e1 t) (p + s • w)) (inner ℝ (e1 t) w) 0 := by
    have : (fun s : ℝ => inner ℝ (e1 t) (p + s • w)) =
        fun s : ℝ => x0 + s * inner ℝ (e1 t) w := by
      ext s; simp [x0, inner_add_right, inner_smul_right]
    rw [this]
    have hd := (hasDerivAt_const (0 : ℝ) x0).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ (e1 t) w))
    rw [zero_add, one_mul] at hd
    exact hd
  have hy_deriv : HasDerivAt (fun s : ℝ => inner ℝ (e2 t) (p + s • w)) (inner ℝ (e2 t) w) 0 := by
    have : (fun s : ℝ => inner ℝ (e2 t) (p + s • w)) =
        fun s : ℝ => y0 + s * inner ℝ (e2 t) w := by
      ext s; simp [y0, inner_add_right, inner_smul_right]
    rw [this]
    have hd := (hasDerivAt_const (0 : ℝ) y0).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ (e2 t) w))
    rw [zero_add, one_mul] at hd
    exact hd
  have hz_deriv : HasDerivAt (fun s : ℝ => inner ℝ (e3 t) (p + s • w) - 1 / 2)
      (inner ℝ (e3 t) w) 0 := by
    have : (fun s : ℝ => inner ℝ (e3 t) (p + s • w) - 1 / 2) =
        fun s : ℝ => (z0 - 1 / 2) + s * inner ℝ (e3 t) w := by
      ext s; simp [z0, inner_add_right, inner_smul_right]; ring
    rw [this]
    have hd := (hasDerivAt_const (0 : ℝ) (z0 - 1 / 2)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ (e3 t) w))
    rw [zero_add, one_mul] at hd
    exact hd
  have hx2_deriv := hx_deriv.pow 2
  have hy2_deriv := hy_deriv.pow 2
  have hy4_deriv := hy_deriv.pow 4
  have hz2_deriv := hz_deriv.pow 2
  have hsum_deriv := hx2_deriv.add hy4_deriv
  have hsqrt_deriv : HasDerivAt
      (fun s : ℝ => Real.sqrt (inner ℝ (e1 t) (p + s • w) ^ 2 + inner ℝ (e2 t) (p + s • w) ^ 4))
      ((2 * x0 ^ 1 * inner ℝ (e1 t) w + 4 * y0 ^ 3 * inner ℝ (e2 t) w) / (2 * r)) 0 := by
    have h0 : inner ℝ (e1 t) (p + (0 : ℝ) • w) ^ 2 + inner ℝ (e2 t) (p + (0 : ℝ) • w) ^ 4 ≠ 0 := by
      simpa [x0, y0] using hr2_pos.ne'
    simpa [x0, y0, r] using hsum_deriv.sqrt h0
  have htotal := ((hsqrt_deriv.add hx2_deriv).add hy2_deriv).add hz2_deriv
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at htotal
  have hgx : inner ℝ grad w =
      (x0 / r + 2 * x0) * inner ℝ (e1 t) w + (2 * y0 ^ 3 / r + 2 * y0) * inner ℝ (e2 t) w +
      (2 * (z0 - 1 / 2)) * inner ℝ (e3 t) w := by
    simp only [grad, inner_add_left, real_inner_smul_left]
  have hder : ((2 * x0 * inner ℝ (e1 t) w + 4 * y0 ^ 3 * inner ℝ (e2 t) w) / (2 * r) +
      2 * inner ℝ (e1 t) p * inner ℝ (e1 t) w +
      2 * inner ℝ (e2 t) p * inner ℝ (e2 t) w +
      2 * (inner ℝ (e3 t) p - 1 / 2) * inner ℝ (e3 t) w) = inner ℝ grad w := by
    rw [hgx]
    change (2 * x0 * inner ℝ (e1 t) w + 4 * y0 ^ 3 * inner ℝ (e2 t) w) / (2 * r) +
      2 * x0 * inner ℝ (e1 t) w + 2 * y0 * inner ℝ (e2 t) w +
      2 * (z0 - 1 / 2) * inner ℝ (e3 t) w = _
    field_simp [hr_pos.ne']
    ring
  rw [hder] at htotal
  have hfn : (fun s : ℝ => g t (p + s • w)) =
      (fun s : ℝ => Real.sqrt (inner ℝ (e1 t) (p + s • w) ^ 2 + inner ℝ (e2 t) (p + s • w) ^ 4)) +
        (fun s : ℝ => inner ℝ (e1 t) (p + s • w)) ^ 2 +
        (fun s : ℝ => inner ℝ (e2 t) (p + s • w)) ^ 2 +
        (fun s : ℝ => inner ℝ (e3 t) (p + s • w) - 1 / 2) ^ 2 := by
    ext s
    simp only [Pi.add_apply, Pi.pow_apply, g, sqrtPart, quadPart]
    ring
  rw [hfn]
  exact htotal

lemma uniqueSupportingPlane_of_smooth (t : ℝ) {u p : E3} (hu : ‖u‖ = 1)
    (hp : p ∈ directionalFace (K t) u)
    (hsmooth : inner ℝ (e1 t) p ≠ 0 ∨ inner ℝ (e2 t) p ≠ 0) :
    uniqueSupportingPlane (K t) p u := by
  intro v hv hvp
  have hg := g_eq_quarter_of_mem_face t hu hp
  let x0 := inner ℝ (e1 t) p
  let y0 := inner ℝ (e2 t) p
  let z0 := inner ℝ (e3 t) p
  let r := Real.sqrt (x0 ^ 2 + y0 ^ 4)
  let grad : E3 := (x0 / r + 2 * x0) • e1 t + (2 * y0 ^ 3 / r + 2 * y0) • e2 t +
    (2 * (z0 - 1 / 2)) • e3 t
  have hr2_pos : 0 < x0 ^ 2 + y0 ^ 4 := by
    rcases hsmooth with hx | hy
    · have : 0 < x0 ^ 2 := sq_pos_iff.mpr hx
      linarith [sq_nonneg (y0 ^ 2), show y0 ^ 4 = (y0 ^ 2) ^ 2 by ring]
    · have hy2 : 0 < y0 ^ 2 := sq_pos_iff.mpr hy
      have : 0 < y0 ^ 4 := by rw [show y0 ^ 4 = (y0 ^ 2) ^ 2 by ring]; positivity
      linarith [sq_nonneg x0]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hgrad_ne : grad ≠ 0 := by
    intro h0
    rcases hsmooth with hx | hy
    · have h1 : inner ℝ (e1 t) grad = 0 := by rw [h0, inner_zero_right]
      simp only [grad, inner_add_right, real_inner_smul_right,
        inner_e1_e1, inner_e1_e2, inner_e1_e3] at h1
      have hpos : 0 < 1 / r + 2 := by positivity
      have hmul : x0 * (1 / r + 2) = 0 := by rw [← h1]; ring
      exact hx ((mul_eq_zero.mp hmul).resolve_right hpos.ne')
    · have h2 : inner ℝ (e2 t) grad = 0 := by rw [h0, inner_zero_right]
      simp only [grad, inner_add_right, real_inner_smul_right,
        inner_e2_e2, inner_e2_e3] at h2
      have h21 : inner ℝ (e2 t) (e1 t) = 0 := by
        rw [real_inner_comm]
        exact inner_e1_e2 t
      rw [h21] at h2
      have hpos : 0 < y0 ^ 2 / r + 1 := by positivity
      have hmul : 2 * y0 * (y0 ^ 2 / r + 1) = 0 := by rw [← h2]; ring
      rcases mul_eq_zero.mp hmul with h2y | hzero
      · exact hy (by linarith)
      · exact hpos.ne' hzero
  have hgrad_norm_pos : 0 < ‖grad‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hgrad_ne)
  have hdir_le : ∀ dir : E3, ‖dir‖ = 1 → p ∈ directionalFace (K t) dir →
      dir = (1 / ‖grad‖) • grad := by
    intro dir hdir_norm hdir_face
    have hmax := (mem_directionalFace_iff.mp hdir_face).2
    have hcone : ∀ w : E3, inner ℝ grad w < 0 → inner ℝ dir w ≤ 0 := by
      intro w hw
      have hd := hasDerivAt_g_line t p w hsmooth
      change HasDerivAt (fun s : ℝ => g t (p + s • w)) (inner ℝ grad w) 0 at hd
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hev : ∀ᶠ s : ℝ in nhdsWithin 0 {0}ᶜ, slope (fun s => g t (p + s • w)) 0 s < 0 :=
        hd.eventually (Iio_mem_nhds hw)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨ε, hε, hball⟩
      let s := ε / 2
      have hs_pos : 0 < s := half_pos hε
      have hs_ball : dist s 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; dsimp [s]; linarith
      have hs_slope : slope (fun s => g t (p + s • w)) 0 s < 0 := hball hs_ball hs_pos.ne'
      rw [slope_def_field, sub_zero] at hs_slope
      simp only [zero_smul, add_zero] at hs_slope
      have hgs_lt : g t (p + s • w) < g t p := by
        have : (g t (p + s • w) - g t p) / s * s < 0 := mul_neg_of_neg_of_pos hs_slope hs_pos
        rw [div_mul_cancel₀ _ hs_pos.ne'] at this
        linarith
      have hmemK : p + s • w ∈ K t := by
        simp only [K, Set.mem_ofPred_eq]
        linarith
      have hle := hmax (p + s • w) hmemK
      rw [inner_add_right, inner_smul_right] at hle
      nlinarith
    let c := inner ℝ dir grad / ‖grad‖ ^ 2
    let d := dir - c • grad
    have hcd : inner ℝ grad d = 0 := by
      simp only [d, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, c]
      field_simp [hgrad_norm_pos.ne']
      rw [real_inner_comm grad dir, sub_self]
    have hd_norm : ‖d‖ ^ 2 = 0 := by
      by_contra hne0
      have hd_pos : 0 < ‖d‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
      let eps := ‖d‖ ^ 2 / (2 * (|inner ℝ dir grad| + 1))
      have heps_pos : 0 < eps := div_pos hd_pos (by positivity)
      have hle_w := hcone (d - eps • grad) (by
        rw [inner_sub_right, inner_smul_right, hcd, real_inner_self_eq_norm_sq]
        nlinarith)
      have hinner_vd : inner ℝ dir d = ‖d‖ ^ 2 := by
        have : dir = d + c • grad := by simp [d]
        rw [this, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial, hcd]
        ring
      rw [inner_sub_right, inner_smul_right, hinner_vd] at hle_w
      have : ‖d‖ ^ 2 ≤ eps * |inner ℝ dir grad| := by
        nlinarith [le_abs_self (inner ℝ dir grad)]
      have hsmall : eps * |inner ℝ dir grad| < ‖d‖ ^ 2 := by
        have hden : 0 < 2 * (|inner ℝ dir grad| + 1) := by positivity
        have hmul : eps * (2 * (|inner ℝ dir grad| + 1)) = ‖d‖ ^ 2 :=
          div_mul_cancel₀ _ hden.ne'
        nlinarith [abs_nonneg (inner ℝ dir grad)]
      linarith
    have hd0 : d = 0 := by
      rw [sq_eq_zero_iff, norm_eq_zero] at hd_norm
      exact hd_norm
    have hdir_eq : dir = c • grad := sub_eq_zero.mp hd0
    have hc_nonneg : 0 ≤ c := by
      have hle_neg := hcone (-grad) (by
        rw [inner_neg_right, real_inner_self_eq_norm_sq]
        linarith)
      rw [hdir_eq, inner_neg_right, inner_smul_left, real_inner_self_eq_norm_sq,
        conj_trivial] at hle_neg
      nlinarith
    have hc_norm : c * ‖grad‖ = 1 := by
      have : ‖dir‖ = ‖c • grad‖ := congrArg norm hdir_eq
      rw [hdir_norm, norm_smul, Real.norm_of_nonneg hc_nonneg] at this
      exact this.symm
    have hc_eq : c = 1 / ‖grad‖ := by
      have hgn : 0 < ‖grad‖ := norm_pos_iff.mpr hgrad_ne
      field_simp [hgn.ne']
      exact hc_norm
    rw [hdir_eq, hc_eq]
  exact Or.inl ((hdir_le v hv hvp).trans (hdir_le u hu hp).symm)

lemma exists_good_t (D : Set E3) (hD : D.Countable)
    (hD_norm : ∀ u ∈ D, ‖u‖ = 1) :
    ∃ t : ℝ, ∀ u ∈ D, inner ℝ (e2 t) u ≠ 0 := by
  let poly : E3 → Polynomial ℝ := fun u =>
    Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X + Polynomial.C (u 2) * Polynomial.X ^ 2
  have hpoly_ne : ∀ u ∈ D, poly u ≠ 0 := by
    intro u hu h0
    have hcoeff0 := congrArg (fun P : Polynomial ℝ => P.coeff 0) h0
    have hcoeff1 := congrArg (fun P : Polynomial ℝ => P.coeff 1) h0
    have hcoeff2 := congrArg (fun P : Polynomial ℝ => P.coeff 2) h0
    simp [poly] at hcoeff0 hcoeff1 hcoeff2
    have hnorm := hD_norm u hu
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [← real_inner_self_eq_norm_sq, inner_E3] at hsq
    rw [hcoeff0, hcoeff1, hcoeff2] at hsq
    norm_num at hsq
  let bad : Set ℝ := ⋃ u ∈ D, ((poly u).roots.toFinset : Set ℝ)
  have hbad_count : bad.Countable :=
    hD.biUnion fun u _ => Finset.countable_toSet _
  have hne : (Set.univ \ bad).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hreal : (Set.univ : Set ℝ).Countable := hbad_count.mono hempty
    exact Cardinal.not_countable_real hreal
  rcases hne with ⟨t, _, ht⟩
  refine ⟨t, fun u hu => ?_⟩
  rw [inner_E3]
  simp only [e2, PiLp.smul_apply, smul_eq_mul, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  have hpos : 0 < Real.sqrt (1 + t ^ 2 + t ^ 4) := Real.sqrt_pos.mpr (pos_1_t2_t4 t)
  intro hzero
  have hpoly_zero : u 0 + u 1 * t + u 2 * t ^ 2 = 0 := by
    have h1 : (1 / Real.sqrt (1 + t ^ 2 + t ^ 4)) * (u 0 + u 1 * t + u 2 * t ^ 2) = 0 := by
      linarith
    exact (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero hpos.ne')
  have heval : (poly u).eval t = 0 := by
    simp [poly, hpoly_zero]
  have hmem : t ∈ (poly u).roots := (Polynomial.mem_roots (hpoly_ne u hu)).mpr heval
  apply ht
  refine Set.mem_biUnion hu ?_
  simpa using hmem

end OMA.P_mo_500121

theorem OMA.solution : type_of% @OMA.S_mo_500121.main := by
  intro h
  obtain ⟨D, hD_count, hD_norm, hD_prop⟩ := h 3
  obtain ⟨t, ht⟩ := OMA.P_mo_500121.exists_good_t D hD_count hD_norm
  have hK_Prop : ∀ u ∈ D, ∃ x, OMA.S_mo_500121.directionalFace (OMA.P_mo_500121.K t) u = {x} ∧
      OMA.S_mo_500121.uniqueSupportingPlane (OMA.P_mo_500121.K t) x u := by
    intro u hu
    obtain ⟨p, hp⟩ := OMA.P_mo_500121.directionalFace_exists_unique t u (hD_norm u hu)
    refine ⟨p, hp, ?_⟩
    have hp_mem : p ∈ OMA.S_mo_500121.directionalFace (OMA.P_mo_500121.K t) u := by
      rw [hp]; rfl
    have hsmooth : inner ℝ (OMA.P_mo_500121.e1 t) p ≠ 0 ∨ inner ℝ (OMA.P_mo_500121.e2 t) p ≠ 0 := by
      by_contra hboth
      rw [not_or, not_not, not_not] at hboth
      exact ht u hu (OMA.P_mo_500121.not_smooth_implies_orth_e2 t (hD_norm u hu) hp_mem hboth.1 hboth.2)
    exact OMA.P_mo_500121.uniqueSupportingPlane_of_smooth t (hD_norm u hu) hp_mem hsmooth
  have hall := hD_prop (OMA.P_mo_500121.K t) (OMA.P_mo_500121.K_compact t)
    (OMA.P_mo_500121.K_convex t) hK_Prop
  let u0 : OMA.P_mo_500121.E3 := -OMA.P_mo_500121.e3 t
  have hu0_norm : ‖u0‖ = 1 := by
    simp [u0, OMA.P_mo_500121.norm_e3]
  have h0_face_u0 : (0 : OMA.P_mo_500121.E3) ∈
      OMA.S_mo_500121.directionalFace (OMA.P_mo_500121.K t) u0 := by
    rw [OMA.P_mo_500121.mem_directionalFace_iff]
    refine ⟨OMA.P_mo_500121.zero_mem_K t, fun q hq => ?_⟩
    simp only [OMA.P_mo_500121.K, Set.mem_ofPred_eq, OMA.P_mo_500121.g,
      OMA.P_mo_500121.sqrtPart, OMA.P_mo_500121.quadPart] at hq
    have hz1 : (inner ℝ (OMA.P_mo_500121.e3 t) q - 1 / 2) ^ 2 ≤ 1 / 4 := by
      nlinarith [Real.sqrt_nonneg (inner ℝ (OMA.P_mo_500121.e1 t) q ^ 2 +
        inner ℝ (OMA.P_mo_500121.e2 t) q ^ 4),
        sq_nonneg (inner ℝ (OMA.P_mo_500121.e1 t) q),
        sq_nonneg (inner ℝ (OMA.P_mo_500121.e2 t) q)]
    have hz0 : 0 ≤ inner ℝ (OMA.P_mo_500121.e3 t) q := by nlinarith
    simp [u0, inner_neg_left, hz0]
  have hface_eq : OMA.S_mo_500121.directionalFace (OMA.P_mo_500121.K t) u0 = {0} := by
    obtain ⟨p, hp⟩ := OMA.P_mo_500121.directionalFace_exists_unique t u0 hu0_norm
    have h0p := h0_face_u0
    rw [hp, Set.mem_singleton_iff] at h0p
    rw [hp, ← h0p]
  have huniq := hall u0 hu0_norm 0 hface_eq
  let v0 : OMA.P_mo_500121.E3 :=
    (1 / Real.sqrt 2) • OMA.P_mo_500121.e1 t - (1 / Real.sqrt 2) • OMA.P_mo_500121.e3 t
  have hv0_norm : ‖v0‖ = 1 := by
    have hv0_sq : ‖v0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, OMA.P_mo_500121.inner_frame t v0 v0]
      have hv1 : inner ℝ (OMA.P_mo_500121.e1 t) v0 = 1 / Real.sqrt 2 := by
        simp [v0, inner_sub_right, inner_smul_right, OMA.P_mo_500121.inner_e1_e3,
          OMA.P_mo_500121.norm_e1]
      have hv2 : inner ℝ (OMA.P_mo_500121.e2 t) v0 = 0 := by
        simp [v0, inner_sub_right, inner_smul_right, real_inner_comm,
          OMA.P_mo_500121.inner_e1_e2, OMA.P_mo_500121.inner_e2_e3]
      have hv3 : inner ℝ (OMA.P_mo_500121.e3 t) v0 = -(1 / Real.sqrt 2) := by
        simp [v0, inner_sub_right, inner_smul_right, real_inner_comm,
          OMA.P_mo_500121.inner_e1_e3, OMA.P_mo_500121.norm_e3]
      rw [hv1, hv2, hv3]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith
    nlinarith [norm_nonneg v0]
  have h0_face_v0 : (0 : OMA.P_mo_500121.E3) ∈
      OMA.S_mo_500121.directionalFace (OMA.P_mo_500121.K t) v0 := by
    rw [OMA.P_mo_500121.mem_directionalFace_iff]
    refine ⟨OMA.P_mo_500121.zero_mem_K t, fun q hq => ?_⟩
    simp only [OMA.P_mo_500121.K, Set.mem_ofPred_eq, OMA.P_mo_500121.g,
      OMA.P_mo_500121.sqrtPart, OMA.P_mo_500121.quadPart] at hq
    set x := inner ℝ (OMA.P_mo_500121.e1 t) q
    set z := inner ℝ (OMA.P_mo_500121.e3 t) q
    have hpow4 : (inner ℝ (OMA.P_mo_500121.e2 t) q) ^ 4 =
        ((inner ℝ (OMA.P_mo_500121.e2 t) q) ^ 2) ^ 2 := by ring
    have hsqrt_ge : |x| ≤ Real.sqrt (x ^ 2 + inner ℝ (OMA.P_mo_500121.e2 t) q ^ 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (inner ℝ (OMA.P_mo_500121.e2 t) q ^ 2), hpow4])
    have hle_z : |x| ≤ z - z ^ 2 := by
      linarith [hsqrt_ge, sq_nonneg x, sq_nonneg (inner ℝ (OMA.P_mo_500121.e2 t) q)]
    have hxz : x ≤ z := by
      linarith [le_abs_self x, sq_nonneg z]
    have hv_q : inner ℝ v0 q = (1 / Real.sqrt 2) * (x - z) := by
      simp [v0, inner_sub_left, inner_smul_left, x, z]
      ring
    rw [hv_q, inner_zero_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rcases huniq v0 hv0_norm h0_face_v0 with hv_eq | hv_eq
  · have h1 := congrArg (fun w : OMA.P_mo_500121.E3 => inner ℝ (OMA.P_mo_500121.e1 t) w) hv_eq
    simp only [v0, u0, inner_sub_right, inner_smul_right, inner_neg_right,
      OMA.P_mo_500121.inner_e1_e3, OMA.P_mo_500121.inner_e1_e1, mul_zero, sub_zero,
      mul_one] at h1
    norm_num at h1
  · have h1 := congrArg (fun w : OMA.P_mo_500121.E3 => inner ℝ (OMA.P_mo_500121.e1 t) w) hv_eq
    simp only [v0, u0, inner_sub_right, inner_smul_right, neg_neg,
      OMA.P_mo_500121.inner_e1_e3, OMA.P_mo_500121.inner_e1_e1, mul_zero, sub_zero,
      mul_one] at h1
    norm_num at h1
