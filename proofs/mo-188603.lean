import OMAStatements.S_mo_188603

/-!
# Proof of MathOverflow 188603: Arbitrarily Flat Embedded Zoll Pancakes

We construct, for every `ε > 0`, an explicit `C^∞` embedded Zoll surface of revolution
`Ψ(x, y, w) = (x, y, Z(w))` on the unit sphere `S² ⊂ ℝ³` with induced metric
`ds² = (1 + h(cos r))² dr² + sin² r dθ²`, where `h : ℝ → (-1, 1)` is smooth, odd, supported
strictly inside `(-1, 1) \ {0}`, and oscillates at high frequency `2K` on a plateau
`[t₁, t₂] ⊂ (0, 1)` so that `Z'(w)` smoothly changes sign as `-cos(Kw) √(...)` on the north
plateau and `-sin(K|w|) √(...)` on the south plateau. Half-period cancellation bounds `|Z(w)|`
uniformly below `17δ < ε` while keeping `Z(w) < 0 < Z(-w)` for all `w ∈ (0, 1]` (zero
self-intersection), area `4π`, and all unit-speed geodesics simple closed of length `2π`.
-/

namespace ZollPancake

open OMA.S_mo_188603

-- =========================================================================
-- Basic R3 algebra helpers
-- =========================================================================

@[simp] lemma mkR3_zero (x y z : ℝ) : (mkR3 x y z) 0 = x := rfl
@[simp] lemma mkR3_one (x y z : ℝ) : (mkR3 x y z) 1 = y := rfl
@[simp] lemma mkR3_two (x y z : ℝ) : (mkR3 x y z) 2 = z := rfl

lemma mkR3_ext {p q : R3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma norm_sq_R3 (p : R3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma inner_R3 (p q : R3) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma mem_unitSphere_iff (p : R3) :
    p ∈ unitSphere ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
  simp only [unitSphere, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h2 : ‖p‖ ^ 2 = 1 := by rw [h]; norm_num
    linarith [norm_sq_R3 p]
  · intro h
    have h2 : ‖p‖ ^ 2 = 1 := by rw [norm_sq_R3 p]; exact h
    nlinarith [norm_nonneg p]

lemma contDiff_mkR3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f0 f1 f2 : E → ℝ}
    (h0 : ContDiff ℝ n f0) (h1 : ContDiff ℝ n f1) (h2 : ContDiff ℝ n f2) :
    ContDiff ℝ n (fun x => mkR3 (f0 x) (f1 x) (f2 x)) := by
  rw [show (fun x => mkR3 (f0 x) (f1 x) (f2 x)) =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv ∘
        (fun x i => ![f0 x, f1 x, f2 x] i) from rfl]
  refine ContinuousLinearEquiv.contDiff _ |>.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

lemma contDiff_coord (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : R3 => p i) :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff

lemma hasDerivAt_mkR3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun s => mkR3 (f0 s) (f1 s) (f2 s)) (mkR3 d0 d1 d2) t := by
  have hpi : HasDerivAt (fun s (i : Fin 3) => ![f0 s, f1 s, f2 s] i)
      (fun i => ![d0, d1, d2] i) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt
    |>.comp_hasDerivAt t hpi

-- =========================================================================
-- Section 1: Pancake parameters, smooth cutoff χ, odd Zoll h, and height Z
-- =========================================================================

structure Params where
  m : ℕ
  hm : 4 ≤ m

namespace Params

variable (P : Params)

noncomputable def δ : ℝ := 1 / (8 * (P.m : ℝ))
noncomputable def M : ℕ := 16 * P.m * P.m
noncomputable def t1 : ℝ := P.δ
noncomputable def t2 : ℝ := 1 - 7 * P.δ
noncomputable def K : ℝ := 2 * Real.pi * ((P.m : ℝ) + 8 * (P.m : ℝ) * (P.M : ℝ))
noncomputable def η : ℝ := Real.pi / (16 * P.K)

lemma m_pos : (0 : ℝ) < (P.m : ℝ) := by exact_mod_cast (by have := P.hm; omega : 0 < P.m)
lemma m_ge_four : (4 : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast P.hm

lemma δ_pos : 0 < P.δ := by
  unfold δ
  positivity [P.m_pos]

lemma δ_le : P.δ ≤ 1 / 32 := by
  unfold δ
  have hm : (4 : ℝ) ≤ P.m := P.m_ge_four
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma K_pos : 0 < P.K := by
  unfold K M
  have := P.m_pos
  have := Real.pi_pos
  positivity

lemma η_pos : 0 < P.η := by
  unfold η
  have := Real.pi_pos
  have := P.K_pos
  positivity

lemma η_lt : P.η < P.δ / 8 := by
  unfold η K δ M
  have hm : (4 : ℝ) ≤ P.m := P.m_ge_four
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : 0 < 16 * (2 * Real.pi * ((P.m : ℝ) + 8 * (P.m : ℝ) * ↑(16 * P.m * P.m))) := by
    positivity
  rw [div_div, div_lt_div_iff₀ h2 (by positivity)]
  push_cast
  have hlt : Real.pi * (8 * (P.m : ℝ) * 8) <
      1 * (16 * (2 * Real.pi * ((P.m : ℝ) + 8 * (P.m : ℝ) * (16 * (P.m : ℝ) * (P.m : ℝ))))) := by
    have hm2 : (16 : ℝ) ≤ (P.m : ℝ) * (P.m : ℝ) := by nlinarith
    have hmul : (8 * (P.m : ℝ) * 8 : ℝ) <
        32 * ((P.m : ℝ) + 8 * (P.m : ℝ) * (16 * (P.m : ℝ) * (P.m : ℝ))) := by nlinarith
    nlinarith
  linarith

lemma t1_sub_η_gt : P.δ / 2 < P.t1 - P.η := by
  unfold t1
  linarith [P.η_lt, P.δ_pos]

lemma t2_add_η_lt : P.t2 + P.η < 1 - P.δ / 2 := by
  unfold t2
  linarith [P.η_lt, P.δ_pos]

lemma t1_lt_t2 : P.t1 < P.t2 := by
  unfold t1 t2
  linarith [P.δ_le]

lemma K_mul_t1 : P.K * P.t1 = Real.pi / 4 + 2 * Real.pi * (P.M : ℝ) := by
  unfold K t1 δ
  have hm : (P.m : ℝ) ≠ 0 := ne_of_gt P.m_pos
  field_simp [hm]
  ring

lemma K_mul_t2 :
    P.K * P.t2 =
      Real.pi / 4 + 2 * Real.pi * ((P.M : ℝ) + (1 + 8 * (P.M : ℝ)) * ((P.m : ℝ) - 1)) := by
  unfold K t2 δ
  have hm : (P.m : ℝ) ≠ 0 := ne_of_gt P.m_pos
  field_simp [hm]
  ring

lemma cos_K_pos_near_t1 {t : ℝ} (h : |t - P.t1| ≤ 2 * P.η) :
    0 < Real.cos (P.K * t) := by
  have hKt : |P.K * t - P.K * P.t1| ≤ Real.pi / 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos P.K_pos]
    have hK : P.K * (2 * P.η) = Real.pi / 8 := by
      unfold η; have := ne_of_gt P.K_pos; field_simp; ring
    nlinarith [P.K_pos]
  rw [P.K_mul_t1] at hKt
  have hper : Real.cos (P.K * t) = Real.cos (P.K * t - 2 * Real.pi * (P.M : ℝ)) := by
    have := Real.cos_sub_int_mul_two_pi (P.K * t) (P.M : ℤ)
    push_cast at this
    rw [← this]; ring_nf
  rw [hper]
  apply Real.cos_pos_of_mem_Ioo
  have h1 := (abs_le.mp hKt).1
  have h2 := (abs_le.mp hKt).2
  constructor <;> linarith [Real.pi_pos]

lemma sin_K_pos_near_t1 {t : ℝ} (h : |t - P.t1| ≤ 2 * P.η) :
    0 < Real.sin (P.K * t) := by
  have hKt : |P.K * t - P.K * P.t1| ≤ Real.pi / 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos P.K_pos]
    have hK : P.K * (2 * P.η) = Real.pi / 8 := by
      unfold η; have := ne_of_gt P.K_pos; field_simp; ring
    nlinarith [P.K_pos]
  rw [P.K_mul_t1] at hKt
  have hper : Real.sin (P.K * t) = Real.sin (P.K * t - 2 * Real.pi * (P.M : ℝ)) := by
    have := Real.sin_sub_int_mul_two_pi (P.K * t) (P.M : ℤ)
    push_cast at this
    rw [← this]; ring_nf
  rw [hper]
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [(abs_le.mp hKt).1, Real.pi_pos]
  · linarith [(abs_le.mp hKt).2, Real.pi_pos]

lemma cos_K_pos_near_t2 {t : ℝ} (h : |t - P.t2| ≤ 2 * P.η) :
    0 < Real.cos (P.K * t) := by
  have hKt : |P.K * t - P.K * P.t2| ≤ Real.pi / 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos P.K_pos]
    have hK : P.K * (2 * P.η) = Real.pi / 8 := by
      unfold η; have := ne_of_gt P.K_pos; field_simp; ring
    nlinarith [P.K_pos]
  rw [P.K_mul_t2] at hKt
  let q : ℤ := (P.M : ℤ) + (1 + 8 * (P.M : ℤ)) * ((P.m : ℤ) - 1)
  have hq : (q : ℝ) = (P.M : ℝ) + (1 + 8 * (P.M : ℝ)) * ((P.m : ℝ) - 1) := by
    simp only [q]; push_cast; ring
  have hper : Real.cos (P.K * t) = Real.cos (P.K * t - 2 * Real.pi * (q : ℝ)) := by
    have := Real.cos_sub_int_mul_two_pi (P.K * t) q
    rw [← this]; ring_nf
  rw [hper, hq]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [(abs_le.mp hKt).1, (abs_le.mp hKt).2, Real.pi_pos]

lemma sin_K_pos_near_t2 {t : ℝ} (h : |t - P.t2| ≤ 2 * P.η) :
    0 < Real.sin (P.K * t) := by
  have hKt : |P.K * t - P.K * P.t2| ≤ Real.pi / 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos P.K_pos]
    have hK : P.K * (2 * P.η) = Real.pi / 8 := by
      unfold η; have := ne_of_gt P.K_pos; field_simp; ring
    nlinarith [P.K_pos]
  rw [P.K_mul_t2] at hKt
  let q : ℤ := (P.M : ℤ) + (1 + 8 * (P.M : ℤ)) * ((P.m : ℤ) - 1)
  have hq : (q : ℝ) = (P.M : ℝ) + (1 + 8 * (P.M : ℝ)) * ((P.m : ℝ) - 1) := by
    simp only [q]; push_cast; ring
  have hper : Real.sin (P.K * t) = Real.sin (P.K * t - 2 * Real.pi * (q : ℝ)) := by
    have := Real.sin_sub_int_mul_two_pi (P.K * t) q
    rw [← this]; ring_nf
  rw [hper, hq]
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [(abs_le.mp hKt).1, Real.pi_pos]
  · linarith [(abs_le.mp hKt).2, Real.pi_pos]

-- Smooth cutoff χ : ℝ → [0, 1]
noncomputable def chi (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - P.δ / 2) / (P.t1 - P.η - P.δ / 2)) *
    Real.smoothTransition ((1 - P.δ / 2 - t) / (1 - P.δ / 2 - (P.t2 + P.η)))

lemma contDiff_chi : ContDiff ℝ (⊤ : ℕ∞) P.chi := by
  unfold chi
  refine (Real.smoothTransition.contDiff.comp ?_).mul (Real.smoothTransition.contDiff.comp ?_)
  · exact ((contDiff_id.sub contDiff_const).div_const _)
  · exact ((contDiff_const.sub contDiff_id).div_const _)

lemma chi_nonneg (t : ℝ) : 0 ≤ P.chi t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma chi_le_one (t : ℝ) : P.chi t ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((t - P.δ / 2) / (P.t1 - P.η - P.δ / 2))
  have h2 := Real.smoothTransition.le_one ((1 - P.δ / 2 - t) / (1 - P.δ / 2 - (P.t2 + P.η)))
  have h1n := Real.smoothTransition.nonneg ((t - P.δ / 2) / (P.t1 - P.η - P.δ / 2))
  have h2n := Real.smoothTransition.nonneg ((1 - P.δ / 2 - t) / (1 - P.δ / 2 - (P.t2 + P.η)))
  unfold chi; nlinarith

lemma chi_zero_of_le {t : ℝ} (ht : t ≤ P.δ / 2) : P.chi t = 0 := by
  unfold chi
  have hd : 0 < P.t1 - P.η - P.δ / 2 := by linarith [P.t1_sub_η_gt]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
    zero_mul]

lemma chi_zero_of_ge {t : ℝ} (ht : 1 - P.δ / 2 ≤ t) : P.chi t = 0 := by
  unfold chi
  have hd : 0 < 1 - P.δ / 2 - (P.t2 + P.η) := by linarith [P.t2_add_η_lt]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
    mul_zero]

lemma chi_one_of_mem {t : ℝ} (h1 : P.t1 - P.η ≤ t) (h2 : t ≤ P.t2 + P.η) : P.chi t = 1 := by
  unfold chi
  have hd1 : 0 < P.t1 - P.η - P.δ / 2 := by linarith [P.t1_sub_η_gt]
  have hd2 : 0 < 1 - P.δ / 2 - (P.t2 + P.η) := by linarith [P.t2_add_η_lt]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hd1).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd2).mpr (by linarith)), mul_one]

lemma chi_lt_one_of_lt {t : ℝ} (ht : t < P.t1 - P.η) : P.chi t < 1 := by
  unfold chi
  have hd1 : 0 < P.t1 - P.η - P.δ / 2 := by linarith [P.t1_sub_η_gt]
  have h1 : Real.smoothTransition ((t - P.δ / 2) / (P.t1 - P.η - P.δ / 2)) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one ((div_lt_one hd1).mpr (by linarith))
  have h2 := Real.smoothTransition.le_one ((1 - P.δ / 2 - t) / (1 - P.δ / 2 - (P.t2 + P.η)))
  have h1n := Real.smoothTransition.nonneg ((t - P.δ / 2) / (P.t1 - P.η - P.δ / 2))
  have h2n := Real.smoothTransition.nonneg ((1 - P.δ / 2 - t) / (1 - P.δ / 2 - (P.t2 + P.η)))
  nlinarith

lemma chi_lt_one_of_gt {t : ℝ} (ht : P.t2 + P.η < t) : P.chi t < 1 := by
  unfold chi
  have hd2 : 0 < 1 - P.δ / 2 - (P.t2 + P.η) := by linarith [P.t2_add_η_lt]
  have h2 : Real.smoothTransition ((1 - P.δ / 2 - t) / (1 - P.δ / 2 - (P.t2 + P.η))) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one ((div_lt_one hd2).mpr (by linarith))
  have h1 := Real.smoothTransition.le_one ((t - P.δ / 2) / (P.t1 - P.η - P.δ / 2))
  have h1n := Real.smoothTransition.nonneg ((t - P.δ / 2) / (P.t1 - P.η - P.δ / 2))
  have h2n := Real.smoothTransition.nonneg ((1 - P.δ / 2 - t) / (1 - P.δ / 2 - (P.t2 + P.η)))
  nlinarith

-- Odd smooth Zoll function h : ℝ → (-1, 1)
noncomputable def hPos (t : ℝ) : ℝ :=
  P.chi t * (1 - t) * Real.cos (2 * P.K * t)

noncomputable def h (t : ℝ) : ℝ :=
  P.hPos t - P.hPos (-t)

lemma contDiff_hPos : ContDiff ℝ (⊤ : ℕ∞) P.hPos :=
  ((P.contDiff_chi.mul (contDiff_const.sub contDiff_id)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

lemma contDiff_h : ContDiff ℝ (⊤ : ℕ∞) P.h :=
  P.contDiff_hPos.sub (P.contDiff_hPos.comp contDiff_neg)

lemma h_odd (t : ℝ) : P.h (-t) = -P.h t := by
  unfold h; simp only [neg_neg]; ring

lemma h_eq_hPos {t : ℝ} (ht : 0 ≤ t) : P.h t = P.hPos t := by
  unfold h hPos
  have h0 : P.chi (-t) = 0 := P.chi_zero_of_le (by linarith [P.δ_pos])
  simp [h0]

lemma h_eq_neg_hPos {t : ℝ} (ht : t ≤ 0) : P.h t = -P.hPos (-t) := by
  have h1 : P.h (-t) = P.hPos (-t) := P.h_eq_hPos (by linarith)
  have h2 := P.h_odd t
  linarith

lemma h_zero_of_abs_le {t : ℝ} (ht : |t| ≤ P.δ / 2) : P.h t = 0 := by
  unfold h hPos
  have h1 : P.chi t = 0 := P.chi_zero_of_le (abs_le.mp ht).2
  have h2 : P.chi (-t) = 0 := P.chi_zero_of_le (by linarith [(abs_le.mp ht).1])
  simp [h1, h2]

lemma h_zero_of_abs_ge {t : ℝ} (ht : 1 - P.δ / 2 ≤ |t|) : P.h t = 0 := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    rw [P.h_eq_hPos h0]; unfold hPos; simp [P.chi_zero_of_ge ht]
  · rw [abs_of_neg h0] at ht
    rw [P.h_eq_neg_hPos h0.le]; unfold hPos; simp [P.chi_zero_of_ge ht]

lemma abs_h_le_one_sub_abs {t : ℝ} (ht : |t| ≤ 1) : |P.h t| ≤ 1 - |t| := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    rw [P.h_eq_hPos h0]; unfold hPos
    rw [abs_mul, abs_mul, abs_of_nonneg (P.chi_nonneg t), abs_of_nonneg (by linarith)]
    have hc := Real.abs_cos_le_one (2 * P.K * t)
    have hchi := P.chi_le_one t
    have hchin := P.chi_nonneg t
    have h1 : P.chi t * (1 - t) ≤ 1 - t := by nlinarith
    have h2 : 0 ≤ P.chi t * (1 - t) := by positivity
    nlinarith
  · rw [abs_of_neg h0] at ht ⊢
    rw [P.h_eq_neg_hPos h0.le, abs_neg]; unfold hPos
    rw [abs_mul, abs_mul, abs_of_nonneg (P.chi_nonneg (-t)), abs_of_nonneg (by linarith)]
    have hc := Real.abs_cos_le_one (2 * P.K * (-t))
    have hchi := P.chi_le_one (-t)
    have hchin := P.chi_nonneg (-t)
    have h1 : P.chi (-t) * (1 - -t) ≤ 1 - -t := by nlinarith
    have h2 : 0 ≤ P.chi (-t) * (1 - -t) := by positivity
    nlinarith

lemma abs_h_lt_one_sub_abs {t : ℝ} (ht : |t| < 1)
    (hout : |t| < P.t1 - P.η ∨ P.t2 + P.η < |t|) : |P.h t| < 1 - |t| := by
  have hchi_lt : P.chi |t| < 1 := by
    rcases hout with h1 | h2
    · exact P.chi_lt_one_of_lt h1
    · exact P.chi_lt_one_of_gt h2
  have h1t : 0 < 1 - |t| := by linarith
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at hchi_lt h1t ⊢
    rw [P.h_eq_hPos h0]; unfold hPos
    rw [abs_mul, abs_mul, abs_of_nonneg (P.chi_nonneg t), abs_of_nonneg h1t.le]
    have hc := Real.abs_cos_le_one (2 * P.K * t)
    have hchin := P.chi_nonneg t
    have h1 : P.chi t * (1 - t) < 1 - t := by nlinarith
    have h2 : 0 ≤ P.chi t * (1 - t) := by positivity
    nlinarith
  · rw [abs_of_neg h0] at hchi_lt h1t ⊢
    rw [P.h_eq_neg_hPos h0.le, abs_neg]; unfold hPos
    rw [abs_mul, abs_mul, abs_of_nonneg (P.chi_nonneg (-t)), abs_of_nonneg h1t.le]
    have hc := Real.abs_cos_le_one (2 * P.K * (-t))
    have hchin := P.chi_nonneg (-t)
    have h1 : P.chi (-t) * (1 - -t) < 1 - -t := by nlinarith
    have h2 : 0 ≤ P.chi (-t) * (1 - -t) := by positivity
    nlinarith

lemma one_add_h_ge_δ_half (t : ℝ) : P.δ / 2 ≤ 1 + P.h t := by
  by_cases h1 : |t| ≤ P.δ / 2
  · rw [P.h_zero_of_abs_le h1]; linarith [P.δ_le]
  · by_cases h2 : 1 - P.δ / 2 ≤ |t|
    · rw [P.h_zero_of_abs_ge h2]; linarith [P.δ_le]
    · push Not at h1 h2
      have hle : |P.h t| ≤ 1 - |t| := P.abs_h_le_one_sub_abs (by linarith [P.δ_pos])
      linarith [(abs_le.mp hle).1]

lemma one_add_h_pos (t : ℝ) : 0 < 1 + P.h t :=
  lt_of_lt_of_le (by linarith [P.δ_pos]) (P.one_add_h_ge_δ_half t)

lemma one_add_h_le_two (t : ℝ) : 1 + P.h t ≤ 2 := by
  by_cases h2 : 1 - P.δ / 2 ≤ |t|
  · rw [P.h_zero_of_abs_ge h2]; norm_num
  · push Not at h2
    have hle : |P.h t| ≤ 1 - |t| := P.abs_h_le_one_sub_abs (by linarith [P.δ_pos])
    linarith [(abs_le.mp hle).2, abs_nonneg t]

-- =========================================================================
-- Smooth derivative Z' : ℝ → ℝ and height Z : ℝ → ℝ
-- =========================================================================

noncomputable def Z'North (w : ℝ) : ℝ :=
  -Real.cos (P.K * w) * Real.sqrt (2 + 2 * ((1 - w) / (1 + w)) * Real.cos (2 * P.K * w))

noncomputable def Z'South (w : ℝ) : ℝ :=
  -Real.sin (P.K * (-w)) * Real.sqrt (2 - 2 * ((1 + w) / (1 - w)) * Real.cos (2 * P.K * (-w)))

noncomputable def Z'Out (w : ℝ) : ℝ :=
  -Real.sqrt (1 + (2 * P.h w + P.h w ^ 2) / (1 - w ^ 2))

noncomputable def Z' (w : ℝ) : ℝ :=
  if P.t1 ≤ w ∧ w ≤ P.t2 then P.Z'North w
  else if P.t1 ≤ -w ∧ -w ≤ P.t2 then P.Z'South w
  else P.Z'Out w

lemma north_radicand_pos {w : ℝ} (hw1 : 0 < w) (hw2 : w < 1) :
    0 < 2 + 2 * ((1 - w) / (1 + w)) * Real.cos (2 * P.K * w) := by
  have h1w : 0 < 1 + w := by linarith
  have hc : -1 ≤ Real.cos (2 * P.K * w) := Real.neg_one_le_cos _
  have hdiv : 0 ≤ (1 - w) / (1 + w) := div_nonneg (by linarith) h1w.le
  have hge : 2 - 2 * ((1 - w) / (1 + w)) ≤
      2 + 2 * ((1 - w) / (1 + w)) * Real.cos (2 * P.K * w) := by nlinarith
  have heq : 2 - 2 * ((1 - w) / (1 + w)) = 4 * w / (1 + w) := by
    field_simp [ne_of_gt h1w]; ring
  rw [heq] at hge
  exact lt_of_lt_of_le (div_pos (by linarith) h1w) hge

lemma south_radicand_pos {w : ℝ} (hw1 : 0 < -w) (hw2 : -w < 1) :
    0 < 2 - 2 * ((1 + w) / (1 - w)) * Real.cos (2 * P.K * (-w)) := by
  have h1w : 0 < 1 - w := by linarith
  have hc : Real.cos (2 * P.K * (-w)) ≤ 1 := Real.cos_le_one _
  have hdiv : 0 ≤ (1 + w) / (1 - w) := div_nonneg (by linarith) h1w.le
  have hge : 2 - 2 * ((1 + w) / (1 - w)) ≤
      2 - 2 * ((1 + w) / (1 - w)) * Real.cos (2 * P.K * (-w)) := by nlinarith
  have heq : 2 - 2 * ((1 + w) / (1 - w)) = 4 * (-w) / (1 - w) := by
    field_simp [ne_of_gt h1w]; ring
  rw [heq] at hge
  exact lt_of_lt_of_le (div_pos (by linarith) h1w) hge

lemma north_sq_eq {w : ℝ} (h1 : P.t1 - P.η ≤ w) (h2 : w ≤ P.t2 + P.η) :
    P.Z'North w ^ 2 = 1 + (2 * P.h w + P.h w ^ 2) / (1 - w ^ 2) := by
  have hw0 : 0 < w := by linarith [P.t1_sub_η_gt, P.δ_pos]
  have hw_lt : w < 1 := by linarith [P.t2_add_η_lt, P.δ_pos]
  have hrad : 0 ≤ 2 + 2 * ((1 - w) / (1 + w)) * Real.cos (2 * P.K * w) := by
    have h1w : 0 < 1 + w := by linarith
    have hc : -1 ≤ Real.cos (2 * P.K * w) := Real.neg_one_le_cos _
    have hdiv : 0 ≤ (1 - w) / (1 + w) := div_nonneg (by linarith) h1w.le
    have hge : 2 - 2 * ((1 - w) / (1 + w)) ≤
        2 + 2 * ((1 - w) / (1 + w)) * Real.cos (2 * P.K * w) := by nlinarith
    have heq : 2 - 2 * ((1 - w) / (1 + w)) = 4 * w / (1 + w) := by
      field_simp [ne_of_gt h1w]; ring
    rw [heq] at hge; exact le_trans (div_nonneg (by linarith) h1w.le) hge
  have hh : P.h w = (1 - w) * Real.cos (2 * P.K * w) := by
    rw [P.h_eq_hPos hw0.le]; unfold hPos; rw [P.chi_one_of_mem h1 h2, one_mul]
  unfold Z'North
  rw [mul_pow, neg_sq, Real.sq_sqrt hrad, hh]
  have hcos2 : Real.cos (2 * P.K * w) = 2 * Real.cos (P.K * w) ^ 2 - 1 := by
    rw [show 2 * P.K * w = 2 * (P.K * w) by ring, Real.cos_two_mul]
  rw [hcos2]
  have h1w : (1 - w ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h1pw : (1 + w : ℝ) ≠ 0 := by linarith
  field_simp [h1w, h1pw]
  ring

lemma south_sq_eq {w : ℝ} (h1 : P.t1 - P.η ≤ -w) (h2 : -w ≤ P.t2 + P.η) :
    P.Z'South w ^ 2 = 1 + (2 * P.h w + P.h w ^ 2) / (1 - w ^ 2) := by
  have hs0 : 0 < -w := by linarith [P.t1_sub_η_gt, P.δ_pos]
  have hs_lt : -w < 1 := by linarith [P.t2_add_η_lt, P.δ_pos]
  have hrad : 0 ≤ 2 - 2 * ((1 + w) / (1 - w)) * Real.cos (2 * P.K * (-w)) := by
    have h1w : 0 < 1 - w := by linarith
    have hc : Real.cos (2 * P.K * (-w)) ≤ 1 := Real.cos_le_one _
    have hdiv : 0 ≤ (1 + w) / (1 - w) := div_nonneg (by linarith) h1w.le
    have hge : 2 - 2 * ((1 + w) / (1 - w)) ≤
        2 - 2 * ((1 + w) / (1 - w)) * Real.cos (2 * P.K * (-w)) := by nlinarith
    have heq : 2 - 2 * ((1 + w) / (1 - w)) = 4 * (-w) / (1 - w) := by
      field_simp [ne_of_gt h1w]; ring
    rw [heq] at hge; exact le_trans (div_nonneg (by linarith) h1w.le) hge
  have hh : P.h w = -(1 + w) * Real.cos (2 * P.K * (-w)) := by
    rw [P.h_eq_neg_hPos (by linarith)]; unfold hPos
    rw [P.chi_one_of_mem h1 h2]; ring
  unfold Z'South
  rw [mul_pow, neg_sq, Real.sq_sqrt hrad, hh]
  have hcos2 : Real.cos (2 * P.K * (-w)) = 1 - 2 * Real.sin (P.K * (-w)) ^ 2 := by
    rw [show 2 * P.K * (-w) = 2 * (P.K * (-w)) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (P.K * (-w)); linarith
  rw [hcos2]
  have h1w : (1 - w ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h1mw : (1 - w : ℝ) ≠ 0 := by linarith
  field_simp [h1w, h1mw]
  ring

lemma Z'North_eq_Z'Out {w : ℝ} (h1 : P.t1 - P.η ≤ w) (h2 : w ≤ P.t2 + P.η)
    (hcos : 0 ≤ Real.cos (P.K * w)) : P.Z'North w = P.Z'Out w := by
  unfold Z'Out
  rw [← P.north_sq_eq h1 h2]
  have hle : P.Z'North w ≤ 0 := by
    unfold Z'North
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcos) (Real.sqrt_nonneg _)
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hle, neg_neg]

lemma Z'South_eq_Z'Out {w : ℝ} (h1 : P.t1 - P.η ≤ -w) (h2 : -w ≤ P.t2 + P.η)
    (hsin : 0 ≤ Real.sin (P.K * (-w))) : P.Z'South w = P.Z'Out w := by
  unfold Z'Out
  rw [← P.south_sq_eq h1 h2]
  have hle : P.Z'South w ≤ 0 := by
    unfold Z'South
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsin) (Real.sqrt_nonneg _)
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hle, neg_neg]

lemma out_radicand_pos {w : ℝ} (hout : |w| < P.t1 - P.η ∨ P.t2 + P.η < |w|) :
    0 < 1 + (2 * P.h w + P.h w ^ 2) / (1 - w ^ 2) := by
  by_cases hge : 1 - P.δ / 2 ≤ |w|
  · rw [P.h_zero_of_abs_ge hge]; norm_num
  · push Not at hge
    have hw_lt : |w| < 1 := by linarith [P.δ_pos]
    have h1w : 0 < 1 - w ^ 2 := by
      have : w ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      linarith
    have heq : 1 + (2 * P.h w + P.h w ^ 2) / (1 - w ^ 2) =
        ((1 + P.h w) ^ 2 - w ^ 2) / (1 - w ^ 2) := by
      field_simp [ne_of_gt h1w]; ring
    rw [heq]
    apply div_pos _ h1w
    have habs : |P.h w| < 1 - |w| := P.abs_h_lt_one_sub_abs hw_lt hout
    have hlow : |w| < 1 + P.h w := by linarith [(abs_lt.mp habs).1]
    have : w ^ 2 < (1 + P.h w) ^ 2 := by
      rw [← sq_abs w]; nlinarith [abs_nonneg w]
    linarith

lemma Z'_eq_neg_one_of_abs_le {w : ℝ} (hw : |w| ≤ P.δ / 2) : P.Z' w = -1 := by
  have ht1 : ¬(P.t1 ≤ w ∧ w ≤ P.t2) := by
    intro ⟨h1, _⟩; linarith [(abs_le.mp hw).2, P.t1_sub_η_gt, P.η_pos]
  have ht2 : ¬(P.t1 ≤ -w ∧ -w ≤ P.t2) := by
    intro ⟨h1, _⟩; linarith [(abs_le.mp hw).1, P.t1_sub_η_gt, P.η_pos]
  unfold Z'
  rw [if_neg ht1, if_neg ht2]
  unfold Z'Out
  rw [P.h_zero_of_abs_le hw]
  norm_num

lemma Z'_eq_neg_one_of_abs_ge {w : ℝ} (hw : 1 - P.δ / 2 ≤ |w|) : P.Z' w = -1 := by
  have ht1 : ¬(P.t1 ≤ w ∧ w ≤ P.t2) := by
    intro ⟨h1, h2⟩
    have : w ≤ 1 - P.δ / 2 := by linarith [P.t2_add_η_lt, P.η_pos]
    have hw0 : 0 ≤ w := by linarith [P.t1_sub_η_gt, P.δ_pos, P.η_pos]
    rw [abs_of_nonneg hw0] at hw; linarith [P.t2_add_η_lt, P.η_pos]
  have ht2 : ¬(P.t1 ≤ -w ∧ -w ≤ P.t2) := by
    intro ⟨h1, h2⟩
    have hw0 : 0 ≤ -w := by linarith [P.t1_sub_η_gt, P.δ_pos, P.η_pos]
    rw [abs_of_nonpos (by linarith)] at hw; linarith [P.t2_add_η_lt, P.η_pos]
  unfold Z'
  rw [if_neg ht1, if_neg ht2]
  unfold Z'Out
  rw [P.h_zero_of_abs_ge hw]
  norm_num

lemma metric_id_Z' {w : ℝ} (hw : |w| ≤ 1) :
    w ^ 2 + (1 - w ^ 2) * P.Z' w ^ 2 = (1 + P.h w) ^ 2 := by
  by_cases hge : 1 - P.δ / 2 ≤ |w|
  · rw [P.Z'_eq_neg_one_of_abs_ge hge, P.h_zero_of_abs_ge hge]; ring
  · push Not at hge
    have h1w : (1 - w ^ 2 : ℝ) ≠ 0 := by
      have : |w| < 1 := by linarith [P.δ_pos]
      have : w ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      linarith
    have hsq : P.Z' w ^ 2 = 1 + (2 * P.h w + P.h w ^ 2) / (1 - w ^ 2) := by
      unfold Z'
      split_ifs with hN hS
      · exact P.north_sq_eq (by linarith [P.η_pos]) (by linarith [P.η_pos])
      · exact P.south_sq_eq (by linarith [P.η_pos]) (by linarith [P.η_pos])
      · unfold Z'Out
        rw [neg_sq, Real.sq_sqrt]
        have hpos : 0 ≤ ((1 + P.h w) ^ 2 - w ^ 2) / (1 - w ^ 2) := by
          apply div_nonneg
          · have habs := P.abs_h_le_one_sub_abs hw
            have hlow : |w| ≤ 1 + P.h w := by linarith [(abs_le.mp habs).1]
            rw [← sq_abs w]; nlinarith [abs_nonneg w]
          · have : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
            linarith
        have heq : 1 + (2 * P.h w + P.h w ^ 2) / (1 - w ^ 2) =
            ((1 + P.h w) ^ 2 - w ^ 2) / (1 - w ^ 2) := by field_simp [h1w]; ring
        linarith
    rw [hsq]
    field_simp [h1w]
    ring

lemma abs_Z'_le_two (w : ℝ) : |P.Z' w| ≤ 2 := by
  by_cases hge : 1 - P.δ / 2 ≤ |w|
  · rw [P.Z'_eq_neg_one_of_abs_ge hge]; norm_num
  · push Not at hge
    have hw : |w| < 1 := by linarith [P.δ_pos]
    have h1w : 0 < 1 - w ^ 2 := by
      have : w ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      linarith
    have hmet := P.metric_id_Z' hw.le
    have habs : |P.h w| ≤ 1 - |w| := P.abs_h_le_one_sub_abs hw.le
    have hhi : 1 + P.h w ≤ 2 - |w| := by linarith [(abs_le.mp habs).2]
    have hlo : 0 ≤ 1 + P.h w := (P.one_add_h_pos w).le
    have hsq1 : (1 + P.h w) ^ 2 - w ^ 2 ≤ 4 * (1 - w ^ 2) := by
      have h1 : (1 + P.h w) ^ 2 ≤ (2 - |w|) ^ 2 := by nlinarith
      have h2 : (2 - |w|) ^ 2 - |w| ^ 2 = 4 * (1 - |w|) := by ring
      have h3 : 4 * (1 - |w|) ≤ 4 * (1 - |w| ^ 2) := by nlinarith [abs_nonneg w]
      rw [← sq_abs w]
      linarith
    have hsq2 : P.Z' w ^ 2 ≤ 4 := by nlinarith
    rw [← sq_abs] at hsq2
    nlinarith [abs_nonneg (P.Z' w)]

lemma contDiff_Z' : ContDiff ℝ (⊤ : ℕ∞) P.Z' := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hN : P.t1 - P.η / 2 < w ∧ w < P.t2 + P.η / 2
  · have hev : P.Z' =ᶠ[nhds w] P.Z'North := by
      filter_upwards [Ioo_mem_nhds hN.1 hN.2] with u hu
      unfold Z'
      by_cases hIn : P.t1 ≤ u ∧ u ≤ P.t2
      · rw [if_pos hIn]
      · rw [if_neg hIn]
        have hNotS : ¬(P.t1 ≤ -u ∧ -u ≤ P.t2) := by
          intro ⟨hs1, _⟩; linarith [hu.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
        rw [if_neg hNotS]
        have hcos : 0 ≤ Real.cos (P.K * u) := by
          by_cases hlt : u < P.t1
          · exact (P.cos_K_pos_near_t1 (abs_le.mpr ⟨by linarith [hu.1, P.η_pos],
              by linarith [P.η_pos]⟩)).le
          · have hgt : P.t2 < u := by
              push Not at hlt; by_contra hle; exact hIn ⟨hlt, le_of_not_gt hle⟩
            exact (P.cos_K_pos_near_t2 (abs_le.mpr ⟨by linarith [P.η_pos],
              by linarith [hu.2, P.η_pos]⟩)).le
        exact (P.Z'North_eq_Z'Out (by linarith [hu.1, P.η_pos])
          (by linarith [hu.2, P.η_pos]) hcos).symm
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    unfold Z'North
    have hrad : 0 < 2 + 2 * ((1 - w) / (1 + w)) * Real.cos (2 * P.K * w) :=
      P.north_radicand_pos
        (by linarith [hN.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos])
        (by linarith [hN.2, P.t2_add_η_lt, P.δ_pos, P.η_pos])
    have h1w : (1 + w : ℝ) ≠ 0 := by linarith [hN.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
    have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => -Real.cos (P.K * u)) w :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg.contDiffAt
    have hc2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u => 2 + 2 * ((1 - u) / (1 + u)) * Real.cos (2 * P.K * u)) w := by
      refine contDiffAt_const.add ((contDiffAt_const.mul ?_).mul ?_)
      · exact (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) h1w
      · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt
    exact hc1.mul (hc2.sqrt (ne_of_gt hrad))
  · by_cases hS : P.t1 - P.η / 2 < -w ∧ -w < P.t2 + P.η / 2
    · have hev : P.Z' =ᶠ[nhds w] P.Z'South := by
        filter_upwards [Ioo_mem_nhds (by linarith [hS.2] : -(P.t2 + P.η / 2) < w)
          (by linarith [hS.1] : w < -(P.t1 - P.η / 2))] with u hu
        unfold Z'
        have hNotN : ¬(P.t1 ≤ u ∧ u ≤ P.t2) := by
          intro ⟨hn1, _⟩; linarith [hu.2, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
        rw [if_neg hNotN]
        by_cases hIn : P.t1 ≤ -u ∧ -u ≤ P.t2
        · rw [if_pos hIn]
        · rw [if_neg hIn]
          have hsin : 0 ≤ Real.sin (P.K * (-u)) := by
            by_cases hlt : -u < P.t1
            · exact (P.sin_K_pos_near_t1 (abs_le.mpr ⟨by linarith [hu.2, P.η_pos],
                by linarith [P.η_pos]⟩)).le
            · have hgt : P.t2 < -u := by
                push Not at hlt; by_contra hle; exact hIn ⟨hlt, le_of_not_gt hle⟩
              exact (P.sin_K_pos_near_t2 (abs_le.mpr ⟨by linarith [P.η_pos],
                by linarith [hu.1, P.η_pos]⟩)).le
          exact (P.Z'South_eq_Z'Out (by linarith [hu.2, P.η_pos])
            (by linarith [hu.1, P.η_pos]) hsin).symm
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      unfold Z'South
      have hrad : 0 < 2 - 2 * ((1 + w) / (1 - w)) * Real.cos (2 * P.K * (-w)) :=
        P.south_radicand_pos
          (by linarith [hS.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos])
          (by linarith [hS.2, P.t2_add_η_lt, P.δ_pos, P.η_pos])
      have h1w : (1 - w : ℝ) ≠ 0 := by linarith [hS.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
      have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => -Real.sin (P.K * (-u))) w :=
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_neg)).neg.contDiffAt
      have hc2 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun u => 2 - 2 * ((1 + u) / (1 - u)) * Real.cos (2 * P.K * (-u))) w := by
        refine contDiffAt_const.sub ((contDiffAt_const.mul ?_).mul ?_)
        · exact (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) h1w
        · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_neg)).contDiffAt
      exact hc1.mul (hc2.sqrt (ne_of_gt hrad))
    · by_cases hcap : 1 - P.δ / 3 < |w|
      · have hev : P.Z' =ᶠ[nhds w] (fun _ => (-1 : ℝ)) := by
          have hmem : {u : ℝ | 1 - P.δ / 2 < |u|} ∈ nhds w :=
            (isOpen_lt continuous_const continuous_abs).mem_nhds
              (show 1 - P.δ / 2 < |w| by linarith [P.δ_pos])
          filter_upwards [hmem] with u hu
          exact P.Z'_eq_neg_one_of_abs_ge hu.le
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · push Not at hcap
        have hout_w : |w| ≤ P.t1 - P.η / 2 ∨ P.t2 + P.η / 2 ≤ |w| := by
          rcases le_or_gt 0 w with hw0 | hw0
          · rw [abs_of_nonneg hw0]
            by_contra hc; push Not at hc; exact hN hc
          · rw [abs_of_neg hw0]
            by_contra hc; push Not at hc; exact hS hc
        have hev : P.Z' =ᶠ[nhds w] P.Z'Out := by
          have hopen : {u : ℝ | u < P.t1 ∨ P.t2 < u} ∩
              {u : ℝ | -u < P.t1 ∨ P.t2 < -u} ∈ nhds w := by
            refine Filter.inter_mem ?_ ?_
            · have hw_mem : w < P.t1 ∨ P.t2 < w := by
                rcases hout_w with h1 | h2
                · left; linarith [(abs_le.mp h1).2, P.η_pos]
                · rcases le_or_gt 0 w with hw0 | hw0
                  · rw [abs_of_nonneg hw0] at h2; right; linarith [P.η_pos]
                  · left; linarith [P.t1_sub_η_gt, P.δ_pos, P.η_pos]
              exact ((isOpen_lt continuous_id continuous_const).union
                (isOpen_lt continuous_const continuous_id)).mem_nhds hw_mem
            · have hnw_mem : -w < P.t1 ∨ P.t2 < -w := by
                rcases hout_w with h1 | h2
                · left; linarith [(abs_le.mp h1).1, P.η_pos]
                · rcases le_or_gt 0 w with hw0 | hw0
                  · left; linarith [P.t1_sub_η_gt, P.δ_pos, P.η_pos]
                  · rw [abs_of_neg hw0] at h2; right; linarith [P.η_pos]
              exact ((isOpen_lt continuous_neg continuous_const).union
                (isOpen_lt continuous_const continuous_neg)).mem_nhds hnw_mem
          filter_upwards [hopen] with u hu
          unfold Z'
          have h1 : ¬(P.t1 ≤ u ∧ u ≤ P.t2) := by
            intro ⟨a, b⟩; rcases hu.1 with c | c <;> linarith
          have h2 : ¬(P.t1 ≤ -u ∧ -u ≤ P.t2) := by
            intro ⟨a, b⟩; rcases hu.2 with c | c <;> linarith
          rw [if_neg h1, if_neg h2]
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        unfold Z'Out
        have h1w : (1 - w ^ 2 : ℝ) ≠ 0 := by
          have : |w| < 1 := by linarith [P.δ_pos]
          have : w ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
          linarith
        have hrad : 0 < 1 + (2 * P.h w + P.h w ^ 2) / (1 - w ^ 2) := by
          by_cases hstrict : |w| < P.t1 - P.η ∨ P.t2 + P.η < |w|
          · exact P.out_radicand_pos hstrict
          · push Not at hstrict
            rcases le_or_gt 0 w with hw0 | hw0
            · rw [abs_of_nonneg hw0] at hstrict hout_w
              rw [← P.north_sq_eq hstrict.1 hstrict.2]
              have hcos : 0 < Real.cos (P.K * w) := by
                rcases hout_w with h1 | h2
                · exact P.cos_K_pos_near_t1 (abs_le.mpr ⟨by linarith [P.η_pos],
                    by linarith [P.η_pos]⟩)
                · exact P.cos_K_pos_near_t2 (abs_le.mpr ⟨by linarith [P.η_pos],
                    by linarith [P.η_pos]⟩)
              have hnp : 0 < 2 + 2 * ((1 - w) / (1 + w)) * Real.cos (2 * P.K * w) :=
                P.north_radicand_pos
                  (by linarith [hstrict.1, P.t1_sub_η_gt, P.δ_pos])
                  (by linarith [hstrict.2, P.t2_add_η_lt, P.δ_pos])
              unfold Z'North; rw [mul_pow, neg_sq, Real.sq_sqrt hnp.le]; positivity
            · rw [abs_of_neg hw0] at hstrict hout_w
              rw [← P.south_sq_eq hstrict.1 hstrict.2]
              have hsin : 0 < Real.sin (P.K * (-w)) := by
                rcases hout_w with h1 | h2
                · exact P.sin_K_pos_near_t1 (abs_le.mpr ⟨by linarith [P.η_pos],
                    by linarith [P.η_pos]⟩)
                · exact P.sin_K_pos_near_t2 (abs_le.mpr ⟨by linarith [P.η_pos],
                    by linarith [P.η_pos]⟩)
              have hsp : 0 < 2 - 2 * ((1 + w) / (1 - w)) * Real.cos (2 * P.K * (-w)) :=
                P.south_radicand_pos
                  (by linarith [hstrict.1, P.t1_sub_η_gt, P.δ_pos])
                  (by linarith [hstrict.2, P.t2_add_η_lt, P.δ_pos])
              unfold Z'South; rw [mul_pow, neg_sq, Real.sq_sqrt hsp.le]; positivity
        have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => 1 + (2 * P.h u + P.h u ^ 2) / (1 - u ^ 2)) w := by
          refine contDiffAt_const.add ?_
          exact ((contDiffAt_const.mul P.contDiff_h.contDiffAt).add
            (P.contDiff_h.contDiffAt.pow 2)).div
            (contDiffAt_const.sub (contDiffAt_id.pow 2)) h1w
        exact (hc.sqrt (ne_of_gt hrad)).neg

-- =========================================================================
-- Section 2: Height Z, Plateau Oscillation, Embedding, Area 4π, Flatness
-- =========================================================================

noncomputable def Z (w : ℝ) : ℝ := ∫ u in (0 : ℝ)..w, P.Z' u

lemma continuous_Z' : Continuous P.Z' := P.contDiff_Z'.continuous

lemma hasDerivAt_Z (w : ℝ) : HasDerivAt P.Z (P.Z' w) w :=
  intervalIntegral.integral_hasDerivAt_right
    (P.continuous_Z'.intervalIntegrable 0 w)
    (P.continuous_Z'.stronglyMeasurableAtFilter _ _)
    P.continuous_Z'.continuousAt

lemma deriv_Z : deriv P.Z = P.Z' := by
  funext w; exact (P.hasDerivAt_Z w).deriv

lemma contDiff_Z : ContDiff ℝ (⊤ : ℕ∞) P.Z := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun w => (P.hasDerivAt_Z w).continuousAt
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun w => (P.hasDerivAt_Z w).differentiableAt, ?_, ?_⟩
    · simp
    · rw [P.deriv_Z]; exact P.contDiff_Z'.of_le (WithTop.coe_le_coe.mpr le_top)

lemma Z_zero : P.Z 0 = 0 := intervalIntegral.integral_same

lemma Z_sub_Z (a b : ℝ) : P.Z b - P.Z a = ∫ u in a..b, P.Z' u := by
  unfold Z
  have h : (∫ u in (0 : ℝ)..a, P.Z' u) + (∫ u in a..b, P.Z' u) = ∫ u in (0 : ℝ)..b, P.Z' u :=
    intervalIntegral.integral_add_adjacent_intervals
      (P.continuous_Z'.intervalIntegrable 0 a) (P.continuous_Z'.intervalIntegrable a b)
  linarith

lemma Z_eq_neg_of_abs_le {w : ℝ} (hw : |w| ≤ P.δ / 2) : P.Z w = -w := by
  unfold Z
  have hcongr : ∫ u in (0 : ℝ)..w, P.Z' u = ∫ u in (0 : ℝ)..w, (-1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have habs : |u| ≤ P.δ / 2 := by
      rcases le_or_gt 0 w with h0 | h0
      · rw [Set.uIcc_of_le h0] at hu
        rw [abs_of_nonneg hu.1]; linarith [(abs_le.mp hw).2, hu.2]
      · rw [Set.uIcc_of_ge h0.le] at hu
        rw [abs_of_nonpos hu.2]; linarith [(abs_le.mp hw).1, hu.1]
    exact P.Z'_eq_neg_one_of_abs_le habs
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma Z'_neg_of_outside {w : ℝ} (hw : |w| ≤ P.t1 ∨ P.t2 ≤ |w|) : P.Z' w < 0 := by
  by_cases hge : 1 - P.δ / 2 ≤ |w|
  · rw [P.Z'_eq_neg_one_of_abs_ge hge]; norm_num
  · push Not at hge
    by_cases hstrict : |w| < P.t1 - P.η ∨ P.t2 + P.η < |w|
    · have h1 : ¬(P.t1 ≤ w ∧ w ≤ P.t2) := by
        intro ⟨a, b⟩
        have hw0 : 0 ≤ w := by linarith [P.δ_pos, P.t1_sub_η_gt, P.η_pos]
        rw [abs_of_nonneg hw0] at hstrict
        rcases hstrict with h | h <;> linarith [P.η_pos]
      have h2 : ¬(P.t1 ≤ -w ∧ -w ≤ P.t2) := by
        intro ⟨a, b⟩
        have hw0 : 0 ≤ -w := by linarith [P.δ_pos, P.t1_sub_η_gt, P.η_pos]
        rw [abs_of_nonpos (by linarith)] at hstrict
        rcases hstrict with h | h <;> linarith [P.η_pos]
      unfold Z'
      rw [if_neg h1, if_neg h2]
      unfold Z'Out
      exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (P.out_radicand_pos hstrict))
    · push Not at hstrict
      rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0] at hstrict hw
        have hcos : 0 < Real.cos (P.K * w) := by
          rcases hw with h1 | h2
          · exact P.cos_K_pos_near_t1 (abs_le.mpr ⟨by linarith [P.η_pos], by linarith [P.η_pos]⟩)
          · exact P.cos_K_pos_near_t2 (abs_le.mpr ⟨by linarith [P.η_pos], by linarith [P.η_pos]⟩)
        have hnp : 0 < 2 + 2 * ((1 - w) / (1 + w)) * Real.cos (2 * P.K * w) :=
          P.north_radicand_pos
            (by linarith [hstrict.1, P.t1_sub_η_gt, P.δ_pos])
            (by linarith [hstrict.2, P.t2_add_η_lt, P.δ_pos])
        have hEq : P.Z' w = P.Z'North w := by
          unfold Z'
          split_ifs with hN hS
          · rfl
          · exfalso; linarith [hS.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
          · exact (P.Z'North_eq_Z'Out hstrict.1 hstrict.2 hcos.le).symm
        rw [hEq]; unfold Z'North
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hcos) (Real.sqrt_pos.mpr hnp)
      · rw [abs_of_neg hw0] at hstrict hw
        have hsin : 0 < Real.sin (P.K * (-w)) := by
          rcases hw with h1 | h2
          · exact P.sin_K_pos_near_t1 (abs_le.mpr ⟨by linarith [P.η_pos], by linarith [P.η_pos]⟩)
          · exact P.sin_K_pos_near_t2 (abs_le.mpr ⟨by linarith [P.η_pos], by linarith [P.η_pos]⟩)
        have hsp : 0 < 2 - 2 * ((1 + w) / (1 - w)) * Real.cos (2 * P.K * (-w)) :=
          P.south_radicand_pos
            (by linarith [hstrict.1, P.t1_sub_η_gt, P.δ_pos])
            (by linarith [hstrict.2, P.t2_add_η_lt, P.δ_pos])
        have hEq : P.Z' w = P.Z'South w := by
          unfold Z'
          split_ifs with hN hS
          · exfalso; linarith [hN.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
          · rfl
          · exact (P.Z'South_eq_Z'Out hstrict.1 hstrict.2 hsin.le).symm
        rw [hEq]; unfold Z'South
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsin) (Real.sqrt_pos.mpr hsp)

lemma integral_nonpos_of_le {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ u ∈ Set.Icc a b, f u ≤ 0) : ∫ u in a..b, f u ≤ 0 := by
  have h : 0 ≤ ∫ u in a..b, (-f u) :=
    intervalIntegral.integral_nonneg hab fun u hu => neg_nonneg.mpr (hf u hu)
  rw [intervalIntegral.integral_neg] at h
  linarith

lemma abs_Z_sub_le {a b : ℝ} (hab : a ≤ b) : |P.Z b - P.Z a| ≤ 2 * (b - a) := by
  rw [P.Z_sub_Z a b]
  have h : |∫ u in a..b, P.Z' u| ≤ ∫ u in a..b, |P.Z' u| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : ∫ u in a..b, |P.Z' u| ≤ ∫ _ in a..b, (2 : ℝ) := by
    apply intervalIntegral.integral_mono_on hab
      (P.continuous_Z'.abs.intervalIntegrable a b) (continuous_const.intervalIntegrable a b)
    intro u _; exact P.abs_Z'_le_two u
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

-- Half-period pairing oscillation lemma
lemma half_period_osc_bound {a b p C0 : ℝ} (hp : 0 < p) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ u ∈ Set.Icc a b, |f u| ≤ 2)
    (hf_pair : ∀ u, a ≤ u → u + p ≤ b → |f u + f (u + p)| ≤ C0) (hC0 : 0 ≤ C0) :
    |∫ u in a..b, f u| ≤ ((b - a) / 2) * C0 + 4 * p := by
  let n : ℕ := ⌊(b - a) / (2 * p)⌋₊
  have hn_le : (n : ℝ) * (2 * p) ≤ b - a := by
    have h1 : (n : ℝ) ≤ (b - a) / (2 * p) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
    exact (le_div_iff₀ (by positivity)).mp h1
  have hn_gt : b - a < ((n : ℝ) + 1) * (2 * p) := by
    have h1 : (b - a) / (2 * p) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    exact (div_lt_iff₀ (by positivity)).mp h1
  have hstep : ∀ k : ℕ, a + (k : ℝ) * (2 * p) ≤ b →
      |∫ u in a..(a + (k : ℝ) * (2 * p)), f u| ≤ (k : ℝ) * (p * C0) := by
    intro k
    induction k with
    | zero =>
      intro _; simp [intervalIntegral.integral_same]
    | succ k ih =>
      intro hk
      have hk_prev : a + (k : ℝ) * (2 * p) ≤ b := by
        push_cast at hk; linarith
      let x := a + (k : ℝ) * (2 * p)
      have hx_next : a + ((k + 1 : ℕ) : ℝ) * (2 * p) = x + 2 * p := by
        simp only [x]; push_cast; ring
      rw [hx_next]
      have hsplit : ∫ u in a..(x + 2 * p), f u =
          (∫ u in a..x, f u) + ∫ u in x..(x + 2 * p), f u :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable a x) (hf_cont.intervalIntegrable x (x + 2 * p))).symm
      rw [hsplit]
      have hpair_int : ∫ u in x..(x + 2 * p), f u = ∫ u in x..(x + p), (f u + f (u + p)) := by
        have h1 : ∫ u in x..(x + 2 * p), f u =
            (∫ u in x..(x + p), f u) + ∫ u in (x + p)..(x + 2 * p), f u :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable x (x + p))
            (hf_cont.intervalIntegrable (x + p) (x + 2 * p))).symm
        have h2 : ∫ u in (x + p)..(x + 2 * p), f u = ∫ u in x..(x + p), f (u + p) := by
          have := intervalIntegral.integral_comp_add_right f p (a := x) (b := x + p)
          rw [show x + p + p = x + 2 * p by ring] at this
          exact this.symm
        have h3 : (∫ u in x..(x + p), f u) + (∫ u in x..(x + p), f (u + p)) =
            ∫ u in x..(x + p), (f u + f (u + p)) :=
          (intervalIntegral.integral_add (hf_cont.intervalIntegrable x (x + p))
            ((hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable
              x (x + p))).symm
        rw [h1, h2, h3]
      have hpair_le : |∫ u in x..(x + 2 * p), f u| ≤ p * C0 := by
        rw [hpair_int]
        have hle1 : |∫ u in x..(x + p), (f u + f (u + p))| ≤
            ∫ u in x..(x + p), |f u + f (u + p)| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
        have hle2 : ∫ u in x..(x + p), |f u + f (u + p)| ≤ ∫ _ in x..(x + p), C0 := by
          apply intervalIntegral.integral_mono_on (by linarith)
            ((hf_cont.add (hf_cont.comp
              (continuous_id.add continuous_const))).abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)
          intro u hu
          apply hf_pair u
          · have : (0 : ℝ) ≤ (k : ℝ) * (2 * p) := by positivity
            linarith [hu.1]
          · linarith [hu.2, hk, hx_next]
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
        linarith
      have htri := abs_add_le (∫ u in a..x, f u) (∫ u in x..(x + 2 * p), f u)
      have hih := ih hk_prev
      push_cast
      linarith
  let xn := a + (n : ℝ) * (2 * p)
  have hxn_le : xn ≤ b := by simp only [xn]; linarith
  have hsplit_all : ∫ u in a..b, f u = (∫ u in a..xn, f u) + ∫ u in xn..b, f u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable a xn) (hf_cont.intervalIntegrable xn b)).symm
  rw [hsplit_all]
  have hrem : |∫ u in xn..b, f u| ≤ 4 * p := by
    have hle1 : |∫ u in xn..b, f u| ≤ ∫ u in xn..b, |f u| :=
      intervalIntegral.abs_integral_le_integral_abs hxn_le
    have hle2 : ∫ u in xn..b, |f u| ≤ ∫ _ in xn..b, (2 : ℝ) := by
      apply intervalIntegral.integral_mono_on hxn_le
        (hf_cont.abs.intervalIntegrable xn b) (continuous_const.intervalIntegrable xn b)
      intro u hu
      exact hf_bdd u ⟨by have : (0 : ℝ) ≤ (n : ℝ) * (2 * p) := by positivity
                         linarith [hu.1], hu.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
    have hlen : b - xn ≤ 2 * p := by simp only [xn]; linarith
    linarith
  have hmain := hstep n hxn_le
  have htri := abs_add_le (∫ u in a..xn, f u) (∫ u in xn..b, f u)
  have hC0_bound : (n : ℝ) * (p * C0) ≤ ((b - a) / 2) * C0 := by
    have : (n : ℝ) * p ≤ (b - a) / 2 := by linarith
    nlinarith
  linarith

lemma plateau_param_bound :
    (Real.pi / P.K) / Real.sqrt P.δ + 4 * (Real.pi / P.K) ≤ P.δ / 4 := by
  have hm : (4 : ℝ) ≤ P.m := P.m_ge_four
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK_ge : 256 * Real.pi * (P.m : ℝ) ^ 3 ≤ P.K := by
    unfold K M
    push_cast
    nlinarith
  have hp_le : Real.pi / P.K ≤ 1 / (256 * (P.m : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ P.K_pos (by positivity)]
    nlinarith
  have hsqrt_le : 1 / Real.sqrt P.δ ≤ 8 * (P.m : ℝ) := by
    have hδ : P.δ = 1 / (8 * (P.m : ℝ)) := rfl
    rw [hδ, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div]
    have hge1 : (1 : ℝ) ≤ 8 * (P.m : ℝ) := by linarith
    have hsq : Real.sqrt (8 * (P.m : ℝ)) ≤ 8 * (P.m : ℝ) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 * (P.m : ℝ) by linarith),
        Real.sqrt_nonneg (8 * (P.m : ℝ))]
    exact hsq
  have h1 : (Real.pi / P.K) / Real.sqrt P.δ ≤ (8 * (P.m : ℝ)) / (256 * (P.m : ℝ) ^ 3) := by
    rw [div_eq_mul_one_div]
    have h1n : 0 ≤ Real.pi / P.K := div_nonneg hpi.le P.K_pos.le
    have h2n : 0 ≤ 1 / Real.sqrt P.δ := by positivity
    calc (Real.pi / P.K) * (1 / Real.sqrt P.δ)
        ≤ (1 / (256 * (P.m : ℝ) ^ 3)) * (8 * (P.m : ℝ)) :=
          mul_le_mul hp_le hsqrt_le h2n (by positivity)
      _ = (8 * (P.m : ℝ)) / (256 * (P.m : ℝ) ^ 3) := by ring
  have h2 : 4 * (Real.pi / P.K) ≤ 4 / (256 * (P.m : ℝ) ^ 3) := by
    have : 4 * (1 / (256 * (P.m : ℝ) ^ 3)) = 4 / (256 * (P.m : ℝ) ^ 3) := by ring
    linarith
  have h3 : (8 * (P.m : ℝ)) / (256 * (P.m : ℝ) ^ 3) + 4 / (256 * (P.m : ℝ) ^ 3) ≤ P.δ / 4 := by
    unfold δ
    rw [div_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm2 : (4 : ℝ) * (P.m : ℝ) ^ 2 ≤ (P.m : ℝ) ^ 3 := by nlinarith
    nlinarith
  linarith

lemma sqrt_diff_bound {A B : ℝ} (hA_ge : 2 * P.δ ≤ A) (hB_ge : 2 * P.δ ≤ B)
    (hAB_diff : |A - B| ≤ 4 * (Real.pi / P.K)) :
    |Real.sqrt A - Real.sqrt B| ≤ 2 * (Real.pi / P.K) / Real.sqrt P.δ := by
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith [P.δ_pos]) hA_ge
  have hB_pos : 0 < B := lt_of_lt_of_le (by linarith [P.δ_pos]) hB_ge
  have hsum_ge : 2 * Real.sqrt P.δ ≤ Real.sqrt A + Real.sqrt B := by
    have h1 : Real.sqrt P.δ ≤ Real.sqrt A := Real.sqrt_le_sqrt (by linarith [P.δ_pos])
    have h2 : Real.sqrt P.δ ≤ Real.sqrt B := Real.sqrt_le_sqrt (by linarith [P.δ_pos])
    linarith
  have hsum_pos : 0 < Real.sqrt A + Real.sqrt B :=
    add_pos (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_pos.mpr hB_pos)
  have hmul : |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) = |A - B| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr P.δ_pos)]
  have hle : |Real.sqrt A - Real.sqrt B| * (2 * Real.sqrt P.δ) ≤
      |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) :=
    mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
  linarith

lemma radicand_ge_two_δ {σ u : ℝ} (hσ : |σ| ≤ 1) (hu1 : P.t1 ≤ u) (hu2 : u < 1) :
    2 * P.δ ≤ 2 + 2 * ((1 - u) / (1 + u)) * σ := by
  have hu0 : 0 < u := by linarith [hu1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
  have h1u : 0 < 1 + u := by linarith
  have hdiv : 0 ≤ (1 - u) / (1 + u) := div_nonneg (by linarith) h1u.le
  have hge : 2 - 2 * ((1 - u) / (1 + u)) ≤ 2 + 2 * ((1 - u) / (1 + u)) * σ := by
    have := (abs_le.mp hσ).1; nlinarith
  have heq : 2 - 2 * ((1 - u) / (1 + u)) = 4 * u / (1 + u) := by
    field_simp [ne_of_gt h1u]; ring
  rw [heq] at hge
  have h4 : 2 * P.δ ≤ 4 * u / (1 + u) := by
    rw [le_div_iff₀ h1u]; unfold t1 at hu1; nlinarith
  linarith

lemma radicand_diff_le {σ u : ℝ} (hσ : |σ| ≤ 1) (hu0 : 0 < u) :
    |(2 + 2 * ((1 - u) / (1 + u)) * σ) -
      (2 + 2 * ((1 - (u + Real.pi / P.K)) / (1 + (u + Real.pi / P.K))) * σ)| ≤
    4 * (Real.pi / P.K) := by
  have hp : 0 < Real.pi / P.K := div_pos Real.pi_pos P.K_pos
  have h1u : (1 + u : ℝ) ≠ 0 := by linarith
  have h1up : (1 + (u + Real.pi / P.K) : ℝ) ≠ 0 := by linarith
  have heq : (2 + 2 * ((1 - u) / (1 + u)) * σ) -
      (2 + 2 * ((1 - (u + Real.pi / P.K)) / (1 + (u + Real.pi / P.K))) * σ) =
      σ * (4 * (Real.pi / P.K) / ((1 + u) * (1 + (u + Real.pi / P.K)))) := by
    field_simp [h1u, h1up]; ring
  rw [heq, abs_mul]
  have hden : 1 ≤ (1 + u) * (1 + (u + Real.pi / P.K)) := by nlinarith
  have hfrac : |4 * (Real.pi / P.K) / ((1 + u) * (1 + (u + Real.pi / P.K)))| ≤
      4 * (Real.pi / P.K) := by
    rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
    exact div_le_self (by positivity) hden
  nlinarith [abs_nonneg (4 * (Real.pi / P.K) / ((1 + u) * (1 + (u + Real.pi / P.K))))]

lemma north_plateau_osc {w : ℝ} (hw1 : P.t1 ≤ w) (hw2 : w ≤ P.t2) :
    |P.Z w - P.Z P.t1| ≤ P.δ / 4 := by
  rw [P.Z_sub_Z P.t1 w]
  have hcongr : ∫ u in P.t1..w, P.Z' u = ∫ u in P.t1..w, P.Z'North u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hw1] at hu
    unfold Z'
    rw [if_pos ⟨hu.1, le_trans hu.2 hw2⟩]
  rw [hcongr]
  let f : ℝ → ℝ := fun u =>
    -Real.cos (P.K * u) *
      Real.sqrt (max 0 (2 + 2 * ((1 - u) / (1 + max u 0)) * Real.cos (2 * P.K * u)))
  have hf_eq : ∀ u ∈ Set.Icc P.t1 w, P.Z'North u = f u := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
    have hu1 : u < 1 := by linarith [hu.2, hw2, P.t2_add_η_lt, P.δ_pos, P.η_pos]
    have hrad := P.north_radicand_pos hu0 hu1
    simp only [f, max_eq_left hu0.le, max_eq_right hrad.le]; rfl
  have hcongr2 : ∫ u in P.t1..w, P.Z'North u = ∫ u in P.t1..w, f u :=
    intervalIntegral.integral_congr fun u hu => by rw [Set.uIcc_of_le hw1] at hu; exact hf_eq u hu
  rw [hcongr2]
  have hf_cont : Continuous f := by
    refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.mul ?_
    refine Real.continuous_sqrt.comp (continuous_const.max ?_)
    refine continuous_const.add ((continuous_const.mul ?_).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    refine (continuous_const.sub continuous_id).div
      (continuous_const.add (continuous_id.max continuous_const)) ?_
    intro u; linarith [le_max_right u 0]
  have hp : 0 < Real.pi / P.K := div_pos Real.pi_pos P.K_pos
  have hosc := half_period_osc_bound (C0 := 2 * (Real.pi / P.K) / Real.sqrt P.δ) hp hw1 hf_cont
    (by
      intro u hu
      rw [← hf_eq u hu]
      have : P.Z'North u = P.Z' u := by
        unfold Z'; rw [if_pos ⟨hu.1, le_trans hu.2 hw2⟩]
      rw [this]; exact P.abs_Z'_le_two u)
    (by
      intro u hu1 hu2
      rw [← hf_eq u ⟨hu1, by linarith⟩, ← hf_eq (u + Real.pi / P.K) ⟨by linarith, hu2⟩]
      unfold Z'North
      have hKp : P.K * (u + Real.pi / P.K) = P.K * u + Real.pi := by
        have := ne_of_gt P.K_pos; field_simp
      have h2Kp : 2 * P.K * (u + Real.pi / P.K) = 2 * P.K * u + 2 * Real.pi := by
        have := ne_of_gt P.K_pos; field_simp
      rw [hKp, h2Kp, Real.cos_add_pi, Real.cos_add_two_pi]
      have hu0 : 0 < u := by linarith [hu1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
      have hup1 : u + Real.pi / P.K < 1 := by linarith [hu2, hw2, P.t2_add_η_lt, P.δ_pos, P.η_pos]
      have hsd := P.sqrt_diff_bound
        (P.radicand_ge_two_δ (Real.abs_cos_le_one (2 * P.K * u)) hu1 (by linarith))
        (P.radicand_ge_two_δ (Real.abs_cos_le_one (2 * P.K * u)) (by linarith) hup1)
        (P.radicand_diff_le (Real.abs_cos_le_one (2 * P.K * u)) hu0)
      set A := 2 + 2 * ((1 - u) / (1 + u)) * Real.cos (2 * P.K * u)
      set B := 2 + 2 * ((1 - (u + Real.pi / P.K)) / (1 + (u + Real.pi / P.K))) *
        Real.cos (2 * P.K * u)
      have hcomb : -Real.cos (P.K * u) * Real.sqrt A + -(-Real.cos (P.K * u)) * Real.sqrt B =
          -Real.cos (P.K * u) * (Real.sqrt A - Real.sqrt B) := by ring
      rw [hcomb, abs_mul, abs_neg]
      have hc := Real.abs_cos_le_one (P.K * u)
      nlinarith [abs_nonneg (Real.sqrt A - Real.sqrt B)])
    (by positivity)
  have hba : (w - P.t1) / 2 ≤ 1 / 2 := by
    have : w - P.t1 ≤ 1 := by linarith [hw2, P.t2_add_η_lt, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
    linarith
  have h1 : ((w - P.t1) / 2) * (2 * (Real.pi / P.K) / Real.sqrt P.δ) ≤
      (Real.pi / P.K) / Real.sqrt P.δ := by
    have hnn : 0 ≤ 2 * (Real.pi / P.K) / Real.sqrt P.δ := by positivity
    calc ((w - P.t1) / 2) * (2 * (Real.pi / P.K) / Real.sqrt P.δ)
        ≤ (1 / 2) * (2 * (Real.pi / P.K) / Real.sqrt P.δ) := mul_le_mul_of_nonneg_right hba hnn
      _ = (Real.pi / P.K) / Real.sqrt P.δ := by ring
  linarith [P.plateau_param_bound]

lemma south_plateau_osc {s : ℝ} (hs1 : P.t1 ≤ s) (hs2 : s ≤ P.t2) :
    |P.Z (-s) - P.Z (-P.t1)| ≤ P.δ / 4 := by
  have hsub : P.Z (-s) - P.Z (-P.t1) = -(∫ u in (-s)..(-P.t1), P.Z' u) := by
    have := P.Z_sub_Z (-s) (-P.t1); linarith
  rw [hsub, abs_neg]
  have hchange : ∫ u in (-s)..(-P.t1), P.Z' u = ∫ v in P.t1..s, P.Z' (-v) :=
    (intervalIntegral.integral_comp_neg P.Z' (a := P.t1) (b := s)).symm
  rw [hchange]
  have hcongr : ∫ v in P.t1..s, P.Z' (-v) = ∫ v in P.t1..s, P.Z'South (-v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hs1] at hv
    show P.Z' (-v) = P.Z'South (-v)
    unfold Z'
    have hNotN : ¬(P.t1 ≤ -v ∧ -v ≤ P.t2) := by
      intro ⟨hn, _⟩; linarith [hv.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
    rw [if_neg hNotN, if_pos ⟨by simpa using hv.1, by simpa using le_trans hv.2 hs2⟩]
  rw [hcongr]
  let f : ℝ → ℝ := fun v =>
    -Real.sin (P.K * v) *
      Real.sqrt (max 0 (2 + 2 * ((1 - v) / (1 + max v 0)) * (-Real.cos (2 * P.K * v))))
  have hf_eq : ∀ v ∈ Set.Icc P.t1 s, P.Z'South (-v) = f v := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
    have hv1 : v < 1 := by linarith [hv.2, hs2, P.t2_add_η_lt, P.δ_pos, P.η_pos]
    have hrad : 0 < 2 + 2 * ((1 - v) / (1 + v)) * (-Real.cos (2 * P.K * v)) := by
      have := P.south_radicand_pos (w := -v) (by simpa using hv0) (by simpa using hv1)
      have heq : 2 - 2 * ((1 + -v) / (1 - -v)) * Real.cos (2 * P.K * - -v) =
          2 + 2 * ((1 - v) / (1 + v)) * (-Real.cos (2 * P.K * v)) := by simp only [neg_neg]; ring
      linarith
    unfold Z'South
    simp only [f, neg_neg, max_eq_left hv0.le]
    have heq : 2 - 2 * ((1 + -v) / (1 - -v)) * Real.cos (2 * P.K * v) =
        2 + 2 * ((1 - v) / (1 + v)) * (-Real.cos (2 * P.K * v)) := by ring
    rw [heq, max_eq_right hrad.le]
  have hcongr2 : ∫ v in P.t1..s, P.Z'South (-v) = ∫ v in P.t1..s, f v :=
    intervalIntegral.integral_congr fun v hv => by rw [Set.uIcc_of_le hs1] at hv; exact hf_eq v hv
  rw [hcongr2]
  have hf_cont : Continuous f := by
    refine (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.mul ?_
    refine Real.continuous_sqrt.comp (continuous_const.max ?_)
    refine continuous_const.add ((continuous_const.mul ?_).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg)
    refine (continuous_const.sub continuous_id).div
      (continuous_const.add (continuous_id.max continuous_const)) ?_
    intro u; linarith [le_max_right u 0]
  have hp : 0 < Real.pi / P.K := div_pos Real.pi_pos P.K_pos
  have hosc := half_period_osc_bound (C0 := 2 * (Real.pi / P.K) / Real.sqrt P.δ) hp hs1 hf_cont
    (by
      intro v hv
      rw [← hf_eq v hv]
      have hNotN : ¬(P.t1 ≤ -v ∧ -v ≤ P.t2) := by
        intro ⟨hn, _⟩; linarith [hv.1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
      have : P.Z'South (-v) = P.Z' (-v) := by
        unfold Z'; rw [if_neg hNotN, if_pos ⟨by simpa using hv.1, by simpa using le_trans hv.2 hs2⟩]
      rw [this]; exact P.abs_Z'_le_two (-v))
    (by
      intro u hu1 hu2
      rw [← hf_eq u ⟨hu1, by linarith⟩, ← hf_eq (u + Real.pi / P.K) ⟨by linarith, hu2⟩]
      unfold Z'South
      simp only [neg_neg]
      have hKp : P.K * (u + Real.pi / P.K) = P.K * u + Real.pi := by
        have := ne_of_gt P.K_pos; field_simp
      have h2Kp : 2 * P.K * (u + Real.pi / P.K) = 2 * P.K * u + 2 * Real.pi := by
        have := ne_of_gt P.K_pos; field_simp
      rw [hKp, h2Kp, Real.sin_add_pi, Real.cos_add_two_pi]
      have heq1 : 2 - 2 * ((1 + -u) / (1 - -u)) * Real.cos (2 * P.K * u) =
          2 + 2 * ((1 - u) / (1 + u)) * (-Real.cos (2 * P.K * u)) := by ring
      have heq2 : 2 - 2 * ((1 + -(u + Real.pi / P.K)) / (1 - -(u + Real.pi / P.K))) *
          Real.cos (2 * P.K * u) =
          2 + 2 * ((1 - (u + Real.pi / P.K)) / (1 + (u + Real.pi / P.K))) *
            (-Real.cos (2 * P.K * u)) := by ring
      rw [heq1, heq2]
      have hu0 : 0 < u := by linarith [hu1, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
      have hup1 : u + Real.pi / P.K < 1 := by linarith [hu2, hs2, P.t2_add_η_lt, P.δ_pos, P.η_pos]
      have hσ : |-Real.cos (2 * P.K * u)| ≤ 1 := by rw [abs_neg]; exact Real.abs_cos_le_one _
      have hsd := P.sqrt_diff_bound
        (P.radicand_ge_two_δ hσ hu1 (by linarith))
        (P.radicand_ge_two_δ hσ (by linarith) hup1)
        (P.radicand_diff_le hσ hu0)
      set A := 2 + 2 * ((1 - u) / (1 + u)) * (-Real.cos (2 * P.K * u))
      set B := 2 + 2 * ((1 - (u + Real.pi / P.K)) / (1 + (u + Real.pi / P.K))) *
        (-Real.cos (2 * P.K * u))
      have hcomb : -Real.sin (P.K * u) * Real.sqrt A + -(-Real.sin (P.K * u)) * Real.sqrt B =
          -Real.sin (P.K * u) * (Real.sqrt A - Real.sqrt B) := by ring
      rw [hcomb, abs_mul, abs_neg]
      have hs := Real.abs_sin_le_one (P.K * u)
      nlinarith [abs_nonneg (Real.sqrt A - Real.sqrt B)])
    (by positivity)
  have hba : (s - P.t1) / 2 ≤ 1 / 2 := by
    have : s - P.t1 ≤ 1 := by linarith [hs2, P.t2_add_η_lt, P.t1_sub_η_gt, P.δ_pos, P.η_pos]
    linarith
  have h1 : ((s - P.t1) / 2) * (2 * (Real.pi / P.K) / Real.sqrt P.δ) ≤
      (Real.pi / P.K) / Real.sqrt P.δ := by
    have hnn : 0 ≤ 2 * (Real.pi / P.K) / Real.sqrt P.δ := by positivity
    calc ((s - P.t1) / 2) * (2 * (Real.pi / P.K) / Real.sqrt P.δ)
        ≤ (1 / 2) * (2 * (Real.pi / P.K) / Real.sqrt P.δ) := mul_le_mul_of_nonneg_right hba hnn
      _ = (Real.pi / P.K) / Real.sqrt P.δ := by ring
  linarith [P.plateau_param_bound]

-- Key consequences: separation (embeddedness) and height bound (pancake flatness)
lemma Z_t1_bounds : -(2 * P.δ) ≤ P.Z P.t1 ∧ P.Z P.t1 ≤ -(P.δ / 2) := by
  have hlow : |P.Z P.t1 - P.Z 0| ≤ 2 * (P.t1 - 0) :=
    P.abs_Z_sub_le (by unfold t1; linarith [P.δ_pos])
  rw [P.Z_zero, sub_zero] at hlow
  have hhi : P.Z P.t1 ≤ P.Z (P.δ / 2) := by
    have hsub := P.Z_sub_Z (P.δ / 2) P.t1
    have hle : ∫ u in (P.δ / 2)..P.t1, P.Z' u ≤ 0 :=
      integral_nonpos_of_le (by unfold t1; linarith [P.δ_pos]) fun u hu => by
        have habs : |u| ≤ P.t1 := by
          rw [abs_of_nonneg (by linarith [hu.1, P.δ_pos])]; exact hu.2
        exact (P.Z'_neg_of_outside (Or.inl habs)).le
    linarith
  have hhalf : P.Z (P.δ / 2) = -(P.δ / 2) :=
    P.Z_eq_neg_of_abs_le (by rw [abs_of_nonneg (by linarith [P.δ_pos])])
  have ht1 : P.t1 = P.δ := rfl
  exact ⟨by linarith [(abs_le.mp hlow).1, ht1], by linarith⟩

lemma Z_neg_t1_bounds : P.δ / 2 ≤ P.Z (-P.t1) ∧ P.Z (-P.t1) ≤ 2 * P.δ := by
  have hhi : |P.Z 0 - P.Z (-P.t1)| ≤ 2 * (0 - (-P.t1)) :=
    P.abs_Z_sub_le (by unfold t1; linarith [P.δ_pos])
  rw [P.Z_zero, zero_sub, abs_neg] at hhi
  have hlow : P.Z (-(P.δ / 2)) ≤ P.Z (-P.t1) := by
    have hsub := P.Z_sub_Z (-P.t1) (-(P.δ / 2))
    have hle : ∫ u in (-P.t1)..(-(P.δ / 2)), P.Z' u ≤ 0 :=
      integral_nonpos_of_le (by unfold t1; linarith [P.δ_pos]) fun u hu => by
        have habs : |u| ≤ P.t1 := by
          rw [abs_of_nonpos (by linarith [hu.2, P.δ_pos])]; linarith [hu.1]
        exact (P.Z'_neg_of_outside (Or.inl habs)).le
    linarith
  have hhalf : P.Z (-(P.δ / 2)) = P.δ / 2 := by
    have := P.Z_eq_neg_of_abs_le (w := -(P.δ / 2))
      (by rw [abs_neg, abs_of_nonneg (by linarith [P.δ_pos])])
    linarith
  have ht1 : P.t1 = P.δ := rfl
  exact ⟨by linarith, by linarith [(abs_le.mp hhi).2, ht1]⟩

lemma Z_neg_of_pos {w : ℝ} (hw0 : 0 < w) (_hw1 : w ≤ 1) : P.Z w < 0 := by
  by_cases h1 : w ≤ P.t1
  · have hsub := P.Z_sub_Z 0 w
    rw [P.Z_zero, sub_zero] at hsub
    have hlt : ∫ u in (0 : ℝ)..w, P.Z' u < 0 := by
      have hneg : ∀ u ∈ Set.Icc (0 : ℝ) w, 0 < -P.Z' u := fun u hu => by
        have habs : |u| ≤ P.t1 := by rw [abs_of_nonneg hu.1]; linarith [hu.2]
        linarith [P.Z'_neg_of_outside (Or.inl habs)]
      have hpos : 0 < ∫ u in (0 : ℝ)..w, (-P.Z' u) :=
        intervalIntegral.integral_pos hw0 P.continuous_Z'.neg.continuousOn
          (fun u hu => (hneg u ⟨hu.1.le, hu.2⟩).le) ⟨w / 2, ⟨by linarith, by linarith⟩,
            hneg (w / 2) ⟨by linarith, by linarith⟩⟩
      rw [intervalIntegral.integral_neg] at hpos; linarith
    linarith
  · push Not at h1
    by_cases h2 : w ≤ P.t2
    · have hosc := P.north_plateau_osc h1.le h2
      linarith [(abs_le.mp hosc).2, P.Z_t1_bounds.2, P.δ_pos]
    · push Not at h2
      have hosc := P.north_plateau_osc P.t1_lt_t2.le le_rfl
      have hsub := P.Z_sub_Z P.t2 w
      have hle : ∫ u in P.t2..w, P.Z' u ≤ 0 :=
        integral_nonpos_of_le h2.le fun u hu => by
          have habs : P.t2 ≤ |u| := by
            rw [abs_of_nonneg (by linarith [hu.1, P.t1_lt_t2, P.t1_sub_η_gt, P.δ_pos, P.η_pos])]
            exact hu.1
          exact (P.Z'_neg_of_outside (Or.inr habs)).le
      linarith [(abs_le.mp hosc).2, P.Z_t1_bounds.2, P.δ_pos]

lemma Z_pos_of_neg {w : ℝ} (hw0 : w < 0) (hw1 : -1 ≤ w) : 0 < P.Z w := by
  set s := -w
  have hs0 : 0 < s := by simp only [s]; linarith
  have hs1 : s ≤ 1 := by simp only [s]; linarith
  have hws : w = -s := by simp only [s]; ring
  rw [hws]
  by_cases h1 : s ≤ P.t1
  · have hsub := P.Z_sub_Z (-s) 0
    rw [P.Z_zero, zero_sub] at hsub
    have hlt : ∫ u in (-s)..(0 : ℝ), P.Z' u < 0 := by
      have hneg : ∀ u ∈ Set.Icc (-s) (0 : ℝ), 0 < -P.Z' u := fun u hu => by
        have habs : |u| ≤ P.t1 := by rw [abs_of_nonpos hu.2]; linarith [hu.1]
        linarith [P.Z'_neg_of_outside (Or.inl habs)]
      have hpos : 0 < ∫ u in (-s)..(0 : ℝ), (-P.Z' u) :=
        intervalIntegral.integral_pos (by linarith) P.continuous_Z'.neg.continuousOn
          (fun u hu => (hneg u ⟨hu.1.le, hu.2⟩).le) ⟨-s / 2, ⟨by linarith, by linarith⟩,
            hneg (-s / 2) ⟨by linarith, by linarith⟩⟩
      rw [intervalIntegral.integral_neg] at hpos; linarith
    linarith
  · push Not at h1
    by_cases h2 : s ≤ P.t2
    · have hosc := P.south_plateau_osc h1.le h2
      linarith [(abs_le.mp hosc).1, P.Z_neg_t1_bounds.1, P.δ_pos]
    · push Not at h2
      have hosc := P.south_plateau_osc P.t1_lt_t2.le le_rfl
      have hsub := P.Z_sub_Z (-s) (-P.t2)
      have hle : ∫ u in (-s)..(-P.t2), P.Z' u ≤ 0 :=
        integral_nonpos_of_le (by linarith) fun u hu => by
          have habs : P.t2 ≤ |u| := by
            rw [abs_of_nonpos (by linarith [hu.2, P.t1_lt_t2, P.t1_sub_η_gt, P.δ_pos, P.η_pos])]
            linarith [hu.2]
          exact (P.Z'_neg_of_outside (Or.inr habs)).le
      linarith [(abs_le.mp hosc).1, P.Z_neg_t1_bounds.1, P.δ_pos]

lemma abs_Z_le {w : ℝ} (hw : |w| ≤ 1) : |P.Z w| ≤ 17 * P.δ := by
  rcases le_or_gt 0 w with hw0 | hw0
  · rw [abs_of_nonneg hw0] at hw
    by_cases h1 : w ≤ P.t1
    · have h := P.abs_Z_sub_le hw0
      rw [P.Z_zero, sub_zero] at h
      unfold t1 at h1; linarith [P.δ_pos]
    · push Not at h1
      by_cases h2 : w ≤ P.t2
      · have hosc := P.north_plateau_osc h1.le h2
        have htri := abs_sub_abs_le_abs_sub (P.Z w) (P.Z P.t1)
        have ht1 : |P.Z P.t1| ≤ 2 * P.δ :=
          abs_le.mpr ⟨P.Z_t1_bounds.1, by linarith [P.Z_t1_bounds.2, P.δ_pos]⟩
        linarith [P.δ_pos]
      · push Not at h2
        have hosc := P.north_plateau_osc P.t1_lt_t2.le le_rfl
        have hcap := P.abs_Z_sub_le h2.le
        have htri1 := abs_sub_abs_le_abs_sub (P.Z w) (P.Z P.t2)
        have htri2 := abs_sub_abs_le_abs_sub (P.Z P.t2) (P.Z P.t1)
        have ht1 : |P.Z P.t1| ≤ 2 * P.δ :=
          abs_le.mpr ⟨P.Z_t1_bounds.1, by linarith [P.Z_t1_bounds.2, P.δ_pos]⟩
        have hlen : w - P.t2 ≤ 7 * P.δ := by unfold t2; linarith
        linarith [P.δ_pos]
  · set s := -w
    have hs0 : 0 ≤ s := by simp only [s]; linarith
    have hs1 : s ≤ 1 := by rw [abs_of_neg hw0] at hw; exact hw
    have hws : w = -s := by simp only [s]; ring
    rw [hws]
    by_cases h1 : s ≤ P.t1
    · have h := P.abs_Z_sub_le (a := -s) (b := 0) (by linarith)
      rw [P.Z_zero, zero_sub, abs_neg] at h
      unfold t1 at h1; linarith [P.δ_pos]
    · push Not at h1
      by_cases h2 : s ≤ P.t2
      · have hosc := P.south_plateau_osc h1.le h2
        have htri := abs_sub_abs_le_abs_sub (P.Z (-s)) (P.Z (-P.t1))
        have ht1 : |P.Z (-P.t1)| ≤ 2 * P.δ :=
          abs_le.mpr ⟨by linarith [P.Z_neg_t1_bounds.1, P.δ_pos], P.Z_neg_t1_bounds.2⟩
        linarith [P.δ_pos]
      · push Not at h2
        have hosc := P.south_plateau_osc P.t1_lt_t2.le le_rfl
        have hcap := P.abs_Z_sub_le (a := -s) (b := -P.t2) (by linarith)
        rw [abs_sub_comm] at hcap
        have htri1 := abs_sub_abs_le_abs_sub (P.Z (-s)) (P.Z (-P.t2))
        have htri2 := abs_sub_abs_le_abs_sub (P.Z (-P.t2)) (P.Z (-P.t1))
        have ht1 : |P.Z (-P.t1)| ≤ 2 * P.δ :=
          abs_le.mpr ⟨by linarith [P.Z_neg_t1_bounds.1, P.δ_pos], P.Z_neg_t1_bounds.2⟩
        have hlen : -P.t2 - (-s) ≤ 7 * P.δ := by unfold t2; linarith
        linarith [P.δ_pos]

-- =========================================================================
-- The Pancake Surface Map Ψ : R3 → R3
-- =========================================================================

noncomputable def Ψ (p : R3) : R3 := mkR3 (p 0) (p 1) (P.Z (p 2))

noncomputable def dΨ (p : R3) : R3 →L[ℝ] R3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun (i : Fin 3) =>
      match i with
      | 0 => (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ)
      | 1 => (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ)
      | 2 => P.Z' (p 2) • (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ))

lemma dΨ_apply (p u : R3) : P.dΨ p u = mkR3 (u 0) (u 1) (P.Z' (p 2) * u 2) := by
  apply mkR3_ext <;> simp [dΨ, mkR3]

lemma hasFDerivAt_Ψ (p : R3) : HasFDerivAt P.Ψ (P.dΨ p) p := by
  have hpi : HasFDerivAt (fun q : R3 => fun i : Fin 3 => ![q 0, q 1, P.Z (q 2)] i)
      (ContinuousLinearMap.pi fun (i : Fin 3) =>
        match i with
        | 0 => (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ)
        | 1 => (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ)
        | 2 => P.Z' (p 2) • (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ)) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt
    · simpa using (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt
    · have h1 := (P.hasDerivAt_Z (p 2)).hasFDerivAt.comp p
        (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt
      have hEq : (ContinuousLinearMap.toSpanSingleton ℝ (P.Z' (p 2))).comp
          (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) =
          P.Z' (p 2) • (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) := by
        ext v; simp [mul_comm]
      rw [hEq] at h1
      exact h1
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp p hpi

lemma fderiv_Ψ_apply (p u : R3) :
    fderiv ℝ P.Ψ p u = mkR3 (u 0) (u 1) (P.Z' (p 2) * u 2) := by
  rw [(P.hasFDerivAt_Ψ p).fderiv, P.dΨ_apply]

lemma isSmoothRevEmbedding_Ψ : IsSmoothRevEmbedding P.Ψ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact contDiff_mkR3 (contDiff_coord 0) (contDiff_coord 1)
      (P.contDiff_Z.comp (contDiff_coord 2))
  · intro θ p; rfl
  · intro p hp q hq hEq
    have h0 : p 0 = q 0 := by simpa [Ψ] using congrArg (fun v : R3 => v 0) hEq
    have h1 : p 1 = q 1 := by simpa [Ψ] using congrArg (fun v : R3 => v 1) hEq
    have hZ : P.Z (p 2) = P.Z (q 2) := by simpa [Ψ] using congrArg (fun v : R3 => v 2) hEq
    have hp2 := (mem_unitSphere_iff p).mp hp
    have hq2 := (mem_unitSphere_iff q).mp hq
    have hsq : p 2 ^ 2 = q 2 ^ 2 := by rw [h0, h1] at hp2; linarith
    have h2 : p 2 = q 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · rcases lt_trichotomy (p 2) 0 with hlt | heq | hgt
        · exfalso
          have hZp : 0 < P.Z (p 2) := P.Z_pos_of_neg hlt (by nlinarith)
          have hZq : P.Z (q 2) < 0 := P.Z_neg_of_pos (by linarith) (by nlinarith)
          linarith
        · linarith
        · exfalso
          have hZp : P.Z (p 2) < 0 := P.Z_neg_of_pos hgt (by nlinarith)
          have hZq : 0 < P.Z (q 2) := P.Z_pos_of_neg (by linarith) (by nlinarith)
          linarith
    exact mkR3_ext h0 h1 h2
  · intro p hp u hperp hzero
    rw [P.fderiv_Ψ_apply] at hzero
    have hu0 : u 0 = 0 := congrArg (fun v : R3 => v 0) hzero
    have hu1 : u 1 = 0 := congrArg (fun v : R3 => v 1) hzero
    have hu2Z : P.Z' (p 2) * u 2 = 0 := congrArg (fun v : R3 => v 2) hzero
    rw [inner_R3, hu0, hu1] at hperp
    have hu2p : p 2 * u 2 = 0 := by linarith
    have hu2 : u 2 = 0 := by
      by_cases hp2 : p 2 = 0
      · rw [hp2, P.Z'_eq_neg_one_of_abs_le (by rw [abs_zero]; linarith [P.δ_pos])] at hu2Z
        linarith
      · exact (mul_eq_zero.mp hu2p).resolve_left hp2
    exact mkR3_ext hu0 hu1 hu2

lemma surfaceArea_Ψ : surfaceArea P.Ψ = 4 * Real.pi := by
  unfold surfaceArea
  have hinner : ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖cross3 (deriv (fun r' => P.Ψ (sph r' θ)) r) (deriv (fun θ' => P.Ψ (sph r θ')) θ)‖) =
      2 * Real.pi * (Real.sin r * (1 + P.h (Real.cos r))) := by
    intro r hr
    have hpt : ∀ θ : ℝ,
        ‖cross3 (deriv (fun r' => P.Ψ (sph r' θ)) r) (deriv (fun θ' => P.Ψ (sph r θ')) θ)‖ =
        Real.sin r * (1 + P.h (Real.cos r)) := by
      intro θ
      have hdr : HasDerivAt (fun r' => P.Ψ (sph r' θ))
          (mkR3 (Real.cos r * Real.cos θ) (Real.cos r * Real.sin θ)
            (P.Z' (Real.cos r) * (-Real.sin r))) r := by
        apply hasDerivAt_mkR3
        · exact (Real.hasDerivAt_sin r).mul_const (Real.cos θ)
        · exact (Real.hasDerivAt_sin r).mul_const (Real.sin θ)
        · exact (P.hasDerivAt_Z (Real.cos r)).comp r (Real.hasDerivAt_cos r)
      have hdθ : HasDerivAt (fun θ' => P.Ψ (sph r θ'))
          (mkR3 (Real.sin r * (-Real.sin θ)) (Real.sin r * Real.cos θ) 0) θ := by
        apply hasDerivAt_mkR3
        · exact (Real.hasDerivAt_cos θ).const_mul (Real.sin r)
        · exact (Real.hasDerivAt_sin θ).const_mul (Real.sin r)
        · exact hasDerivAt_const θ (P.Z (Real.cos r))
      rw [hdr.deriv, hdθ.deriv]
      have hsq : ‖cross3
          (mkR3 (Real.cos r * Real.cos θ) (Real.cos r * Real.sin θ)
            (P.Z' (Real.cos r) * (-Real.sin r)))
          (mkR3 (Real.sin r * (-Real.sin θ)) (Real.sin r * Real.cos θ) 0)‖ ^ 2 =
          (Real.sin r * (1 + P.h (Real.cos r))) ^ 2 := by
        rw [norm_sq_R3]
        simp only [cross3, mkR3_zero, mkR3_one, mkR3_two]
        have hmet := P.metric_id_Z' (Real.abs_cos_le_one r)
        have hsc1 := Real.sin_sq_add_cos_sq θ
        have hsc2 := Real.sin_sq_add_cos_sq r
        have h1c : 1 - Real.cos r ^ 2 = Real.sin r ^ 2 := by linarith
        rw [h1c] at hmet
        calc (Real.cos r * Real.sin θ * 0 -
                P.Z' (Real.cos r) * -Real.sin r * (Real.sin r * Real.cos θ)) ^ 2 +
              (P.Z' (Real.cos r) * -Real.sin r * (Real.sin r * -Real.sin θ) -
                Real.cos r * Real.cos θ * 0) ^ 2 +
              (Real.cos r * Real.cos θ * (Real.sin r * Real.cos θ) -
                Real.cos r * Real.sin θ * (Real.sin r * -Real.sin θ)) ^ 2
            = Real.sin r ^ 2 * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) *
                (Real.sin r ^ 2 * P.Z' (Real.cos r) ^ 2) +
                (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 * Real.cos r ^ 2) := by ring
          _ = Real.sin r ^ 2 * (Real.cos r ^ 2 + Real.sin r ^ 2 * P.Z' (Real.cos r) ^ 2) := by
                rw [hsc1]; ring
          _ = Real.sin r ^ 2 * (1 + P.h (Real.cos r)) ^ 2 := by rw [hmet]
          _ = (Real.sin r * (1 + P.h (Real.cos r))) ^ 2 := by ring
      have hnn : 0 ≤ Real.sin r * (1 + P.h (Real.cos r)) :=
        mul_nonneg (Real.sin_nonneg_of_mem_Icc hr) (P.one_add_h_pos _).le
      nlinarith [norm_nonneg (cross3
        (mkR3 (Real.cos r * Real.cos θ) (Real.cos r * Real.sin θ)
          (P.Z' (Real.cos r) * (-Real.sin r)))
        (mkR3 (Real.sin r * (-Real.sin θ)) (Real.sin r * Real.cos θ) 0))]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hcongr : ∫ r in (0 : ℝ)..Real.pi, (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖cross3 (deriv (fun r' => P.Ψ (sph r' θ)) r) (deriv (fun θ' => P.Ψ (sph r θ')) θ)‖) =
      ∫ r in (0 : ℝ)..Real.pi, (2 * Real.pi * (Real.sin r * (1 + P.h (Real.cos r)))) :=
    intervalIntegral.integral_congr fun r hr => by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hr; exact hinner r hr
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsplit : ∫ r in (0 : ℝ)..Real.pi, (Real.sin r * (1 + P.h (Real.cos r))) =
      (∫ r in (0 : ℝ)..Real.pi, Real.sin r) +
      ∫ r in (0 : ℝ)..Real.pi, (Real.sin r * P.h (Real.cos r)) := by
    have heq : (fun r => Real.sin r * (1 + P.h (Real.cos r))) =
        fun r => Real.sin r + Real.sin r * P.h (Real.cos r) := by funext r; ring
    rw [heq]
    exact intervalIntegral.integral_add (Real.continuous_sin.intervalIntegrable _ _)
      ((Real.continuous_sin.mul
        (P.contDiff_h.continuous.comp Real.continuous_cos)).intervalIntegrable _ _)
  have hodd_int : ∫ r in (0 : ℝ)..Real.pi, (Real.sin r * P.h (Real.cos r)) = 0 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r => Real.sin r * P.h (Real.cos r)) Real.pi (a := 0) (b := Real.pi)
    simp only [sub_zero, sub_self] at hsub
    have hneg : ∫ x in (0 : ℝ)..Real.pi, Real.sin (Real.pi - x) * P.h (Real.cos (Real.pi - x)) =
        -(∫ x in (0 : ℝ)..Real.pi, Real.sin x * P.h (Real.cos x)) := by
      simp_rw [Real.sin_pi_sub, Real.cos_pi_sub, P.h_odd, mul_neg]
      exact intervalIntegral.integral_neg
    linarith
  rw [hsplit, hodd_int, add_zero, integral_sin]
  simp only [Real.cos_zero, Real.cos_pi]
  ring

lemma dist_poles_le : dist (P.Ψ northPole) (P.Ψ southPole) ≤ 34 * P.δ := by
  rw [dist_eq_norm]
  have hsq : ‖P.Ψ northPole - P.Ψ southPole‖ ^ 2 = (P.Z 1 - P.Z (-1)) ^ 2 := by
    rw [norm_sq_R3]
    simp [Ψ, northPole, southPole, mkR3]
  have hnorm : ‖P.Ψ northPole - P.Ψ southPole‖ = |P.Z 1 - P.Z (-1)| := by
    rw [← sq_abs (P.Z 1 - P.Z (-1))] at hsq
    nlinarith [norm_nonneg (P.Ψ northPole - P.Ψ southPole), abs_nonneg (P.Z 1 - P.Z (-1))]
  rw [hnorm]
  have h1 : |P.Z 1| ≤ 17 * P.δ := P.abs_Z_le (by norm_num)
  have h2 : |P.Z (-1)| ≤ 17 * P.δ := P.abs_Z_le (by norm_num)
  linarith [abs_sub (P.Z 1) (P.Z (-1))]

lemma hausdorffDist_le : Metric.hausdorffDist (P.Ψ '' unitSphere) flatUnitDisk ≤ 17 * P.δ := by
  apply Metric.hausdorffDist_le_of_mem_dist (by linarith [P.δ_pos])
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨mkR3 (p 0) (p 1) 0, ?_, ?_⟩
    · have hp2 := (mem_unitSphere_iff p).mp hp
      refine ⟨?_, rfl⟩
      simp only [mkR3_zero, mkR3_one]; nlinarith [sq_nonneg (p 2)]
    · rw [dist_eq_norm]
      have hsq : ‖P.Ψ p - mkR3 (p 0) (p 1) 0‖ ^ 2 = P.Z (p 2) ^ 2 := by
        rw [norm_sq_R3]; simp [Ψ, mkR3]
      have hnorm : ‖P.Ψ p - mkR3 (p 0) (p 1) 0‖ = |P.Z (p 2)| := by
        rw [← sq_abs (P.Z (p 2))] at hsq
        nlinarith [norm_nonneg (P.Ψ p - mkR3 (p 0) (p 1) 0), abs_nonneg (P.Z (p 2))]
      rw [hnorm]
      have hp2 := (mem_unitSphere_iff p).mp hp
      have habs : |p 2| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      exact P.abs_Z_le habs
  · intro q hq
    have hq1 : q 0 ^ 2 + q 1 ^ 2 ≤ 1 := hq.1
    have hq2 : q 2 = 0 := hq.2
    let w := Real.sqrt (1 - q 0 ^ 2 - q 1 ^ 2)
    let p := mkR3 (q 0) (q 1) w
    have hp : p ∈ unitSphere := by
      rw [mem_unitSphere_iff]
      simp only [p, mkR3_zero, mkR3_one, mkR3_two, w]
      rw [Real.sq_sqrt (by linarith)]
      ring
    refine ⟨P.Ψ p, ⟨p, hp, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖q - P.Ψ p‖ ^ 2 = P.Z w ^ 2 := by
      rw [norm_sq_R3]; simp [Ψ, p, hq2, mkR3]
    have hnorm : ‖q - P.Ψ p‖ = |P.Z w| := by
      rw [← sq_abs (P.Z w)] at hsq
      nlinarith [norm_nonneg (q - P.Ψ p), abs_nonneg (P.Z w)]
    rw [hnorm]
    have habs : |w| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : 1 - q 0 ^ 2 - q 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      calc Real.sqrt (1 - q 0 ^ 2 - q 1 ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    exact P.abs_Z_le habs


-- =========================================================================
-- Section 3: Universal Zoll Property + Geodesic Existence
-- =========================================================================

lemma hasDerivAt_eq {f : ℝ → ℝ} {d₁ d₂ t : ℝ} (h : HasDerivAt f d₁ t) (heq : d₁ = d₂) :
    HasDerivAt f d₂ t := heq ▸ h

lemma coe_one_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

lemma coe_two_le_top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

lemma deriv_coord_eq {γ : ℝ → R3} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) (i : Fin 3) :
    deriv (fun t => γ t i) s = (deriv γ s) i :=
  ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv

lemma deriv2_coord_eq {γ : ℝ → R3} {s : ℝ} (hγ : ContDiff ℝ 2 γ) (i : Fin 3) :
    deriv (deriv (fun t => γ t i)) s = (deriv (deriv γ) s) i := by
  have h1 : deriv (fun t => γ t i) = fun t => (deriv γ t) i := by
    funext t
    exact deriv_coord_eq ((hγ.differentiable (by norm_num)) t) i
  rw [h1]
  have hd : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv (n := 1)).mp hγ |>.2.2
  exact deriv_coord_eq ((hd.differentiable (by norm_num)) s) i

lemma harmonic_oscillator_sol {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (hode : ∀ t, deriv (deriv W) t + W t = 0) :
    ∀ t, W t = W 0 * Real.cos t + deriv W 0 * Real.sin t := by
  have hW1 : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hW' : ContDiff ℝ 1 (deriv W) := (contDiff_succ_iff_deriv (n := 1)).mp hW |>.2.2
  have hW'1 : Differentiable ℝ (deriv W) := hW'.differentiable (by norm_num)
  let F : ℝ → ℝ := fun t => W t * Real.cos t - deriv W t * Real.sin t
  let G : ℝ → ℝ := fun t => W t * Real.sin t + deriv W t * Real.cos t
  have hF0 : ∀ t, HasDerivAt F 0 t := fun t => by
    have h1 : HasDerivAt F
        (deriv W t * Real.cos t + W t * (-Real.sin t) -
          (deriv (deriv W) t * Real.sin t + deriv W t * Real.cos t)) t :=
      ((hW1 t).hasDerivAt.mul (Real.hasDerivAt_cos t)).sub
        ((hW'1 t).hasDerivAt.mul (Real.hasDerivAt_sin t))
    exact hasDerivAt_eq h1 (by
      have ho := hode t
      have hid : deriv W t * Real.cos t + W t * -Real.sin t -
          (deriv (deriv W) t * Real.sin t + deriv W t * Real.cos t) =
          -(deriv (deriv W) t + W t) * Real.sin t := by ring
      rw [hid, ho]; ring)
  have hG0 : ∀ t, HasDerivAt G 0 t := fun t => by
    have h1 : HasDerivAt G
        (deriv W t * Real.sin t + W t * Real.cos t +
          (deriv (deriv W) t * Real.cos t + deriv W t * (-Real.sin t))) t :=
      ((hW1 t).hasDerivAt.mul (Real.hasDerivAt_sin t)).add
        ((hW'1 t).hasDerivAt.mul (Real.hasDerivAt_cos t))
    exact hasDerivAt_eq h1 (by
      have ho := hode t
      have hid : deriv W t * Real.sin t + W t * Real.cos t +
          (deriv (deriv W) t * Real.cos t + deriv W t * -Real.sin t) =
          (deriv (deriv W) t + W t) * Real.cos t := by ring
      rw [hid, ho]; ring)
  have hFc : ∀ t, F t = F 0 := fun t =>
    is_const_of_deriv_eq_zero (fun u => (hF0 u).differentiableAt) (fun u => (hF0 u).deriv) t 0
  have hGc : ∀ t, G t = G 0 := fun t =>
    is_const_of_deriv_eq_zero (fun u => (hG0 u).differentiableAt) (fun u => (hG0 u).deriv) t 0
  intro t
  have hFt : W t * Real.cos t - deriv W t * Real.sin t = W 0 := by simpa [F] using hFc t
  have hGt : W t * Real.sin t + deriv W t * Real.cos t = deriv W 0 := by simpa [G] using hGc t
  have hsc := Real.sin_sq_add_cos_sq t
  have hcomb : W t * (Real.sin t ^ 2 + Real.cos t ^ 2) =
      (W t * Real.cos t - deriv W t * Real.sin t) * Real.cos t +
      (W t * Real.sin t + deriv W t * Real.cos t) * Real.sin t := by ring
  rw [hsc, mul_one, hFt, hGt] at hcomb
  exact hcomb

lemma integral_anti_two_pi {f : ℝ → ℝ} (hf : Continuous f)
    (hanti : ∀ u, f (u + Real.pi) = -f u) (a : ℝ) :
    ∫ u in a..(a + 2 * Real.pi), f u = 0 := by
  have hsplit : ∫ u in a..(a + 2 * Real.pi), f u =
      (∫ u in a..(a + Real.pi), f u) + ∫ u in (a + Real.pi)..(a + 2 * Real.pi), f u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a (a + Real.pi))
      (hf.intervalIntegrable (a + Real.pi) (a + 2 * Real.pi))).symm
  have hshift : ∫ u in (a + Real.pi)..(a + 2 * Real.pi), f u =
      ∫ u in a..(a + Real.pi), f (u + Real.pi) := by
    have := intervalIntegral.integral_comp_add_right f Real.pi (a := a) (b := a + Real.pi)
    rw [show a + Real.pi + Real.pi = a + 2 * Real.pi by ring] at this
    exact this.symm
  rw [hsplit, hshift]
  simp_rw [hanti]
  rw [intervalIntegral.integral_neg]
  ring

lemma clairaut_quarter_integral {L : ℝ} (hL : 0 < L) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) =
      Real.pi / 2 := by
  have hden_pos : ∀ u : ℝ, 0 < L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2 := fun u => by
    have hsc := Real.sin_sq_add_cos_sq u
    by_cases hc : Real.cos u = 0
    · rw [hc] at hsc ⊢; nlinarith
    · positivity
  have hcont : Continuous (fun u => L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)) :=
    continuous_const.div
      ((continuous_const.mul (Real.continuous_cos.pow 2)).add (Real.continuous_sin.pow 2))
      (fun u => ne_of_gt (hden_pos u))
  have hsplit : ∫ u in (0 : ℝ)..(Real.pi / 2), L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) =
      (∫ u in (0 : ℝ)..(Real.pi / 4), L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)) +
      ∫ u in (Real.pi / 4)..(Real.pi / 2), L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 4))
      (hcont.intervalIntegrable (Real.pi / 4) (Real.pi / 2))).symm
  have h1 : ∫ u in (0 : ℝ)..(Real.pi / 4), L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) =
      Real.arctan (L⁻¹) := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
        HasDerivAt (fun x => Real.arctan (Real.tan x / L))
          (L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)) u := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      have hcos : Real.cos u ≠ 0 :=
        ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1],
          by linarith [Real.pi_pos, hu.2]⟩)
      have htan := (Real.hasDerivAt_tan hcos).div_const L
      have hcomp := (Real.hasDerivAt_arctan (Real.tan u / L)).comp u htan
      refine hasDerivAt_eq hcomp ?_
      rw [Real.tan_eq_sin_div_cos]
      have hLne : L ≠ 0 := ne_of_gt hL
      have hden := ne_of_gt (hden_pos u)
      field_simp [hcos, hLne, hden]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp [Real.tan_pi_div_four, one_div]
  have h2 : ∫ u in (Real.pi / 4)..(Real.pi / 2), L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) =
      Real.arctan L := by
    have hd : ∀ u ∈ Set.uIcc (Real.pi / 4) (Real.pi / 2),
        HasDerivAt (fun x => -Real.arctan (L * Real.cos x / Real.sin x))
          (L / (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)) u := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      have hsin : Real.sin u ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hu.1])
          (by linarith [Real.pi_pos, hu.2]))
      have hq := ((Real.hasDerivAt_cos u).const_mul L).div (Real.hasDerivAt_sin u) hsin
      have hcomp := ((Real.hasDerivAt_arctan (L * Real.cos u / Real.sin u)).comp u hq).neg
      refine hasDerivAt_eq hcomp ?_
      have hsc := Real.sin_sq_add_cos_sq u
      have hden := ne_of_gt (hden_pos u)
      field_simp [hsin, hden]
      have hneg1 : -Real.sin u ^ 2 - Real.cos u ^ 2 = -1 := by linarith
      have hid : -((-Real.sin u ^ 2 - Real.cos u ^ 2) * (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)) =
          (Real.sin u ^ 2 + Real.cos u ^ 2) * (L ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2) := by ring
      rw [hid, hsc]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [hsplit, h1, h2, Real.arctan_inv_of_pos hL]
  ring

lemma integral_clairaut_angle {L : ℝ} (hL : L ≠ 0) (τ₀ : ℝ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), L / (1 - (1 - L ^ 2) * Real.cos (u - τ₀) ^ 2) =
      (if 0 < L then 1 else -1) * (2 * Real.pi) := by
  have heq_den : ∀ x : ℝ,
      1 - (1 - L ^ 2) * Real.cos x ^ 2 = L ^ 2 * Real.cos x ^ 2 + Real.sin x ^ 2 := fun x => by
    have := Real.sin_sq_add_cos_sq x; nlinarith
  simp_rw [heq_den]
  let g : ℝ → ℝ := fun x => L / (L ^ 2 * Real.cos x ^ 2 + Real.sin x ^ 2)
  have hper_pi : Function.Periodic g Real.pi := fun x => by
    simp only [g, Real.cos_add_pi, Real.sin_add_pi, neg_sq]
  have hper_2pi : Function.Periodic g (2 * Real.pi) := by
    intro x
    rw [show x + 2 * Real.pi = (x + Real.pi) + Real.pi by ring, hper_pi, hper_pi]
  have hden_pos : ∀ x : ℝ, 0 < L ^ 2 * Real.cos x ^ 2 + Real.sin x ^ 2 := fun x => by
    have hsc := Real.sin_sq_add_cos_sq x
    by_cases hc : Real.cos x = 0
    · rw [hc] at hsc ⊢; nlinarith
    · have : 0 < L ^ 2 := sq_pos_of_ne_zero hL; positivity
  have hg_cont : Continuous g :=
    continuous_const.div
      ((continuous_const.mul (Real.continuous_cos.pow 2)).add (Real.continuous_sin.pow 2))
      (fun x => ne_of_gt (hden_pos x))
  have hshift : ∫ u in (0 : ℝ)..(2 * Real.pi), g (u - τ₀) = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    have h1 := intervalIntegral.integral_comp_sub_right g τ₀ (a := 0) (b := 2 * Real.pi)
    rw [h1, zero_sub]
    have h2 := hper_2pi.intervalIntegral_add_eq (-τ₀) 0
    simpa [sub_eq_add_neg, add_comm] using h2
  change ∫ u in (0 : ℝ)..(2 * Real.pi), g (u - τ₀) = _
  rw [hshift]
  have h2pi : ∫ u in (0 : ℝ)..(2 * Real.pi), g u = 2 * ∫ u in (0 : ℝ)..Real.pi, g u := by
    have hs : (∫ u in (0 : ℝ)..Real.pi, g u) + (∫ u in Real.pi..(2 * Real.pi), g u) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), g u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 Real.pi)
        (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))
    have hsh : ∫ u in Real.pi..(2 * Real.pi), g u = ∫ u in (0 : ℝ)..Real.pi, g u := by
      have := hper_pi.intervalIntegral_add_eq Real.pi 0
      simpa [two_mul] using this
    linarith
  have hpi : ∫ u in (0 : ℝ)..Real.pi, g u = 2 * ∫ u in (0 : ℝ)..(Real.pi / 2), g u := by
    have hs : (∫ u in (0 : ℝ)..(Real.pi / 2), g u) + (∫ u in (Real.pi / 2)..Real.pi, g u) =
        ∫ u in (0 : ℝ)..Real.pi, g u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Real.pi / 2))
        (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi)
    have hsym : ∫ u in (Real.pi / 2)..Real.pi, g u = ∫ u in (0 : ℝ)..(Real.pi / 2), g u := by
      have hsub := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
      simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
      have hge : ∀ x, g (Real.pi - x) = g x := fun x => by
        simp only [g, Real.cos_pi_sub, Real.sin_pi_sub, neg_sq]
      simp_rw [hge] at hsub
      exact hsub.symm
    linarith
  rw [h2pi, hpi]
  by_cases hpos : 0 < L
  · rw [if_pos hpos, clairaut_quarter_integral hpos]; ring
  · rw [if_neg hpos]
    have hneg : 0 < -L := by
      have : L < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hL
      linarith
    have hg_eq : ∀ u, g u = -((-L) / ((-L) ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)) := fun u => by
      simp only [g, neg_sq]; ring
    simp_rw [hg_eq]
    rw [intervalIntegral.integral_neg, clairaut_quarter_integral hneg]
    ring

lemma smooth_inv_reparam {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hF' : ∀ t, c ≤ deriv F t) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ G 0 = 0 ∧
      (∀ t, G (F t) = t) ∧ (∀ x, F (G x) = x) ∧
      (∀ x, HasDerivAt G (deriv F (G x))⁻¹ x) := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF_cont : Continuous F := hF.continuous
  have hF'_cont : Continuous (deriv F) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF).2.2.continuous
  have hmono : StrictMono F :=
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le hc (hF' t)
  have hgrowth : ∀ a b, a ≤ b → c * (b - a) ≤ F b - F a := fun a b hab => by
    have hftc : F b - F a = ∫ u in a..b, deriv F u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (hF_diff u).hasDerivAt)
        (hF'_cont.intervalIntegrable a b)).symm
    rw [hftc]
    have hle : ∫ _ in a..b, c ≤ ∫ u in a..b, deriv F u :=
      intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable a b)
        (hF'_cont.intervalIntegrable a b) (fun u _ => hF' u)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hsurj : Function.Surjective F := fun y => by
    let R := (|y| + 1) / c
    have hR : 0 < R := div_pos (by positivity) hc
    have hmul : c * R = |y| + 1 := mul_div_cancel₀ _ (ne_of_gt hc)
    have hlow : F (-R) ≤ y := by
      have hg := hgrowth (-R) 0 (by linarith)
      rw [hF0] at hg
      have : c * (0 - -R) = c * R := by ring
      linarith [neg_abs_le y]
    have hhi : y ≤ F R := by
      have hg := hgrowth 0 R hR.le
      rw [hF0] at hg
      have : c * (R - 0) = c * R := by ring
      linarith [le_abs_self y]
    have hivt := intermediate_value_Icc (by linarith : -R ≤ R) hF_cont.continuousOn ⟨hlow, hhi⟩
    exact ⟨hivt.choose, hivt.choose_spec.2⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective F hsurj
  let G : ℝ → ℝ := e.symm
  have hG_cont : Continuous G := e.toHomeomorph.symm.continuous
  have hGF : ∀ t, G (F t) = t := e.symm_apply_apply
  have hFG : ∀ x, F (G x) = x := e.apply_symm_apply
  have hG0 : G 0 = 0 := by calc
    G 0 = G (F 0) := by rw [hF0]
    _ = 0 := hGF 0
  have hG_deriv : ∀ x, HasDerivAt G (deriv F (G x))⁻¹ x := fun x =>
    HasDerivAt.of_local_left_inverse hG_cont.continuousAt (hF_diff (G x)).hasDerivAt
      (ne_of_gt (lt_of_lt_of_le hc (hF' (G x)))) (Filter.Eventually.of_forall hFG)
  have hG_d : deriv G = fun x => (deriv F (G x))⁻¹ := funext fun x => (hG_deriv x).deriv
  have hG1 : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hG_deriv x).differentiableAt, ?_⟩
    rw [hG_d]
    exact (hF'_cont.comp hG_cont).inv₀ fun x => ne_of_gt (lt_of_lt_of_le hc (hF' (G x)))
  have hG2 : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_add, Nat.cast_one,
      contDiff_succ_iff_deriv]
    refine ⟨fun x => (hG_deriv x).differentiableAt, by simp, ?_⟩
    rw [hG_d]
    have hF'1 : ContDiff ℝ 1 (deriv F) := ((contDiff_succ_iff_deriv (n := 1)).mp hF).2.2
    exact (hF'1.comp hG1).inv fun x => ne_of_gt (lt_of_lt_of_le hc (hF' (G x)))
  exact ⟨G, hG2, hG0, hGF, hFG, hG_deriv⟩

lemma metric_id_deriv {w : ℝ} (hw : |w| < 1) :
    w - w * P.Z' w ^ 2 + (1 - w ^ 2) * P.Z' w * deriv P.Z' w =
      (1 + P.h w) * deriv P.h w := by
  have hev : (fun u => u ^ 2 + (1 - u ^ 2) * P.Z' u ^ 2) =ᶠ[nhds w]
      (fun u => (1 + P.h u) ^ 2) := by
    have hmem : {u : ℝ | |u| < 1} ∈ nhds w :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hw
    filter_upwards [hmem] with u hu
    exact P.metric_id_Z' hu.le
  have hZ'd : HasDerivAt P.Z' (deriv P.Z' w) w :=
    (P.contDiff_Z'.differentiable (by simp) w).hasDerivAt
  have hhd : HasDerivAt P.h (deriv P.h w) w :=
    (P.contDiff_h.differentiable (by simp) w).hasDerivAt
  have hL : HasDerivAt (fun u => u ^ 2 + (1 - u ^ 2) * P.Z' u ^ 2)
      (2 * w + (-2 * w) * P.Z' w ^ 2 + (1 - w ^ 2) * (2 * P.Z' w * deriv P.Z' w)) w := by
    have h1 := (hasDerivAt_id w).pow 2
    have h2 := (hasDerivAt_const w (1 : ℝ)).sub h1
    have h3 := hZ'd.pow 2
    exact hasDerivAt_eq (h1.add (h2.mul h3))
      (by dsimp only [id, Pi.sub_apply, Pi.pow_apply]; ring)
  have hR : HasDerivAt (fun u => (1 + P.h u) ^ 2) (2 * (1 + P.h w) * deriv P.h w) w := by
    have h1 := ((hasDerivAt_const w (1 : ℝ)).add hhd).pow 2
    exact hasDerivAt_eq h1 (by dsimp only [Pi.add_apply]; ring)
  have hEq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  linarith

-- =========================================================================
-- Modular Helpers for Universal Zoll Property
-- =========================================================================

lemma sphere_deriv1 {x y w : ℝ → ℝ}
    (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) (hw : Differentiable ℝ w)
    (hsph : ∀ s, x s ^ 2 + y s ^ 2 + w s ^ 2 = 1) (s : ℝ) :
    x s * deriv x s + y s * deriv y s + w s * deriv w s = 0 := by
  have hd : HasDerivAt (fun t => x t ^ 2 + y t ^ 2 + w t ^ 2)
      (2 * x s * deriv x s + 2 * y s * deriv y s + 2 * w s * deriv w s) s :=
    hasDerivAt_eq
      ((((hx s).hasDerivAt.pow 2).add ((hy s).hasDerivAt.pow 2)).add ((hw s).hasDerivAt.pow 2))
      (by ring)
  have hc0 : HasDerivAt (fun t => x t ^ 2 + y t ^ 2 + w t ^ 2) 0 s := by
    rw [show (fun t => x t ^ 2 + y t ^ 2 + w t ^ 2) = fun _ => (1 : ℝ) from funext hsph]
    exact hasDerivAt_const s 1
  linarith [hd.unique hc0]

lemma sphere_deriv2 {x y w : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) (hw : ContDiff ℝ 2 w)
    (hsph : ∀ s, x s ^ 2 + y s ^ 2 + w s ^ 2 = 1) (s : ℝ) :
    x s * deriv (deriv x) s + y s * deriv (deriv y) s + w s * deriv (deriv w) s +
      deriv x s ^ 2 + deriv y s ^ 2 + deriv w s ^ 2 = 0 := by
  have hx1 := hx.differentiable (by norm_num)
  have hy1 := hy.differentiable (by norm_num)
  have hw1 := hw.differentiable (by norm_num)
  have hx'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hx).2.2.differentiable (by norm_num)
  have hy'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hy).2.2.differentiable (by norm_num)
  have hw'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hw).2.2.differentiable (by norm_num)
  have hd : HasDerivAt (fun t => x t * deriv x t + y t * deriv y t + w t * deriv w t)
      (x s * deriv (deriv x) s + y s * deriv (deriv y) s + w s * deriv (deriv w) s +
        deriv x s ^ 2 + deriv y s ^ 2 + deriv w s ^ 2) s :=
    hasDerivAt_eq
      ((((hx1 s).hasDerivAt.mul (hx'1 s).hasDerivAt).add
        ((hy1 s).hasDerivAt.mul (hy'1 s).hasDerivAt)).add
        ((hw1 s).hasDerivAt.mul (hw'1 s).hasDerivAt))
      (by ring)
  have hc0 : HasDerivAt (fun t => x t * deriv x t + y t * deriv y t + w t * deriv w t) 0 s := by
    rw [show (fun t => x t * deriv x t + y t * deriv y t + w t * deriv w t) = fun _ => (0 : ℝ) from
      funext (sphere_deriv1 hx1 hy1 hw1 hsph)]
    exact hasDerivAt_const s 0
  exact hd.unique hc0

lemma meridian_xy_sol {X Y W : ℝ → ℝ} {τ₀ : ℝ}
    (hX_c2 : ContDiff ℝ 2 X) (hY_c2 : ContDiff ℝ 2 Y)
    (hXY_sq : ∀ t, X t ^ 2 + Y t ^ 2 = Real.sin (t - τ₀) ^ 2)
    (hXY_dot : ∀ t, X t * deriv X t + Y t * deriv Y t = Real.cos (t - τ₀) * Real.sin (t - τ₀))
    (hXY_cl : ∀ t, X t * deriv Y t - Y t * deriv X t = 0) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ t, X t = a * Real.sin (t - τ₀) ∧ Y t = b * Real.sin (t - τ₀) := by
  have hX1 := hX_c2.differentiable (by norm_num)
  have hY1 := hY_c2.differentiable (by norm_num)
  have hsin_d : ∀ t, HasDerivAt (fun u => Real.sin (u - τ₀)) (Real.cos (t - τ₀)) t := fun t => by
    have h := (Real.hasDerivAt_sin (t - τ₀)).comp t
      ((hasDerivAt_id t).sub (hasDerivAt_const t τ₀))
    exact hasDerivAt_eq h (by ring)
  have hqX_d : ∀ t, Real.sin (t - τ₀) ≠ 0 →
      HasDerivAt (fun u => X u / Real.sin (u - τ₀)) 0 t := fun t hs => by
    refine hasDerivAt_eq ((hX1 t).hasDerivAt.div (hsin_d t) hs) ?_
    have hnum : deriv X t * Real.sin (t - τ₀) - X t * Real.cos (t - τ₀) = 0 := by
      have hmul : Real.sin (t - τ₀) *
          (deriv X t * Real.sin (t - τ₀) - X t * Real.cos (t - τ₀)) = 0 := by
        have h1 := hXY_sq t; have h2 := hXY_dot t; have h3 := hXY_cl t
        have hid : Real.sin (t - τ₀) *
            (deriv X t * Real.sin (t - τ₀) - X t * Real.cos (t - τ₀)) =
            deriv X t * (Real.sin (t - τ₀) ^ 2) -
            X t * (Real.cos (t - τ₀) * Real.sin (t - τ₀)) := by ring
        rw [hid, ← h1, ← h2]
        have hid2 : deriv X t * (X t ^ 2 + Y t ^ 2) - X t * (X t * deriv X t + Y t * deriv Y t) =
            -Y t * (X t * deriv Y t - Y t * deriv X t) := by ring
        rw [hid2, h3]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hs
    rw [hnum, zero_div]
  have hqY_d : ∀ t, Real.sin (t - τ₀) ≠ 0 →
      HasDerivAt (fun u => Y u / Real.sin (u - τ₀)) 0 t := fun t hs => by
    refine hasDerivAt_eq ((hY1 t).hasDerivAt.div (hsin_d t) hs) ?_
    have hnum : deriv Y t * Real.sin (t - τ₀) - Y t * Real.cos (t - τ₀) = 0 := by
      have hmul : Real.sin (t - τ₀) *
          (deriv Y t * Real.sin (t - τ₀) - Y t * Real.cos (t - τ₀)) = 0 := by
        have h1 := hXY_sq t; have h2 := hXY_dot t; have h3 := hXY_cl t
        have hid : Real.sin (t - τ₀) *
            (deriv Y t * Real.sin (t - τ₀) - Y t * Real.cos (t - τ₀)) =
            deriv Y t * (Real.sin (t - τ₀) ^ 2) -
            Y t * (Real.cos (t - τ₀) * Real.sin (t - τ₀)) := by ring
        rw [hid, ← h1, ← h2]
        have hid2 : deriv Y t * (X t ^ 2 + Y t ^ 2) - Y t * (X t * deriv X t + Y t * deriv Y t) =
            X t * (X t * deriv Y t - Y t * deriv X t) := by ring
        rw [hid2, h3]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hs
    rw [hnum, zero_div]
  let mid (k : ℤ) : ℝ := τ₀ + ((k : ℝ) + 1 / 2) * Real.pi
  let ak (k : ℤ) : ℝ := X (mid k) / Real.sin (mid k - τ₀)
  let bk (k : ℤ) : ℝ := Y (mid k) / Real.sin (mid k - τ₀)
  have hsin_ne_Ioo : ∀ (k : ℤ) {t : ℝ},
      τ₀ + (k : ℝ) * Real.pi < t → t < τ₀ + ((k : ℝ) + 1) * Real.pi →
      Real.sin (t - τ₀) ≠ 0 := by
    intro k t h1 h2 hz
    have hpos : 0 < Real.sin (t - τ₀ - (k : ℝ) * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h := Real.sin_add_int_mul_pi (t - τ₀ - (k : ℝ) * Real.pi) k
    rw [show t - τ₀ - (k : ℝ) * Real.pi + (k : ℝ) * Real.pi = t - τ₀ by ring, hz] at h
    exact (mul_ne_zero (zpow_ne_zero k (by norm_num)) (ne_of_gt hpos)) h.symm
  have hXY_on_Ioo : ∀ (k : ℤ) {t : ℝ},
      τ₀ + (k : ℝ) * Real.pi < t → t < τ₀ + ((k : ℝ) + 1) * Real.pi →
      X t = ak k * Real.sin (t - τ₀) ∧ Y t = bk k * Real.sin (t - τ₀) := by
    intro k t h1 h2
    have hmid_mem : mid k ∈ Set.Ioo (τ₀ + (k : ℝ) * Real.pi) (τ₀ + ((k : ℝ) + 1) * Real.pi) := by
      simp only [mid, Set.mem_Ioo]; constructor <;> linarith [Real.pi_pos]
    have hXc : X t / Real.sin (t - τ₀) = ak k := by
      have hftc : ∫ _ in (mid k)..t, (0 : ℝ) =
          X t / Real.sin (t - τ₀) - X (mid k) / Real.sin (mid k - τ₀) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu => hqX_d u (by
            have h1' : τ₀ + (k : ℝ) * Real.pi < u := by
              rcases le_or_gt (mid k) t with hle | hgt
              · rw [Set.uIcc_of_le hle] at hu; linarith [hmid_mem.1, hu.1]
              · rw [Set.uIcc_of_ge hgt.le] at hu; linarith [h1, hu.1]
            have h2' : u < τ₀ + ((k : ℝ) + 1) * Real.pi := by
              rcases le_or_gt (mid k) t with hle | hgt
              · rw [Set.uIcc_of_le hle] at hu; linarith [h2, hu.2]
              · rw [Set.uIcc_of_ge hgt.le] at hu; linarith [hmid_mem.2, hu.2]
            exact hsin_ne_Ioo k h1' h2'))
          (continuous_const.intervalIntegrable _ _)
      rw [intervalIntegral.integral_zero] at hftc
      change X t / Real.sin (t - τ₀) = X (mid k) / Real.sin (mid k - τ₀)
      linarith
    have hYc : Y t / Real.sin (t - τ₀) = bk k := by
      have hftc : ∫ _ in (mid k)..t, (0 : ℝ) =
          Y t / Real.sin (t - τ₀) - Y (mid k) / Real.sin (mid k - τ₀) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu => hqY_d u (by
            have h1' : τ₀ + (k : ℝ) * Real.pi < u := by
              rcases le_or_gt (mid k) t with hle | hgt
              · rw [Set.uIcc_of_le hle] at hu; linarith [hmid_mem.1, hu.1]
              · rw [Set.uIcc_of_ge hgt.le] at hu; linarith [h1, hu.1]
            have h2' : u < τ₀ + ((k : ℝ) + 1) * Real.pi := by
              rcases le_or_gt (mid k) t with hle | hgt
              · rw [Set.uIcc_of_le hle] at hu; linarith [h2, hu.2]
              · rw [Set.uIcc_of_ge hgt.le] at hu; linarith [hmid_mem.2, hu.2]
            exact hsin_ne_Ioo k h1' h2'))
          (continuous_const.intervalIntegrable _ _)
      rw [intervalIntegral.integral_zero] at hftc
      change Y t / Real.sin (t - τ₀) = Y (mid k) / Real.sin (mid k - τ₀)
      linarith
    have hs := hsin_ne_Ioo k h1 h2
    exact ⟨(div_eq_iff hs).mp hXc, (div_eq_iff hs).mp hYc⟩
  have hX'_cont : Continuous (deriv X) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hX_c2).2.2.continuous
  have hY'_cont : Continuous (deriv Y) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hY_c2).2.2.continuous
  -- Helper: matching constant across a boundary using continuity of derivative
  have hlim_match : ∀ (f : ℝ → ℝ) (hf' : Continuous (deriv f)) (tk cR cL : ℝ),
      (∀ t ∈ Set.Ioo tk (tk + Real.pi), f t = cR * Real.sin (t - τ₀)) →
      (∀ t ∈ Set.Ioo (tk - Real.pi) tk, f t = cL * Real.sin (t - τ₀)) →
      Real.cos (tk - τ₀) ≠ 0 → cR = cL := by
    intro f hf' tk cR cL hR hL hcos_ne
    have hd_on : ∀ {a b c0 : ℝ}, (∀ t ∈ Set.Ioo a b, f t = c0 * Real.sin (t - τ₀)) →
        ∀ t ∈ Set.Ioo a b, deriv f t = c0 * Real.cos (t - τ₀) := by
      intro a b c0 hEq t ht
      have hev : f =ᶠ[nhds t] fun u => c0 * Real.sin (u - τ₀) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu; exact hEq u hu
      exact (((hsin_d t).const_mul c0).congr_of_eventuallyEq hev).deriv
    have hseq0 : Filter.Tendsto (fun n : ℕ => Real.pi / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hseqR : Filter.Tendsto (fun n : ℕ => tk + Real.pi / ((n : ℝ) + 2))
        Filter.atTop (nhds tk) := by simpa using tendsto_const_nhds.add hseq0
    have hseqL : Filter.Tendsto (fun n : ℕ => tk - Real.pi / ((n : ℝ) + 2))
        Filter.atTop (nhds tk) := by simpa using tendsto_const_nhds.sub hseq0
    have hstep_pos : ∀ n : ℕ, 0 < Real.pi / ((n : ℝ) + 2) ∧ Real.pi / ((n : ℝ) + 2) < Real.pi :=
      fun n => ⟨div_pos Real.pi_pos (by positivity),
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
    have hvalR : deriv f tk = cR * Real.cos (tk - τ₀) := by
      have h1 := hf'.continuousAt.tendsto.comp hseqR
      have h2 : Filter.Tendsto
          (fun n : ℕ => cR * Real.cos (tk + Real.pi / ((n : ℝ) + 2) - τ₀))
          Filter.atTop (nhds (cR * Real.cos (tk - τ₀))) :=
        ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_id.sub continuous_const))).continuousAt.tendsto).comp hseqR
      have hEq : (fun n : ℕ => deriv f (tk + Real.pi / ((n : ℝ) + 2))) =
          fun n : ℕ => cR * Real.cos (tk + Real.pi / ((n : ℝ) + 2) - τ₀) := funext fun n =>
        hd_on hR _ ⟨by linarith [(hstep_pos n).1], by linarith [(hstep_pos n).2]⟩
      change Filter.Tendsto (fun n : ℕ => deriv f (tk + Real.pi / ((n : ℝ) + 2))) _ _ at h1
      rw [hEq] at h1
      exact tendsto_nhds_unique h1 h2
    have hvalL : deriv f tk = cL * Real.cos (tk - τ₀) := by
      have h1 := hf'.continuousAt.tendsto.comp hseqL
      have h2 : Filter.Tendsto
          (fun n : ℕ => cL * Real.cos (tk - Real.pi / ((n : ℝ) + 2) - τ₀))
          Filter.atTop (nhds (cL * Real.cos (tk - τ₀))) :=
        ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_id.sub continuous_const))).continuousAt.tendsto).comp hseqL
      have hEq : (fun n : ℕ => deriv f (tk - Real.pi / ((n : ℝ) + 2))) =
          fun n : ℕ => cL * Real.cos (tk - Real.pi / ((n : ℝ) + 2) - τ₀) := funext fun n =>
        hd_on hL _ ⟨by linarith [(hstep_pos n).2], by linarith [(hstep_pos n).1]⟩
      change Filter.Tendsto (fun n : ℕ => deriv f (tk - Real.pi / ((n : ℝ) + 2))) _ _ at h1
      rw [hEq] at h1
      exact tendsto_nhds_unique h1 h2
    exact mul_right_cancel₀ hcos_ne (hvalR.symm.trans hvalL)
  have hstep_ab : ∀ k : ℤ, ak k = ak (k - 1) ∧ bk k = bk (k - 1) := fun k => by
    let tk := τ₀ + (k : ℝ) * Real.pi
    have hcos_ne : Real.cos (tk - τ₀) ≠ 0 := by
      simp only [tk, add_sub_cancel_left]; rw [Real.cos_int_mul_pi]
      exact zpow_ne_zero k (by norm_num)
    have hR : ∀ t ∈ Set.Ioo tk (tk + Real.pi),
        X t = ak k * Real.sin (t - τ₀) ∧ Y t = bk k * Real.sin (t - τ₀) := fun t ht =>
      hXY_on_Ioo k ht.1 (by simp only [tk] at ht; linarith [ht.2])
    have hL : ∀ t ∈ Set.Ioo (tk - Real.pi) tk,
        X t = ak (k - 1) * Real.sin (t - τ₀) ∧ Y t = bk (k - 1) * Real.sin (t - τ₀) := fun t ht =>
      hXY_on_Ioo (k - 1) (by push_cast; simp only [tk] at ht; linarith [ht.1])
        (by push_cast; simp only [tk] at ht; linarith [ht.2])
    exact ⟨hlim_match X hX'_cont tk (ak k) (ak (k - 1)) (fun t ht => (hR t ht).1)
        (fun t ht => (hL t ht).1) hcos_ne,
      hlim_match Y hY'_cont tk (bk k) (bk (k - 1)) (fun t ht => (hR t ht).2)
        (fun t ht => (hL t ht).2) hcos_ne⟩
  have hab_const : ∀ k : ℤ, ak k = ak 0 ∧ bk k = bk 0 := fun k => by
    induction k using Int.induction_on with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have h := hstep_ab ((n : ℤ) + 1); simp only [add_sub_cancel_right] at h
      exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩
    | pred n ih =>
      have h := hstep_ab (-(n : ℤ))
      exact ⟨h.1.symm.trans ih.1, h.2.symm.trans ih.2⟩
  have hXY_all : ∀ t, X t = ak 0 * Real.sin (t - τ₀) ∧ Y t = bk 0 * Real.sin (t - τ₀) := fun t => by
    let k : ℤ := ⌊(t - τ₀) / Real.pi⌋
    have hk1 : τ₀ + (k : ℝ) * Real.pi ≤ t := by
      have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((t - τ₀) / Real.pi)); linarith
    have hk2 : t < τ₀ + ((k : ℝ) + 1) * Real.pi := by
      have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((t - τ₀) / Real.pi)); linarith
    rcases eq_or_lt_of_le hk1 with heq | hlt
    · have hs0 : Real.sin (t - τ₀) = 0 := by
        rw [← heq, add_sub_cancel_left, Real.sin_int_mul_pi]
      have hsq := hXY_sq t; rw [hs0] at hsq ⊢
      have hx0 : X t = 0 := by nlinarith [sq_nonneg (X t), sq_nonneg (Y t)]
      have hy0 : Y t = 0 := by nlinarith [sq_nonneg (X t), sq_nonneg (Y t)]
      simp [hx0, hy0]
    · have h := hXY_on_Ioo k hlt hk2
      rw [(hab_const k).1, (hab_const k).2] at h; exact h
  have hab_sq : ak 0 ^ 2 + bk 0 ^ 2 = 1 := by
    have h := hXY_sq (mid 0); have h1 := hXY_all (mid 0)
    have hs : Real.sin (mid 0 - τ₀) = 1 := by
      simp only [mid, Int.cast_zero, zero_add, add_sub_cancel_left, one_div,
        show (2 : ℝ)⁻¹ * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [h1.1, h1.2, hs] at h; linarith
  exact ⟨ak 0, bk 0, hab_sq, hXY_all⟩

lemma nonmeridian_xy_sol {X Y W : ℝ → ℝ} {L : ℝ} (hL0 : L ≠ 0)
    (hX_c2 : ContDiff ℝ 2 X) (hY_c2 : ContDiff ℝ 2 Y) (hW_c2 : ContDiff ℝ 2 W)
    (hW_sol : ∀ t, W t = W 0 * Real.cos t + deriv W 0 * Real.sin t)
    (hW_sq : W 0 ^ 2 + deriv W 0 ^ 2 = 1 - L ^ 2)
    (hXYW : ∀ t, X t ^ 2 + Y t ^ 2 + W t ^ 2 = 1)
    (hXY_dot : ∀ t, X t * deriv X t + Y t * deriv Y t = -(W t * deriv W t))
    (hXY_cl : ∀ t, X t * deriv Y t - Y t * deriv X t = L * (1 + P.h (W t))) :
    (∀ t, X (t + 2 * Real.pi) = X t ∧ Y (t + 2 * Real.pi) = Y t) ∧
    (∀ t₁ t₂, 0 ≤ t₁ → t₁ < t₂ → t₂ < 2 * Real.pi →
      ¬(X t₁ = X t₂ ∧ Y t₁ = Y t₂ ∧ W t₁ = W t₂)) := by
  have hX1 := hX_c2.differentiable (by norm_num)
  have hY1 := hY_c2.differentiable (by norm_num)
  have hW1 := hW_c2.differentiable (by norm_num)
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_ne_zero hL0
  have hW_anti : ∀ t, W (t + Real.pi) = -W t := fun t => by
    rw [hW_sol (t + Real.pi), hW_sol t, Real.cos_add_pi, Real.sin_add_pi]; ring
  have hW_per : ∀ t, W (t + 2 * Real.pi) = W t := fun t => by
    rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring, hW_anti, hW_anti, neg_neg]
  have h1W_pos : ∀ t, 0 < 1 - W t ^ 2 := fun t => by
    have hdW : deriv W t = -W 0 * Real.sin t + deriv W 0 * Real.cos t := by
      have heq : deriv W t = deriv (fun u => W 0 * Real.cos u + deriv W 0 * Real.sin u) t :=
        congrArg (fun f => deriv f t) (funext hW_sol)
      rw [heq]
      have h1 : HasDerivAt (fun u => W 0 * Real.cos u + deriv W 0 * Real.sin u)
          (-W 0 * Real.sin t + deriv W 0 * Real.cos t) t :=
        hasDerivAt_eq (((Real.hasDerivAt_cos t).const_mul (W 0)).add
          ((Real.hasDerivAt_sin t).const_mul (deriv W 0))) (by ring)
      exact h1.deriv
    have hsq : W t ^ 2 + deriv W t ^ 2 = 1 - L ^ 2 := by
      rw [hW_sol t, hdW]
      have hsc := Real.sin_sq_add_cos_sq t; nlinarith [hW_sq]
    nlinarith [sq_nonneg (deriv W t)]
  let θ' : ℝ → ℝ := fun u => L * (1 + P.h (W u)) / (1 - W u ^ 2)
  have hθ'_cont : Continuous θ' :=
    (continuous_const.mul (continuous_const.add
      (P.contDiff_h.continuous.comp hW_c2.continuous))).div
      (continuous_const.sub (hW_c2.continuous.pow 2)) (fun u => ne_of_gt (h1W_pos u))
  let θ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, θ' u
  have hθ_d : ∀ t, HasDerivAt θ (θ' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hθ'_cont.intervalIntegrable 0 t)
      (hθ'_cont.stronglyMeasurableAtFilter _ _) hθ'_cont.continuousAt
  let R : ℝ → ℝ := fun t => Real.sqrt (1 - W t ^ 2)
  have hR_pos : ∀ t, 0 < R t := fun t => Real.sqrt_pos.mpr (h1W_pos t)
  have hR_sq : ∀ t, R t ^ 2 = 1 - W t ^ 2 := fun t => Real.sq_sqrt (h1W_pos t).le
  have hR_d : ∀ t, HasDerivAt R (-(W t * deriv W t) / R t) t := fun t => by
    have h1 : HasDerivAt (fun u => 1 - W u ^ 2) (-(2 * W t * deriv W t)) t :=
      hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).sub ((hW1 t).hasDerivAt.pow 2)) (by ring)
    refine hasDerivAt_eq (h1.sqrt (ne_of_gt (h1W_pos t))) ?_
    have hRne : Real.sqrt (1 - W t ^ 2) ≠ 0 := ne_of_gt (hR_pos t)
    dsimp only [R]; field_simp [hRne]
  let U : ℝ → ℝ := fun t => (X t * Real.cos (θ t) + Y t * Real.sin (θ t)) / R t
  let V : ℝ → ℝ := fun t => (-X t * Real.sin (θ t) + Y t * Real.cos (θ t)) / R t
  have hxy_sys : ∀ t,
      deriv X t * (1 - W t ^ 2) + X t * (W t * deriv W t) + Y t * (L * (1 + P.h (W t))) = 0 ∧
      deriv Y t * (1 - W t ^ 2) + Y t * (W t * deriv W t) - X t * (L * (1 + P.h (W t))) = 0 :=
    fun t => by
      have hdot := hXY_dot t; have hcl := hXY_cl t
      have hxy : X t ^ 2 + Y t ^ 2 = 1 - W t ^ 2 := by linarith [hXYW t]
      constructor
      · have hid : X t * (X t * deriv X t + Y t * deriv Y t) -
            Y t * (X t * deriv Y t - Y t * deriv X t) = (X t ^ 2 + Y t ^ 2) * deriv X t := by ring
        rw [hdot, hcl, hxy] at hid; linarith
      · have hid : Y t * (X t * deriv X t + Y t * deriv Y t) +
            X t * (X t * deriv Y t - Y t * deriv X t) = (X t ^ 2 + Y t ^ 2) * deriv Y t := by ring
        rw [hdot, hcl, hxy] at hid; linarith
  have hU_d0 : ∀ t, HasDerivAt U 0 t := fun t => by
    have hcos_d : HasDerivAt (fun u => Real.cos (θ u)) (-Real.sin (θ t) * θ' t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t (hθ_d t)
    have hsin_d : HasDerivAt (fun u => Real.sin (θ u)) (Real.cos (θ t) * θ' t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t (hθ_d t)
    have hnum_d := ((hX1 t).hasDerivAt.mul hcos_d).add ((hY1 t).hasDerivAt.mul hsin_d)
    refine hasDerivAt_eq (hnum_d.div (hR_d t) (ne_of_gt (hR_pos t))) ?_
    have hRne := ne_of_gt (hR_pos t); have h1Wne := ne_of_gt (h1W_pos t)
    have hRs := hR_sq t; have ⟨h_id1, h_id2⟩ := hxy_sys t
    dsimp only [Pi.add_apply, Pi.mul_apply, θ']
    field_simp [hRne, h1Wne]
    rw [hRs]
    have hcomb : (deriv X t * Real.cos (θ t) * (1 - W t ^ 2) +
        -(X t * Real.sin (θ t) * L * (1 + P.h (W t))) +
        (Real.sin (θ t) * (1 - W t ^ 2) * deriv Y t +
          Real.cos (θ t) * L * (1 + P.h (W t)) * Y t)) * (1 - W t ^ 2) -
        -(W t * (1 - W t ^ 2) * (Real.cos (θ t) * X t + Real.sin (θ t) * Y t) * deriv W t) =
        (1 - W t ^ 2) * (Real.cos (θ t) *
            (deriv X t * (1 - W t ^ 2) + X t * (W t * deriv W t) +
              Y t * (L * (1 + P.h (W t)))) +
          Real.sin (θ t) *
            (deriv Y t * (1 - W t ^ 2) + Y t * (W t * deriv W t) -
              X t * (L * (1 + P.h (W t))))) := by ring
    rw [hcomb, h_id1, h_id2]; ring
  have hV_d0 : ∀ t, HasDerivAt V 0 t := fun t => by
    have hcos_d : HasDerivAt (fun u => Real.cos (θ u)) (-Real.sin (θ t) * θ' t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t (hθ_d t)
    have hsin_d : HasDerivAt (fun u => Real.sin (θ u)) (Real.cos (θ t) * θ' t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t (hθ_d t)
    have hnum_d := ((hX1 t).hasDerivAt.neg.mul hsin_d).add ((hY1 t).hasDerivAt.mul hcos_d)
    refine hasDerivAt_eq (hnum_d.div (hR_d t) (ne_of_gt (hR_pos t))) ?_
    have hRne := ne_of_gt (hR_pos t); have h1Wne := ne_of_gt (h1W_pos t)
    have hRs := hR_sq t; have ⟨h_id1, h_id2⟩ := hxy_sys t
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, θ']
    field_simp [hRne, h1Wne]
    rw [hRs]
    have hcomb : (-(deriv X t * Real.sin (θ t) * (1 - W t ^ 2)) +
        -(X t * Real.cos (θ t) * L * (1 + P.h (W t))) +
        (Real.cos (θ t) * (1 - W t ^ 2) * deriv Y t +
          -(Real.sin (θ t) * L * (1 + P.h (W t)) * Y t))) * (1 - W t ^ 2) -
        -(W t * (1 - W t ^ 2) * (-(Real.sin (θ t) * X t) + Real.cos (θ t) * Y t) * deriv W t) =
        (1 - W t ^ 2) * (-Real.sin (θ t) *
            (deriv X t * (1 - W t ^ 2) + X t * (W t * deriv W t) +
              Y t * (L * (1 + P.h (W t)))) +
          Real.cos (θ t) *
            (deriv Y t * (1 - W t ^ 2) + Y t * (W t * deriv W t) -
              X t * (L * (1 + P.h (W t))))) := by ring
    rw [hcomb, h_id1, h_id2]; ring
  have hU_c : ∀ t, U t = U 0 := fun t =>
    is_const_of_deriv_eq_zero (fun u => (hU_d0 u).differentiableAt) (fun u => (hU_d0 u).deriv) t 0
  have hV_c : ∀ t, V t = V 0 := fun t =>
    is_const_of_deriv_eq_zero (fun u => (hV_d0 u).differentiableAt) (fun u => (hV_d0 u).deriv) t 0
  have hX_expr : ∀ t, X t = R t * (U 0 * Real.cos (θ t) - V 0 * Real.sin (θ t)) := fun t => by
    have hu' : X t * Real.cos (θ t) + Y t * Real.sin (θ t) = U 0 * R t :=
      (div_eq_iff (ne_of_gt (hR_pos t))).mp (hU_c t)
    have hv' : -X t * Real.sin (θ t) + Y t * Real.cos (θ t) = V 0 * R t :=
      (div_eq_iff (ne_of_gt (hR_pos t))).mp (hV_c t)
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    have hid : X t * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) =
        (X t * Real.cos (θ t) + Y t * Real.sin (θ t)) * Real.cos (θ t) -
        (-X t * Real.sin (θ t) + Y t * Real.cos (θ t)) * Real.sin (θ t) := by ring
    rw [hsc, mul_one, hu', hv'] at hid; linarith
  have hY_expr : ∀ t, Y t = R t * (U 0 * Real.sin (θ t) + V 0 * Real.cos (θ t)) := fun t => by
    have hu' : X t * Real.cos (θ t) + Y t * Real.sin (θ t) = U 0 * R t :=
      (div_eq_iff (ne_of_gt (hR_pos t))).mp (hU_c t)
    have hv' : -X t * Real.sin (θ t) + Y t * Real.cos (θ t) = V 0 * R t :=
      (div_eq_iff (ne_of_gt (hR_pos t))).mp (hV_c t)
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    have hid : Y t * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) =
        (X t * Real.cos (θ t) + Y t * Real.sin (θ t)) * Real.sin (θ t) +
        (-X t * Real.sin (θ t) + Y t * Real.cos (θ t)) * Real.cos (θ t) := by ring
    rw [hsc, mul_one, hu', hv'] at hid; linarith
  have hUV_sq : U 0 ^ 2 + V 0 ^ 2 = 1 := by
    have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
    have hRne := ne_of_gt (hR_pos 0); have hRs := hR_sq 0
    have hxy : X 0 ^ 2 + Y 0 ^ 2 = 1 - W 0 ^ 2 := by linarith [hXYW 0]
    simp only [U, V, hθ0, Real.cos_zero, Real.sin_zero]
    field_simp [hRne]; nlinarith
  have hθ_step : ∀ t, θ (t + 2 * Real.pi) - θ t =
      (if 0 < L then 1 else -1) * (2 * Real.pi) := fun t => by
    have hsub : θ (t + 2 * Real.pi) - θ t = ∫ u in t..(t + 2 * Real.pi), θ' u := by
      have h : (∫ u in (0 : ℝ)..t, θ' u) + (∫ u in t..(t + 2 * Real.pi), θ' u) =
          ∫ u in (0 : ℝ)..(t + 2 * Real.pi), θ' u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hθ'_cont.intervalIntegrable 0 t) (hθ'_cont.intervalIntegrable t (t + 2 * Real.pi))
      change (∫ u in (0 : ℝ)..(t + 2 * Real.pi), θ' u) - (∫ u in (0 : ℝ)..t, θ' u) = _
      linarith
    rw [hsub]
    have hsplit : ∫ u in t..(t + 2 * Real.pi), θ' u =
        (∫ u in t..(t + 2 * Real.pi), L / (1 - W u ^ 2)) +
        ∫ u in t..(t + 2 * Real.pi), L * P.h (W u) / (1 - W u ^ 2) := by
      have heq : θ' = fun u => L / (1 - W u ^ 2) + L * P.h (W u) / (1 - W u ^ 2) := by
        funext u; simp only [θ']; ring
      rw [heq]
      exact intervalIntegral.integral_add
        ((continuous_const.div (continuous_const.sub (hW_c2.continuous.pow 2))
          (fun u => ne_of_gt (h1W_pos u))).intervalIntegrable _ _)
        (((continuous_const.mul (P.contDiff_h.continuous.comp hW_c2.continuous)).div
          (continuous_const.sub (hW_c2.continuous.pow 2))
          (fun u => ne_of_gt (h1W_pos u))).intervalIntegrable _ _)
    have hanti_int : ∫ u in t..(t + 2 * Real.pi), L * P.h (W u) / (1 - W u ^ 2) = 0 :=
      integral_anti_two_pi
        ((continuous_const.mul (P.contDiff_h.continuous.comp hW_c2.continuous)).div
          (continuous_const.sub (hW_c2.continuous.pow 2)) (fun u => ne_of_gt (h1W_pos u)))
        (fun u => by
          change L * P.h (W (u + Real.pi)) / (1 - W (u + Real.pi) ^ 2) =
            -(L * P.h (W u) / (1 - W u ^ 2))
          rw [hW_anti u, P.h_odd, neg_sq]; ring) t
    rw [hsplit, hanti_int, add_zero]
    have hper_main : Function.Periodic (fun u => L / (1 - W u ^ 2)) (2 * Real.pi) := fun u => by
      simp [hW_per u]
    have hshift_0 : ∫ u in t..(t + 2 * Real.pi), L / (1 - W u ^ 2) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), L / (1 - W u ^ 2) := by
      simpa using hper_main.intervalIntegral_add_eq t 0
    rw [hshift_0]
    by_cases hA0 : W 0 ^ 2 + deriv W 0 ^ 2 = 0
    · have hW0 : W 0 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (deriv W 0)]
      have hdW0 : deriv W 0 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (deriv W 0)]
      have hW_z : ∀ u, W u = 0 := fun u => by rw [hW_sol u, hW0, hdW0]; ring
      have hL_sq : L ^ 2 = 1 := by linarith
      simp_rw [hW_z]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one,
        intervalIntegral.integral_const, smul_eq_mul]
      rcases sq_eq_one_iff.mp hL_sq with rfl | rfl <;> norm_num
    · have hA_pos : 0 < W 0 ^ 2 + deriv W 0 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hA0)
      let A := Real.sqrt (W 0 ^ 2 + deriv W 0 ^ 2)
      have hA_gt : 0 < A := Real.sqrt_pos.mpr hA_pos
      have hA_sq : A ^ 2 = 1 - L ^ 2 := by rw [Real.sq_sqrt hA_pos.le, hW_sq]
      let τ₀ : ℝ := Complex.arg (⟨W 0 / A, deriv W 0 / A⟩ : ℂ)
      have hnormA : ‖(⟨W 0 / A, deriv W 0 / A⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hAne := ne_of_gt hA_gt
        have h1 : (W 0 / A) ^ 2 + (deriv W 0 / A) ^ 2 = 1 := by
          have := Real.sq_sqrt hA_pos.le; field_simp [hAne]; nlinarith
        simp [← sq, h1]
      have hneA : (⟨W 0 / A, deriv W 0 / A⟩ : ℂ) ≠ 0 := by
        intro hz; rw [hz, norm_zero] at hnormA; norm_num at hnormA
      have hcosA : Real.cos τ₀ = W 0 / A := by simpa [τ₀, hnormA] using Complex.cos_arg hneA
      have hsinA : Real.sin τ₀ = deriv W 0 / A := by
        simpa [τ₀, hnormA] using Complex.sin_arg (⟨W 0 / A, deriv W 0 / A⟩ : ℂ)
      have hW_Acos : ∀ u, W u ^ 2 = (1 - L ^ 2) * Real.cos (u - τ₀) ^ 2 := fun u => by
        have hWu : W u = A * Real.cos (u - τ₀) := by
          rw [hW_sol u, Real.cos_sub, hcosA, hsinA]
          have hAne := ne_of_gt hA_gt; field_simp [hAne]
        rw [hWu, mul_pow, hA_sq]
      simp_rw [hW_Acos]
      exact integral_clairaut_angle hL0 τ₀
  constructor
  · intro t
    have htrig_per : Real.cos (θ (t + 2 * Real.pi)) = Real.cos (θ t) ∧
        Real.sin (θ (t + 2 * Real.pi)) = Real.sin (θ t) := by
      have hs := hθ_step t
      split_ifs at hs
      · have heq : θ (t + 2 * Real.pi) = θ t + 2 * Real.pi := by linarith
        rw [heq, Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl⟩
      · have heq : θ (t + 2 * Real.pi) = θ t - 2 * Real.pi := by linarith
        rw [heq, Real.cos_sub_two_pi, Real.sin_sub_two_pi]; exact ⟨rfl, rfl⟩
    have hR_per : R (t + 2 * Real.pi) = R t := by simp [R, hW_per t]
    rw [hX_expr, hX_expr, hY_expr, hY_expr, hR_per, htrig_per.1, htrig_per.2]
    exact ⟨rfl, rfl⟩
  · intro t₁ t₂ ht1 h12 ht2 ⟨hXeq, hYeq, hWeq⟩
    have hReq : R t₁ = R t₂ := by simp [R, hWeq]
    rw [hX_expr t₁, hX_expr t₂, hReq] at hXeq
    rw [hY_expr t₁, hY_expr t₂, hReq] at hYeq
    have hRne := ne_of_gt (hR_pos t₂)
    have h1 : U 0 * Real.cos (θ t₁) - V 0 * Real.sin (θ t₁) =
        U 0 * Real.cos (θ t₂) - V 0 * Real.sin (θ t₂) := mul_left_cancel₀ hRne hXeq
    have h2 : U 0 * Real.sin (θ t₁) + V 0 * Real.cos (θ t₁) =
        U 0 * Real.sin (θ t₂) + V 0 * Real.cos (θ t₂) := mul_left_cancel₀ hRne hYeq
    have hcos_eq : Real.cos (θ t₁) = Real.cos (θ t₂) := by
      have hid : (U 0 ^ 2 + V 0 ^ 2) * (Real.cos (θ t₁) - Real.cos (θ t₂)) =
          U 0 * ((U 0 * Real.cos (θ t₁) - V 0 * Real.sin (θ t₁)) -
            (U 0 * Real.cos (θ t₂) - V 0 * Real.sin (θ t₂))) +
          V 0 * ((U 0 * Real.sin (θ t₁) + V 0 * Real.cos (θ t₁)) -
            (U 0 * Real.sin (θ t₂) + V 0 * Real.cos (θ t₂))) := by ring
      rw [hUV_sq, one_mul, h1, h2] at hid; linarith
    have hsin_eq : Real.sin (θ t₁) = Real.sin (θ t₂) := by
      have hid : (U 0 ^ 2 + V 0 ^ 2) * (Real.sin (θ t₁) - Real.sin (θ t₂)) =
          U 0 * ((U 0 * Real.sin (θ t₁) + V 0 * Real.cos (θ t₁)) -
            (U 0 * Real.sin (θ t₂) + V 0 * Real.cos (θ t₂))) -
          V 0 * ((U 0 * Real.cos (θ t₁) - V 0 * Real.sin (θ t₁)) -
            (U 0 * Real.cos (θ t₂) - V 0 * Real.sin (θ t₂))) := by ring
      rw [hUV_sq, one_mul, h1, h2] at hid; linarith
    have hexp : Complex.exp (Complex.I * ↑(θ t₁)) = Complex.exp (Complex.I * ↑(θ t₂)) := by
      rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hcos_eq, hsin_eq]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hre : θ t₁ = θ t₂ + (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
    have hθ2pi := hθ_step 0; rw [zero_add, hθ0, sub_zero] at hθ2pi
    have habs_lt : |θ t₂ - θ t₁| < 2 * Real.pi ∧ 0 < |θ t₂ - θ t₁| := by
      by_cases hpos : 0 < L
      · rw [if_pos hpos] at hθ2pi
        have hmono : StrictMono θ := strictMono_of_deriv_pos fun u => by
          rw [(hθ_d u).deriv]; exact div_pos (mul_pos hpos (P.one_add_h_pos _)) (h1W_pos u)
        have ha := hmono.monotone ht1; have hb := hmono h12; have hc := hmono ht2
        rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg hpos] at hθ2pi
        have hneg : L < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hL0
        have hanti : StrictAnti θ := strictAnti_of_deriv_neg fun u => by
          rw [(hθ_d u).deriv]
          exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (P.one_add_h_pos _)) (h1W_pos u)
        have ha := hanti.antitone ht1; have hb := hanti h12; have hc := hanti ht2
        rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
    have hdiff : |θ t₂ - θ t₁| = |(n : ℝ)| * (2 * Real.pi) := by
      have h1' : θ t₂ - θ t₁ = -(n : ℝ) * (2 * Real.pi) := by linarith
      rw [h1', abs_mul, abs_neg, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    rw [hdiff] at habs_lt
    have hgt0 : 0 < |(n : ℝ)| := by nlinarith [Real.pi_pos]
    have hlt1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hn1 : n < 1 := by exact_mod_cast (abs_lt.mp hlt1).2
    have hn2 : -1 < n := by exact_mod_cast (abs_lt.mp hlt1).1
    have hn0 : n = 0 := by omega
    subst hn0; simp at hgt0

lemma geodesic_lift_c2 (γ : ℝ → R3) (hγ : IsUnitSpeedGeodesic P.Ψ γ) :
    ∃ (c : ℝ → R3) (L : ℝ),
      (∀ s, c s ∈ unitSphere ∧ P.Ψ (c s) = γ s) ∧
      ContDiff ℝ 2 (fun s => (c s) 2) ∧
      (∀ s, (γ s) 0 * deriv (fun t => (γ t) 1) s - (γ s) 1 * deriv (fun t => (γ t) 0) s = L) ∧
      (∀ s, ((1 + P.h ((c s) 2)) * deriv (fun t => (c t) 2) s) ^ 2 + (c s) 2 ^ 2 = 1 - L ^ 2) ∧
      (∀ s, (1 + P.h ((c s) 2)) ^ 2 * deriv (deriv (fun t => (c t) 2)) s +
        (1 + P.h ((c s) 2)) * deriv P.h ((c s) 2) * deriv (fun t => (c t) 2) s ^ 2 +
        (c s) 2 = 0) := by
  obtain ⟨hγ_c2, hγ_mem, hγ_unit, hγ_norm⟩ := hγ
  choose c hc_sph hc_eq using hγ_mem
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let z : ℝ → ℝ := fun s => (γ s) 2
  let w : ℝ → ℝ := fun s => (c s) 2
  have hx_c : ∀ s, (c s) 0 = x s := fun s => by
    simpa [Ψ, x] using congrArg (fun v : R3 => v 0) (hc_eq s)
  have hy_c : ∀ s, (c s) 1 = y s := fun s => by
    simpa [Ψ, y] using congrArg (fun v : R3 => v 1) (hc_eq s)
  have hz_c : ∀ s, z s = P.Z (w s) := fun s => by
    simpa [Ψ, z, w] using (congrArg (fun v : R3 => v 2) (hc_eq s)).symm
  have hsph_eq : ∀ s, x s ^ 2 + y s ^ 2 + w s ^ 2 = 1 := fun s => by
    have h := (mem_unitSphere_iff (c s)).mp (hc_sph s); rw [hx_c s, hy_c s] at h; exact h
  have hw_abs : ∀ s, |w s| ≤ 1 := fun s => by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [hsph_eq s, sq_nonneg (x s), sq_nonneg (y s)]
  have hx_c2 : ContDiff ℝ 2 x := (contDiff_coord 0).comp hγ_c2
  have hy_c2 : ContDiff ℝ 2 y := (contDiff_coord 1).comp hγ_c2
  have hz_c2 : ContDiff ℝ 2 z := (contDiff_coord 2).comp hγ_c2
  have hw_cont : Continuous w := by
    have hsp : unitSphere = Metric.sphere (0 : R3) 1 := by
      ext p; simp [unitSphere]
    have : CompactSpace unitSphere :=
      isCompact_iff_compactSpace.mp (hsp ▸ isCompact_sphere (0 : R3) 1)
    let e : unitSphere ≃ P.Ψ '' unitSphere :=
      Equiv.Set.imageOfInjOn P.Ψ unitSphere P.isSmoothRevEmbedding_Ψ.2.2.1
    have he_cont : Continuous e :=
      (P.isSmoothRevEmbedding_Ψ.1.continuous.comp continuous_subtype_val).subtype_mk _
    let H : unitSphere ≃ₜ P.Ψ '' unitSphere := he_cont.homeoOfEquivCompactToT2
    have hγ_m : ∀ s, γ s ∈ P.Ψ '' unitSphere := fun s => ⟨c s, hc_sph s, hc_eq s⟩
    have hc_cont : Continuous c := by
      have hEq : c = (fun q : unitSphere => (q : R3)) ∘ H.symm ∘
          (fun s => (⟨γ s, hγ_m s⟩ : P.Ψ '' unitSphere)) := by
        funext s
        have h1 : P.Ψ ((H.symm ⟨γ s, hγ_m s⟩ : unitSphere) : R3) = γ s :=
          congrArg Subtype.val (H.apply_symm_apply ⟨γ s, hγ_m s⟩)
        exact P.isSmoothRevEmbedding_Ψ.2.2.1 (hc_sph s)
          (H.symm ⟨γ s, hγ_m s⟩).2 (by rw [hc_eq s]; exact h1.symm)
      rw [hEq]
      exact continuous_subtype_val.comp (H.symm.continuous.comp (hγ_c2.continuous.subtype_mk _))
    exact (contDiff_coord 2 (n := 0)).continuous.comp hc_cont
  have hw_c2 : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro s₀
    by_cases h0 : |w s₀| < P.δ / 2
    · have hev : w =ᶠ[nhds s₀] (fun s => -z s) := by
        have hmem : {s : ℝ | |w s| < P.δ / 2} ∈ nhds s₀ :=
          (isOpen_lt (continuous_abs.comp hw_cont) continuous_const).mem_nhds h0
        filter_upwards [hmem] with s hs
        have hz := hz_c s; rw [P.Z_eq_neg_of_abs_le hs.le] at hz; linarith
      exact hz_c2.neg.contDiffAt.congr_of_eventuallyEq hev
    · push Not at h0
      have hne : w s₀ ≠ 0 := by intro hz; rw [hz, abs_zero] at h0; linarith [P.δ_pos]
      have hrad : 1 - x s₀ ^ 2 - y s₀ ^ 2 ≠ 0 := by
        have : 1 - x s₀ ^ 2 - y s₀ ^ 2 = w s₀ ^ 2 := by linarith [hsph_eq s₀]
        rw [this]; exact pow_ne_zero 2 hne
      have hcd : ContDiffAt ℝ 2 (fun s => 1 - x s ^ 2 - y s ^ 2) s₀ :=
        (contDiffAt_const.sub (hx_c2.contDiffAt.pow 2)).sub (hy_c2.contDiffAt.pow 2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : w =ᶠ[nhds s₀] (fun s => -Real.sqrt (1 - x s ^ 2 - y s ^ 2)) := by
          filter_upwards [(isOpen_lt hw_cont continuous_const).mem_nhds hlt] with s hs
          have hsq : 1 - x s ^ 2 - y s ^ 2 = w s ^ 2 := by linarith [hsph_eq s]
          rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg hs, neg_neg]
        exact (hcd.sqrt hrad).neg.congr_of_eventuallyEq hev
      · have hev : w =ᶠ[nhds s₀] (fun s => Real.sqrt (1 - x s ^ 2 - y s ^ 2)) := by
          filter_upwards [(isOpen_lt continuous_const hw_cont).mem_nhds hgt] with s hs
          have hsq : 1 - x s ^ 2 - y s ^ 2 = w s ^ 2 := by linarith [hsph_eq s]
          rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hs]
        exact (hcd.sqrt hrad).congr_of_eventuallyEq hev
  have hx1 := hx_c2.differentiable (by norm_num)
  have hy1 := hy_c2.differentiable (by norm_num)
  have hw1 := hw_c2.differentiable (by norm_num)
  have hx'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hx_c2).2.2.differentiable (by norm_num)
  have hy'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hy_c2).2.2.differentiable (by norm_num)
  have hw'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hw_c2).2.2.differentiable (by norm_num)
  have hz_d : ∀ s, deriv z s = P.Z' (w s) * deriv w s := fun s => by
    have heq : z = fun t => P.Z (w t) := funext hz_c
    rw [heq]; exact ((P.hasDerivAt_Z (w s)).comp s (hw1 s).hasDerivAt).deriv
  have hz_d2 : ∀ s, deriv (deriv z) s =
      deriv P.Z' (w s) * deriv w s ^ 2 + P.Z' (w s) * deriv (deriv w) s := fun s => by
    have heq : deriv z = fun t => P.Z' (w t) * deriv w t := funext hz_d
    rw [heq]
    have hZ'd : HasDerivAt (fun t => P.Z' (w t)) (deriv P.Z' (w s) * deriv w s) s :=
      ((P.contDiff_Z'.differentiable (by simp) (w s)).hasDerivAt).comp s (hw1 s).hasDerivAt
    have hd : HasDerivAt (fun t => P.Z' (w t) * deriv w t)
        (deriv P.Z' (w s) * deriv w s ^ 2 + P.Z' (w s) * deriv (deriv w) s) s :=
      hasDerivAt_eq (hZ'd.mul (hw'1 s).hasDerivAt) (by ring)
    exact hd.deriv
  have hunit_eq : ∀ s, deriv x s ^ 2 + deriv y s ^ 2 + P.Z' (w s) ^ 2 * deriv w s ^ 2 = 1 :=
    fun s => by
      have h1 : ‖deriv γ s‖ ^ 2 = 1 := by rw [hγ_unit s]; norm_num
      rw [norm_sq_R3] at h1
      rw [← deriv_coord_eq (hγ_c2.differentiable (by norm_num) s) 0,
        ← deriv_coord_eq (hγ_c2.differentiable (by norm_num) s) 1,
        ← deriv_coord_eq (hγ_c2.differentiable (by norm_num) s) 2] at h1
      change deriv x s ^ 2 + deriv y s ^ 2 + deriv z s ^ 2 = 1 at h1
      rw [hz_d s, mul_pow] at h1; exact h1
  let L : ℝ := x 0 * deriv y 0 - y 0 * deriv x 0
  have hclairaut : ∀ s, x s * deriv y s - y s * deriv x s = L := by
    have hd0 : ∀ s, HasDerivAt (fun t => x t * deriv y t - y t * deriv x t) 0 s := fun s => by
      have htan : mkR3 (-y s) (x s) 0 ∈ tangentSpaceAt P.Ψ (c s) := by
        refine ⟨mkR3 (-y s) (x s) 0, ?_, ?_⟩
        · rw [inner_R3, hx_c s, hy_c s]; simp [mkR3]; ring
        · rw [P.fderiv_Ψ_apply]; simp [mkR3]
      have hperp := hγ_norm s (c s) (hc_sph s) (hc_eq s) _ htan
      rw [inner_R3, ← deriv2_coord_eq hγ_c2 0, ← deriv2_coord_eq hγ_c2 1,
        ← deriv2_coord_eq hγ_c2 2] at hperp
      simp only [mkR3_zero, mkR3_one, mkR3_two] at hperp
      exact hasDerivAt_eq
        (((hx1 s).hasDerivAt.mul (hy'1 s).hasDerivAt).sub
          ((hy1 s).hasDerivAt.mul (hx'1 s).hasDerivAt))
        (by change deriv x s * deriv y s + x s * deriv (deriv y) s -
            (deriv y s * deriv x s + y s * deriv (deriv x) s) = 0; linarith)
    intro s
    exact is_const_of_deriv_eq_zero (fun u => (hd0 u).differentiableAt)
      (fun u => (hd0 u).deriv) s 0
  have hw_first_int : ∀ s, ((1 + P.h (w s)) * deriv w s) ^ 2 + w s ^ 2 = 1 - L ^ 2 := fun s => by
    have hlag : (x s ^ 2 + y s ^ 2) * (deriv x s ^ 2 + deriv y s ^ 2) =
        (x s * deriv x s + y s * deriv y s) ^ 2 + (x s * deriv y s - y s * deriv x s) ^ 2 := by
      ring
    have hxy : x s ^ 2 + y s ^ 2 = 1 - w s ^ 2 := by linarith [hsph_eq s]
    have hxy' : deriv x s ^ 2 + deriv y s ^ 2 = 1 - P.Z' (w s) ^ 2 * deriv w s ^ 2 := by
      linarith [hunit_eq s]
    have hdot : x s * deriv x s + y s * deriv y s = -(w s * deriv w s) := by
      linarith [sphere_deriv1 hx1 hy1 hw1 hsph_eq s]
    rw [hxy, hxy', hdot, hclairaut s] at hlag
    have hmet := P.metric_id_Z' (hw_abs s)
    have hstep : (w s ^ 2 + (1 - w s ^ 2) * P.Z' (w s) ^ 2) * deriv w s ^ 2 + w s ^ 2 =
        1 - L ^ 2 := by
      linarith [show (1 - w s ^ 2) * (1 - P.Z' (w s) ^ 2 * deriv w s ^ 2) =
        1 - w s ^ 2 - (1 - w s ^ 2) * P.Z' (w s) ^ 2 * deriv w s ^ 2 by ring,
        show (-(w s * deriv w s)) ^ 2 = w s ^ 2 * deriv w s ^ 2 by ring]
    rw [hmet] at hstep
    linarith [show ((1 + P.h (w s)) * deriv w s) ^ 2 = (1 + P.h (w s)) ^ 2 * deriv w s ^ 2 by ring]
  have hw_ode : ∀ s, (1 + P.h (w s)) ^ 2 * deriv (deriv w) s +
      (1 + P.h (w s)) * deriv P.h (w s) * deriv w s ^ 2 + w s = 0 := fun s => by
    by_cases hlt : |w s| < 1
    · let u_mer := mkR3 (-w s * x s) (-w s * y s) (1 - w s ^ 2)
      let v_mer := mkR3 (-w s * x s) (-w s * y s) ((1 - w s ^ 2) * P.Z' (w s))
      have htan : v_mer ∈ tangentSpaceAt P.Ψ (c s) := by
        refine ⟨u_mer, ?_, ?_⟩
        · rw [inner_R3, hx_c s, hy_c s]
          change x s * (-w s * x s) + y s * (-w s * y s) + w s * (1 - w s ^ 2) = 0
          have hxy : x s ^ 2 + y s ^ 2 = 1 - w s ^ 2 := by linarith [hsph_eq s]
          have hid : x s * (-w s * x s) + y s * (-w s * y s) + w s * (1 - w s ^ 2) =
              -w s * (x s ^ 2 + y s ^ 2) + w s * (1 - w s ^ 2) := by ring
          rw [hid, hxy]; ring
        · rw [P.fderiv_Ψ_apply]; apply mkR3_ext <;> simp [u_mer, v_mer, w, mul_comm]
      have hperp := hγ_norm s (c s) (hc_sph s) (hc_eq s) v_mer htan
      rw [inner_R3, ← deriv2_coord_eq hγ_c2 0, ← deriv2_coord_eq hγ_c2 1,
        ← deriv2_coord_eq hγ_c2 2] at hperp
      change deriv (deriv x) s * (-w s * x s) + deriv (deriv y) s * (-w s * y s) +
        deriv (deriv z) s * ((1 - w s ^ 2) * P.Z' (w s)) = 0 at hperp
      rw [hz_d2 s] at hperp
      have hxy2 : x s * deriv (deriv x) s + y s * deriv (deriv y) s =
          -w s * deriv (deriv w) s - deriv w s ^ 2 - (1 - P.Z' (w s) ^ 2 * deriv w s ^ 2) := by
        linarith [sphere_deriv2 hx_c2 hy_c2 hw_c2 hsph_eq s, hunit_eq s]
      have hmet := P.metric_id_Z' (hw_abs s)
      have hmet' := P.metric_id_deriv hlt
      have hid : -w s * (x s * deriv (deriv x) s + y s * deriv (deriv y) s) +
          (deriv P.Z' (w s) * deriv w s ^ 2 + P.Z' (w s) * deriv (deriv w) s) *
            ((1 - w s ^ 2) * P.Z' (w s)) = 0 := by linarith
      rw [hxy2] at hid
      have hexp : (w s ^ 2 + (1 - w s ^ 2) * P.Z' (w s) ^ 2) * deriv (deriv w) s +
          (w s - w s * P.Z' (w s) ^ 2 + (1 - w s ^ 2) * P.Z' (w s) * deriv P.Z' (w s)) *
            deriv w s ^ 2 + w s = 0 := by linarith
      rw [hmet, hmet'] at hexp
      exact hexp
    · have hw1_eq : |w s| = 1 := le_antisymm (hw_abs s) (le_of_not_gt hlt)
      have hw_sq : w s ^ 2 = 1 := by rw [← sq_abs, hw1_eq]; norm_num
      have hw_ne : w s ≠ 0 := by intro hz; rw [hz] at hw_sq; norm_num at hw_sq
      have hx0 : x s = 0 := by nlinarith [hsph_eq s, sq_nonneg (x s), sq_nonneg (y s)]
      have hy0 : y s = 0 := by nlinarith [hsph_eq s, sq_nonneg (x s), sq_nonneg (y s)]
      have hdw0 : deriv w s = 0 := by
        have h1 := sphere_deriv1 hx1 hy1 hw1 hsph_eq s; rw [hx0, hy0] at h1
        exact (mul_eq_zero.mp (by linarith)).resolve_left hw_ne
      have hxy'1 : deriv x s ^ 2 + deriv y s ^ 2 = 1 := by
        have := hunit_eq s; rw [hdw0] at this; linarith
      have hd2 : w s * deriv (deriv w) s + 1 = 0 := by
        have := sphere_deriv2 hx_c2 hy_c2 hw_c2 hsph_eq s; rw [hx0, hy0, hdw0] at this; linarith
      have hh0 : P.h (w s) = 0 := P.h_zero_of_abs_ge (by rw [hw1_eq]; linarith [P.δ_pos])
      have hmul : w s * (w s * deriv (deriv w) s + 1) = w s ^ 2 * deriv (deriv w) s + w s := by
        ring
      rw [hd2, hw_sq] at hmul
      rw [hh0, hdw0]; linarith
  exact ⟨c, L, fun s => ⟨hc_sph s, hc_eq s⟩, hw_c2, hclairaut, hw_first_int, hw_ode⟩

lemma zoll_universal (γ : ℝ → R3) (hγ : IsUnitSpeedGeodesic P.Ψ γ) :
    (∀ s, γ (s + 2 * Real.pi) = γ s) ∧
    (∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → s₂ < 2 * Real.pi → γ s₁ ≠ γ s₂) := by
  obtain ⟨c, L, hc, hw_c2, hclairaut, hw_first_int, hw_ode⟩ := P.geodesic_lift_c2 γ hγ
  have hγ_c2 := hγ.1
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let z : ℝ → ℝ := fun s => (γ s) 2
  let w : ℝ → ℝ := fun s => (c s) 2
  have hx_c : ∀ s, (c s) 0 = x s := fun s => by
    simpa [Ψ, x] using congrArg (fun v : R3 => v 0) (hc s).2
  have hy_c : ∀ s, (c s) 1 = y s := fun s => by
    simpa [Ψ, y] using congrArg (fun v : R3 => v 1) (hc s).2
  have hz_c : ∀ s, z s = P.Z (w s) := fun s => by
    simpa [Ψ, z, w] using (congrArg (fun v : R3 => v 2) (hc s).2).symm
  have hsph_eq : ∀ s, x s ^ 2 + y s ^ 2 + w s ^ 2 = 1 := fun s => by
    have h := (mem_unitSphere_iff (c s)).mp (hc s).1; rw [hx_c s, hy_c s] at h; exact h
  have hx_c2 : ContDiff ℝ 2 x := (contDiff_coord 0).comp hγ_c2
  have hy_c2 : ContDiff ℝ 2 y := (contDiff_coord 1).comp hγ_c2
  have hx1 := hx_c2.differentiable (by norm_num)
  have hy1 := hy_c2.differentiable (by norm_num)
  have hw1 := hw_c2.differentiable (by norm_num)
  have hw'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hw_c2).2.2.differentiable (by norm_num)
  -- Time reparametrization τ(s) = ∫_0^s (1 + h(w(u)))⁻¹ du
  let τ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, (1 + P.h (w u))⁻¹
  have hτ_d : ∀ s, HasDerivAt τ (1 + P.h (w s))⁻¹ s := fun s => by
    have hc' : Continuous (fun u => (1 + P.h (w u))⁻¹) :=
      (continuous_const.add (P.contDiff_h.continuous.comp hw_c2.continuous)).inv₀
        fun u => ne_of_gt (P.one_add_h_pos (w u))
    exact intervalIntegral.integral_hasDerivAt_right (hc'.intervalIntegrable 0 s)
      (hc'.stronglyMeasurableAtFilter _ _) hc'.continuousAt
  have hτ_deriv : deriv τ = fun s => (1 + P.h (w s))⁻¹ := funext fun s => (hτ_d s).deriv
  have hτ_c2 : ContDiff ℝ 2 τ := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_add, Nat.cast_one,
      contDiff_succ_iff_deriv]
    refine ⟨fun s => (hτ_d s).differentiableAt, by simp, ?_⟩
    rw [hτ_deriv]
    exact (contDiff_const.add ((P.contDiff_h.of_le coe_one_le_top).comp
      (hw_c2.of_le (by norm_num)))).inv fun s => ne_of_gt (P.one_add_h_pos (w s))
  have hτ_ge : ∀ s, (1 / 2 : ℝ) ≤ deriv τ s := fun s => by
    rw [hτ_deriv, one_div, inv_le_inv₀ (by norm_num) (P.one_add_h_pos (w s))]
    exact P.one_add_h_le_two (w s)
  obtain ⟨sfn, hsfn_c2, _, hsfn_τ, hτ_sfn, hsfn_d⟩ :=
    smooth_inv_reparam (by norm_num : (0 : ℝ) < 1 / 2) hτ_c2 intervalIntegral.integral_same hτ_ge
  have hsfn_deriv : ∀ t, HasDerivAt sfn (1 + P.h (w (sfn t))) t := fun t => by
    have h := hsfn_d t; rw [hτ_deriv, inv_inv] at h; exact h
  let W : ℝ → ℝ := fun t => w (sfn t)
  have hW_c2 : ContDiff ℝ 2 W := hw_c2.comp hsfn_c2
  have hW_d1 : ∀ t, deriv W t = (1 + P.h (W t)) * deriv w (sfn t) := fun t => by
    have hd : HasDerivAt W ((1 + P.h (W t)) * deriv w (sfn t)) t :=
      hasDerivAt_eq ((hw1 (sfn t)).hasDerivAt.comp t (hsfn_deriv t)) (by ring)
    exact hd.deriv
  have hW_ode : ∀ t, deriv (deriv W) t + W t = 0 := fun t => by
    have heq : deriv W = fun u => (1 + P.h (W u)) * deriv w (sfn u) := funext hW_d1
    rw [heq]
    have h1 : HasDerivAt (fun u => 1 + P.h (W u)) (deriv P.h (W t) * deriv W t) t := by
      have hh := (P.contDiff_h.differentiable (by simp) (W t)).hasDerivAt
      have hWd := (hW_c2.differentiable (by norm_num) t).hasDerivAt
      exact hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).add (hh.comp t hWd)) (by ring)
    have h2 : HasDerivAt (fun u => deriv w (sfn u))
        (deriv (deriv w) (sfn t) * (1 + P.h (W t))) t :=
      (hw'1 (sfn t)).hasDerivAt.comp t (hsfn_deriv t)
    have hd : deriv (fun u => (1 + P.h (W u)) * deriv w (sfn u)) t =
        (deriv P.h (W t) * deriv W t) * deriv w (sfn t) +
        (1 + P.h (W t)) * (deriv (deriv w) (sfn t) * (1 + P.h (W t))) := (h1.mul h2).deriv
    rw [hd, hW_d1 t]
    have ho := hw_ode (sfn t)
    change (1 + P.h (W t)) ^ 2 * deriv (deriv w) (sfn t) +
      (1 + P.h (W t)) * deriv P.h (W t) * deriv w (sfn t) ^ 2 + W t = 0 at ho
    linarith
  have hW_sol := harmonic_oscillator_sol hW_c2 hW_ode
  have hW_anti : ∀ t, W (t + Real.pi) = -W t := fun t => by
    rw [hW_sol (t + Real.pi), hW_sol t, Real.cos_add_pi, Real.sin_add_pi]; ring
  have hW_per : ∀ t, W (t + 2 * Real.pi) = W t := fun t => by
    rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring, hW_anti, hW_anti, neg_neg]
  have hW_sq : W 0 ^ 2 + deriv W 0 ^ 2 = 1 - L ^ 2 := by
    have h := hw_first_int (sfn 0); rw [← hW_d1 0] at h; linarith
  have hsfn_per : ∀ t, sfn (t + 2 * Real.pi) = sfn t + 2 * Real.pi := fun t => by
    have hftc : sfn (t + 2 * Real.pi) - sfn t = ∫ u in t..(t + 2 * Real.pi), (1 + P.h (W u)) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hsfn_deriv u)
        ((continuous_const.add (P.contDiff_h.continuous.comp hW_c2.continuous)).intervalIntegrable
          _ _)).symm
    have hsplit : ∫ u in t..(t + 2 * Real.pi), (1 + P.h (W u)) =
        (∫ _ in t..(t + 2 * Real.pi), (1 : ℝ)) + ∫ u in t..(t + 2 * Real.pi), P.h (W u) :=
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((P.contDiff_h.continuous.comp hW_c2.continuous).intervalIntegrable _ _)
    have h0 : ∫ u in t..(t + 2 * Real.pi), P.h (W u) = 0 :=
      integral_anti_two_pi (P.contDiff_h.continuous.comp hW_c2.continuous)
        (fun u => by change P.h (W (u + Real.pi)) = -P.h (W u); rw [hW_anti u, P.h_odd]) t
    rw [hsplit, h0, add_zero, intervalIntegral.integral_const, smul_eq_mul] at hftc
    linarith
  have hτ_per : ∀ s, τ (s + 2 * Real.pi) = τ s + 2 * Real.pi := fun s => by
    have h := hsfn_per (τ s); rw [hsfn_τ s] at h
    have h2 := congrArg τ h; rw [hτ_sfn (τ s + 2 * Real.pi)] at h2; exact h2.symm
  let X : ℝ → ℝ := fun t => x (sfn t)
  let Y : ℝ → ℝ := fun t => y (sfn t)
  have hX_c2 : ContDiff ℝ 2 X := hx_c2.comp hsfn_c2
  have hY_c2 : ContDiff ℝ 2 Y := hy_c2.comp hsfn_c2
  have hXYW : ∀ t, X t ^ 2 + Y t ^ 2 + W t ^ 2 = 1 := fun t => hsph_eq (sfn t)
  have hXY_dot : ∀ t, X t * deriv X t + Y t * deriv Y t = -(W t * deriv W t) := fun t => by
    linarith [sphere_deriv1 (hX_c2.differentiable (by norm_num))
      (hY_c2.differentiable (by norm_num)) (hW_c2.differentiable (by norm_num)) hXYW t]
  have hXY_cl : ∀ t, X t * deriv Y t - Y t * deriv X t = L * (1 + P.h (W t)) := fun t => by
    have hdX : deriv X t = deriv x (sfn t) * (1 + P.h (W t)) :=
      ((hx1 (sfn t)).hasDerivAt.comp t (hsfn_deriv t)).deriv
    have hdY : deriv Y t = deriv y (sfn t) * (1 + P.h (W t)) :=
      ((hy1 (sfn t)).hasDerivAt.comp t (hsfn_deriv t)).deriv
    rw [hdX, hdY]
    have hcl := hclairaut (sfn t)
    change X t * deriv y (sfn t) - Y t * deriv x (sfn t) = L at hcl
    have hid : X t * (deriv y (sfn t) * (1 + P.h (W t))) -
        Y t * (deriv x (sfn t) * (1 + P.h (W t))) =
        (X t * deriv y (sfn t) - Y t * deriv x (sfn t)) * (1 + P.h (W t)) := by ring
    rw [hid, hcl]
  have hτ_mono : StrictMono τ :=
    strictMono_of_deriv_pos fun s => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hτ_ge s)
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτ2pi : τ (2 * Real.pi) = 2 * Real.pi := by
    have := hτ_per 0; rw [zero_add, hτ0, zero_add] at this; exact this
  -- Conclude from the period/injectivity of (X, Y, W) in t
  have hfinish : (∀ t, X (t + 2 * Real.pi) = X t ∧ Y (t + 2 * Real.pi) = Y t) →
      (∀ t₁ t₂, 0 ≤ t₁ → t₁ < t₂ → t₂ < 2 * Real.pi →
        ¬(X t₁ = X t₂ ∧ Y t₁ = Y t₂ ∧ W t₁ = W t₂)) →
      (∀ s, γ (s + 2 * Real.pi) = γ s) ∧
      (∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → s₂ < 2 * Real.pi → γ s₁ ≠ γ s₂) := by
    intro hper hinj
    constructor
    · intro s
      have hX_s : x (s + 2 * Real.pi) = x s := by
        calc x (s + 2 * Real.pi) = X (τ (s + 2 * Real.pi)) := by simp [X, hsfn_τ]
          _ = X (τ s + 2 * Real.pi) := by rw [hτ_per s]
          _ = X (τ s) := (hper (τ s)).1
          _ = x s := by simp [X, hsfn_τ]
      have hY_s : y (s + 2 * Real.pi) = y s := by
        calc y (s + 2 * Real.pi) = Y (τ (s + 2 * Real.pi)) := by simp [Y, hsfn_τ]
          _ = Y (τ s + 2 * Real.pi) := by rw [hτ_per s]
          _ = Y (τ s) := (hper (τ s)).2
          _ = y s := by simp [Y, hsfn_τ]
      have hW_s : w (s + 2 * Real.pi) = w s := by
        calc w (s + 2 * Real.pi) = W (τ (s + 2 * Real.pi)) := by simp [W, hsfn_τ]
          _ = W (τ s + 2 * Real.pi) := by rw [hτ_per s]
          _ = W (τ s) := hW_per (τ s)
          _ = w s := by simp [W, hsfn_τ]
      apply mkR3_ext
      · exact hX_s
      · exact hY_s
      · change z (s + 2 * Real.pi) = z s; rw [hz_c, hz_c, hW_s]
    · intro s₁ s₂ hs1 h12 hs2 hEq
      have hc12 : c s₁ = c s₂ :=
        P.isSmoothRevEmbedding_Ψ.2.2.1 (hc s₁).1 (hc s₂).1 (by rw [(hc s₁).2, (hc s₂).2, hEq])
      have hXeq : X (τ s₁) = X (τ s₂) := by
        change x (sfn (τ s₁)) = x (sfn (τ s₂)); rw [hsfn_τ, hsfn_τ, ← hx_c, ← hx_c, hc12]
      have hYeq : Y (τ s₁) = Y (τ s₂) := by
        change y (sfn (τ s₁)) = y (sfn (τ s₂)); rw [hsfn_τ, hsfn_τ, ← hy_c, ← hy_c, hc12]
      have hWeq : W (τ s₁) = W (τ s₂) := by
        change w (sfn (τ s₁)) = w (sfn (τ s₂)); rw [hsfn_τ, hsfn_τ]; simp [w, hc12]
      exact hinj (τ s₁) (τ s₂) (by rw [← hτ0]; exact hτ_mono.monotone hs1) (hτ_mono h12)
        (by rw [← hτ2pi]; exact hτ_mono hs2) ⟨hXeq, hYeq, hWeq⟩
  by_cases hL0 : L = 0
  · rw [hL0] at hW_sq hXY_cl
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      at hW_sq hXY_cl
    let τ₀ : ℝ := Complex.arg (⟨W 0, deriv W 0⟩ : ℂ)
    have hnorm0 : ‖(⟨W 0, deriv W 0⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hW_sq]
    have hne0 : (⟨W 0, deriv W 0⟩ : ℂ) ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hnorm0; norm_num at hnorm0
    have hcos_τ0 : Real.cos τ₀ = W 0 := by simpa [τ₀, hnorm0] using Complex.cos_arg hne0
    have hsin_τ0 : Real.sin τ₀ = deriv W 0 := by
      simpa [τ₀, hnorm0] using Complex.sin_arg (⟨W 0, deriv W 0⟩ : ℂ)
    have hW_cos : ∀ t, W t = Real.cos (t - τ₀) := fun t => by
      rw [hW_sol t, Real.cos_sub, hcos_τ0, hsin_τ0]; ring
    have hW'_sin : ∀ t, deriv W t = -Real.sin (t - τ₀) := fun t => by
      have heq : W = fun u => Real.cos (u - τ₀) := funext hW_cos
      rw [heq]
      have h := (Real.hasDerivAt_cos (t - τ₀)).comp t
        ((hasDerivAt_id t).sub (hasDerivAt_const t τ₀))
      exact (hasDerivAt_eq h (by ring)).deriv
    have hXY_sq : ∀ t, X t ^ 2 + Y t ^ 2 = Real.sin (t - τ₀) ^ 2 := fun t => by
      have := hXYW t; rw [hW_cos t] at this
      have := Real.sin_sq_add_cos_sq (t - τ₀); linarith
    have hXY_dot' : ∀ t, X t * deriv X t + Y t * deriv Y t =
        Real.cos (t - τ₀) * Real.sin (t - τ₀) := fun t => by
      have := hXY_dot t; rw [hW_cos t, hW'_sin t] at this; linarith
    obtain ⟨a, b, hab_sq, hXY_all⟩ :=
      meridian_xy_sol (W := W) hX_c2 hY_c2 hXY_sq hXY_dot' hXY_cl
    refine hfinish ?_ ?_
    · intro t
      rw [(hXY_all (t + 2 * Real.pi)).1, (hXY_all t).1,
        (hXY_all (t + 2 * Real.pi)).2, (hXY_all t).2,
        show t + 2 * Real.pi - τ₀ = (t - τ₀) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      exact ⟨rfl, rfl⟩
    · intro t₁ t₂ ht1 h12 ht2 ⟨hXeq, hYeq, hWeq⟩
      rw [(hXY_all t₁).1, (hXY_all t₂).1] at hXeq
      rw [(hXY_all t₁).2, (hXY_all t₂).2] at hYeq
      rw [hW_cos t₁, hW_cos t₂] at hWeq
      have hsin_eq : Real.sin (t₁ - τ₀) = Real.sin (t₂ - τ₀) := by
        have hid : (a ^ 2 + b ^ 2) * (Real.sin (t₁ - τ₀) - Real.sin (t₂ - τ₀)) =
            a * (a * Real.sin (t₁ - τ₀) - a * Real.sin (t₂ - τ₀)) +
            b * (b * Real.sin (t₁ - τ₀) - b * Real.sin (t₂ - τ₀)) := by ring
        rw [hab_sq, one_mul, hXeq, hYeq] at hid; linarith
      have hexp : Complex.exp (Complex.I * ↑(t₁ - τ₀)) =
          Complex.exp (Complex.I * ↑(t₂ - τ₀)) := by
        rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          hWeq, hsin_eq]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hre : t₁ - τ₀ = t₂ - τ₀ + (n : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hn
        simp at this
        linarith
      have hgt0 : 0 < -(n : ℝ) := by nlinarith [Real.pi_pos]
      have hlt1 : -(n : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hn_lt : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
      have hn_gt : -1 < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith)
      omega
  · obtain ⟨hper, hinj⟩ :=
      P.nonmeridian_xy_sol hL0 hX_c2 hY_c2 hW_c2 hW_sol hW_sq hXYW hXY_dot hXY_cl
    exact hfinish hper hinj

-- =========================================================================
-- Modular Helpers for Geodesic Existence
-- =========================================================================

lemma geodesic_unit_speed_at {X Y W τ : ℝ → ℝ} {L : ℝ}
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y) (hW : ContDiff ℝ 2 W) (hτ : ContDiff ℝ 2 τ)
    (hsph : ∀ t, X t ^ 2 + Y t ^ 2 + W t ^ 2 = 1)
    (hW_ode : ∀ t, deriv (deriv W) t + W t = 0)
    (hW_sq : ∀ t, W t ^ 2 + deriv W t ^ 2 = 1 - L ^ 2)
    (hcl : ∀ t, X t * deriv Y t - Y t * deriv X t = L * (1 + P.h (W t)))
    (hτ_d : ∀ s, HasDerivAt τ (1 + P.h (W (τ s)))⁻¹ s) (s : ℝ) :
    ‖deriv (fun r => P.Ψ (mkR3 (X (τ r)) (Y (τ r)) (W (τ r)))) s‖ = 1 := by
  let x : ℝ → ℝ := fun r => X (τ r)
  let y : ℝ → ℝ := fun r => Y (τ r)
  let w : ℝ → ℝ := fun r => W (τ r)
  have hx1 : Differentiable ℝ x := (hX.comp hτ).differentiable (by norm_num)
  have hy1 : Differentiable ℝ y := (hY.comp hτ).differentiable (by norm_num)
  have hw1 : Differentiable ℝ w := (hW.comp hτ).differentiable (by norm_num)
  have hγ_d : HasDerivAt (fun r => P.Ψ (mkR3 (x r) (y r) (w r)))
      (mkR3 (deriv x s) (deriv y s) (P.Z' (w s) * deriv w s)) s :=
    hasDerivAt_mkR3 (hx1 s).hasDerivAt (hy1 s).hasDerivAt
      ((P.hasDerivAt_Z (w s)).comp s (hw1 s).hasDerivAt)
  rw [hγ_d.deriv]
  have hw_abs : |w s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [hsph (τ s), sq_nonneg (x s), sq_nonneg (y s)]
  have hdx : deriv x s = deriv X (τ s) * (1 + P.h (w s))⁻¹ :=
    ((hX.differentiable (by norm_num) (τ s)).hasDerivAt.comp s (hτ_d s)).deriv
  have hdy : deriv y s = deriv Y (τ s) * (1 + P.h (w s))⁻¹ :=
    ((hY.differentiable (by norm_num) (τ s)).hasDerivAt.comp s (hτ_d s)).deriv
  have hdw : deriv w s = deriv W (τ s) * (1 + P.h (w s))⁻¹ :=
    ((hW.differentiable (by norm_num) (τ s)).hasDerivAt.comp s (hτ_d s)).deriv
  have hpos := ne_of_gt (P.one_add_h_pos (w s))
  have hxy_cl : x s * deriv y s - y s * deriv x s = L := by
    rw [hdx, hdy]
    have h := hcl (τ s)
    change x s * deriv Y (τ s) - y s * deriv X (τ s) = L * (1 + P.h (w s)) at h
    field_simp [hpos]; linarith
  have hxy_dot : x s * deriv x s + y s * deriv y s = -(w s * deriv w s) := by
    linarith [sphere_deriv1 hx1 hy1 hw1 (fun r => hsph (τ r)) s]
  have hsq1 : deriv x s ^ 2 + deriv y s ^ 2 + P.Z' (w s) ^ 2 * deriv w s ^ 2 = 1 := by
    by_cases hlt : |w s| < 1
    · have h1w_pos : 0 < 1 - w s ^ 2 := by
        have : w s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w s)]
        linarith
      have hlag : (x s ^ 2 + y s ^ 2) * (deriv x s ^ 2 + deriv y s ^ 2) =
          (x s * deriv x s + y s * deriv y s) ^ 2 + (x s * deriv y s - y s * deriv x s) ^ 2 := by
        ring
      have hxy : x s ^ 2 + y s ^ 2 = 1 - w s ^ 2 := by linarith [hsph (τ s)]
      rw [hxy, hxy_dot, hxy_cl] at hlag
      have hWsq := hW_sq (τ s)
      have hdw_eq : (1 + P.h (w s)) * deriv w s = deriv W (τ s) := by
        rw [hdw]; field_simp [hpos]
      have hmet := P.metric_id_Z' hw_abs
      have hstep : (1 - w s ^ 2) * (deriv x s ^ 2 + deriv y s ^ 2 +
          P.Z' (w s) ^ 2 * deriv w s ^ 2) =
          (w s ^ 2 + (1 - w s ^ 2) * P.Z' (w s) ^ 2) * deriv w s ^ 2 + L ^ 2 := by
        linarith [show (-(w s * deriv w s)) ^ 2 = w s ^ 2 * deriv w s ^ 2 by ring]
      rw [hmet] at hstep
      have hstep2 : (1 + P.h (w s)) ^ 2 * deriv w s ^ 2 + L ^ 2 = 1 - w s ^ 2 := by
        have : ((1 + P.h (w s)) * deriv w s) ^ 2 = deriv W (τ s) ^ 2 := by rw [hdw_eq]
        change w s ^ 2 + deriv W (τ s) ^ 2 = 1 - L ^ 2 at hWsq
        nlinarith
      nlinarith
    · have hw1_eq : |w s| = 1 := le_antisymm hw_abs (le_of_not_gt hlt)
      have hw_sq : w s ^ 2 = 1 := by rw [← sq_abs, hw1_eq]; norm_num
      have hw_ne : w s ≠ 0 := by intro hz; rw [hz] at hw_sq; norm_num at hw_sq
      have hx0 : x s = 0 := by nlinarith [hsph (τ s), sq_nonneg (x s), sq_nonneg (y s)]
      have hy0 : y s = 0 := by nlinarith [hsph (τ s), sq_nonneg (x s), sq_nonneg (y s)]
      have hdw0 : deriv w s = 0 := by
        rw [hx0, hy0] at hxy_dot
        exact (mul_eq_zero.mp (by linarith)).resolve_left hw_ne
      have hL0 : L = 0 := by rw [hx0, hy0] at hxy_cl; linarith
      have hh0 : P.h (w s) = 0 := P.h_zero_of_abs_ge (by rw [hw1_eq]; linarith [P.δ_pos])
      have hdW0 : deriv W (τ s) = 0 := by
        have := hW_sq (τ s); rw [hL0] at this
        change w s ^ 2 + deriv W (τ s) ^ 2 = 1 - 0 ^ 2 at this; nlinarith
      have hd2W : deriv (deriv W) (τ s) = -w s := by linarith [hW_ode (τ s)]
      have h2 := sphere_deriv2 hX hY hW hsph (τ s)
      change x s * deriv (deriv X) (τ s) + y s * deriv (deriv Y) (τ s) +
          w s * deriv (deriv W) (τ s) + deriv X (τ s) ^ 2 + deriv Y (τ s) ^ 2 +
          deriv W (τ s) ^ 2 = 0 at h2
      rw [hx0, hy0, hdW0, hd2W] at h2
      rw [hdx, hdy, hdw0, hh0]; simp; linarith
  have hnsq : ‖mkR3 (deriv x s) (deriv y s) (P.Z' (w s) * deriv w s)‖ ^ 2 = 1 := by
    rw [norm_sq_R3]; simp [mkR3, mul_pow, hsq1]
  nlinarith [norm_nonneg (mkR3 (deriv x s) (deriv y s) (P.Z' (w s) * deriv w s))]

lemma geodesic_normal_accel_at {X Y W τ : ℝ → ℝ} {L : ℝ}
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y) (hW : ContDiff ℝ 2 W) (hτ : ContDiff ℝ 2 τ)
    (hsph : ∀ t, X t ^ 2 + Y t ^ 2 + W t ^ 2 = 1)
    (hW_ode : ∀ t, deriv (deriv W) t + W t = 0)
    (hW_sq : ∀ t, W t ^ 2 + deriv W t ^ 2 = 1 - L ^ 2)
    (hcl : ∀ t, X t * deriv Y t - Y t * deriv X t = L * (1 + P.h (W t)))
    (hpole : ∀ t, |W t| = 1 → deriv (deriv X) t = 0 ∧ deriv (deriv Y) t = 0)
    (hτ_d : ∀ s, HasDerivAt τ (1 + P.h (W (τ s)))⁻¹ s)
    (s : ℝ) (u : R3) (hu_perp : X (τ s) * u 0 + Y (τ s) * u 1 + W (τ s) * u 2 = 0) :
    inner ℝ (deriv (deriv (fun r => P.Ψ (mkR3 (X (τ r)) (Y (τ r)) (W (τ r))))) s)
      (mkR3 (u 0) (u 1) (P.Z' (W (τ s)) * u 2)) = 0 := by
  let x : ℝ → ℝ := fun r => X (τ r)
  let y : ℝ → ℝ := fun r => Y (τ r)
  let w : ℝ → ℝ := fun r => W (τ r)
  let γ : ℝ → R3 := fun r => P.Ψ (mkR3 (x r) (y r) (w r))
  have hγ_c2 : ContDiff ℝ 2 γ :=
    (P.isSmoothRevEmbedding_Ψ.1.of_le coe_two_le_top).comp
      (contDiff_mkR3 (hX.comp hτ) (hY.comp hτ) (hW.comp hτ))
  have hx_c2 : ContDiff ℝ 2 x := hX.comp hτ
  have hy_c2 : ContDiff ℝ 2 y := hY.comp hτ
  have hw_c2 : ContDiff ℝ 2 w := hW.comp hτ
  have hx1 := hx_c2.differentiable (by norm_num)
  have hy1 := hy_c2.differentiable (by norm_num)
  have hw1 := hw_c2.differentiable (by norm_num)
  have hx'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hx_c2).2.2.differentiable (by norm_num)
  have hy'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hy_c2).2.2.differentiable (by norm_num)
  have hw'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hw_c2).2.2.differentiable (by norm_num)
  have hW'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hW).2.2.differentiable (by norm_num)
  rw [inner_R3, ← deriv2_coord_eq hγ_c2 0, ← deriv2_coord_eq hγ_c2 1, ← deriv2_coord_eq hγ_c2 2]
  simp only [mkR3_zero, mkR3_one, mkR3_two]
  have hdx_eq : ∀ s', deriv x s' = deriv X (τ s') * (1 + P.h (w s'))⁻¹ := fun s' =>
    ((hX.differentiable (by norm_num) (τ s')).hasDerivAt.comp s' (hτ_d s')).deriv
  have hdy_eq : ∀ s', deriv y s' = deriv Y (τ s') * (1 + P.h (w s'))⁻¹ := fun s' =>
    ((hY.differentiable (by norm_num) (τ s')).hasDerivAt.comp s' (hτ_d s')).deriv
  have hdw_eq : ∀ s', deriv w s' = deriv W (τ s') * (1 + P.h (w s'))⁻¹ := fun s' =>
    ((hW.differentiable (by norm_num) (τ s')).hasDerivAt.comp s' (hτ_d s')).deriv
  have hxy_cl : ∀ s', x s' * deriv y s' - y s' * deriv x s' = L := fun s' => by
    rw [hdx_eq s', hdy_eq s']
    have hpos := ne_of_gt (P.one_add_h_pos (w s'))
    have h := hcl (τ s')
    change x s' * deriv Y (τ s') - y s' * deriv X (τ s') = L * (1 + P.h (w s')) at h
    field_simp [hpos]; linarith
  have hrot_0 : x s * deriv (deriv y) s - y s * deriv (deriv x) s = 0 := by
    have hd : HasDerivAt (fun t => x t * deriv y t - y t * deriv x t)
        (x s * deriv (deriv y) s - y s * deriv (deriv x) s) s :=
      hasDerivAt_eq (((hx1 s).hasDerivAt.mul (hy'1 s).hasDerivAt).sub
        ((hy1 s).hasDerivAt.mul (hx'1 s).hasDerivAt)) (by ring)
    have hc0 : HasDerivAt (fun t => x t * deriv y t - y t * deriv x t) 0 s := by
      rw [show (fun t => x t * deriv y t - y t * deriv x t) = fun _ => L from funext hxy_cl]
      exact hasDerivAt_const s L
    exact hd.unique hc0
  have hw_abs : |w s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [hsph (τ s), sq_nonneg (x s), sq_nonneg (y s)]
  by_cases hlt : |w s| < 1
  · have h1w_pos : 0 < 1 - w s ^ 2 := by
      have : w s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w s)]
      linarith
    have hxy : x s ^ 2 + y s ^ 2 = 1 - w s ^ 2 := by linarith [hsph (τ s)]
    have hw_ode_s : (1 + P.h (w s)) ^ 2 * deriv (deriv w) s +
        (1 + P.h (w s)) * deriv P.h (w s) * deriv w s ^ 2 + w s = 0 := by
      have h1 : ∀ t, (1 + P.h (w t)) * deriv w t = deriv W (τ t) := fun t => by
        rw [hdw_eq t]; have hp := ne_of_gt (P.one_add_h_pos (w t)); field_simp [hp]
      have hdL : HasDerivAt (fun t => (1 + P.h (w t)) * deriv w t)
          (deriv P.h (w s) * deriv w s ^ 2 + (1 + P.h (w s)) * deriv (deriv w) s) s := by
        have hh := (P.contDiff_h.differentiable (by simp) (w s)).hasDerivAt.comp s
          (hw1 s).hasDerivAt
        exact hasDerivAt_eq (((hasDerivAt_const s (1 : ℝ)).add hh).mul (hw'1 s).hasDerivAt)
          (by dsimp only [Pi.add_apply, Function.comp]; ring)
      have hdR : HasDerivAt (fun t => deriv W (τ t))
          (deriv (deriv W) (τ s) * (1 + P.h (w s))⁻¹) s :=
        (hW'1 (τ s)).hasDerivAt.comp s (hτ_d s)
      have hEq := hdL.unique (hdR.congr_of_eventuallyEq (Filter.Eventually.of_forall h1))
      have hpos := ne_of_gt (P.one_add_h_pos (w s))
      have hmul := congrArg (fun a => (1 + P.h (w s)) * a) hEq
      field_simp [hpos] at hmul
      have hWo := hW_ode (τ s)
      change deriv (deriv W) (τ s) + w s = 0 at hWo
      linarith
    have hunit_s : deriv x s ^ 2 + deriv y s ^ 2 + P.Z' (w s) ^ 2 * deriv w s ^ 2 = 1 := by
      have hu := P.geodesic_unit_speed_at hX hY hW hτ hsph hW_ode hW_sq hcl hτ_d s
      have h1 : ‖deriv γ s‖ ^ 2 = 1 := by rw [hu]; norm_num
      rw [norm_sq_R3, ← deriv_coord_eq (hγ_c2.differentiable (by norm_num) s) 0,
        ← deriv_coord_eq (hγ_c2.differentiable (by norm_num) s) 1,
        ← deriv_coord_eq (hγ_c2.differentiable (by norm_num) s) 2] at h1
      have hzd : deriv (fun r => (γ r) 2) s = P.Z' (w s) * deriv w s :=
        ((P.hasDerivAt_Z (w s)).comp s (hw1 s).hasDerivAt).deriv
      change deriv x s ^ 2 + deriv y s ^ 2 + deriv (fun r => (γ r) 2) s ^ 2 = 1 at h1
      rw [hzd, mul_pow] at h1; exact h1
    have hz_d2 : deriv (deriv (fun t => (γ t) 2)) s =
        deriv P.Z' (w s) * deriv w s ^ 2 + P.Z' (w s) * deriv (deriv w) s := by
      have h1 : deriv (fun t => (γ t) 2) = fun t => P.Z' (w t) * deriv w t := funext fun t =>
        ((P.hasDerivAt_Z (w t)).comp t (hw1 t).hasDerivAt).deriv
      rw [h1]
      have hZ'd := (P.contDiff_Z'.differentiable (by simp) (w s)).hasDerivAt.comp s
        (hw1 s).hasDerivAt
      exact (hasDerivAt_eq (hZ'd.mul (hw'1 s).hasDerivAt)
        (by dsimp only [Function.comp]; ring)).deriv
    have hxy2 : x s * deriv (deriv x) s + y s * deriv (deriv y) s =
        -w s * deriv (deriv w) s - deriv w s ^ 2 - (1 - P.Z' (w s) ^ 2 * deriv w s ^ 2) := by
      linarith [sphere_deriv2 hx_c2 hy_c2 hw_c2 (fun r => hsph (τ r)) s, hunit_s]
    have hmer_0 : -w s * x s * deriv (deriv x) s - w s * y s * deriv (deriv y) s +
        (1 - w s ^ 2) * P.Z' (w s) * deriv (deriv (fun t => (γ t) 2)) s = 0 := by
      rw [hz_d2]
      have hmet := P.metric_id_Z' hw_abs
      have hmet' := P.metric_id_deriv hlt
      have hstep : -w s * (x s * deriv (deriv x) s + y s * deriv (deriv y) s) +
          (1 - w s ^ 2) * P.Z' (w s) *
            (deriv P.Z' (w s) * deriv w s ^ 2 + P.Z' (w s) * deriv (deriv w) s) =
          (w s ^ 2 + (1 - w s ^ 2) * P.Z' (w s) ^ 2) * deriv (deriv w) s +
          (w s - w s * P.Z' (w s) ^ 2 + (1 - w s ^ 2) * P.Z' (w s) * deriv P.Z' (w s)) *
            deriv w s ^ 2 + w s := by rw [hxy2]; ring
      rw [hmet, hmet'] at hstep
      linarith
    change deriv (deriv x) s * u 0 + deriv (deriv y) s * u 1 +
      deriv (deriv (fun t => (γ t) 2)) s * (P.Z' (w s) * u 2) = 0
    have hcomb : (x s ^ 2 + y s ^ 2) * (deriv (deriv x) s * u 0 + deriv (deriv y) s * u 1 +
        deriv (deriv (fun t => (γ t) 2)) s * (P.Z' (w s) * u 2)) =
        (-y s * u 0 + x s * u 1) * (x s * deriv (deriv y) s - y s * deriv (deriv x) s) +
        u 2 * (-w s * x s * deriv (deriv x) s - w s * y s * deriv (deriv y) s +
          (x s ^ 2 + y s ^ 2) * P.Z' (w s) * deriv (deriv (fun t => (γ t) 2)) s) +
        (x s * u 0 + y s * u 1 + w s * u 2) *
          (x s * deriv (deriv x) s + y s * deriv (deriv y) s) := by ring
    rw [hxy, hrot_0, hmer_0, hu_perp] at hcomb
    nlinarith
  · have hw1_eq : |w s| = 1 := le_antisymm hw_abs (le_of_not_gt hlt)
    have hw_sq : w s ^ 2 = 1 := by rw [← sq_abs, hw1_eq]; norm_num
    have hw_ne : w s ≠ 0 := by intro hz; rw [hz] at hw_sq; norm_num at hw_sq
    have hx0 : x s = 0 := by nlinarith [hsph (τ s), sq_nonneg (x s), sq_nonneg (y s)]
    have hy0 : y s = 0 := by nlinarith [hsph (τ s), sq_nonneg (x s), sq_nonneg (y s)]
    change x s * u 0 + y s * u 1 + w s * u 2 = 0 at hu_perp
    rw [hx0, hy0] at hu_perp
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hw_ne
    have hev_τ : deriv τ =ᶠ[nhds s] fun _ => (1 : ℝ) := by
      have hmem : {t : ℝ | 1 - P.δ / 2 < |w t|} ∈ nhds s :=
        (isOpen_lt continuous_const (continuous_abs.comp hw_c2.continuous)).mem_nhds
          (show 1 - P.δ / 2 < |w s| by rw [hw1_eq]; linarith [P.δ_pos])
      filter_upwards [hmem] with t ht
      rw [(hτ_d t).deriv, P.h_zero_of_abs_ge ht.le]; norm_num
    have hτ''0 : deriv (deriv τ) s = 0 :=
      ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev_τ).deriv
    have hτ'1_diff : DifferentiableAt ℝ (deriv τ) s :=
      ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev_τ).differentiableAt
    have hX'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hX).2.2.differentiable (by norm_num)
    have hY'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hY).2.2.differentiable (by norm_num)
    have hdx2 : deriv (deriv x) s = 0 := by
      have h1 : deriv x = fun t => deriv X (τ t) * deriv τ t := funext fun t => by
        rw [hdx_eq t, (hτ_d t).deriv]
      rw [h1]
      have hd : HasDerivAt (fun t => deriv X (τ t) * deriv τ t)
          (deriv (deriv X) (τ s) * (1 + P.h (w s))⁻¹ * deriv τ s +
            deriv X (τ s) * deriv (deriv τ) s) s :=
        ((hX'1 (τ s)).hasDerivAt.comp s (hτ_d s)).mul hτ'1_diff.hasDerivAt
      rw [hd.deriv, (hpole (τ s) hw1_eq).1, hτ''0]; ring
    have hdy2 : deriv (deriv y) s = 0 := by
      have h1 : deriv y = fun t => deriv Y (τ t) * deriv τ t := funext fun t => by
        rw [hdy_eq t, (hτ_d t).deriv]
      rw [h1]
      have hd : HasDerivAt (fun t => deriv Y (τ t) * deriv τ t)
          (deriv (deriv Y) (τ s) * (1 + P.h (w s))⁻¹ * deriv τ s +
            deriv Y (τ s) * deriv (deriv τ) s) s :=
        ((hY'1 (τ s)).hasDerivAt.comp s (hτ_d s)).mul hτ'1_diff.hasDerivAt
      rw [hd.deriv, (hpole (τ s) hw1_eq).2, hτ''0]; ring
    change deriv (deriv x) s * u 0 + deriv (deriv y) s * u 1 +
      deriv (deriv (fun t => (γ t) 2)) s * (P.Z' (w s) * u 2) = 0
    rw [hdx2, hdy2, hu2]; ring

lemma isUnitSpeedGeodesic_of_reparam {X Y W : ℝ → ℝ} {L : ℝ}
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y) (hW : ContDiff ℝ 2 W)
    (hsph : ∀ t, X t ^ 2 + Y t ^ 2 + W t ^ 2 = 1)
    (hW_ode : ∀ t, deriv (deriv W) t + W t = 0)
    (hW_sq : ∀ t, W t ^ 2 + deriv W t ^ 2 = 1 - L ^ 2)
    (hcl : ∀ t, X t * deriv Y t - Y t * deriv X t = L * (1 + P.h (W t)))
    (hpole : ∀ t, |W t| = 1 → deriv (deriv X) t = 0 ∧ deriv (deriv Y) t = 0) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ 2 τ ∧ τ 0 = 0 ∧
      (∀ s, HasDerivAt τ (1 + P.h (W (τ s)))⁻¹ s) ∧
      IsUnitSpeedGeodesic P.Ψ (fun s => P.Ψ (mkR3 (X (τ s)) (Y (τ s)) (W (τ s)))) := by
  let sfn : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, (1 + P.h (W u))
  have hsfn_d : ∀ t, HasDerivAt sfn (1 + P.h (W t)) t := fun t => by
    have hc : Continuous (fun u => 1 + P.h (W u)) :=
      continuous_const.add (P.contDiff_h.continuous.comp hW.continuous)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hsfn_deriv : deriv sfn = fun t => 1 + P.h (W t) := funext fun t => (hsfn_d t).deriv
  have hsfn_c2 : ContDiff ℝ 2 sfn := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_add, Nat.cast_one,
      contDiff_succ_iff_deriv]
    refine ⟨fun t => (hsfn_d t).differentiableAt, by simp, ?_⟩
    rw [hsfn_deriv]
    exact contDiff_const.add ((P.contDiff_h.of_le coe_one_le_top).comp (hW.of_le (by norm_num)))
  have hsfn_ge : ∀ t, P.δ / 2 ≤ deriv sfn t := fun t => by
    rw [hsfn_deriv]; exact P.one_add_h_ge_δ_half (W t)
  obtain ⟨τ, hτ_c2, hτ0, _, _, hτ_d'⟩ :=
    smooth_inv_reparam (by linarith [P.δ_pos]) hsfn_c2 intervalIntegral.integral_same hsfn_ge
  have hτ_d : ∀ s, HasDerivAt τ (1 + P.h (W (τ s)))⁻¹ s := fun s => by
    have h := hτ_d' s; rw [hsfn_deriv] at h; exact h
  refine ⟨τ, hτ_c2, hτ0, hτ_d, ?_, ?_, ?_, ?_⟩
  · exact (P.isSmoothRevEmbedding_Ψ.1.of_le coe_two_le_top).comp
      (contDiff_mkR3 (hX.comp hτ_c2) (hY.comp hτ_c2) (hW.comp hτ_c2))
  · intro s
    refine ⟨mkR3 (X (τ s)) (Y (τ s)) (W (τ s)), ?_, rfl⟩
    rw [mem_unitSphere_iff]; simp [mkR3, hsph (τ s)]
  · intro s
    exact P.geodesic_unit_speed_at hX hY hW hτ_c2 hsph hW_ode hW_sq hcl hτ_d s
  · intro s p hp hp_eq v hv
    have hp_c : p = mkR3 (X (τ s)) (Y (τ s)) (W (τ s)) := by
      have hc_sph : mkR3 (X (τ s)) (Y (τ s)) (W (τ s)) ∈ unitSphere := by
        rw [mem_unitSphere_iff]; simp [mkR3, hsph (τ s)]
      exact P.isSmoothRevEmbedding_Ψ.2.2.1 hp hc_sph hp_eq
    rw [hp_c] at hv
    obtain ⟨u, hu_perp, rfl⟩ := hv
    rw [P.fderiv_Ψ_apply]
    rw [inner_R3] at hu_perp; simp only [mkR3_zero, mkR3_one, mkR3_two] at hu_perp
    exact P.geodesic_normal_accel_at hX hY hW hτ_c2 hsph hW_ode hW_sq hcl hpole hτ_d s u hu_perp


lemma meridian_dir_exists (p u : R3) (τ₀ : ℝ) (hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1)
    (hu_perp : p 0 * u 0 + p 1 * u 1 + p 2 * u 2 = 0)
    (hv_sq : u 0 ^ 2 + u 1 ^ 2 + P.Z' (p 2) ^ 2 * u 2 ^ 2 = 1)
    (hL0 : p 0 * u 1 - p 1 * u 0 = 0)
    (hw0_sq : p 2 ^ 2 + ((1 + P.h (p 2)) * u 2) ^ 2 = 1)
    (hcos0 : Real.cos τ₀ = p 2) (hsin0 : Real.sin τ₀ = (1 + P.h (p 2)) * u 2) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      a * Real.sin (-τ₀) = p 0 ∧ b * Real.sin (-τ₀) = p 1 ∧
      a * Real.cos (-τ₀) = (1 + P.h (p 2)) * u 0 ∧
      b * Real.cos (-τ₀) = (1 + P.h (p 2)) * u 1 := by
  have hp_abs : |p 2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  by_cases hlt : |p 2| < 1
  · have hs_ne : Real.sin (-τ₀) ≠ 0 := by
      rw [Real.sin_neg]; intro hz
      have : Real.cos τ₀ ^ 2 = 1 := by have := Real.sin_sq_add_cos_sq τ₀; nlinarith
      rw [hcos0, ← sq_abs] at this; nlinarith [abs_nonneg (p 2)]
    have h1p : 0 < 1 - p 2 ^ 2 := by
      have : p 2 ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 2)]
      linarith
    have h1p_ne := ne_of_gt h1p
    have hxy : p 0 ^ 2 + p 1 ^ 2 = 1 - p 2 ^ 2 := by linarith
    have hdot : p 0 * u 0 + p 1 * u 1 = -(p 2 * u 2) := by linarith
    have h_u0 : (1 - p 2 ^ 2) * u 0 = -p 0 * p 2 * u 2 := by
      have hid : p 0 * (p 0 * u 0 + p 1 * u 1) - p 1 * (p 0 * u 1 - p 1 * u 0) =
          (p 0 ^ 2 + p 1 ^ 2) * u 0 := by ring
      rw [hxy, hL0, hdot] at hid; linarith
    have h_u1 : (1 - p 2 ^ 2) * u 1 = -p 1 * p 2 * u 2 := by
      have hid : p 1 * (p 0 * u 0 + p 1 * u 1) + p 0 * (p 0 * u 1 - p 1 * u 0) =
          (p 0 ^ 2 + p 1 ^ 2) * u 1 := by ring
      rw [hxy, hL0, hdot] at hid; linarith
    have h_u2 : ((1 + P.h (p 2)) * u 2) ^ 2 = 1 - p 2 ^ 2 := by linarith
    refine ⟨p 0 / Real.sin (-τ₀), p 1 / Real.sin (-τ₀), ?_,
      div_mul_cancel₀ _ hs_ne, div_mul_cancel₀ _ hs_ne, ?_, ?_⟩
    · have h1 : Real.sin τ₀ ^ 2 = 1 - p 2 ^ 2 := by
        have := Real.sin_sq_add_cos_sq τ₀; rw [← hcos0]; linarith
      field_simp [hs_ne]; rw [Real.sin_neg, neg_sq, h1]; linarith
    · rw [Real.cos_neg, hcos0, Real.sin_neg, hsin0]
      have hs_ne' : -((1 + P.h (p 2)) * u 2) ≠ 0 := by
        rw [Real.sin_neg, hsin0] at hs_ne; exact hs_ne
      rw [div_mul_eq_mul_div, div_eq_iff hs_ne']
      have hmul : (1 - p 2 ^ 2) * (p 0 * p 2 +
          (1 + P.h (p 2)) * u 0 * ((1 + P.h (p 2)) * u 2)) = 0 := by
        calc (1 - p 2 ^ 2) * (p 0 * p 2 +
              (1 + P.h (p 2)) * u 0 * ((1 + P.h (p 2)) * u 2))
            = (1 - p 2 ^ 2) * (p 0 * p 2) +
              (1 + P.h (p 2)) ^ 2 * u 2 * ((1 - p 2 ^ 2) * u 0) := by ring
          _ = (1 - p 2 ^ 2) * (p 0 * p 2) +
              (1 + P.h (p 2)) ^ 2 * u 2 * (-p 0 * p 2 * u 2) := by rw [h_u0]
          _ = (p 0 * p 2) * ((1 - p 2 ^ 2) - ((1 + P.h (p 2)) * u 2) ^ 2) := by ring
          _ = 0 := by rw [h_u2]; ring
      have h0 := (mul_eq_zero.mp hmul).resolve_left h1p_ne
      linarith
    · rw [Real.cos_neg, hcos0, Real.sin_neg, hsin0]
      have hs_ne' : -((1 + P.h (p 2)) * u 2) ≠ 0 := by
        rw [Real.sin_neg, hsin0] at hs_ne; exact hs_ne
      rw [div_mul_eq_mul_div, div_eq_iff hs_ne']
      have hmul : (1 - p 2 ^ 2) * (p 1 * p 2 +
          (1 + P.h (p 2)) * u 1 * ((1 + P.h (p 2)) * u 2)) = 0 := by
        calc (1 - p 2 ^ 2) * (p 1 * p 2 +
              (1 + P.h (p 2)) * u 1 * ((1 + P.h (p 2)) * u 2))
            = (1 - p 2 ^ 2) * (p 1 * p 2) +
              (1 + P.h (p 2)) ^ 2 * u 2 * ((1 - p 2 ^ 2) * u 1) := by ring
          _ = (1 - p 2 ^ 2) * (p 1 * p 2) +
              (1 + P.h (p 2)) ^ 2 * u 2 * (-p 1 * p 2 * u 2) := by rw [h_u1]
          _ = (p 1 * p 2) * ((1 - p 2 ^ 2) - ((1 + P.h (p 2)) * u 2) ^ 2) := by ring
          _ = 0 := by rw [h_u2]; ring
      have h0 := (mul_eq_zero.mp hmul).resolve_left h1p_ne
      linarith
  · have hp1 : |p 2| = 1 := le_antisymm hp_abs (le_of_not_gt hlt)
    have hp2_sq : p 2 ^ 2 = 1 := by rw [← sq_abs, hp1]; norm_num
    have hp2_ne : p 2 ≠ 0 := by intro hz; rw [hz] at hp2_sq; norm_num at hp2_sq
    have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1' : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hu2 : u 2 = 0 := by
      rw [hp0, hp1'] at hu_perp
      exact (mul_eq_zero.mp (by linarith)).resolve_left hp2_ne
    have hh0 : P.h (p 2) = 0 := P.h_zero_of_abs_ge (by rw [hp1]; linarith [P.δ_pos])
    have hsin_z : Real.sin (-τ₀) = 0 := by rw [Real.sin_neg, hsin0, hu2]; ring
    have hcos_e : Real.cos (-τ₀) = p 2 := by rw [Real.cos_neg, hcos0]
    refine ⟨p 2 * u 0, p 2 * u 1, ?_, by rw [hsin_z, hp0]; ring, by rw [hsin_z, hp1']; ring,
      ?_, ?_⟩
    · rw [hu2] at hv_sq
      have : (p 2 * u 0) ^ 2 + (p 2 * u 1) ^ 2 = p 2 ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
      rw [this, hp2_sq]; linarith
    · rw [hcos_e, hh0]; have : p 2 * u 0 * p 2 = p 2 ^ 2 * u 0 := by ring
      rw [this, hp2_sq]; ring
    · rw [hcos_e, hh0]; have : p 2 * u 1 * p 2 = p 2 ^ 2 * u 1 := by ring
      rw [this, hp2_sq]; ring

lemma zoll_existence_meridian (p u : R3) (hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1)
    (hu_perp : p 0 * u 0 + p 1 * u 1 + p 2 * u 2 = 0)
    (hv_sq : u 0 ^ 2 + u 1 ^ 2 + P.Z' (p 2) ^ 2 * u 2 ^ 2 = 1)
    (hL0 : p 0 * u 1 - p 1 * u 0 = 0)
    (hw0_sq : p 2 ^ 2 + ((1 + P.h (p 2)) * u 2) ^ 2 = 1) :
    ∃ γ, IsUnitSpeedGeodesic P.Ψ γ ∧ γ 0 = P.Ψ p ∧
      deriv γ 0 = mkR3 (u 0) (u 1) (P.Z' (p 2) * u 2) := by
  let W : ℝ → ℝ := fun t => p 2 * Real.cos t + ((1 + P.h (p 2)) * u 2) * Real.sin t
  have hW_c2 : ContDiff ℝ 2 W :=
    ((contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)).of_le
      coe_two_le_top
  have hW_d1 : ∀ t, deriv W t = -p 2 * Real.sin t + ((1 + P.h (p 2)) * u 2) * Real.cos t :=
    fun t => (hasDerivAt_eq (((Real.hasDerivAt_cos t).const_mul (p 2)).add
      ((Real.hasDerivAt_sin t).const_mul ((1 + P.h (p 2)) * u 2))) (by ring)).deriv
  have hW_ode : ∀ t, deriv (deriv W) t + W t = 0 := fun t => by
    rw [show deriv W = fun r => -p 2 * Real.sin r + ((1 + P.h (p 2)) * u 2) * Real.cos r from
      funext hW_d1]
    have h : deriv (fun r => -p 2 * Real.sin r + ((1 + P.h (p 2)) * u 2) * Real.cos r) t =
        -p 2 * Real.cos t + ((1 + P.h (p 2)) * u 2) * (-Real.sin t) :=
      (((Real.hasDerivAt_sin t).const_mul (-p 2)).add
        ((Real.hasDerivAt_cos t).const_mul ((1 + P.h (p 2)) * u 2))).deriv
    rw [h]; simp only [W]; ring
  have hW_sq : ∀ t, W t ^ 2 + deriv W t ^ 2 = 1 - (0 : ℝ) ^ 2 := fun t => by
    rw [hW_d1 t]; simp only [W]
    have hsc := Real.sin_sq_add_cos_sq t
    have hid : (p 2 * Real.cos t + (1 + P.h (p 2)) * u 2 * Real.sin t) ^ 2 +
        (-p 2 * Real.sin t + (1 + P.h (p 2)) * u 2 * Real.cos t) ^ 2 =
        (p 2 ^ 2 + ((1 + P.h (p 2)) * u 2) ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [hid, hw0_sq, hsc]; ring
  let τ₀ : ℝ := Complex.arg (⟨p 2, (1 + P.h (p 2)) * u 2⟩ : ℂ)
  have hnorm0 : ‖(⟨p 2, (1 + P.h (p 2)) * u 2⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hw0_sq]
  have hne0 : (⟨p 2, (1 + P.h (p 2)) * u 2⟩ : ℂ) ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hnorm0; norm_num at hnorm0
  have hcos0 : Real.cos τ₀ = p 2 := by simpa [τ₀, hnorm0] using Complex.cos_arg hne0
  have hsin0 : Real.sin τ₀ = (1 + P.h (p 2)) * u 2 := by
    simpa [τ₀, hnorm0] using Complex.sin_arg (⟨p 2, (1 + P.h (p 2)) * u 2⟩ : ℂ)
  have hW_cos : ∀ t, W t = Real.cos (t - τ₀) := fun t => by
    simp only [W]; rw [Real.cos_sub, hcos0, hsin0]; ring
  obtain ⟨a, b, hab_sq, ha0, hb0, ha1, hb1⟩ :=
    P.meridian_dir_exists p u τ₀ hp2 hu_perp hv_sq hL0 hw0_sq hcos0 hsin0
  let X : ℝ → ℝ := fun t => a * Real.sin (t - τ₀)
  let Y : ℝ → ℝ := fun t => b * Real.sin (t - τ₀)
  have hX_c2 : ContDiff ℝ 2 X :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))).of_le
      coe_two_le_top
  have hY_c2 : ContDiff ℝ 2 Y :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))).of_le
      coe_two_le_top
  have hsin_d : ∀ t, HasDerivAt (fun r => Real.sin (r - τ₀)) (Real.cos (t - τ₀)) t := fun t => by
    have h := (Real.hasDerivAt_sin (t - τ₀)).comp t ((hasDerivAt_id t).sub (hasDerivAt_const t τ₀))
    exact hasDerivAt_eq h (by ring)
  have hcos_d : ∀ t, HasDerivAt (fun r => Real.cos (r - τ₀)) (-Real.sin (t - τ₀)) t := fun t => by
    have h := (Real.hasDerivAt_cos (t - τ₀)).comp t ((hasDerivAt_id t).sub (hasDerivAt_const t τ₀))
    exact hasDerivAt_eq h (by ring)
  have hX_d : ∀ t, deriv X t = a * Real.cos (t - τ₀) := fun t =>
    ((hsin_d t).const_mul a).deriv
  have hY_d : ∀ t, deriv Y t = b * Real.cos (t - τ₀) := fun t =>
    ((hsin_d t).const_mul b).deriv
  obtain ⟨τ, _, hτ0, hτ_d, hgeo⟩ := P.isUnitSpeedGeodesic_of_reparam (L := 0) hX_c2 hY_c2 hW_c2
    (fun t => by
      simp only [X, Y, hW_cos t]
      have hsc := Real.sin_sq_add_cos_sq (t - τ₀)
      have hid : (a * Real.sin (t - τ₀)) ^ 2 + (b * Real.sin (t - τ₀)) ^ 2 =
          (a ^ 2 + b ^ 2) * Real.sin (t - τ₀) ^ 2 := by ring
      rw [hid, hab_sq]; linarith)
    hW_ode hW_sq (fun t => by rw [hX_d t, hY_d t]; simp only [X, Y]; ring)
    (fun t hWt => by
      have hs0 : Real.sin (t - τ₀) = 0 := by
        have : Real.cos (t - τ₀) ^ 2 = 1 := by rw [← hW_cos t, ← sq_abs, hWt]; norm_num
        have := Real.sin_sq_add_cos_sq (t - τ₀); nlinarith
      have hXd2 : deriv (deriv X) t = a * (-Real.sin (t - τ₀)) := by
        rw [show deriv X = fun r => a * Real.cos (r - τ₀) from funext hX_d]
        exact ((hcos_d t).const_mul a).deriv
      have hYd2 : deriv (deriv Y) t = b * (-Real.sin (t - τ₀)) := by
        rw [show deriv Y = fun r => b * Real.cos (r - τ₀) from funext hY_d]
        exact ((hcos_d t).const_mul b).deriv
      rw [hXd2, hYd2, hs0]; simp)
  refine ⟨_, hgeo, ?_, ?_⟩
  · simp only [hτ0, X, Y, W, zero_sub, ha0, hb0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      add_zero]
    congr 1; apply mkR3_ext <;> simp [mkR3]
  · have hW0 : W 0 = p 2 := by simp [W]
    have hfn : (fun s => P.Ψ (mkR3 (X (τ s)) (Y (τ s)) (W (τ s)))) =
        fun s => mkR3 (X (τ s)) (Y (τ s)) (P.Z (W (τ s))) := rfl
    rw [hfn]
    have hd0 : HasDerivAt (fun s => mkR3 (X (τ s)) (Y (τ s)) (P.Z (W (τ s))))
        (mkR3 (deriv X 0 * (1 + P.h (p 2))⁻¹) (deriv Y 0 * (1 + P.h (p 2))⁻¹)
          (P.Z' (p 2) * (deriv W 0 * (1 + P.h (p 2))⁻¹))) 0 := by
      apply hasDerivAt_mkR3
      · have h := (hX_c2.differentiable (by norm_num) (τ 0)).hasDerivAt.comp 0 (hτ_d 0)
        rw [hτ0, hW0] at h; exact h
      · have h := (hY_c2.differentiable (by norm_num) (τ 0)).hasDerivAt.comp 0 (hτ_d 0)
        rw [hτ0, hW0] at h; exact h
      · have h1 := (hW_c2.differentiable (by norm_num) (τ 0)).hasDerivAt.comp 0 (hτ_d 0)
        have h2 := (P.hasDerivAt_Z (W (τ 0))).comp 0 h1
        rw [hτ0, hW0] at h2; exact h2
    rw [hd0.deriv, hX_d 0, hY_d 0, hW_d1 0]
    simp only [zero_sub, ha1, hb1, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add]
    have hpos := ne_of_gt (P.one_add_h_pos (p 2))
    apply mkR3_ext <;> simp only [mkR3_zero, mkR3_one, mkR3_two] <;> field_simp [hpos]

lemma zoll_existence_nonmeridian (p u : R3) (hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1)
    (hu_perp : p 0 * u 0 + p 1 * u 1 + p 2 * u 2 = 0)
    (hL0 : p 0 * u 1 - p 1 * u 0 ≠ 0)
    (hw0_sq : p 2 ^ 2 + ((1 + P.h (p 2)) * u 2) ^ 2 = 1 - (p 0 * u 1 - p 1 * u 0) ^ 2) :
    ∃ γ, IsUnitSpeedGeodesic P.Ψ γ ∧ γ 0 = P.Ψ p ∧
      deriv γ 0 = mkR3 (u 0) (u 1) (P.Z' (p 2) * u 2) := by
  let L : ℝ := p 0 * u 1 - p 1 * u 0
  let W : ℝ → ℝ := fun t => p 2 * Real.cos t + ((1 + P.h (p 2)) * u 2) * Real.sin t
  have hW_c2 : ContDiff ℝ 2 W :=
    ((contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)).of_le
      coe_two_le_top
  have hW_d1 : ∀ t, deriv W t = -p 2 * Real.sin t + ((1 + P.h (p 2)) * u 2) * Real.cos t :=
    fun t => (hasDerivAt_eq (((Real.hasDerivAt_cos t).const_mul (p 2)).add
      ((Real.hasDerivAt_sin t).const_mul ((1 + P.h (p 2)) * u 2))) (by ring)).deriv
  have hW_ode : ∀ t, deriv (deriv W) t + W t = 0 := fun t => by
    rw [show deriv W = fun r => -p 2 * Real.sin r + ((1 + P.h (p 2)) * u 2) * Real.cos r from
      funext hW_d1]
    have h : deriv (fun r => -p 2 * Real.sin r + ((1 + P.h (p 2)) * u 2) * Real.cos r) t =
        -p 2 * Real.cos t + ((1 + P.h (p 2)) * u 2) * (-Real.sin t) :=
      (((Real.hasDerivAt_sin t).const_mul (-p 2)).add
        ((Real.hasDerivAt_cos t).const_mul ((1 + P.h (p 2)) * u 2))).deriv
    rw [h]; simp only [W]; ring
  have hW_sq : ∀ t, W t ^ 2 + deriv W t ^ 2 = 1 - L ^ 2 := fun t => by
    rw [hW_d1 t]; simp only [W]
    have hsc := Real.sin_sq_add_cos_sq t
    have hid : (p 2 * Real.cos t + (1 + P.h (p 2)) * u 2 * Real.sin t) ^ 2 +
        (-p 2 * Real.sin t + (1 + P.h (p 2)) * u 2 * Real.cos t) ^ 2 =
        (p 2 ^ 2 + ((1 + P.h (p 2)) * u 2) ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [hid, hw0_sq, hsc]; ring
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_ne_zero hL0
  have h1W_pos : ∀ t, 0 < 1 - W t ^ 2 := fun t => by
    have := hW_sq t; nlinarith [sq_nonneg (deriv W t)]
  let R : ℝ → ℝ := fun t => Real.sqrt (1 - W t ^ 2)
  have hR_pos : ∀ t, 0 < R t := fun t => Real.sqrt_pos.mpr (h1W_pos t)
  have hR_sq : ∀ t, R t ^ 2 = 1 - W t ^ 2 := fun t => Real.sq_sqrt (h1W_pos t).le
  have hR_c2 : ContDiff ℝ 2 R :=
    (contDiff_const.sub (hW_c2.pow 2)).sqrt (fun t => ne_of_gt (h1W_pos t))
  let θ' : ℝ → ℝ := fun t => L * (1 + P.h (W t)) / (1 - W t ^ 2)
  have hθ'_c1 : ContDiff ℝ 1 θ' :=
    (contDiff_const.mul (contDiff_const.add ((P.contDiff_h.of_le coe_one_le_top).comp
      (hW_c2.of_le (by norm_num))))).div
      (contDiff_const.sub ((hW_c2.of_le (by norm_num)).pow 2))
      (fun t => ne_of_gt (h1W_pos t))
  let θ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, θ' r
  have hθ_d : ∀ t, HasDerivAt θ (θ' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hθ'_c1.continuous.intervalIntegrable 0 t)
      (hθ'_c1.continuous.stronglyMeasurableAtFilter _ _) hθ'_c1.continuous.continuousAt
  have hθ_c2 : ContDiff ℝ 2 θ := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_add, Nat.cast_one,
      contDiff_succ_iff_deriv]
    refine ⟨fun t => (hθ_d t).differentiableAt, by simp, ?_⟩
    have : deriv θ = θ' := funext fun t => (hθ_d t).deriv
    rw [this]; exact hθ'_c1
  have hW0 : W 0 = p 2 := by simp [W]
  have hR0_pos : 0 < R 0 := hR_pos 0
  have hR0_ne := ne_of_gt hR0_pos
  have hR0_sq : R 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by rw [hR_sq 0, hW0]; linarith
  let c0 : ℝ := p 0 / R 0
  let s0 : ℝ := p 1 / R 0
  have hcs0 : c0 ^ 2 + s0 ^ 2 = 1 := by simp only [c0, s0]; field_simp [hR0_ne]; linarith
  let X : ℝ → ℝ := fun t => R t * (c0 * Real.cos (θ t) - s0 * Real.sin (θ t))
  let Y : ℝ → ℝ := fun t => R t * (s0 * Real.cos (θ t) + c0 * Real.sin (θ t))
  have hX_c2 : ContDiff ℝ 2 X :=
    hR_c2.mul ((contDiff_const.mul ((Real.contDiff_cos.of_le coe_two_le_top).comp hθ_c2)).sub
      (contDiff_const.mul ((Real.contDiff_sin.of_le coe_two_le_top).comp hθ_c2)))
  have hY_c2 : ContDiff ℝ 2 Y :=
    hR_c2.mul ((contDiff_const.mul ((Real.contDiff_cos.of_le coe_two_le_top).comp hθ_c2)).add
      (contDiff_const.mul ((Real.contDiff_sin.of_le coe_two_le_top).comp hθ_c2)))
  have hR_d : ∀ t, HasDerivAt R (-(W t * deriv W t) / R t) t := fun t => by
    have h1 : HasDerivAt (fun r => 1 - W r ^ 2) (-(2 * W t * deriv W t)) t :=
      hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).sub
        (((hW_c2.differentiable (by norm_num) t).hasDerivAt).pow 2)) (by ring)
    refine hasDerivAt_eq (h1.sqrt (ne_of_gt (h1W_pos t))) ?_
    have hRne : Real.sqrt (1 - W t ^ 2) ≠ 0 := ne_of_gt (hR_pos t)
    dsimp only [R]; field_simp [hRne]
  have hX_d : ∀ t, deriv X t =
      (-(W t * deriv W t) / R t) * (c0 * Real.cos (θ t) - s0 * Real.sin (θ t)) +
      R t * (-c0 * Real.sin (θ t) - s0 * Real.cos (θ t)) * θ' t := fun t => by
    have hc := ((Real.hasDerivAt_cos (θ t)).comp t (hθ_d t)).const_mul c0
    have hs := ((Real.hasDerivAt_sin (θ t)).comp t (hθ_d t)).const_mul s0
    exact (hasDerivAt_eq ((hR_d t).mul (hc.sub hs))
      (by dsimp only [Pi.sub_apply, Function.comp]; ring)).deriv
  have hY_d : ∀ t, deriv Y t =
      (-(W t * deriv W t) / R t) * (s0 * Real.cos (θ t) + c0 * Real.sin (θ t)) +
      R t * (-s0 * Real.sin (θ t) + c0 * Real.cos (θ t)) * θ' t := fun t => by
    have hc := ((Real.hasDerivAt_cos (θ t)).comp t (hθ_d t)).const_mul s0
    have hs := ((Real.hasDerivAt_sin (θ t)).comp t (hθ_d t)).const_mul c0
    exact (hasDerivAt_eq ((hR_d t).mul (hc.add hs))
      (by dsimp only [Pi.add_apply, Function.comp]; ring)).deriv
  obtain ⟨τ, _, hτ0, hτ_d, hgeo⟩ := P.isUnitSpeedGeodesic_of_reparam (L := L) hX_c2 hY_c2 hW_c2
    (fun t => by
      simp only [X, Y]
      have hsc := Real.sin_sq_add_cos_sq (θ t)
      have hRs := hR_sq t
      have hid : (R t * (c0 * Real.cos (θ t) - s0 * Real.sin (θ t))) ^ 2 +
          (R t * (s0 * Real.cos (θ t) + c0 * Real.sin (θ t))) ^ 2 =
          R t ^ 2 * (c0 ^ 2 + s0 ^ 2) * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by ring
      rw [hid, hRs, hcs0, hsc]; ring)
    hW_ode hW_sq
    (fun t => by
      rw [hX_d t, hY_d t]; simp only [X, Y]
      have hsc := Real.sin_sq_add_cos_sq (θ t)
      have hRs := hR_sq t
      have h1Wne := ne_of_gt (h1W_pos t)
      have hid : R t * (c0 * Real.cos (θ t) - s0 * Real.sin (θ t)) *
          (-(W t * deriv W t) / R t * (s0 * Real.cos (θ t) + c0 * Real.sin (θ t)) +
            R t * (-s0 * Real.sin (θ t) + c0 * Real.cos (θ t)) * θ' t) -
          R t * (s0 * Real.cos (θ t) + c0 * Real.sin (θ t)) *
          (-(W t * deriv W t) / R t * (c0 * Real.cos (θ t) - s0 * Real.sin (θ t)) +
            R t * (-c0 * Real.sin (θ t) - s0 * Real.cos (θ t)) * θ' t) =
          R t ^ 2 * (c0 ^ 2 + s0 ^ 2) * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) * θ' t := by
        ring
      rw [hid, hRs, hcs0, hsc, mul_one, mul_one]
      simp only [θ']
      exact mul_div_cancel₀ _ h1Wne)
    (fun t hWt => by
      exfalso; have h1 := h1W_pos t
      have : W t ^ 2 = 1 := by rw [← sq_abs, hWt]; norm_num
      linarith)
  have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
  refine ⟨_, hgeo, ?_, ?_⟩
  · simp only [hτ0, X, Y, hW0, hθ0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero,
      add_zero, c0, s0, mul_div_cancel₀ _ hR0_ne]
    congr 1; apply mkR3_ext <;> simp [mkR3]
  · have hfn : (fun s => P.Ψ (mkR3 (X (τ s)) (Y (τ s)) (W (τ s)))) =
        fun s => mkR3 (X (τ s)) (Y (τ s)) (P.Z (W (τ s))) := rfl
    rw [hfn]
    have hd0 : HasDerivAt (fun s => mkR3 (X (τ s)) (Y (τ s)) (P.Z (W (τ s))))
        (mkR3 (deriv X 0 * (1 + P.h (p 2))⁻¹) (deriv Y 0 * (1 + P.h (p 2))⁻¹)
          (P.Z' (p 2) * (deriv W 0 * (1 + P.h (p 2))⁻¹))) 0 := by
      apply hasDerivAt_mkR3
      · have h := (hX_c2.differentiable (by norm_num) (τ 0)).hasDerivAt.comp 0 (hτ_d 0)
        rw [hτ0, hW0] at h; exact h
      · have h := (hY_c2.differentiable (by norm_num) (τ 0)).hasDerivAt.comp 0 (hτ_d 0)
        rw [hτ0, hW0] at h; exact h
      · have h1 := (hW_c2.differentiable (by norm_num) (τ 0)).hasDerivAt.comp 0 (hτ_d 0)
        have h2 := (P.hasDerivAt_Z (W (τ 0))).comp 0 h1
        rw [hτ0, hW0] at h2; exact h2
    rw [hd0.deriv, hX_d 0, hY_d 0, hW_d1 0]
    simp only [hW0, hθ0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add,
      add_zero, c0, s0, θ']
    have hpos := ne_of_gt (P.one_add_h_pos (p 2))
    have h1W0 : (1 - p 2 ^ 2 : ℝ) ≠ 0 := by rw [← hW0]; exact ne_of_gt (h1W_pos 0)
    have hR0sq : R 0 ^ 2 = 1 - p 2 ^ 2 := by rw [hR_sq 0, hW0]
    have hxy : p 0 ^ 2 + p 1 ^ 2 = 1 - p 2 ^ 2 := by linarith
    have hdot : p 0 * u 0 + p 1 * u 1 = -(p 2 * u 2) := by linarith
    apply mkR3_ext
    · simp only [mkR3_zero]
      have hid : -(p 2 * u 2) * p 0 - p 1 * L = (p 0 ^ 2 + p 1 ^ 2) * u 0 := by
        have h1 : (p 0 * u 0 + p 1 * u 1) * p 0 - p 1 * (p 0 * u 1 - p 1 * u 0) =
            (p 0 ^ 2 + p 1 ^ 2) * u 0 := by ring
        rw [hdot] at h1; exact h1
      field_simp [hpos, hR0_ne, h1W0]
      rw [hR0sq]
      have hstep : -(p 2 * u 2 * p 0 * (1 - p 2 ^ 2)) + (1 - p 2 ^ 2) * (R 0 * 0 - p 1) * L =
          (1 - p 2 ^ 2) * (-(p 2 * u 2) * p 0 - p 1 * L) := by ring
      rw [hstep, hid, hxy]; ring
    · simp only [mkR3_one]
      have hid : -(p 2 * u 2) * p 1 + p 0 * L = (p 0 ^ 2 + p 1 ^ 2) * u 1 := by
        have h1 : (p 0 * u 0 + p 1 * u 1) * p 1 + p 0 * (p 0 * u 1 - p 1 * u 0) =
            (p 0 ^ 2 + p 1 ^ 2) * u 1 := by ring
        rw [hdot] at h1; exact h1
      field_simp [hpos, hR0_ne, h1W0]
      rw [hR0sq]
      have hstep : -(p 2 * u 2 * p 1 * (1 - p 2 ^ 2)) + (1 - p 2 ^ 2) * p 0 * L =
          (1 - p 2 ^ 2) * (-(p 2 * u 2) * p 1 + p 0 * L) := by ring
      rw [hstep, hid, hxy]; ring
    · simp only [mkR3_two]
      field_simp [hpos]

lemma zoll_existence (p : R3) (hp : p ∈ unitSphere)
    (v : R3) (hv : v ∈ tangentSpaceAt P.Ψ p) (hv1 : ‖v‖ = 1) :
    ∃ γ, IsUnitSpeedGeodesic P.Ψ γ ∧ γ 0 = P.Ψ p ∧ deriv γ 0 = v := by
  obtain ⟨u, hu_perp, rfl⟩ := hv
  have hp2 := (mem_unitSphere_iff p).mp hp
  have hp_abs : |p 2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  rw [inner_R3] at hu_perp
  rw [P.fderiv_Ψ_apply] at hv1 ⊢
  have hv_sq : u 0 ^ 2 + u 1 ^ 2 + P.Z' (p 2) ^ 2 * u 2 ^ 2 = 1 := by
    have h1 : ‖mkR3 (u 0) (u 1) (P.Z' (p 2) * u 2)‖ ^ 2 = 1 := by rw [hv1]; norm_num
    rw [norm_sq_R3] at h1; simpa [mkR3, mul_pow] using h1
  have hw0_sq : p 2 ^ 2 + ((1 + P.h (p 2)) * u 2) ^ 2 = 1 - (p 0 * u 1 - p 1 * u 0) ^ 2 := by
    have hlag : (p 0 ^ 2 + p 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) =
        (p 0 * u 0 + p 1 * u 1) ^ 2 + (p 0 * u 1 - p 1 * u 0) ^ 2 := by ring
    have hxy : p 0 ^ 2 + p 1 ^ 2 = 1 - p 2 ^ 2 := by linarith
    have huv : u 0 ^ 2 + u 1 ^ 2 = 1 - P.Z' (p 2) ^ 2 * u 2 ^ 2 := by linarith
    have hdot : p 0 * u 0 + p 1 * u 1 = -(p 2 * u 2) := by linarith
    rw [hxy, huv, hdot] at hlag
    have hmet := P.metric_id_Z' hp_abs
    have hstep : p 2 ^ 2 + (p 2 ^ 2 + (1 - p 2 ^ 2) * P.Z' (p 2) ^ 2) * u 2 ^ 2 =
        1 - (p 0 * u 1 - p 1 * u 0) ^ 2 := by
      linarith [show (1 - p 2 ^ 2) * (1 - P.Z' (p 2) ^ 2 * u 2 ^ 2) =
        1 - p 2 ^ 2 - (1 - p 2 ^ 2) * P.Z' (p 2) ^ 2 * u 2 ^ 2 by ring,
        show (-(p 2 * u 2)) ^ 2 = p 2 ^ 2 * u 2 ^ 2 by ring]
    rw [hmet] at hstep
    linarith [show ((1 + P.h (p 2)) * u 2) ^ 2 = (1 + P.h (p 2)) ^ 2 * u 2 ^ 2 by ring]
  by_cases hL0 : p 0 * u 1 - p 1 * u 0 = 0
  · rw [hL0] at hw0_sq; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hw0_sq
    exact P.zoll_existence_meridian p u hp2 hu_perp hv_sq hL0 hw0_sq
  · exact P.zoll_existence_nonmeridian p u hp2 hu_perp hL0 hw0_sq

lemma isZollSurface_Ψ : IsZollSurface P.Ψ :=
  ⟨P.zoll_existence, P.zoll_universal⟩

end Params

-- =========================================================================
-- Main Theorem Proof
-- =========================================================================

theorem main_proof :
    ∀ ε : ℝ, 0 < ε →
      ∃ Ψ : R3 → R3,
        IsSmoothRevEmbedding Ψ ∧
        surfaceArea Ψ = 4 * Real.pi ∧
        IsZollSurface Ψ ∧
        dist (Ψ northPole) (Ψ southPole) < ε ∧
        Metric.hausdorffDist (Ψ '' unitSphere) flatUnitDisk < ε := by
  intro ε hε
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (5 / ε)
  let P : Params := ⟨max 4 m, le_max_left 4 m⟩
  refine ⟨P.Ψ, P.isSmoothRevEmbedding_Ψ, P.surfaceArea_Ψ, P.isZollSurface_Ψ, ?_, ?_⟩
  · have h1 := P.dist_poles_le
    have hδ : 34 * P.δ < ε := by
      change 34 * (1 / (8 * (P.m : ℝ))) < ε
      have hm_ge : (m : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast le_max_right 4 m
      have hpos : (0 : ℝ) < 8 * (P.m : ℝ) := by positivity [P.m_pos]
      rw [mul_one_div, div_lt_iff₀ hpos]
      have h5 : 5 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
      nlinarith
    linarith
  · have h1 := P.hausdorffDist_le
    have hδ : 17 * P.δ < ε := by
      change 17 * (1 / (8 * (P.m : ℝ))) < ε
      have hm_ge : (m : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast le_max_right 4 m
      have hpos : (0 : ℝ) < 8 * (P.m : ℝ) := by positivity [P.m_pos]
      rw [mul_one_div, div_lt_iff₀ hpos]
      have h5 : 5 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
      nlinarith
    linarith

end ZollPancake

theorem OMA.solution : type_of% @OMA.S_mo_188603.main :=
  ZollPancake.main_proof
