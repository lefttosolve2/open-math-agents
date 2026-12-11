import OMAStatements.S_mo_90440
import Mathlib

-- Problem: mo-90440
-- Upstream: https://mathoverflow.net/questions/90440
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_90440

open scoped ContDiff

private theorem abs_rpow_shift (x : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    |x| ^ (q + 1) = |x| ^ q * |x| := by
  rw [Real.rpow_add_of_nonneg (abs_nonneg x) hq zero_le_one, Real.rpow_one]

private theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ p) (p * |x| ^ (p - 2) * x) x := by
  have hq : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hc : Continuous (fun t : ℝ => |t| ^ p) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp continuous_abs
  have hd : Continuous (fun t : ℝ => p * |t| ^ (p - 2) * t) :=
    (continuous_const.mul ((Real.continuous_rpow_const hq).comp continuous_abs)).mul
      continuous_id
  have away (y : ℝ) (hy : y ≠ 0) :
      HasDerivAt (fun t : ℝ => |t| ^ p) (p * |y| ^ (p - 2) * y) y := by
    have hs : |y| ^ (p - 1) = |y| ^ (p - 2) * |y| := by
      rw [show p - 1 = (p - 2) + 1 by ring, abs_rpow_shift y hq]
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hneg : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id y).neg
      have h := hneg.rpow_const (p := p) (Or.inl (neg_pos.mpr hy).ne')
      have hcoef : -1 * p * (-y) ^ (p - 1) = p * |y| ^ (p - 2) * y := by
        calc
          _ = -1 * p * |y| ^ (p - 1) := by rw [abs_of_neg hy]
          _ = _ := by rw [hs, abs_of_neg hy]; ring
      rw [← hcoef]
      exact h.congr_of_eventuallyEq <| (gt_mem_nhds hy).mono fun t ht =>
        by simp only [abs_of_neg (show t < 0 from ht)]
    · have h := Real.hasDerivAt_rpow_const (p := p) (x := y) (Or.inl hy.ne')
      have hcoef : p * y ^ (p - 1) = p * |y| ^ (p - 2) * y := by
        calc
          _ = p * |y| ^ (p - 1) := by rw [abs_of_pos hy]
          _ = _ := by rw [hs, abs_of_pos hy]; ring
      rw [← hcoef]
      exact h.congr_of_eventuallyEq <| (lt_mem_nhds hy).mono fun t ht =>
        by simp only [abs_of_pos (show 0 < t from ht)]
  by_cases hx : x = 0
  · subst x
    exact hasDerivAt_of_hasDerivAt_of_ne
      (g := fun y : ℝ => p * |y| ^ (p - 2) * y) away hc.continuousAt hd.continuousAt
  · exact away x hx

private theorem hasDerivAt_abs_rpow_mul_id {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ q * t) ((q + 1) * |x| ^ q) x := by
  have hc : Continuous (fun t : ℝ => |t| ^ q * t) :=
    ((Real.continuous_rpow_const hq).comp continuous_abs).mul continuous_id
  have hd : Continuous (fun t : ℝ => (q + 1) * |t| ^ q) :=
    continuous_const.mul ((Real.continuous_rpow_const hq).comp continuous_abs)
  have away (y : ℝ) (hy : y ≠ 0) :
      HasDerivAt (fun t : ℝ => |t| ^ q * t) ((q + 1) * |y| ^ q) y := by
    rcases lt_or_gt_of_ne hy with hy | hy
    · have h := ((hasDerivAt_id y).neg.rpow_const (p := q + 1)
          (Or.inl (neg_pos.mpr hy).ne')).neg
      have h' : HasDerivAt (fun t : ℝ => -((-t) ^ (q + 1))) ((q + 1) * |y| ^ q) y := by
        simpa only [Pi.neg_apply, id_eq, neg_one_mul, neg_mul, neg_neg, one_mul, abs_of_neg hy,
          show q + 1 - 1 = q by ring] using! h
      exact h'.congr_of_eventuallyEq <| (gt_mem_nhds hy).mono fun t ht => by
        change |t| ^ q * t = -((-t) ^ (q + 1))
        rw [← abs_of_neg (show t < 0 from ht), abs_rpow_shift t hq,
          abs_of_neg (show t < 0 from ht), mul_neg, neg_neg]
    · have h := Real.hasDerivAt_rpow_const (p := q + 1) (x := y) (Or.inl hy.ne')
      have h' : HasDerivAt (fun t : ℝ => t ^ (q + 1)) ((q + 1) * |y| ^ q) y := by
        simpa [abs_of_pos hy, show q + 1 - 1 = q by ring] using! h
      exact h'.congr_of_eventuallyEq <| (lt_mem_nhds hy).mono fun t ht => by
        change |t| ^ q * t = t ^ (q + 1)
        rw [← abs_of_pos (show 0 < t from ht), abs_rpow_shift t hq, abs_abs]
  by_cases hx : x = 0
  · subst x
    exact hasDerivAt_of_hasDerivAt_of_ne away hc.continuousAt hd.continuousAt
  · exact away x hx

private theorem contDiff_abs_rpow {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) := by
  have hq : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have h₁ (x : ℝ) := hasDerivAt_abs_rpow hp x
  have e₁ : deriv (fun t : ℝ => |t| ^ p) = fun t => p * (|t| ^ (p - 2) * t) := by
    funext x
    rw [(h₁ x).deriv, mul_assoc]
  have h₂ (x : ℝ) := (hasDerivAt_abs_rpow_mul_id hq x).const_mul p
  have e₂ : deriv (fun t : ℝ => p * (|t| ^ (p - 2) * t)) =
      fun t => p * ((p - 2 + 1) * |t| ^ (p - 2)) := funext fun x => (h₂ x).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, e₁,
    contDiff_one_iff_deriv, e₂]
  refine ⟨fun x => (h₁ x).differentiableAt, by simp, fun x => (h₂ x).differentiableAt, ?_⟩
  exact continuous_const.mul
    (continuous_const.mul ((Real.continuous_rpow_const hq).comp continuous_abs))

private theorem rpow_pairing {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    (p * |x| ^ (p - 2) * x) * x = p * |x| ^ p := by
  have hq : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hs : |x| ^ p = |x| ^ (p - 2) * x ^ 2 := by
    calc
      _ = |x| ^ ((p - 2) + 2) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add_of_nonneg (abs_nonneg x) hq zero_le_two,
        Real.rpow_two, sq_abs]
  rw [hs]
  ring

private theorem sphere_derivative (p : ℝ) (hp : 2 ≤ p)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : (∑ i : Fin n, |x i| ^ p) = 1) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, |y i| ^ p)
      (∑ i : Fin n, (p * |x i| ^ (p - 2) * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x ∧
    (∑ i : Fin n, (p * |x i| ^ (p - 2) * x i) * x i) = p := by
  constructor
  · apply HasFDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_abs_rpow hp (x i)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  · simp_rw [rpow_pairing hp, ← Finset.mul_sum, hx, mul_one]

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def expMap {n : ℕ} (b w : E n) (t : ℝ) : E n :=
  if ‖w‖ = 0 then b
  else Real.cos (‖w‖ * t) • b + (Real.sin (‖w‖ * t) / ‖w‖) • w

private theorem geodesic {n : ℕ} (b v : E n) (hb : ‖b‖ = 1) (ho : inner ℝ b v = 0) :
    (∀ t : ℝ, ‖expMap b v t‖ = 1) ∧ expMap b v 0 = b ∧
    HasDerivAt (expMap b v) v 0 ∧
    (∀ t : ℝ, HasDerivAt (fun s => deriv (expMap b v) s) (-(‖v‖ ^ 2) • expMap b v t) t) := by
  by_cases hv : v = 0
  · subst v
    rw [show expMap b 0 = fun _ : ℝ => b by funext t; simp [expMap]]
    simp only [hb, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_smul,
      deriv_const, true_and]
    exact ⟨fun _ => trivial, hasDerivAt_const (0 : ℝ) b,
      fun t => hasDerivAt_const t (0 : E n)⟩
  let r : ℝ := ‖v‖
  have hr : r ≠ 0 := fun h => hv (norm_eq_zero.mp h)
  have he : expMap b v = fun t => Real.cos (r * t) • b + (Real.sin (r * t) / r) • v := by
    funext t
    exact if_neg hr
  have osc (t : ℝ) : HasDerivAt (fun s : ℝ => r * s) r t := by
    simpa using (hasDerivAt_id t).const_mul r
  have h₁ (t : ℝ) : HasDerivAt (expMap b v)
      ((-Real.sin (r * t) * r) • b + Real.cos (r * t) • v) t := by
    rw [he]
    have h := ((osc t).cos.smul_const b).add (((osc t).sin.div_const r).smul_const v)
    rw [mul_div_cancel_right₀ _ hr] at h
    exact h
  have h₂ (t : ℝ) : HasDerivAt
      (fun s => (-Real.sin (r * s) * r) • b + Real.cos (r * s) • v)
      (-(r ^ 2) • expMap b v t) t := by
    have h := ((((osc t).sin.neg).mul_const r).smul_const b).add ((osc t).cos.smul_const v)
    rw [he, smul_add, smul_smul, smul_smul]
    have hb' : -(r ^ 2) * Real.cos (r * t) = -(Real.cos (r * t) * r) * r := by ring
    have hv' : -(r ^ 2) * (Real.sin (r * t) / r) = -Real.sin (r * t) * r := by
      field_simp
    rw [hb', hv']
    exact h
  refine ⟨?_, by simp [he], ?_, ?_⟩
  · intro t
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [he, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul,
      norm_smul, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_pow, sq_abs, sq_abs]
    change Real.cos (r * t) ^ 2 + 2 * (Real.cos (r * t) * (Real.sin (r * t) / r * 0)) +
      (Real.sin (r * t) / r) ^ 2 * r ^ 2 = 1 ^ 2
    have hs : (Real.sin (r * t) / r) ^ 2 * r ^ 2 = Real.sin (r * t) ^ 2 := by
      rw [← mul_pow, div_mul_cancel₀ _ hr]
    simp [hs, add_comm]
  · simpa using h₁ 0
  · have hd : (fun s => deriv (expMap b v) s) =
        fun s => (-Real.sin (r * s) * r) • b + Real.cos (r * s) • v :=
      funext fun s => (h₁ s).deriv
    rw [hd]
    exact h₂

private theorem extrapolation {n : ℕ} (a b : E n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : -1 < inner ℝ a b) :
    ∃ v : E n, inner ℝ b v = 0 ∧ expMap b (-v) 1 = a ∧
      expMap b v 1 = (2 * inner ℝ a b) • b - a ∧
      ‖expMap b v 1‖ = 1 ∧ inner ℝ (expMap b v 1) b = inner ℝ a b := by
  let d : ℝ := inner ℝ a b
  have hdle : d ≤ 1 := by simpa [d, ha, hb] using real_inner_le_norm a b
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hab : inner ℝ b a = d := real_inner_comm a b
  have hn (k : ℝ) : ‖k • b - a‖ ^ 2 = k ^ 2 - 2 * (k * d) + 1 := by
    rw [norm_sub_sq_real, norm_smul, hb, ha, real_inner_smul_left, hab,
      Real.norm_eq_abs, mul_one, sq_abs, one_pow]
  rcases eq_or_lt_of_le hdle with hd | hd
  · have hzero : ‖d • b - a‖ = 0 := by
      apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
      rw [hn, hd]
      norm_num
    have hab' : b = a := by
      simpa [hd, sub_eq_zero] using norm_eq_zero.mp hzero
    have he : expMap b 0 1 = b := by simp [expMap]
    refine ⟨0, by simp, by simpa only [neg_zero, he] using hab', ?_, ?_, ?_⟩
    · change expMap b 0 1 = (2 * d) • b - a
      rw [he, hd, ← hab']
      module
    · rw [he, hb]
    · change inner ℝ (expMap b 0 1) b = d
      rw [he, hbb, hd]
  · let θ := Real.arccos d
    have hθ : 0 < θ := Real.arccos_pos.mpr hd
    have hc : Real.cos θ = d := Real.cos_arccos (le_of_lt h) hdle
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (Real.arccos_lt_pi.mpr h)
    have ht : ‖d • b - a‖ = Real.sin θ := by
      apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
      rw [hn]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    let v : E n := (θ / Real.sin θ) • (d • b - a)
    have hv : ‖v‖ = θ := by
      rw [show ‖v‖ = ‖(θ / Real.sin θ) • (d • b - a)‖ from rfl, norm_smul,
        ht, Real.norm_eq_abs, abs_of_pos (div_pos hθ hs), div_mul_cancel₀ _ hs.ne']
    have hvorth : inner ℝ b v = 0 := by
      change inner ℝ b ((θ / Real.sin θ) • (d • b - a)) = 0
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hbb, hab,
        mul_one, sub_self, mul_zero]
    have hw : (Real.sin θ / θ) • v = d • b - a := by
      rw [show v = (θ / Real.sin θ) • (d • b - a) from rfl, smul_smul]
      have hcancel : Real.sin θ / θ * (θ / Real.sin θ) = 1 := by
        field_simp
      rw [hcancel, one_smul]
    have heplus : expMap b v 1 = (2 * d) • b - a := by
      simp only [expMap, hv, hθ.ne', if_false, mul_one, hc, hw]
      module
    have heminus : expMap b (-v) 1 = a := by
      simp only [expMap, norm_neg, hv, hθ.ne', if_false, mul_one, hc, smul_neg, hw]
      module
    refine ⟨v, hvorth, heminus, heplus, (geodesic b v hb hvorth).1 1, ?_⟩
    rw [heplus, inner_sub_left, real_inner_smul_left, hbb]
    change 2 * d * 1 - d = d
    ring

end OMA.Aux_mo_90440

theorem OMA.solution : type_of% @OMA.S_mo_90440.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact ⟨OMA.Aux_mo_90440.contDiff_abs_rpow hp, OMA.Aux_mo_90440.sphere_derivative p hp⟩
  · intro n b v hb ho
    exact OMA.Aux_mo_90440.geodesic b v hb ho
  · intro n a b ha hb h
    obtain ⟨v, h₁, h₂, h₃, h₄, h₅⟩ := OMA.Aux_mo_90440.extrapolation a b ha hb h
    refine ⟨v, h₁, ?_, ?_, ?_, ?_⟩
    · simpa [OMA.Aux_mo_90440.expMap] using h₂
    · simpa [OMA.Aux_mo_90440.expMap] using h₃
    · simpa [OMA.Aux_mo_90440.expMap] using h₄
    · simpa [OMA.Aux_mo_90440.expMap] using h₅
