import OMAStatements.S_arxiv_2003_12732
import Mathlib

namespace OMA.S_arxiv_2003_12732.Aux

open scoped ENNReal

abbrev HH : Type := lp (fun _ : ℤ => ℂ) 2

theorem two_pos' : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

theorem mem_ws (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ = 1) (s : ℤ) (f : HH) :
    Memℓp (fun n => c n * f (n - s)) 2 := by
  rw [memℓp_gen_iff two_pos']
  have h := (lp.memℓp f).summable two_pos'
  simp only [norm_mul, hc, one_mul]
  exact h.comp_injective (sub_left_injective (b := s))

theorem norm_ws (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ = 1) (s : ℤ) (f : HH) :
    ‖(⟨fun n => c n * f (n - s), mem_ws c hc s f⟩ : HH)‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos', lp.norm_eq_tsum_rpow two_pos']
  congr 1
  simp only [norm_mul, hc, one_mul]
  exact (Equiv.subRight s).tsum_eq (fun n => ‖f n‖ ^ (2 : ℝ≥0∞).toReal)

/-- weighted shift: `(ws c s f) n = c n * f (n - s)` -/
noncomputable def ws (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ = 1) (s : ℤ) : HH ≃ₗᵢ[ℂ] HH where
  toFun f := ⟨fun n => c n * f (n - s), mem_ws c hc s f⟩
  map_add' f g := by
    ext n
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' a f := by
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
  invFun g := ⟨fun n => (c (n - -s))⁻¹ * g (n - -s),
    mem_ws (fun n => (c (n - -s))⁻¹) (fun n => by simp [hc]) (-s) g⟩
  left_inv f := by
    ext n
    have h : c (n + s) ≠ 0 := fun h0 => by simpa [h0] using hc (n + s)
    simp [h]
  right_inv g := by
    ext n
    have h : c n ≠ 0 := fun h0 => by simpa [h0] using hc n
    simp [h]
  norm_map' f := norm_ws c hc s f

@[simp] theorem ws_apply (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ = 1) (s : ℤ) (f : HH) (n : ℤ) :
    ws c hc s f n = c n * f (n - s) := rfl

noncomputable def ee (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  simp [ee, add_mul, Complex.exp_add]

theorem ee_zero : ee 0 = 1 := by simp [ee]

theorem ee_ne_zero (t : ℝ) : ee t ≠ 0 := Complex.exp_ne_zero _

theorem continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

theorem ee_two_pi_mul (n : ℤ) : ee (2 * Real.pi * n) = 1 := by
  have h := Complex.exp_int_mul_two_pi_mul_I n
  rw [← h]
  simp only [ee]
  congr 1
  push_cast
  ring

theorem ee_pi : ee Real.pi = -1 := by simp [ee]

/-- the shift -/
noncomputable def uu : HH ≃ₗᵢ[ℂ] HH := ws (fun _ => 1) (fun _ => by simp) 1

/-- the coordinate representation -/
noncomputable def qq : Coordinates 1 HH where
  toFun k := ws (fun n => ee (Multiplicative.toAdd k 0 * n)) (fun n => norm_ee _) 0
  map_one' := by
    ext f n
    simp [ee_zero]
  map_mul' a b := by
    ext f n
    simp [add_mul, ee_add, mul_assoc]

theorem qq_apply (k : EuclideanSpace ℝ (Fin 1)) (f : HH) (n : ℤ) :
    qq (Multiplicative.ofAdd k) f n = ee (k 0 * n) * f n := by
  simp [qq]

theorem uu_apply (f : HH) (n : ℤ) : uu f n = f (n - 1) := by
  simp [uu]


theorem uu_single (n : ℤ) (a : ℂ) : uu (lp.single 2 n a) = lp.single 2 (n + 1) a := by
  ext j
  simp only [uu_apply, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext sub_eq_iff_eq_add

theorem qq_single (k : EuclideanSpace ℝ (Fin 1)) (n : ℤ) (a : ℂ) :
    qq (Multiplicative.ofAdd k) (lp.single 2 n a) = ee (k 0 * n) • lp.single 2 n a := by
  ext j
  simp only [qq_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_apply]
  split_ifs with h
  · rw [h]
  · simp

theorem qq_cont (x : HH) :
    Continuous fun k : EuclideanSpace ℝ (Fin 1) => qq (Multiplicative.ofAdd k) x := by
  have hs := lp.hasSum_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) x
  refine TendstoUniformly.continuous (F := fun (s : Finset ℤ) (k : EuclideanSpace ℝ (Fin 1)) =>
      qq (Multiplicative.ofAdd k) (∑ i ∈ s, lp.single 2 i (x i))) (p := Filter.atTop) ?_ ?_
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp hs) ε hε
    filter_upwards [h1] with s hs' k
    rw [LinearIsometryEquiv.dist_map, dist_comm]
    exact hs'
  · refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun s => ?_)
    simp only [map_sum, qq_single]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_ee.comp (by fun_prop)).smul continuous_const

theorem conj_uu (k : EuclideanSpace ℝ (Fin 1)) (f : HH) :
    (qq (Multiplicative.ofAdd k) * uu * qq (Multiplicative.ofAdd (-k))) f = ee (k 0) • uu f := by
  ext n
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, qq_apply, uu_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, PiLp.neg_apply]
  rw [← mul_assoc, ← ee_add]
  congr 2
  push_cast
  ring

theorem uu_uniform : IsUniform qq uu := by
  unfold IsUniform
  have h : (fun k : EuclideanSpace ℝ (Fin 1) =>
      (qq (Multiplicative.ofAdd k) * uu *
        qq (Multiplicative.ofAdd (-k))).toLinearIsometry.toContinuousLinearMap) =
      fun k => ee (k 0) • uu.toLinearIsometry.toContinuousLinearMap := by
    funext k
    ext f : 1
    exact conj_uu k f
  rw [h]
  exact (continuous_ee.comp (by fun_prop)).smul continuous_const

noncomputable def k1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 * Real.pi)

theorem qq_k1 : qq (Multiplicative.ofAdd k1) = 1 := by
  ext f n
  simp [qq_apply, k1, ee_two_pi_mul]

theorem qq_neg_k1 : qq (Multiplicative.ofAdd (-k1)) = 1 := by
  rw [ofAdd_neg, map_inv, qq_k1, inv_one]


theorem apply_eq_tsum (A : HH →L[ℂ] HH) (f : HH) (j : ℤ) :
    A f j = ∑' m, f m * A (lp.single 2 m 1) j := by
  have h := lp.hasSum_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) f
  have h2 := ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp A).hasSum h
  refine Eq.trans h2.tsum_eq.symm ?_
  refine tsum_congr fun m => ?_
  have h3 := lp.single_smul (E := fun _ : ℤ => ℂ) 2 m (f m) (1 : ℂ)
  rw [smul_eq_mul, mul_one] at h3
  show A (lp.single 2 m (f m)) j = f m * A (lp.single 2 m 1) j
  rw [h3, map_smul]
  rfl

theorem shift_inv (A : HH →L[ℂ] HH) (hA : ∀ f, A (uu f) = uu (A f)) (m j : ℤ) :
    A (lp.single 2 m 1) j = A (lp.single 2 0 1) (j - m) := by
  have hper : Function.Periodic (fun i : ℤ => A (lp.single 2 i 1) (j - m + i)) 1 := by
    intro i
    show A (lp.single 2 (i + 1) 1) (j - m + (i + 1)) = A (lp.single 2 i 1) (j - m + i)
    have e : j - m + (i + 1) - 1 = j - m + i := by ring
    rw [← uu_single, hA, uu_apply, e]
  have h := hper.int_mul_eq m
  simp only [Int.cast_id, mul_one, add_zero, sub_add_cancel] at h
  exact h

theorem comm_of_comm_shift (A B : HH →L[ℂ] HH) (hA : ∀ f, A (uu f) = uu (A f))
    (hB : ∀ f, B (uu f) = uu (B f)) : A * B = B * A := by
  refine lp.ext_continuousLinearMap (by norm_num) fun n => ?_
  refine ContinuousLinearMap.ext_ring ?_
  show A (B (lp.single 2 n 1)) = B (A (lp.single 2 n 1))
  ext j
  obtain ⟨α, hα⟩ : ∃ α : ℤ → ℂ, ∀ m j, A (lp.single 2 m 1) j = α (j - m) :=
    ⟨_, shift_inv A hA⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℤ → ℂ, ∀ m j, B (lp.single 2 m 1) j = β (j - m) :=
    ⟨_, shift_inv B hB⟩
  rw [apply_eq_tsum A, apply_eq_tsum B]
  simp only [hα, hβ]
  refine ((Equiv.subLeft (j + n)).tsum_eq (fun m => β (m - n) * α (j - m))).symm.trans ?_
  refine tsum_congr fun m => ?_
  show β (j + n - m - n) * α (j - (j + n - m)) = α (m - n) * β (j - m)
  have e1 : j + n - m - n = j - m := by ring
  have e2 : j - (j + n - m) = m - n := by ring
  rw [e1, e2, mul_comm]

theorem key {A B B' : HH →L[ℂ] HH} (hAB : A * B = B * A) (hsq : A * A = B * B)
    (hB : B * B' = 1) (hB' : ‖B'‖ ≤ 1) (hlt : ‖A - B‖ < 2) : A = B := by
  have h1 : (A - B) * (A - B) = -((2 : ℂ) • ((A - B) * B)) := by
    have h0 : (A - B) * (A - B) + (2 : ℂ) • ((A - B) * B) =
        (A * A - B * B) + (A * B - B * A) := by
      rw [two_smul]
      noncomm_ring
    rw [hsq, hAB, sub_self, sub_self, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2 : (2 : ℂ) • (A - B) = -((A - B) * (A - B) * B') := by
    rw [h1, neg_mul, neg_neg, smul_mul_assoc, mul_assoc, hB, mul_one]
  have h3 : 2 * ‖A - B‖ ≤ ‖A - B‖ * ‖A - B‖ := by
    calc 2 * ‖A - B‖ = ‖(2 : ℂ) • (A - B)‖ := by rw [norm_smul]; simp
      _ = ‖(A - B) * (A - B) * B'‖ := by rw [h2, norm_neg]
      _ ≤ ‖(A - B) * (A - B)‖ * ‖B'‖ := norm_mul_le _ _
      _ ≤ (‖A - B‖ * ‖A - B‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) hB' (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h4 : ‖A - B‖ = 0 := by nlinarith [norm_nonneg (A - B)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

/-- a unitary as a bounded operator -/
noncomputable def cl (e : HH ≃ₗᵢ[ℂ] HH) : HH →L[ℂ] HH := e.toLinearIsometry.toContinuousLinearMap

theorem cl_apply (e : HH ≃ₗᵢ[ℂ] HH) (f : HH) : cl e f = e f := rfl

theorem cl_mul (a b : HH ≃ₗᵢ[ℂ] HH) : cl (a * b) = cl a * cl b := rfl

theorem cl_one : cl 1 = 1 := rfl

theorem norm_cl_le (e : HH ≃ₗᵢ[ℂ] HH) : ‖cl e‖ ≤ 1 :=
  e.toLinearIsometry.norm_toContinuousLinearMap_le

theorem comm_of_sq_eq {A U : HH →L[ℂ] HH} {c : ℂ} (hc : c ≠ 0) (h : A * A = c • U) :
    A * U = U * A := by
  have hU : U = c⁻¹ • (A * A) := by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hU, mul_smul_comm, smul_mul_assoc, mul_assoc]

theorem no_sqrt (w : HH ≃ₗᵢ[ℂ] HH) (hww : w * w = uu)
    (hc : Continuous fun k : EuclideanSpace ℝ (Fin 1) =>
      cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k)))) : False := by
  have hq : ∀ k : EuclideanSpace ℝ (Fin 1),
      qq (Multiplicative.ofAdd (-k)) * qq (Multiplicative.ofAdd k) = 1 := by
    intro k
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
  have hA2 : ∀ k : EuclideanSpace ℝ (Fin 1),
      cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) *
        cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) =
      ee (k 0) • cl uu := by
    intro k
    have h1 : qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k)) *
        (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) =
        qq (Multiplicative.ofAdd k) * w *
          (qq (Multiplicative.ofAdd (-k)) * qq (Multiplicative.ofAdd k)) * w *
          qq (Multiplicative.ofAdd (-k)) := by group
    have h2 : qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k)) *
        (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) =
        qq (Multiplicative.ofAdd k) * uu * qq (Multiplicative.ofAdd (-k)) := by
      rw [h1, hq, mul_one, ← hww]
      group
    rw [← cl_mul, h2]
    ext f : 1
    exact conj_uu k f
  have hW2 : cl w * cl w = cl uu := by rw [← cl_mul, hww]
  have hWU : ∀ f, cl w (uu f) = uu (cl w f) := by
    intro f
    have h1 : w * uu = uu * w := by rw [← hww, mul_assoc]
    exact DFunLike.congr_fun h1 f
  have hAU : ∀ (k : EuclideanSpace ℝ (Fin 1)) (f : HH),
      cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) (uu f) =
      uu (cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) f) := by
    intro k f
    exact DFunLike.congr_fun (comm_of_sq_eq (ee_ne_zero _) (hA2 k)) f
  have hcomm : ∀ k : EuclideanSpace ℝ (Fin 1),
      cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) * cl w =
      cl w * cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) :=
    fun k => comm_of_comm_shift _ _ (hAU k) hWU
  have hc2 : Continuous fun k : EuclideanSpace ℝ (Fin 1) => ee (k 0 / 2) • cl w :=
    (continuous_ee.comp (by fun_prop)).smul continuous_const
  have hclopen : IsClopen {k : EuclideanSpace ℝ (Fin 1) |
      cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) =
        ee (k 0 / 2) • cl w} := by
    refine ⟨isClosed_eq hc hc2, ?_⟩
    rw [isOpen_iff_mem_nhds]
    intro k₀ hk₀
    have hk₀' : cl (qq (Multiplicative.ofAdd k₀) * w * qq (Multiplicative.ofAdd (-k₀))) =
        ee (k₀ 0 / 2) • cl w := hk₀
    have hcont : Continuous fun k : EuclideanSpace ℝ (Fin 1) =>
        ‖cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) -
          ee (k 0 / 2) • cl w‖ := (hc.sub hc2).norm
    have h0 : ‖cl (qq (Multiplicative.ofAdd k₀) * w * qq (Multiplicative.ofAdd (-k₀))) -
          ee (k₀ 0 / 2) • cl w‖ < (2 : ℝ) := by
      rw [hk₀', sub_self, norm_zero]
      norm_num
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h0] with k hk
    refine key (B' := (ee (k 0 / 2))⁻¹ • cl w⁻¹) ?_ ?_ ?_ ?_ hk
    · rw [mul_smul_comm, smul_mul_assoc, hcomm]
    · rw [hA2, smul_mul_smul_comm, ← ee_add, add_halves, hW2]
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ (ee_ne_zero _), one_smul, ← cl_mul,
        mul_inv_cancel, cl_one]
    · rw [norm_smul, norm_inv, norm_ee, inv_one, one_mul]
      exact norm_cl_le _
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ {k : EuclideanSpace ℝ (Fin 1) |
      cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) =
        ee (k 0 / 2) • cl w} := by
    show cl (qq (Multiplicative.ofAdd 0) * w * qq (Multiplicative.ofAdd (-0))) =
        ee ((0 : EuclideanSpace ℝ (Fin 1)) 0 / 2) • cl w
    simp [ee_zero]
  have huniv := hclopen.eq_univ ⟨0, h0⟩
  have h1 : k1 ∈ {k : EuclideanSpace ℝ (Fin 1) |
      cl (qq (Multiplicative.ofAdd k) * w * qq (Multiplicative.ofAdd (-k))) =
        ee (k 0 / 2) • cl w} := by
    rw [huniv]
    exact Set.mem_univ _
  have h2 : cl (qq (Multiplicative.ofAdd k1) * w * qq (Multiplicative.ofAdd (-k1))) =
        ee (k1 0 / 2) • cl w := h1
  rw [qq_k1, qq_neg_k1, one_mul, mul_one] at h2
  have h3 : k1 0 / 2 = Real.pi := by
    simp [k1]
  rw [h3, ee_pi] at h2
  have h4 := DFunLike.congr_fun h2 (lp.single 2 0 1)
  have h5 : w (lp.single 2 0 1) = -w (lp.single 2 0 1) := by
    simpa [cl_apply] using h4
  have h6' : (2 : ℂ) • w (lp.single 2 0 1) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h5]
    exact add_neg_cancel _
  have h6 : w (lp.single 2 0 1) = 0 := (smul_eq_zero.mp h6').resolve_left two_ne_zero
  have h7 : ‖w (lp.single 2 0 (1 : ℂ))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num)]
    simp
  rw [h6, norm_zero] at h7
  exact zero_ne_one h7

end OMA.S_arxiv_2003_12732.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_12732.main) := by
  intro h
  obtain ⟨v, hv1, -, hv3⟩ := h 1 OMA.S_arxiv_2003_12732.Aux.HH OMA.S_arxiv_2003_12732.Aux.qq
    OMA.S_arxiv_2003_12732.Aux.qq_cont OMA.S_arxiv_2003_12732.Aux.uu
    OMA.S_arxiv_2003_12732.Aux.uu_uniform
  refine OMA.S_arxiv_2003_12732.Aux.no_sqrt (v (Multiplicative.ofAdd (1 / 2))) ?_ (hv3 (1 / 2))
  rw [← map_mul, ← ofAdd_add, ← hv1]
  norm_num
