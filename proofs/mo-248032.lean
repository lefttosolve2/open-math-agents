import OMAStatements.S_mo_248032
import Mathlib

noncomputable def OMA.S_mo_248032.PP (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range (n + 1), z ^ k

noncomputable def OMA.S_mo_248032.GG (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((n : ℂ) + 1 - k) * z ^ k

theorem OMA.S_mo_248032.PP_succ (n : ℕ) (z : ℂ) :
    OMA.S_mo_248032.PP (n + 1) z = 1 + z * OMA.S_mo_248032.PP n z := by
  unfold OMA.S_mo_248032.PP
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _; ring

theorem OMA.S_mo_248032.PP_succ' (n : ℕ) (z : ℂ) :
    OMA.S_mo_248032.PP (n + 1) z = OMA.S_mo_248032.PP n z + z ^ (n + 1) := by
  unfold OMA.S_mo_248032.PP
  rw [Finset.sum_range_succ]

theorem OMA.S_mo_248032.GG_succ (n : ℕ) (z : ℂ) :
    OMA.S_mo_248032.GG (n + 1) z = OMA.S_mo_248032.GG n z + OMA.S_mo_248032.PP (n + 1) z := by
  unfold OMA.S_mo_248032.GG OMA.S_mo_248032.PP
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => z ^ k), ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _; push_cast; ring
  · push_cast; ring

theorem OMA.S_mo_248032.normSq_one {z : ℂ} (hz : ‖z‖ = 1) : Complex.normSq z = 1 := by
  rw [Complex.normSq_eq_norm_sq, hz]; norm_num

theorem OMA.S_mo_248032.conjP {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    OMA.S_mo_248032.PP n z * (starRingEnd ℂ z) ^ n = starRingEnd ℂ (OMA.S_mo_248032.PP n z) := by
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, OMA.S_mo_248032.normSq_one hz]; simp
  induction n with
  | zero => simp [OMA.S_mo_248032.PP]
  | succ n ih =>
    rw [show OMA.S_mo_248032.PP (n + 1) z * starRingEnd ℂ z ^ (n + 1) =
        OMA.S_mo_248032.PP n z * starRingEnd ℂ z ^ n * starRingEnd ℂ z +
          (z * starRingEnd ℂ z) ^ (n + 1) by rw [OMA.S_mo_248032.PP_succ']; ring,
      ih, hzz, one_pow, OMA.S_mo_248032.PP_succ, map_add, map_one, map_mul]
    ring

theorem OMA.S_mo_248032.circle {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (OMA.S_mo_248032.GG n z).re * 2 = (n + 1) + Complex.normSq (OMA.S_mo_248032.PP n z) := by
  induction n with
  | zero => simp [OMA.S_mo_248032.GG, OMA.S_mo_248032.PP]; norm_num
  | succ n ih =>
    rw [OMA.S_mo_248032.GG_succ, Complex.add_re, add_mul, ih]
    have h1 : Complex.normSq (OMA.S_mo_248032.PP (n + 1) z) =
        Complex.normSq (OMA.S_mo_248032.PP n z) + 1 +
          2 * (OMA.S_mo_248032.PP n z * starRingEnd ℂ (z ^ (n + 1))).re := by
      rw [OMA.S_mo_248032.PP_succ', Complex.normSq_add, map_pow, OMA.S_mo_248032.normSq_one hz,
        one_pow]
    have h2 : (OMA.S_mo_248032.PP n z * starRingEnd ℂ (z ^ (n + 1))).re =
        (OMA.S_mo_248032.PP (n + 1) z).re - 1 := by
      rw [map_pow, pow_succ, ← mul_assoc, OMA.S_mo_248032.conjP hz, ← map_mul,
        Complex.conj_re, OMA.S_mo_248032.PP_succ, Complex.add_re, mul_comm]
      simp
    rw [h1, h2]
    push_cast
    ring

theorem OMA.S_mo_248032.disk (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((N : ℝ) + 1) / 2 ≤ (OMA.S_mo_248032.GG N z).re := by
  let g : ℂ → ℂ := fun w => OMA.S_mo_248032.GG N w - (((N : ℂ) + 1) / 2)
  let F : ℂ → ℂ := fun w => Complex.exp (-(g w))
  have hF : ∀ w, ‖F w‖ = Real.exp (-(g w).re) := by
    intro w; simp only [F, Complex.norm_exp, Complex.neg_re]
  have hgre : ∀ w, (g w).re = (OMA.S_mo_248032.GG N w).re - ((N : ℝ) + 1) / 2 := by
    intro w
    simp only [g, Complex.sub_re, Complex.div_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.natCast_im, Complex.add_im, Complex.one_im]
    norm_num
    try ring
  have hdiff : Differentiable ℂ F := by
    simp only [F, g, OMA.S_mo_248032.GG]
    fun_prop
  have hbd : ‖F z‖ ≤ 1 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
      Metric.isBounded_ball hdiff.diffContOnCl
    · intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      rw [hF, Real.exp_le_one_iff, hgre]
      have := OMA.S_mo_248032.circle hw N
      have h0 := Complex.normSq_nonneg (OMA.S_mo_248032.PP N w)
      linarith
    · rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
      exact hz
  rw [hF, Real.exp_le_one_iff, hgre] at hbd
  linarith

theorem OMA.S_mo_248032.wsum (n : ℕ) :
    ∑ k ∈ Finset.range n, ((n : ℝ) - k) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : ∑ k ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - k) = ∑ k ∈ Finset.range n, (((n : ℝ) - k) + 1) := by
      apply Finset.sum_congr rfl; intro k _; push_cast; ring
    rw [this, Finset.sum_add_distrib, ih]
    simp
    ring

theorem OMA.S_mo_248032.term (x c : ℝ) (k : ℕ) (hc : 0 < c) :
    Real.cos (x * Real.sqrt (c * (k + 1)) ^ 2) / Real.exp ((x * Real.sqrt (c * (k + 1))) ^ 2) =
      ((Complex.exp ((c : ℂ) * (-(x : ℂ) ^ 2 + x * Complex.I))) ^ (k + 1)).re := by
  have hs : Real.sqrt (c * (k + 1)) ^ 2 = c * (k + 1) := Real.sq_sqrt (by positivity)
  rw [← Complex.exp_nat_mul, Complex.exp_re, mul_pow, hs]
  have hre : ((((k + 1 : ℕ) : ℂ)) * ((c : ℂ) * (-(x : ℂ) ^ 2 + x * Complex.I))).re =
      -(x ^ 2 * (c * (k + 1))) := by
    simp [Complex.mul_re, Complex.mul_im, pow_two]
    ring
  have him : ((((k + 1 : ℕ) : ℂ)) * ((c : ℂ) * (-(x : ℂ) ^ 2 + x * Complex.I))).im =
      x * (c * (k + 1)) := by
    simp [Complex.mul_re, Complex.mul_im, pow_two]
    ring
  rw [hre, him, Real.exp_neg, div_eq_mul_inv, mul_comm]

theorem OMA.S_mo_248032.znorm (x c : ℝ) (hc : 0 < c) :
    ‖Complex.exp ((c : ℂ) * (-(x : ℂ) ^ 2 + x * Complex.I))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp [Complex.mul_re, pow_two]
  nlinarith [sq_nonneg x]

theorem OMA.S_mo_248032.perI (N : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    -(((N : ℝ) + 1) / 2) ≤ ∑ k ∈ Finset.range N, ((N : ℝ) - k) * (w ^ (k + 1)).re := by
  have h := OMA.S_mo_248032.disk N hw
  unfold OMA.S_mo_248032.GG at h
  rw [Finset.sum_range_succ', Complex.add_re, Complex.re_sum] at h
  have e : ∀ k ∈ Finset.range N, (((N : ℂ) + 1 - ((k + 1 : ℕ) : ℂ)) * w ^ (k + 1)).re =
      ((N : ℝ) - k) * (w ^ (k + 1)).re := by
    intro k _
    have : ((N : ℂ) + 1 - ((k + 1 : ℕ) : ℂ)) = ((((N : ℝ) - k : ℝ)) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl e] at h
  simp at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_248032.main := by
  intro M x L A hL hyp
  have hTpos : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  by_contra hcon
  rw [not_le] at hcon
  set T := L ^ A with hT
  set N : ℕ := 2 * M + 1 with hN
  have hNr : (N : ℝ) = 2 * M + 1 := by rw [hN]; push_cast; ring
  have hNpos : (0 : ℝ) < N := by rw [hNr]; positivity
  have hLT : L ^ 2 < T ^ 2 / N := by rw [lt_div_iff₀ hNpos, hNr]; linarith
  set c : ℝ := (L ^ 2 + T ^ 2 / N) / 2 with hc
  have hc1 : L ^ 2 < c := by rw [hc]; linarith
  have hc2 : (N : ℝ) * c < T ^ 2 := by
    have : c < T ^ 2 / N := by rw [hc]; linarith
    rw [lt_div_iff₀ hNpos] at this; linarith
  have hcpos : 0 < c := lt_of_le_of_lt (sq_nonneg L) hc1
  have hin : ∀ k ∈ Finset.range N, L < Real.sqrt (c * (k + 1)) ∧ Real.sqrt (c * (k + 1)) < T := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
    constructor
    · rw [Real.lt_sqrt hL.le]
      nlinarith
    · rw [Real.sqrt_lt' hTpos]
      nlinarith
  have hup : ∑ k ∈ Finset.range N, ((N : ℝ) - k) *
      ∑ i, Real.cos (x i * Real.sqrt (c * (k + 1)) ^ 2) /
        Real.exp ((x i * Real.sqrt (c * (k + 1))) ^ 2) ≤
      ∑ k ∈ Finset.range N, ((N : ℝ) - k) * (-(1 / 2)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : (k : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hk
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact hyp _ (hin k hk).1 (hin k hk).2
  have hlow : -(M : ℝ) * (((N : ℝ) + 1) / 2) ≤ ∑ k ∈ Finset.range N, ((N : ℝ) - k) *
      ∑ i, Real.cos (x i * Real.sqrt (c * (k + 1)) ^ 2) /
        Real.exp ((x i * Real.sqrt (c * (k + 1))) ^ 2) := by
    simp_rw [OMA.S_mo_248032.term _ c _ hcpos, Finset.mul_sum]
    rw [Finset.sum_comm]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
      (fun i _ => OMA.S_mo_248032.perI N (OMA.S_mo_248032.znorm (x i) c hcpos))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  rw [← Finset.sum_mul, OMA.S_mo_248032.wsum] at hup
  have := hlow.trans hup
  rw [hNr] at this
  nlinarith
