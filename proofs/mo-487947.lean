import OMAStatements.S_mo_487947
import Mathlib

namespace Mo487947

open Filter Topology

/-- The base frequencies. -/
def M (k : ℕ) : ℕ := 2 ^ ((2 * k + 1) ^ 2)

/-- Frequencies: adjacent pairs `M k`, `M k + 1`. -/
def lam (n : ℕ) : ℕ := M (n / 2) + n % 2

/-- Coefficients `1, -1, 1, -1, ...`. -/
def a (n : ℕ) : ℂ := (-1) ^ n

lemma lam_even (k : ℕ) : lam (2 * k) = M k := by
  have h1 : 2 * k / 2 = k := by omega
  have h2 : 2 * k % 2 = 0 := by omega
  simp [lam, h1, h2]

lemma lam_odd (k : ℕ) : lam (2 * k + 1) = M k + 1 := by
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  simp [lam, h1, h2]

lemma two_pow_le_M (k : ℕ) : 2 ^ k ≤ M k := by
  unfold M
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith

lemma M_pos (k : ℕ) : 0 < M k := by unfold M; positivity

lemma M_step (k : ℕ) : M k + 1 < M (k + 1) := by
  have h1 : 2 ≤ M k := by
    unfold M
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((2 * k + 1) ^ 2) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by omega))
  have h2 : 2 * M k ≤ M (k + 1) := by
    have e : (2 * (k + 1) + 1) ^ 2 = (2 * k + 1) ^ 2 + (8 * k + 8) := by ring
    unfold M
    calc 2 * 2 ^ ((2 * k + 1) ^ 2) = 2 ^ ((2 * k + 1) ^ 2 + 1) := by ring
      _ ≤ 2 ^ ((2 * (k + 1) + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma lam_pos (n : ℕ) : 0 < lam n := by
  unfold lam; have := M_pos (n / 2); omega

lemma lam_strictMono : StrictMono lam := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [lam_even, lam_odd]; omega
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, lam_odd, lam_even]; exact M_step k

lemma lam_ge (n : ℕ) : (2 ^ n) ^ n ≤ lam n := by
  have h : n ^ 2 ≤ (2 * (n / 2) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc (2 ^ n) ^ n = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
    _ ≤ 2 ^ ((2 * (n / 2) + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) h
    _ ≤ lam n := Nat.le_add_right _ _

lemma lam_growth : Tendsto (fun n : ℕ => ((lam n : ℝ)) ^ (1 / (n : ℝ))) atTop atTop := by
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  have h1 : ((2 : ℝ) ^ n) ^ n ≤ (lam n : ℝ) := by exact_mod_cast lam_ge n
  calc (2 : ℝ) ^ n = (((2 : ℝ) ^ n) ^ n) ^ ((n : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) hn0).symm
    _ ≤ (lam n : ℝ) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (lam n : ℝ) ^ (1 / (n : ℝ)) := by rw [one_div]

lemma summable_M_rpow {x : ℝ} (hx : 0 < x) : Summable (fun k : ℕ => ((M k : ℕ) : ℝ) ^ (-x)) := by
  have hr : (2 : ℝ) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg := summable_geometric_of_lt_one (by positivity) hr
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hg
  have h1 : ((2 : ℝ) ^ k) ≤ (M k : ℝ) := by exact_mod_cast two_pow_le_M k
  calc ((M k : ℕ) : ℝ) ^ (-x) ≤ ((2 : ℝ) ^ k) ^ (-x) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = ((2 : ℝ) ^ (-x)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]

lemma summable_cpow (N : ℕ → ℕ) (hN : ∀ k, M k ≤ N k) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => ((N k : ℕ) : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded (summable_M_rpow hs) (fun k => ?_)
  have hNpos : 0 < N k := lt_of_lt_of_le (M_pos k) (hN k)
  rw [Complex.norm_natCast_cpow_of_pos hNpos, Complex.neg_re]
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast M_pos k) (by exact_mod_cast hN k)
    (by linarith)

/-- The grouped terms. -/
noncomputable def t (k : ℕ) (s : ℂ) : ℂ :=
  ((M k : ℕ) : ℂ) ^ (-s) - ((M k + 1 : ℕ) : ℂ) ^ (-s)

/-- The sum of the grouped series. -/
noncomputable def F (s : ℂ) : ℂ := ∑' k, t k s

lemma hasSum_even {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k => a (2 * k) * ((lam (2 * k) : ℕ) : ℂ) ^ (-s))
      (∑' k, ((M k : ℕ) : ℂ) ^ (-s)) := by
  have hA : Summable (fun k : ℕ => ((M k : ℕ) : ℂ) ^ (-s)) :=
    summable_cpow M (fun k => le_rfl) hs
  have e : (fun k => a (2 * k) * ((lam (2 * k) : ℕ) : ℂ) ^ (-s))
      = fun k => ((M k : ℕ) : ℂ) ^ (-s) := by
    funext k
    rw [lam_even]
    simp [a, pow_mul]
  rw [e]
  exact hA.hasSum

lemma hasSum_odd {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k => a (2 * k + 1) * ((lam (2 * k + 1) : ℕ) : ℂ) ^ (-s))
      (-∑' k, ((M k + 1 : ℕ) : ℂ) ^ (-s)) := by
  have hB : Summable (fun k : ℕ => ((M k + 1 : ℕ) : ℂ) ^ (-s)) :=
    summable_cpow (fun k => M k + 1) (fun k => Nat.le_succ _) hs
  have e : (fun k => a (2 * k + 1) * ((lam (2 * k + 1) : ℕ) : ℂ) ^ (-s))
      = fun k => -(((M k + 1 : ℕ) : ℂ) ^ (-s)) := by
    funext k
    rw [lam_odd]
    simp [a, pow_succ, pow_mul]
  rw [e]
  exact hB.hasSum.neg

lemma F_eq {s : ℂ} (hs : 0 < s.re) :
    F s = (∑' k, ((M k : ℕ) : ℂ) ^ (-s)) + -∑' k, ((M k + 1 : ℕ) : ℂ) ^ (-s) := by
  have hA : Summable (fun k : ℕ => ((M k : ℕ) : ℂ) ^ (-s)) :=
    summable_cpow M (fun k => le_rfl) hs
  have hB : Summable (fun k : ℕ => ((M k + 1 : ℕ) : ℂ) ^ (-s)) :=
    summable_cpow (fun k => M k + 1) (fun k => Nat.le_succ _) hs
  unfold F t
  rw [hA.tsum_sub hB, sub_eq_add_neg]

lemma conv {s : ℂ} (hs : 0 < s.re) :
    Tendsto (OMA.S_mo_487947.partialSum a lam s) atTop (𝓝 (F s)) := by
  have h := HasSum.even_add_odd (f := fun n => a n * ((lam n : ℕ) : ℂ) ^ (-s))
    (hasSum_even hs) (hasSum_odd hs)
  rw [F_eq hs]
  exact h.tendsto_sum_nat

lemma div {s : ℂ} (hs : s.re < 0) :
    ¬ ∃ l, Tendsto (OMA.S_mo_487947.partialSum a lam s) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have h1 := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  rw [sub_self] at h1
  have h2 : ∀ n, 1 ≤ ‖((OMA.S_mo_487947.partialSum a lam s) ∘ fun n => n + 1) n
      - OMA.S_mo_487947.partialSum a lam s n‖ := by
    intro n
    simp only [Function.comp, OMA.S_mo_487947.partialSum, Finset.sum_range_succ,
      add_sub_cancel_left]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (lam_pos n)]
    have : ‖a n‖ = 1 := by simp [a]
    rw [this, one_mul, Complex.neg_re]
    exact Real.one_le_rpow (by exact_mod_cast lam_pos n) (by linarith)
  have h3 := ge_of_tendsto' h1.norm h2
  simp at h3
  linarith

lemma term_bound (m : ℕ) (hm : 0 < m) (w : ℂ) (hw : -1 ≤ w.re) :
    ‖((m : ℕ) : ℂ) ^ (-w) - ((m + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * (m : ℝ) ^ (-w.re - 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : ∀ x ∈ Set.Ici (m : ℝ), HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-w))
      (-w * (x : ℂ) ^ (-w - 1)) (Set.Ici (m : ℝ)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hm' hx
    have h := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -w)
      (Complex.ofReal_mem_slitPlane.mpr hx0))
    simp only [id, mul_one] at h
    exact h.comp_ofReal.hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ici (m : ℝ), ‖-w * (x : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * (m : ℝ) ^ (-w.re - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hm' hx
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have : (-w - 1).re = -w.re - 1 := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm' hx (by linarith))
      (norm_nonneg _)
  have h := (convex_Ici (m : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith : (m : ℝ) ≤ (m : ℝ) + 1))
  simp only [add_sub_cancel_left, norm_one, mul_one] at h
  have e1 : ((m + 1 : ℕ) : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) := by simp
  have e2 : ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by simp
  rw [norm_sub_rev, e1, e2]
  exact h

lemma t_diff (k : ℕ) : Differentiable ℂ (t k) := by
  have h1 : ((M k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (M_pos k).ne'
  have h2 : ((M k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  intro s
  exact (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))

lemma F_diff : DifferentiableOn ℂ F {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  intro s0 hs0
  have hVo : IsOpen ({s : ℂ | -(1 / 2 : ℝ) < s.re} ∩ Metric.ball 0 (‖s0‖ + 1)) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs0V : s0 ∈ {s : ℂ | -(1 / 2 : ℝ) < s.re} ∩ Metric.ball 0 (‖s0‖ + 1) :=
    ⟨hs0, by simp⟩
  have hu : Summable (fun k : ℕ => (‖s0‖ + 1) * ((M k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (summable_M_rpow (by norm_num : (0 : ℝ) < 1 / 2)).mul_left _
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k, t k w)
      ({s : ℂ | -(1 / 2 : ℝ) < s.re} ∩ Metric.ball 0 (‖s0‖ + 1)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun k => (t_diff k).differentiableOn) hVo ?_
    intro k w hw
    have hw1 : -(1 / 2 : ℝ) < w.re := hw.1
    have hw2 : ‖w‖ < ‖s0‖ + 1 := by simpa using hw.2
    have hM : (1 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast M_pos k
    calc ‖t k w‖ ≤ ‖w‖ * ((M k : ℕ) : ℝ) ^ (-w.re - 1) :=
          term_bound (M k) (M_pos k) w (by linarith)
      _ ≤ (‖s0‖ + 1) * ((M k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          apply mul_le_mul hw2.le (Real.rpow_le_rpow_of_exponent_le hM (by linarith))
            (by positivity) (by positivity)
  exact ((hd s0 hs0V).differentiableAt (hVo.mem_nhds hs0V)).differentiableWithinAt

end Mo487947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487947.main) := by
  intro h
  refine h Mo487947.a Mo487947.lam 0 Mo487947.lam_pos Mo487947.lam_strictMono
    Mo487947.lam_growth (fun s hs => ⟨Mo487947.F s, Mo487947.conv hs⟩)
    (fun s hs => Mo487947.div hs) ?_
  refine ⟨{s : ℂ | -(1 / 2 : ℝ) < s.re}, Mo487947.F,
    isOpen_lt continuous_const Complex.continuous_re,
    (convex_halfSpace_re_gt _).isConnected ⟨0, by norm_num⟩, ?_, Mo487947.F_diff,
    fun s hs => Mo487947.conv hs⟩
  refine ⟨fun s hs => ?_, fun hsub => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hs ⊢
    linarith
  · have h4 : (-(1 / 4 : ℝ) : ℂ) ∈ {s : ℂ | (0 : ℝ) < s.re} := hsub (by simp; norm_num)
    simp at h4
    linarith
