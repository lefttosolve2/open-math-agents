import OMAStatements.S_mo_487947
import Mathlib

open Filter Topology

namespace OMA.P_mo_487947

/-- The pair base `N_k = 2^((2k+1)^2)`. -/
def Nb (k : ℕ) : ℕ := 2 ^ ((2 * k + 1) ^ 2)

/-- Frequencies `N_0, N_0 + 1, N_1, N_1 + 1, ...`. -/
def lam (n : ℕ) : ℕ := Nb (n / 2) + n % 2

/-- Coefficients `1, -1, 1, -1, ...`. -/
noncomputable def a (n : ℕ) : ℂ := if n % 2 = 0 then 1 else -1

lemma Nb_pos (k : ℕ) : 0 < Nb k := by unfold Nb; positivity

lemma Nb_ge (k : ℕ) : 4 ^ k ≤ Nb k := by
  unfold Nb
  rw [show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma Nb_step (k : ℕ) : Nb k + 2 ≤ Nb (k + 1) := by
  unfold Nb
  have h1 : (2 * k + 1) ^ 2 + 1 ≤ (2 * (k + 1) + 1) ^ 2 := by
    have : (2 * (k + 1) + 1) ^ 2 = (2 * k + 1) ^ 2 + (8 * k + 8) := by ring
    omega
  have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h1
  have h2 : 2 ≤ 2 ^ ((2 * k + 1) ^ 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((2 * k + 1) ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 (by positivity))
  rw [pow_succ] at h3
  omega

lemma lam_even (k : ℕ) : lam (2 * k) = Nb k := by
  unfold lam
  rw [show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, add_zero]

lemma lam_odd (k : ℕ) : lam (2 * k + 1) = Nb k + 1 := by
  unfold lam
  rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]

lemma a_even (k : ℕ) : a (2 * k) = 1 := by
  unfold a; rw [if_pos (by omega)]

lemma a_odd (k : ℕ) : a (2 * k + 1) = -1 := by
  unfold a; rw [if_neg (by omega)]

lemma lam_pos (n : ℕ) : 0 < lam n := by
  unfold lam; have := Nb_pos (n / 2); omega

lemma lam_mono : StrictMono lam := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [lam_even, lam_odd]; omega
  · rw [lam_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, lam_even]
    have := Nb_step k; omega

lemma lam_ge_one (n : ℕ) : (1 : ℝ) ≤ lam n := by
  have := lam_pos n
  exact_mod_cast this

lemma growth_bound (n : ℕ) (hn : 1 ≤ n) : (2 : ℝ) ^ n ≤ ((lam n : ℝ)) ^ (1 / (n : ℝ)) := by
  have h1 : (2 : ℝ) ^ (n ^ 2) ≤ (lam n : ℝ) := by
    have : 2 ^ (n ^ 2) ≤ lam n := by
      unfold lam Nb
      have h4 : n ≤ 2 * (n / 2) + 1 := by omega
      have h5 : n ^ 2 ≤ (2 * (n / 2) + 1) ^ 2 := Nat.pow_le_pow_left h4 2
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h5
      omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  have heq : ((2 : ℝ) ^ (n ^ 2)) ^ (1 / (n : ℝ)) = (2 : ℝ) ^ n := by
    rw [show ((2 : ℝ) ^ (n ^ 2)) = (2 : ℝ) ^ ((n : ℝ) * n) by
      rw [← Real.rpow_natCast]; push_cast; ring_nf]
    rw [← Real.rpow_mul (by norm_num)]
    rw [show (n : ℝ) * n * (1 / n) = n by field_simp]
    exact Real.rpow_natCast 2 n
  calc (2 : ℝ) ^ n = ((2 : ℝ) ^ (n ^ 2)) ^ (1 / (n : ℝ)) := heq.symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 hpos.le

lemma growth : Tendsto (fun n : ℕ => ((lam n : ℝ)) ^ (1 / (n : ℝ))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact growth_bound n hn

/-- The paired terms. -/
noncomputable def D (k : ℕ) (s : ℂ) : ℂ :=
  ((lam (2 * k) : ℂ)) ^ (-s) - ((lam (2 * k + 1) : ℂ)) ^ (-s)

lemma norm_cpow_nat (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ‖((m : ℂ)) ^ (-s)‖ = (m : ℝ) ^ (-s.re) := by
  have : ((m : ℂ)) = (((m : ℝ)) : ℂ) := by push_cast; rfl
  rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hm)]
  simp

lemma D_bound (k : ℕ) (s : ℂ) (hs : -1 / 2 < s.re) : ‖D k s‖ ≤ ‖s‖ * (1 / 2) ^ k := by
  set N : ℝ := (Nb k : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    have := Nb_pos k
    rw [hN]; exact_mod_cast this
  have hN4 : (4 : ℝ) ^ k ≤ N := by
    rw [hN]; exact_mod_cast Nb_ge k
  let g : ℝ → ℂ := fun t => ((t : ℂ)) ^ (-s)
  let g' : ℝ → ℂ := fun t => (-s) * ((t : ℂ)) ^ (-s - 1)
  have hderiv : ∀ t ∈ Set.Icc N (N + 1), HasDerivWithinAt g (g' t) (Set.Icc N (N + 1)) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have h := (Complex.hasStrictDerivAt_cpow_const (c := -s)
      (Complex.ofReal_mem_slitPlane.2 htpos)).hasDerivAt
    exact h.comp_ofReal.hasDerivWithinAt
  have hC : ∀ t ∈ Set.Ico N (N + 1), ‖g' t‖ ≤ ‖s‖ * N ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have ht1 : 1 ≤ t := by linarith [ht.1]
    simp only [g']
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    gcongr
    have e1 : (-s - 1).re = -s.re - 1 := by simp
    rw [e1]
    calc t ^ (-s.re - 1) ≤ t ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      _ ≤ N ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by norm_num)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hC (N + 1)
    ⟨by linarith, le_rfl⟩
  have hD : D k s = -(g (N + 1) - g N) := by
    simp only [D, g, lam_even, lam_odd, hN]
    push_cast
    ring
  have hsq : N ^ (-(1 / 2 : ℝ)) ≤ (1 / 2) ^ k := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    have h2 : (2 : ℝ) ^ k ≤ Real.sqrt N := by
      rw [show (2 : ℝ) ^ k = Real.sqrt ((4 : ℝ) ^ k) by
        rw [show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hN4
    rw [one_div_pow]
    rw [one_div]
    exact inv_anti₀ (by positivity) h2
  rw [hD, norm_neg]
  calc ‖g (N + 1) - g N‖ ≤ ‖s‖ * N ^ (-(1 / 2 : ℝ)) * (N + 1 - N) := hmvt
    _ = ‖s‖ * N ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ ‖s‖ * (1 / 2) ^ k := by gcongr

lemma D_summable (s : ℂ) (hs : -1 / 2 < s.re) : Summable (fun k => D k s) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ * (1 / 2 : ℝ) ^ k) ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · intro k; exact D_bound k s hs

/-- The continuation. -/
noncomputable def F (s : ℂ) : ℂ := ∑' k, D k s

lemma ps_even (s : ℂ) (K : ℕ) :
    OMA.S_mo_487947.partialSum a lam s (2 * K) = ∑ k ∈ Finset.range K, D k s := by
  induction K with
  | zero => simp [OMA.S_mo_487947.partialSum]
  | succ K ih =>
    unfold OMA.S_mo_487947.partialSum at ih ⊢
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, a_even, a_odd]
    simp only [D]
    ring

lemma ps_odd (s : ℂ) (K : ℕ) :
    OMA.S_mo_487947.partialSum a lam s (2 * K + 1) =
      ∑ k ∈ Finset.range K, D k s + ((lam (2 * K) : ℂ)) ^ (-s) := by
  rw [← ps_even]
  unfold OMA.S_mo_487947.partialSum
  rw [Finset.sum_range_succ, a_even, one_mul]

lemma ps_formula (s : ℂ) (n : ℕ) :
    OMA.S_mo_487947.partialSum a lam s n =
      ∑ k ∈ Finset.range (n / 2), D k s +
        (if n % 2 = 1 then ((lam (2 * (n / 2)) : ℂ)) ^ (-s) else 0) := by
  rcases Nat.even_or_odd' n with ⟨K, rfl | rfl⟩
  · rw [ps_even, show 2 * K / 2 = K by omega, if_neg (by omega), add_zero]
  · rw [ps_odd, show (2 * K + 1) / 2 = K by omega, if_pos (by omega)]

lemma half_tendsto : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩

lemma conv (s : ℂ) (hs : 0 < s.re) :
    Tendsto (OMA.S_mo_487947.partialSum a lam s) atTop (𝓝 (F s)) := by
  have hsum := (D_summable s (by linarith)).hasSum
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n / 2), D k s) atTop (𝓝 (F s)) :=
    hsum.tendsto_sum_nat.comp half_tendsto
  have he : Tendsto (fun K : ℕ => ((lam (2 * K) : ℂ)) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [fun K => norm_cpow_nat (lam (2 * K)) (lam_pos _) s]
    have hl : Tendsto (fun K : ℕ => ((lam (2 * K) : ℝ))) atTop atTop := by
      have hm : StrictMono (fun K : ℕ => lam (2 * K)) :=
        lam_mono.comp (fun x y h => by omega)
      exact tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
    exact (tendsto_rpow_neg_atTop hs).comp hl
  have h2 : Tendsto (fun n : ℕ =>
      (if n % 2 = 1 then ((lam (2 * (n / 2)) : ℂ)) ^ (-s) else 0)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => ‖((lam (2 * (n / 2)) : ℂ)) ^ (-s)‖)
    · intro n
      split_ifs
      · exact le_rfl
      · simp
    · exact (tendsto_norm_zero.comp he).comp half_tendsto
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr ?_
  intro n
  rw [ps_formula]

lemma div (s : ℂ) (hs : s.re < 0) :
    ¬ ∃ l, Tendsto (OMA.S_mo_487947.partialSum a lam s) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have h1 := ((hl.comp (tendsto_add_atTop_nat 1)).sub hl)
  rw [sub_self] at h1
  have h2 : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  have h3 := (h1.comp h2).norm
  rw [norm_zero] at h3
  have h4 := h3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨K, hK⟩ := h4.exists
  simp only [Function.comp_apply, OMA.S_mo_487947.partialSum, Finset.sum_range_succ,
    add_sub_cancel_left, a_even, one_mul] at hK
  rw [norm_cpow_nat _ (lam_pos _)] at hK
  have : (1 : ℝ) ≤ (lam (2 * K) : ℝ) ^ (-s.re) :=
    Real.one_le_rpow (lam_ge_one _) (by linarith)
  linarith

lemma F_diff : DifferentiableOn ℂ F {s : ℂ | -1 / 2 < s.re} := by
  intro s₀ hs₀
  set V : Set ℂ := {s : ℂ | -1 / 2 < s.re} ∩ {s : ℂ | ‖s‖ < ‖s₀‖ + 1} with hV
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hdV : DifferentiableOn ℂ F V := by
    have := Complex.differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => (‖s₀‖ + 1) * (1 / 2 : ℝ) ^ k)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (F := fun k s => D k s) (U := V) ?_ hVo ?_
    · exact this
    · intro k
      apply Differentiable.differentiableOn
      apply Differentiable.sub
      · exact Differentiable.const_cpow differentiable_neg
          (Or.inl (by exact_mod_cast (lam_pos _).ne'))
      · exact Differentiable.const_cpow differentiable_neg
          (Or.inl (by exact_mod_cast (lam_pos _).ne'))
    · intro k w hw
      calc ‖D k w‖ ≤ ‖w‖ * (1 / 2) ^ k := D_bound k w hw.1
        _ ≤ (‖s₀‖ + 1) * (1 / 2) ^ k := by gcongr; exact hw.2.le
  have hmem : s₀ ∈ V := ⟨hs₀, by simp⟩
  exact (hdV.differentiableAt (hVo.mem_nhds hmem)).differentiableWithinAt

end OMA.P_mo_487947

open OMA.P_mo_487947 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487947.main) := by
  intro h
  apply h a lam 0 lam_pos lam_mono growth (fun s hs => ⟨F s, conv s hs⟩) div
  refine ⟨{s : ℂ | -1 / 2 < s.re}, F, isOpen_lt continuous_const Complex.continuous_re,
    (convex_halfSpace_re_gt (-1 / 2)).isConnected ⟨0, by norm_num⟩, ⟨?_, ?_⟩, F_diff,
    fun s hs => conv s hs⟩
  · intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    linarith
  · intro hsub
    have := hsub (show (-1 / 4 : ℂ) ∈ {s : ℂ | -1 / 2 < s.re} by norm_num)
    norm_num at this
