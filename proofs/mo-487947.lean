import OMAStatements.S_mo_487947

open Filter Topology

namespace OMA.S_mo_487947

private def a0 (n : ℕ) : ℂ := if n % 2 = 0 then 1 else -1

private def lam0 (n : ℕ) : ℕ := 2 ^ ((n / 2) ^ 2 + 1) + n % 2

private lemma lam0_pos (n : ℕ) : 0 < lam0 n := by
  unfold lam0
  have : 0 < 2 ^ ((n / 2) ^ 2 + 1) := Nat.pos_of_ne_zero (by positivity)
  omega

private lemma lam0_ge_two (n : ℕ) : 2 ≤ lam0 n := by
  unfold lam0
  have : 2 ≤ 2 ^ ((n / 2) ^ 2 + 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((n / 2) ^ 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma lam0_strictMono : StrictMono lam0 := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold lam0
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) / 2 = n / 2 := by omega
    have h2 : (n + 1) % 2 = 1 := by omega
    rw [h, h1, h2]
    omega
  · have hm : n % 2 = 1 := by omega
    have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
    have h2 : (n + 1) % 2 = 0 := by omega
    rw [hm, h1, h2]
    set k := n / 2
    have hexp : k ^ 2 + 2 ≤ (k + 1) ^ 2 + 1 := by nlinarith
    have hpow1 : 2 ^ (k ^ 2 + 1) + 1 < 2 ^ (k ^ 2 + 2) := by
      have hge : 2 ≤ 2 ^ (k ^ 2 + 1) := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k ^ 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have heq : 2 ^ (k ^ 2 + 2) = 2 ^ (k ^ 2 + 1) * 2 := by
        rw [show k ^ 2 + 2 = (k ^ 2 + 1) + 1 by omega, pow_succ]
      omega
    have hpow2 : 2 ^ (k ^ 2 + 2) ≤ 2 ^ ((k + 1) ^ 2 + 1) :=
      Nat.pow_le_pow_right (by norm_num) hexp
    omega

private lemma lam0_root_tendsto :
    Tendsto (fun n : ℕ => ((lam0 n : ℝ)) ^ (1 / (n : ℝ))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt (max b 1)
  refine ⟨max 4 (8 * K), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn8 : 8 * K ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : ((2 : ℝ) ^ ((n / 2) ^ 2 : ℕ)) ≤ (lam0 n : ℝ) := by
    have hnat : 2 ^ ((n / 2) ^ 2) ≤ lam0 n := by
      unfold lam0
      have : 2 ^ ((n / 2) ^ 2) ≤ 2 ^ ((n / 2) ^ 2 + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact_mod_cast hnat
  have h2 : (2 : ℝ) ^ (((n / 2) ^ 2 : ℕ) / (n : ℝ)) ≤ (lam0 n : ℝ) ^ (1 / (n : ℝ)) := by
    calc
      (2 : ℝ) ^ (((n / 2) ^ 2 : ℕ) / (n : ℝ))
          = ((2 : ℝ) ^ ((n / 2) ^ 2 : ℕ)) ^ (1 / (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            ring_nf
      _ ≤ (lam0 n : ℝ) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hexp_ge : (K : ℝ) ≤ (((n / 2) ^ 2 : ℕ) : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hnat : K * n ≤ (n / 2) ^ 2 := by
      have hdiv : n ≤ 2 * (n / 2) + 1 := by omega
      have h4 : 4 * (n / 2) ≥ n := by omega
      nlinarith
    exact_mod_cast hnat
  have h3 : (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ ((((n / 2) ^ 2 : ℕ) : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have h4 : (K : ℝ) < (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self
  have hbK : b < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
  linarith

private lemma norm_cpow_nat_neg (m : ℕ) (hm : 0 < m) (s : ℂ) :
    ‖(m : ℂ) ^ (-s)‖ = (m : ℝ) ^ (-s.re) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hm']
  simp

private lemma summable_pos_re (s : ℂ) (hs : 0 < s.re) :
    Summable (fun n : ℕ => a0 n * ((lam0 n : ℂ) ^ (-s))) := by
  let r : ℝ := (2 : ℝ) ^ (-s.re)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsr_lt1 : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa using hr1
  have hgeom : Summable (fun n : ℕ => r ^ (n / 2)) := by
    have hle : ∀ n : ℕ, ‖r ^ (n / 2)‖ ≤ (Real.sqrt r) ^ n * (1 / Real.sqrt r) := by
      intro n
      have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by positivity)
      have hsr_sq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr0
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (Real.sqrt r) ^ (2 * (n / 2)) = r ^ (n / 2) := by
        rw [pow_mul, hsr_sq]
      have h2' : n ≤ 2 * (n / 2) + 1 := by omega
      calc
        r ^ (n / 2) = (Real.sqrt r) ^ (2 * (n / 2)) := h1.symm
        _ = (Real.sqrt r) ^ (2 * (n / 2) + 1) * (1 / Real.sqrt r) := by
          rw [pow_succ]; field_simp
        _ ≤ (Real.sqrt r) ^ n * (1 / Real.sqrt r) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_of_le_one (le_of_lt hsr_pos) (le_of_lt hsr_lt1) h2'
    refine Summable.of_norm_bounded (g := fun n : ℕ => (Real.sqrt r) ^ n * (1 / Real.sqrt r)) ?_ hle
    exact (summable_geometric_of_lt_one (Real.sqrt_nonneg _) hsr_lt1).mul_right _
  refine Summable.of_norm_bounded (g := fun n : ℕ => r ^ (n / 2)) hgeom fun n => ?_
  have ha : ‖a0 n‖ = 1 := by
    unfold a0; split_ifs <;> simp
  rw [norm_mul, ha, one_mul, norm_cpow_nat_neg _ (lam0_pos n)]
  have hlam : ((2 : ℝ) ^ (n / 2 : ℕ)) ≤ (lam0 n : ℝ) := by
    have hnat : 2 ^ (n / 2) ≤ lam0 n := by
      unfold lam0
      have hsq : n / 2 ≤ (n / 2) ^ 2 + 1 := by nlinarith
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hsq
      omega
    exact_mod_cast hnat
  calc
    (lam0 n : ℝ) ^ (-s.re) ≤ ((2 : ℝ) ^ (n / 2 : ℕ)) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlam (by linarith)
    _ = r ^ (n / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma not_tendsto_neg_re (s : ℂ) (hs : s.re < 0) :
    ¬ ∃ l, Tendsto (partialSum a0 lam0 s) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hdiff : Tendsto (fun n => partialSum a0 lam0 s (n + 1) - partialSum a0 lam0 s n)
      atTop (𝓝 (l - l)) := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  rw [sub_self] at hdiff
  have hterm : Tendsto (fun n => ‖a0 n * ((lam0 n : ℂ) ^ (-s))‖) atTop (𝓝 0) := by
    have hfun : (fun n => partialSum a0 lam0 s (n + 1) - partialSum a0 lam0 s n) =
        (fun n => a0 n * ((lam0 n : ℂ) ^ (-s))) := by
      funext n
      unfold partialSum
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hfun] at hdiff
    simpa using hdiff.norm
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖a0 n * ((lam0 n : ℂ) ^ (-s))‖ := by
    intro n
    have ha : ‖a0 n‖ = 1 := by unfold a0; split_ifs <;> simp
    rw [norm_mul, ha, one_mul, norm_cpow_nat_neg _ (lam0_pos n)]
    have hlam : (1 : ℝ) ≤ (lam0 n : ℝ) := by exact_mod_cast (show 1 ≤ lam0 n by have := lam0_ge_two n; omega)
    exact Real.one_le_rpow hlam (by linarith)
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hterm (Eventually.of_forall hge)
  linarith

private noncomputable def pairTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 ^ (k ^ 2 + 1) : ℕ) : ℂ) ^ (-s) - ((2 ^ (k ^ 2 + 1) + 1 : ℕ) : ℂ) ^ (-s)

private lemma hasDerivAt_ofReal_cpow (t : ℝ) (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s))
      (Complex.exp ((Real.log t : ℂ) * (-s)) * ((t⁻¹ : ℂ) * (-s))) t := by
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht)
  have hlogc : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) (t⁻¹ : ℂ) t := by
    simpa using hlog.ofReal_comp
  have hmul : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) * (-s)) ((t⁻¹ : ℂ) * (-s)) t :=
    hlogc.mul_const (-s)
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (-s)))
      (Complex.exp ((Real.log t : ℂ) * (-s)) * ((t⁻¹ : ℂ) * (-s))) t :=
    hmul.cexp
  have hev : (fun x : ℝ => (x : ℂ) ^ (-s)) =ᶠ[𝓝 t]
      (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (-s))) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    rw [Complex.cpow_def_of_ne_zero hx_ne, Complex.ofReal_log (le_of_lt hx)]
  exact hexp.congr_of_eventuallyEq hev

private lemma norm_pairTerm_le (k : ℕ) (s : ℂ) (hs : -1 < s.re) :
    ‖pairTerm k s‖ ≤ ‖s‖ * ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) ^ (-s.re - 1) := by
  let M : ℝ := (2 ^ (k ^ 2 + 1) : ℕ)
  have hM : (1 : ℝ) ≤ M := by
    dsimp [M]
    have : 1 ≤ 2 ^ (k ^ 2 + 1) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have hMpos : 0 < M := by linarith
  let h : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  let h' : ℝ → ℂ := fun t => Complex.exp ((Real.log t : ℂ) * (-s)) * ((t⁻¹ : ℂ) * (-s))
  have hderiv : ∀ t ∈ Set.Icc M (M + 1), HasDerivWithinAt h (h' t) (Set.Icc M (M + 1)) t :=
    fun t ht => (hasDerivAt_ofReal_cpow t (lt_of_lt_of_le hMpos ht.1) s).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc M (M + 1), ‖h' t‖ ≤ ‖s‖ * M ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hMpos ht.1
    dsimp [h']
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_neg]
    have hre : ((Real.log t : ℂ) * (-s)).re = Real.log t * (-s.re) := by simp
    have hinv : ‖(t⁻¹ : ℂ)‖ = t⁻¹ := by
      have : (t⁻¹ : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hre, hinv, ← Real.rpow_def_of_pos ht_pos]
    have hcomb : t ^ (-s.re) * t⁻¹ = t ^ (-s.re - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one]
    rw [← mul_assoc, hcomb, mul_comm (t ^ (-s.re - 1)) ‖s‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hMpos ht.1 (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc M (M + 1))
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have hpair : pairTerm k s = -(h (M + 1) - h M) := by
    unfold pairTerm h
    dsimp [M]
    push_cast
    ring
  rw [hpair, norm_neg]
  have hdist : ‖M + 1 - M‖ = 1 := by norm_num
  simpa [M, hdist] using hmvt

private lemma pairTerm_differentiable (k : ℕ) :
    Differentiable ℂ (pairTerm k) := by
  unfold pairTerm
  have h1 : ((2 ^ (k ^ 2 + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h2 : ((2 ^ (k ^ 2 + 1) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  exact (differentiable_neg.const_cpow (Or.inl h1)).sub
    (differentiable_neg.const_cpow (Or.inl h2))

private lemma differentiableOn_F :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, pairTerm k s) {s : ℂ | -1 < s.re} := by
  intro s₀ hs₀
  change -1 < s₀.re at hs₀
  let δ : ℝ := (s₀.re + 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let B : Set ℂ := Metric.ball s₀ δ
  have hBsub : B ⊆ {s : ℂ | -1 < s.re} := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
    have h1 : s₀.re - s.re ≤ |s.re - s₀.re| := by
      rw [abs_sub_comm]; exact le_abs_self _
    change -1 < s.re
    dsimp [δ] at hs
    linarith
  let C : ℝ := ‖s₀‖ + δ
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hu : Summable (fun k : ℕ => C * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ B → ‖pairTerm k w‖ ≤ C * r ^ k := by
    intro k w hw
    have hwU : -1 < w.re := hBsub hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm : ‖w‖ ≤ C := by
      have htri := norm_sub_norm_le w s₀
      dsimp [C]; linarith
    have hw_re : -w.re - 1 ≤ -δ := by
      have hre : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
      have h1 : s₀.re - w.re ≤ |w.re - s₀.re| := by
        rw [abs_sub_comm]; exact le_abs_self _
      dsimp [δ] at hw ⊢
      linarith
    have hMge : (2 : ℝ) ^ k ≤ ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) := by
      have hnat : 2 ^ k ≤ 2 ^ (k ^ 2 + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      exact_mod_cast hnat
    have hM1 : (1 : ℝ) ≤ ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) := by
      have hnat : 1 ≤ 2 ^ (k ^ 2 + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast hnat
    have hpow_eq : ((2 : ℝ) ^ k) ^ (-δ) = r ^ k := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc
      ‖pairTerm k w‖ ≤ ‖w‖ * ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) ^ (-w.re - 1) :=
        norm_pairTerm_le k w hwU
      _ ≤ C * ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) ^ (-w.re - 1) :=
        mul_le_mul_of_nonneg_right hw_norm (by positivity)
      _ ≤ C * ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) ^ (-δ) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
        exact Real.rpow_le_rpow_of_exponent_le hM1 hw_re
      _ ≤ C * ((2 : ℝ) ^ k) ^ (-δ) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hMge (by linarith)
      _ = C * r ^ k := by rw [hpow_eq]
  have hdiffB : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, pairTerm k s) B :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k => (pairTerm_differentiable k).differentiableOn) Metric.isOpen_ball hbound
  have hdiffAt : DifferentiableAt ℂ (fun s : ℂ => ∑' k : ℕ, pairTerm k s) s₀ :=
    hdiffB.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  exact hdiffAt.differentiableWithinAt

private lemma partialSum_two_mul (s : ℂ) (K : ℕ) :
    partialSum a0 lam0 s (2 * K) = ∑ k ∈ Finset.range K, pairTerm k s := by
  induction K with
  | zero => simp [partialSum]
  | succ K ih =>
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega]
    unfold partialSum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : a0 (2 * K) * ((lam0 (2 * K) : ℂ) ^ (-s)) +
        a0 (2 * K + 1) * ((lam0 (2 * K + 1) : ℂ) ^ (-s)) = pairTerm K s := by
      unfold a0 lam0 pairTerm
      have hm0 : (2 * K) % 2 = 0 := by omega
      have hm1 : (2 * K + 1) % 2 = 1 := by omega
      have hd0 : (2 * K) / 2 = K := by omega
      have hd1 : (2 * K + 1) / 2 = K := by omega
      rw [hm0, hm1, hd0, hd1]
      simp [sub_eq_add_neg]
    rw [add_assoc, h1]

end OMA.S_mo_487947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487947.main) := by
  intro hmain
  have hconv : ∀ s : ℂ, (0 : ℝ) < s.re →
      ∃ l, Tendsto (OMA.S_mo_487947.partialSum OMA.S_mo_487947.a0 OMA.S_mo_487947.lam0 s)
        atTop (𝓝 l) := by
    intro s hs
    exact ⟨_, (OMA.S_mo_487947.summable_pos_re s hs).hasSum.tendsto_sum_nat⟩
  have hno := hmain OMA.S_mo_487947.a0 OMA.S_mo_487947.lam0 0
    OMA.S_mo_487947.lam0_pos OMA.S_mo_487947.lam0_strictMono
    OMA.S_mo_487947.lam0_root_tendsto hconv OMA.S_mo_487947.not_tendsto_neg_re
  apply hno
  refine ⟨{s : ℂ | -1 < s.re}, fun s => ∑' k : ℕ, OMA.S_mo_487947.pairTerm k s, ?_, ?_, ?_,
    OMA.S_mo_487947.differentiableOn_F, ?_⟩
  · exact isOpen_lt continuous_const Complex.continuous_re
  · refine Convex.isConnected ?_ ⟨0, by simp⟩
    intro x hx y hy a b ha hb hab
    change -1 < (a • x + b • y).re
    change -1 < x.re at hx
    change -1 < y.re at hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : a * (-1) + b * (-1) = -1 := by linarith
    have h2 : a * (-1) ≤ a * x.re := mul_le_mul_of_nonneg_left (le_of_lt hx) ha
    have h3 : b * (-1) ≤ b * y.re := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h2' : a * (-1) < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
      linarith
  · rw [Set.ssubset_iff_subset_ne]
    refine ⟨fun s hs => by change -1 < s.re; change 0 < s.re at hs; linarith, ?_⟩
    intro heq
    have h0 : (0 : ℂ) ∈ {s : ℂ | -1 < s.re} := by simp
    rw [← heq] at h0
    simp at h0
  · intro s hs
    have hsum := OMA.S_mo_487947.summable_pos_re s hs
    have hlim : Tendsto (OMA.S_mo_487947.partialSum OMA.S_mo_487947.a0 OMA.S_mo_487947.lam0 s)
        atTop (𝓝 (∑' n : ℕ, OMA.S_mo_487947.a0 n * ((OMA.S_mo_487947.lam0 n : ℂ) ^ (-s)))) :=
      hsum.hasSum.tendsto_sum_nat
    have heven : Tendsto (fun K => ∑ k ∈ Finset.range K, OMA.S_mo_487947.pairTerm k s)
        atTop (𝓝 (∑' n : ℕ, OMA.S_mo_487947.a0 n * ((OMA.S_mo_487947.lam0 n : ℂ) ^ (-s)))) := by
      have hsub := hlim.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega)
        (fun b => ⟨b, by omega⟩) : Tendsto (fun K => 2 * K) atTop atTop)
      simpa [Function.comp_def, OMA.S_mo_487947.partialSum_two_mul] using hsub
    have hpsum : Summable (fun k => OMA.S_mo_487947.pairTerm k s) := by
      let r : ℝ := (2 : ℝ) ^ (-1 / 2 : ℝ)
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      refine Summable.of_norm_bounded (g := fun k => ‖s‖ * r ^ k)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖s‖) fun k => ?_
      have hM1 : (1 : ℝ) ≤ ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow (k ^ 2 + 1) 2 (by norm_num)
      have hMge : (2 : ℝ) ^ k ≤ ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by nlinarith)
      have hpow_eq : ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) = r ^ k := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      calc
        ‖OMA.S_mo_487947.pairTerm k s‖ ≤ ‖s‖ * ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) ^ (-s.re - 1) :=
          OMA.S_mo_487947.norm_pairTerm_le k s (by linarith)
        _ ≤ ‖s‖ * ((2 ^ (k ^ 2 + 1) : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
          exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
        _ ≤ ‖s‖ * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hMge (by norm_num)
        _ = ‖s‖ * r ^ k := by rw [hpow_eq]
    have heq : (∑' n : ℕ, OMA.S_mo_487947.a0 n * ((OMA.S_mo_487947.lam0 n : ℂ) ^ (-s))) =
        ∑' k : ℕ, OMA.S_mo_487947.pairTerm k s :=
      tendsto_nhds_unique heven hpsum.hasSum.tendsto_sum_nat
    rwa [heq] at hlim
