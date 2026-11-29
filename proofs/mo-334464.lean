import OMAStatements.S_mo_334464

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace MO334464Disproof

open Filter Topology Finset

/-- Extend prime values `u` to a completely multiplicative function on `ℕ \ {0}`. -/
noncomputable def extMul (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else n.factorization.prod (fun p e => u p ^ e)

lemma extMul_mul (u : ℕ → ℂ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    extMul u (m * n) = extMul u m * extMul u n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  simp only [extMul, hm0, hn0, hmn0, ↓reduceIte, Nat.factorization_mul hm0 hn0]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma extMul_prime (u : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    extMul u p = u p := by
  simp only [extMul, hp.ne_zero, ↓reduceIte, hp.factorization]
  rw [Finsupp.prod_single_index (h := fun p e => u p ^ e) (pow_zero (u p)), pow_one]

lemma norm_extMul {u : ℕ → ℂ} (hu : ∀ p, p.Prime → ‖u p‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖extMul u n‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [extMul, hn0, ↓reduceIte, Finsupp.prod, norm_prod, norm_pow]
  apply Finset.prod_eq_one
  intro p hp
  rw [Nat.support_factorization] at hp
  rw [hu p (Nat.prime_of_mem_primeFactors hp), one_pow]

lemma extMul_eq_of_eq_on_le {u v : ℕ → ℂ} {N : ℕ}
    (huv : ∀ p ≤ N, p.Prime → u p = v p) {n : ℕ} (hn : n ≤ N) :
    extMul u n = extMul v n := by
  by_cases hn0 : n = 0
  · simp [extMul, hn0]
  · simp only [extMul, hn0, ↓reduceIte, Finsupp.prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.support_factorization] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ N :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)).trans hn
    rw [huv p hp_le hp_prime]

lemma extMul_eq_of_not_dvd {u u' : ℕ → ℂ} {q n : ℕ}
    (h : ∀ p, p ≠ q → u' p = u p) (hqn : ¬ q ∣ n) :
    extMul u' n = extMul u n := by
  by_cases hn0 : n = 0
  · simp [extMul, hn0]
  · simp only [extMul, hn0, ↓reduceIte, Finsupp.prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.support_factorization] at hp
    have hne : p ≠ q := by
      intro heq
      subst heq
      exact hqn (Nat.dvd_of_mem_primeFactors hp)
    rw [h p hne]

lemma extMul_one {u : ℕ → ℂ} (hu : ∀ p, p.Prime → u p = 1) {n : ℕ} (hn : 1 ≤ n) :
    extMul u n = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [extMul, hn0, ↓reduceIte, Finsupp.prod]
  apply Finset.prod_eq_one
  intro p hp
  rw [Nat.support_factorization] at hp
  rw [hu p (Nat.prime_of_mem_primeFactors hp), one_pow]

/-- Partial logarithmic sum `∑_{n=1}^N f(n)/n`. -/
noncomputable def partSum (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ)

lemma logAvg_eq_mul_partSum (f : ℕ → ℂ) (N : ℕ) :
    OMA.S_mo_334464.logAvg f N = (1 / (Real.log (N : ℝ) : ℂ)) * partSum f N := rfl

/-- Local Euler factor `(1 - 1/p) / (1 - z/p)`. -/
noncomputable def eulerFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - 1 / (p : ℂ)) / (1 - z / (p : ℂ))

lemma tendsto_logAvg_const_one :
    Tendsto (OMA.S_mo_334464.logAvg (fun _ => 1)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    Real.tendsto_harmonic_sub_log.div_atTop hlog
  have hreal : Tendsto (fun n : ℕ => (harmonic n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 + ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hdiv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
    field_simp [hlog_ne]
    ring
  have hcomp : Tendsto (fun n : ℕ => (((harmonic n : ℝ) / Real.log (n : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [Complex.ofReal_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  rw [OMA.S_mo_334464.logAvg, Complex.ofReal_div]
  have hsum : (∑ k ∈ Finset.Icc 1 n, (1 : ℂ) / (k : ℂ)) = ((harmonic n : ℝ) : ℂ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [one_div]
  rw [hsum]
  ring

lemma partSum_sub_div_norm_le {h : ℕ → ℂ} (hh : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ‖partSum h N - partSum h (N / q)‖ ≤ (q : ℝ) := by
  have hsub : Finset.Icc 1 (N / q) ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self N q)
  have heq : partSum h N - partSum h (N / q) =
      ∑ n ∈ Finset.Icc 1 N \ Finset.Icc 1 (N / q), h n / (n : ℂ) := by
    unfold partSum
    rw [← Finset.sum_sdiff_eq_sub hsub]
  rw [heq]
  have hden_pos : (0 : ℝ) < ((N / q + 1 : ℕ) : ℝ) := by positivity
  have hterm : ∀ n ∈ Finset.Icc 1 N \ Finset.Icc 1 (N / q),
      ‖h n / (n : ℂ)‖ ≤ 1 / ((N / q + 1 : ℕ) : ℝ) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1.1
    have hngt : N / q + 1 ≤ n := by omega
    rw [norm_div, hh n hn1, Complex.norm_natCast]
    exact one_div_le_one_div_of_le hden_pos (by exact_mod_cast hngt)
  have hcard : ((Finset.Icc 1 N \ Finset.Icc 1 (N / q)).card : ℝ) ≤ (N : ℝ) := by
    have h1 : (Finset.Icc 1 N \ Finset.Icc 1 (N / q)).card ≤ (Finset.Icc 1 N).card :=
      Finset.card_le_card Finset.sdiff_subset
    have h2 : (Finset.Icc 1 N).card = N := by simp
    exact_mod_cast h1.trans_eq h2
  have hNlt : (N : ℝ) ≤ (q : ℝ) * ((N / q + 1 : ℕ) : ℝ) := by
    have hq_pos : 0 < q := by omega
    have hnat : N < q * (N / q + 1) := by
      have hdm := Nat.div_add_mod N q
      have hmod := Nat.mod_lt N hq_pos
      nlinarith
    exact_mod_cast hnat.le
  calc ‖∑ n ∈ Finset.Icc 1 N \ Finset.Icc 1 (N / q), h n / (n : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 N \ Finset.Icc 1 (N / q), ‖h n / (n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N \ Finset.Icc 1 (N / q), (1 / ((N / q + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 N \ Finset.Icc 1 (N / q)).card : ℝ) * (1 / ((N / q + 1 : ℕ) : ℝ)) := by
        simp
    _ ≤ (N : ℝ) * (1 / ((N / q + 1 : ℕ) : ℝ)) := by gcongr
    _ ≤ (q : ℝ) := by
        rw [mul_one_div, div_le_iff₀ hden_pos]
        exact hNlt

lemma sum_filter_dvd_eq {g : ℕ → ℂ} {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hg : ∀ k, 1 ≤ k → g (q * k) = z * g k) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (q ∣ ·), g n / (n : ℂ) =
      (z / (q : ℂ)) * partSum g (N / q) := by
  unfold partSum
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => q * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right q k⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    · exact (Nat.mul_le_mul_left q hk.2).trans (Nat.mul_div_le N q)
  · intro k₁ _ k₂ _ heq
    exact mul_left_cancel₀ (by omega) heq
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨k, rfl⟩ := hn.2
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [hn.1.2])
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [hg k hk.1, Nat.cast_mul]
    ring

lemma partSum_step_identity {u : ℕ → ℂ} {q : ℕ} (hq : q.Prime) (huq : u q = 1) (z : ℂ) (N : ℕ) :
    let u' : ℕ → ℂ := fun p => if p = q then z else u p
    partSum (extMul u') N - (z / (q : ℂ)) * partSum (extMul u') (N / q) =
      partSum (extMul u) N - (1 / (q : ℂ)) * partSum (extMul u) (N / q) := by
  intro u'
  have hq1 : 1 ≤ q := hq.one_le
  have hsplit : ∀ f : ℕ → ℂ,
      partSum f N =
        (∑ n ∈ (Finset.Icc 1 N).filter (q ∣ ·), f n / (n : ℂ)) +
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ q ∣ n), f n / (n : ℂ)) := by
    intro f
    unfold partSum
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (q ∣ ·) _).symm
  have hmul_u' : ∀ k, 1 ≤ k → extMul u' (q * k) = z * extMul u' k := by
    intro k hk
    rw [extMul_mul u' hq1 hk, extMul_prime u' hq]
    simp [u']
  have hmul_u : ∀ k, 1 ≤ k → extMul u (q * k) = 1 * extMul u k := by
    intro k hk
    rw [extMul_mul u hq1 hk, extMul_prime u hq, huq]
  have hnotdvd :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ q ∣ n), extMul u' n / (n : ℂ) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ q ∣ n), extMul u n / (n : ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [extMul_eq_of_not_dvd (u := u) (fun p hp => by simp [u', hp]) hn.2]
  rw [hsplit (extMul u'), hsplit (extMul u),
      sum_filter_dvd_eq hq1 hmul_u' N, sum_filter_dvd_eq hq1 hmul_u N, hnotdvd]
  ring

lemma tendsto_logAvg_step {u : ℕ → ℂ} (hu : ∀ p, p.Prime → ‖u p‖ = 1)
    {q : ℕ} (hq : q.Prime) (huq : u q = 1) {z : ℂ} (hz : ‖z‖ = 1)
    {L : ℂ} (hL : Tendsto (OMA.S_mo_334464.logAvg (extMul u)) atTop (𝓝 L)) :
    Tendsto (OMA.S_mo_334464.logAvg (extMul (fun p => if p = q then z else u p)))
      atTop (𝓝 (eulerFactor q z * L)) := by
  let u' : ℕ → ℂ := fun p => if p = q then z else u p
  have hu' : ∀ p, p.Prime → ‖u' p‖ = 1 := by
    intro p hp
    by_cases hpq : p = q
    · simp [u', hpq, hz]
    · simp [u', hpq, hu p hp]
  have hden_ne : (1 : ℂ) - z / (q : ℂ) ≠ 0 := by
    intro h0
    have h1 : z / (q : ℂ) = 1 := sub_eq_zero.mp h0 |>.symm
    have hnorm : ‖z / (q : ℂ)‖ = 1 := by rw [h1, norm_one]
    rw [norm_div, hz, Complex.norm_natCast] at hnorm
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
    rw [div_eq_iff hqpos.ne'] at hnorm
    linarith
  let err : ℕ → ℂ := fun N =>
    (1 / (Real.log (N : ℝ) : ℂ)) *
      ((1 / (q : ℂ)) * (partSum (extMul u) N - partSum (extMul u) (N / q)) -
       (z / (q : ℂ)) * (partSum (extMul u') N - partSum (extMul u') (N / q)))
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    rw [Filter.tendsto_atTop_atTop] at hlog_atTop
    obtain ⟨N₀, hN₀⟩ := hlog_atTop (max 1 (3 / ε))
    refine ⟨max N₀ 2, fun N hN => ?_⟩
    have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hlog_ge : max 1 (3 / ε) ≤ Real.log (N : ℝ) := hN₀ N hN1
    have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlog_ge)
    have hlog_gt : 2 / ε < Real.log (N : ℝ) := by
      have : 3 / ε ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlog_ge
      have : 2 / ε < 3 / ε := by gcongr; norm_num
      linarith
    rw [dist_zero_right]
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    have hbound1 : ‖partSum (extMul u) N - partSum (extMul u) (N / q)‖ ≤ (q : ℝ) :=
      partSum_sub_div_norm_le (fun _ hn => norm_extMul hu hn) hq.one_le N
    have hbound2 : ‖partSum (extMul u') N - partSum (extMul u') (N / q)‖ ≤ (q : ℝ) :=
      partSum_sub_div_norm_le (fun _ hn => norm_extMul hu' hn) hq.one_le N
    have hinner :
        ‖(1 / (q : ℂ)) * (partSum (extMul u) N - partSum (extMul u) (N / q)) -
         (z / (q : ℂ)) * (partSum (extMul u') N - partSum (extMul u') (N / q))‖ ≤ 2 := by
      calc ‖(1 / (q : ℂ)) * (partSum (extMul u) N - partSum (extMul u) (N / q)) -
            (z / (q : ℂ)) * (partSum (extMul u') N - partSum (extMul u') (N / q))‖
          ≤ ‖(1 / (q : ℂ)) * (partSum (extMul u) N - partSum (extMul u) (N / q))‖ +
            ‖(z / (q : ℂ)) * (partSum (extMul u') N - partSum (extMul u') (N / q))‖ :=
            norm_sub_le _ _
        _ = (1 / (q : ℝ)) * ‖partSum (extMul u) N - partSum (extMul u) (N / q)‖ +
            (1 / (q : ℝ)) * ‖partSum (extMul u') N - partSum (extMul u') (N / q)‖ := by
            rw [norm_mul, norm_mul, norm_div, norm_div, norm_one, hz, Complex.norm_natCast]
        _ ≤ (1 / (q : ℝ)) * (q : ℝ) + (1 / (q : ℝ)) * (q : ℝ) := by gcongr
        _ = 2 := by field_simp [hqpos.ne']; ring
    have herr_le : ‖err N‖ ≤ 2 / Real.log (N : ℝ) := by
      dsimp only [err]
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hlog_pos, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hinner hlog_pos.le
    calc ‖err N‖ ≤ 2 / Real.log (N : ℝ) := herr_le
      _ < ε := by
        rw [div_lt_iff₀ hlog_pos]
        rw [div_lt_iff₀ hε] at hlog_gt
        linarith
  have hmain : Tendsto (fun N => eulerFactor q z * OMA.S_mo_334464.logAvg (extMul u) N +
      (1 - z / (q : ℂ))⁻¹ * err N) atTop (𝓝 (eulerFactor q z * L + (1 - z / (q : ℂ))⁻¹ * 0)) :=
    (hL.const_mul _).add (herr_tendsto.const_mul _)
  rw [mul_zero, add_zero] at hmain
  refine hmain.congr fun N => ?_
  have hid := partSum_step_identity hq huq z N
  change partSum (extMul u') N - (z / (q : ℂ)) * partSum (extMul u') (N / q) =
      partSum (extMul u) N - (1 / (q : ℂ)) * partSum (extMul u) (N / q) at hid
  have hrel : (1 - z / (q : ℂ)) * OMA.S_mo_334464.logAvg (extMul u') N =
      (1 - 1 / (q : ℂ)) * OMA.S_mo_334464.logAvg (extMul u) N + err N := by
    simp only [logAvg_eq_mul_partSum, err]
    have halg : (1 - z / (q : ℂ)) * partSum (extMul u') N =
        (1 - 1 / (q : ℂ)) * partSum (extMul u) N +
        ((1 / (q : ℂ)) * (partSum (extMul u) N - partSum (extMul u) (N / q)) -
         (z / (q : ℂ)) * (partSum (extMul u') N - partSum (extMul u') (N / q))) := by
      linear_combination hid
    calc (1 - z / (q : ℂ)) * (1 / (Real.log (N : ℝ) : ℂ) * partSum (extMul u') N)
        = (1 / (Real.log (N : ℝ) : ℂ)) * ((1 - z / (q : ℂ)) * partSum (extMul u') N) := by ring
      _ = (1 / (Real.log (N : ℝ) : ℂ)) * ((1 - 1 / (q : ℂ)) * partSum (extMul u) N +
          ((1 / (q : ℂ)) * (partSum (extMul u) N - partSum (extMul u) (N / q)) -
           (z / (q : ℂ)) * (partSum (extMul u') N - partSum (extMul u') (N / q)))) := by rw [halg]
      _ = (1 - 1 / (q : ℂ)) * (1 / (Real.log (N : ℝ) : ℂ) * partSum (extMul u) N) +
          (1 / (Real.log (N : ℝ) : ℂ)) *
            ((1 / (q : ℂ)) * (partSum (extMul u) N - partSum (extMul u) (N / q)) -
             (z / (q : ℂ)) * (partSum (extMul u') N - partSum (extMul u') (N / q))) := by ring
  unfold eulerFactor
  apply mul_left_cancel₀ hden_ne
  calc (1 - z / (q : ℂ)) * ((1 - 1 / (q : ℂ)) / (1 - z / (q : ℂ)) *
          OMA.S_mo_334464.logAvg (extMul u) N + (1 - z / (q : ℂ))⁻¹ * err N)
      = (1 - 1 / (q : ℂ)) * OMA.S_mo_334464.logAvg (extMul u) N + err N := by
        field_simp [hden_ne]
    _ = (1 - z / (q : ℂ)) * OMA.S_mo_334464.logAvg (extMul u') N := hrel.symm

lemma tendsto_logAvg_finSupp (S : Finset ℕ) :
    ∀ (u : ℕ → ℂ),
      (∀ p, p.Prime → ‖u p‖ = 1) →
      (∀ p ∈ S, p.Prime) →
      (∀ p, p.Prime → p ∉ S → u p = 1) →
      Tendsto (OMA.S_mo_334464.logAvg (extMul u)) atTop
        (𝓝 (∏ p ∈ S, eulerFactor p (u p))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro u _ _ hu_one
    rw [Finset.prod_empty]
    refine tendsto_logAvg_const_one.congr fun N => ?_
    simp only [OMA.S_mo_334464.logAvg]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [extMul_one (fun p hp => hu_one p hp (by simp)) hn.1]
  | @insert q S hqS ih =>
    intro u hu hSprime hu_one
    have hq : q.Prime := hSprime q (Finset.mem_insert_self q S)
    let u₀ : ℕ → ℂ := fun p => if p = q then 1 else u p
    have hu₀_norm : ∀ p, p.Prime → ‖u₀ p‖ = 1 := by
      intro p hp
      by_cases hpq : p = q
      · simp [u₀, hpq]
      · simp [u₀, hpq, hu p hp]
    have hu₀_one : ∀ p, p.Prime → p ∉ S → u₀ p = 1 := by
      intro p hp hpS
      by_cases hpq : p = q
      · simp [u₀, hpq]
      · simp only [u₀, hpq, ↓reduceIte]
        exact hu_one p hp (by simp [hpq, hpS])
    have hih := ih u₀ hu₀_norm (fun p hp => hSprime p (Finset.mem_insert_of_mem hp)) hu₀_one
    have hprod_eq : ∏ p ∈ S, eulerFactor p (u₀ p) = ∏ p ∈ S, eulerFactor p (u p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpq : p ≠ q := fun h => hqS (h ▸ hp)
      simp [u₀, hpq]
    rw [hprod_eq] at hih
    have hstep := tendsto_logAvg_step hu₀_norm hq (by simp [u₀]) (hu q hq) hih
    rw [Finset.prod_insert hqS]
    refine hstep.congr fun N => ?_
    have heq_u : (fun p => if p = q then u q else u₀ p) = u := by
      funext p
      by_cases hpq : p = q <;> simp [u₀, hpq]
    rw [heq_u]

/-- Prime reciprocal sums over `Ioc A B` are unbounded. -/
lemma exists_prime_sum_ge (A : ℕ) (M : ℝ) :
    ∃ B : ℕ, A < B ∧ M ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)) := by
  by_contra h
  push Not at h
  let C : ℝ := max M 0 + ∑ p ∈ (Finset.range (A + 1)).filter Nat.Prime, (1 / (p : ℝ))
  have hsumm : Summable (fun p : Nat.Primes => (1 / (p : ℝ))) := by
    refine summable_of_sum_le (c := C) (fun p => by positivity) (fun s => ?_)
    let B : ℕ := max (A + 1) (s.sup (fun p => (p : ℕ)) + 1)
    have hAB : A < B := by omega
    have hs_sub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆
        (Finset.range (A + 1)).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨p, hp, rfl⟩ := hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      by_cases hle : (p : ℕ) ≤ A
      · left; exact ⟨by omega, p.prop⟩
      · right
        have hsup : (p : ℕ) ≤ s.sup (fun p => (p : ℕ)) := Finset.le_sup hp
        exact ⟨⟨by omega, by omega⟩, p.prop⟩
    have hsum_eq : ∑ p ∈ s, (1 / (p : ℝ)) =
        ∑ n ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (1 / (n : ℝ)) := by
      rw [Finset.sum_image]
      intro p _ q _ hpq
      exact Subtype.ext hpq
    rw [hsum_eq]
    have hle1 : ∑ n ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (1 / (n : ℝ)) ≤
        ∑ n ∈ (Finset.range (A + 1)).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime,
          (1 / (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ => by positivity)
    have hdisj : Disjoint ((Finset.range (A + 1)).filter Nat.Prime)
        ((Finset.Ioc A B).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2
      omega
    have hle2 : ∑ n ∈ (Finset.range (A + 1)).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime,
          (1 / (n : ℝ)) =
        (∑ n ∈ (Finset.range (A + 1)).filter Nat.Prime, (1 / (n : ℝ))) +
        (∑ n ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (n : ℝ))) :=
      Finset.sum_union hdisj
    have hlt : ∑ n ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (n : ℝ)) < M := h B hAB
    linarith [le_max_left M 0]
  exact Nat.Primes.not_summable_one_div hsumm

/-- Pick a finite block of primes `(A, B]` whose `θ`-weighted reciprocal sum hits `[π, π + θ/A]`. -/
lemma exists_prime_block (A : ℕ) (hA : 1 ≤ A) (θ : ℝ) (hθ : 0 < θ) :
    ∃ B : ℕ, A < B ∧
      Real.pi ≤ θ * ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)) ∧
      θ * ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)) ≤ Real.pi + θ / (A : ℝ) := by
  classical
  let P : ℕ → ℝ := fun B => ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ))
  have hex : ∃ B : ℕ, Real.pi / θ ≤ P B := by
    obtain ⟨B, _, hB⟩ := exists_prime_sum_ge A (Real.pi / θ)
    exact ⟨B, hB⟩
  let B := Nat.find hex
  have hB_ge : Real.pi / θ ≤ P B := Nat.find_spec hex
  have hAB : A < B := by
    by_contra hle
    have hPB : P B = 0 := by
      simp [P, Finset.Ioc_eq_empty (by omega : ¬ A < B)]
    have hpos : 0 < Real.pi / θ := div_pos Real.pi_pos hθ
    linarith
  have hprev : P (B - 1) < Real.pi / θ := by
    have hlt : B - 1 < B := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)
  have hstep : P B ≤ P (B - 1) + 1 / (B : ℝ) := by
    have hIoc : Finset.Ioc A B = insert B (Finset.Ioc A (B - 1)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : B ∉ (Finset.Ioc A (B - 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    dsimp only [P]
    rw [hIoc, Finset.filter_insert]
    split_ifs
    · rw [Finset.sum_insert hnotmem]
      linarith
    · have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
      linarith
  have hinv_le : 1 / (B : ℝ) ≤ 1 / (A : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB.le)
  refine ⟨B, hAB, ?_, ?_⟩
  · exact (div_le_iff₀' hθ).mp hB_ge
  · have h1 : P B ≤ Real.pi / θ + 1 / (A : ℝ) := by linarith
    calc θ * P B ≤ θ * (Real.pi / θ + 1 / (A : ℝ)) := by gcongr
      _ = Real.pi + θ / (A : ℝ) := by field_simp [hθ.ne']

/-- Telescoping product bound for factors in the unit disk. -/
lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hprod_a : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun i _ => norm_nonneg _)
        (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hbx : ‖b x‖ ≤ 1 := hb x (Finset.mem_insert_self x s)
    calc ‖a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i‖
        = ‖(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := by ring_nf
      _ ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ :=
          norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * 1 + 1 * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by gcongr
      _ ≤ ‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖ := by
          have := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
                     (fun i hi => hb i (Finset.mem_insert_of_mem hi))
          linarith

lemma norm_eulerFactor_le_one {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖eulerFactor p z‖ ≤ 1 := by
  unfold eulerFactor
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1 : ‖(1 : ℂ) - 1 / (p : ℂ)‖ = 1 - 1 / (p : ℝ) := by
    have heq : (1 : ℂ) - 1 / (p : ℂ) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
    linarith
  have h2 : 1 - 1 / (p : ℝ) ≤ ‖(1 : ℂ) - z / (p : ℂ)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z / (p : ℂ))
    rw [norm_one, norm_div, hz, Complex.norm_natCast] at htri
    exact htri
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) hp_real
    linarith
  rw [norm_div, h1]
  exact (div_le_one (lt_of_lt_of_le hpos h2)).mpr h2

lemma norm_eulerFactor_sub_exp_le {A p : ℕ} (hA : 100 ≤ A) (hAp : A < p)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 10) :
    ‖eulerFactor p (Complex.exp ((θ : ℂ) * Complex.I)) -
      Complex.exp (((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * (θ + 3 / (A : ℝ)) * (θ / (p : ℝ)) := by
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let w : ℂ := Complex.exp (((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I)
  have hp_real : (100 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 100 < p)
  have hA_real : (100 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hAp_real : (A : ℝ) < (p : ℝ) := by exact_mod_cast hAp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hden_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - z / (p : ℂ)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z / (p : ℂ))
    rw [norm_one, norm_div, hz_norm, Complex.norm_natCast] at htri
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hden_ne : (1 : ℂ) - z / (p : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden_ge
    linarith
  let δz : ℂ := z - 1 - (θ : ℂ) * Complex.I
  let δw : ℂ := w - 1 - ((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I
  have hnorm_θI : ‖(θ : ℂ) * Complex.I‖ = θ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ0, Complex.norm_I, mul_one]
  have hnorm_θpI : ‖((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I‖ = θ / (p : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hθ0 hp_pos.le),
        Complex.norm_I, mul_one]
  have hδz : ‖δz‖ ≤ θ ^ 2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := (θ : ℂ) * Complex.I) (by rw [hnorm_θI]; linarith)
    rwa [hnorm_θI] at h
  have hθp_le1 : θ / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]; linarith
  have hδw : ‖δw‖ ≤ (θ / (p : ℝ)) ^ 2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := ((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I)
      (by rw [hnorm_θpI]; exact hθp_le1)
    rwa [hnorm_θpI] at h
  have hw1 : ‖w - 1‖ ≤ 2 * (θ / (p : ℝ)) := by
    have heq : w - 1 = δw + ((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I := by dsimp [δw]; ring
    rw [heq]
    calc ‖δw + ((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖δw‖ + ‖((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ (θ / (p : ℝ)) ^ 2 + θ / (p : ℝ) := by rw [hnorm_θpI]; linarith
      _ ≤ θ / (p : ℝ) + θ / (p : ℝ) := by
          have : (θ / (p : ℝ)) ^ 2 ≤ θ / (p : ℝ) := by
            nlinarith [div_nonneg hθ0 hp_pos.le]
          linarith
      _ = 2 * (θ / (p : ℝ)) := by ring
  have hnum_id :
      (1 - 1 / (p : ℂ)) - w * (1 - z / (p : ℂ)) =
        -δw + (w - 1) * z / (p : ℂ) + δz / (p : ℂ) := by
    dsimp only [δw, δz]
    push_cast
    field_simp [hp_ne]
    ring
  have hnum_norm :
      ‖(1 - 1 / (p : ℂ)) - w * (1 - z / (p : ℂ))‖ ≤ (θ + 3 / (A : ℝ)) * (θ / (p : ℝ)) := by
    rw [hnum_id]
    have h1 : ‖-δw + (w - 1) * z / (p : ℂ) + δz / (p : ℂ)‖ ≤
        ‖δw‖ + ‖w - 1‖ * ‖z‖ / (p : ℝ) + ‖δz‖ / (p : ℝ) := by
      calc ‖-δw + (w - 1) * z / (p : ℂ) + δz / (p : ℂ)‖
          ≤ ‖-δw + (w - 1) * z / (p : ℂ)‖ + ‖δz / (p : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖-δw‖ + ‖(w - 1) * z / (p : ℂ)‖) + ‖δz / (p : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ = ‖δw‖ + ‖w - 1‖ * ‖z‖ / (p : ℝ) + ‖δz‖ / (p : ℝ) := by
            rw [norm_neg, norm_div, norm_mul, norm_div, Complex.norm_natCast]
    have h2 : ‖δw‖ + ‖w - 1‖ * ‖z‖ / (p : ℝ) + ‖δz‖ / (p : ℝ) ≤
        (θ / (p : ℝ)) ^ 2 + (2 * (θ / (p : ℝ))) * 1 / (p : ℝ) + θ ^ 2 / (p : ℝ) := by
      rw [hz_norm]
      gcongr
    have h3 : (θ / (p : ℝ)) ^ 2 + (2 * (θ / (p : ℝ))) * 1 / (p : ℝ) + θ ^ 2 / (p : ℝ) =
        (θ + (θ + 2) / (p : ℝ)) * (θ / (p : ℝ)) := by
      field_simp [hp_pos.ne']
      ring
    have h4 : (θ + 2) / (p : ℝ) ≤ 3 / (A : ℝ) := by
      have hnum_le : θ + 2 ≤ 3 := by linarith
      calc (θ + 2) / (p : ℝ) ≤ 3 / (p : ℝ) := by gcongr
        _ ≤ 3 / (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) hA_pos hAp_real.le
    calc ‖-δw + (w - 1) * z / (p : ℂ) + δz / (p : ℂ)‖
        ≤ (θ + (θ + 2) / (p : ℝ)) * (θ / (p : ℝ)) := by linarith
      _ ≤ (θ + 3 / (A : ℝ)) * (θ / (p : ℝ)) := by gcongr
  have hquot : eulerFactor p z - w =
      ((1 - 1 / (p : ℂ)) - w * (1 - z / (p : ℂ))) / (1 - z / (p : ℂ)) := by
    unfold eulerFactor
    rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
  change ‖eulerFactor p z - w‖ ≤ 2 * (θ + 3 / (A : ℝ)) * (θ / (p : ℝ))
  rw [hquot, norm_div]
  calc ‖(1 - 1 / (p : ℂ)) - w * (1 - z / (p : ℂ))‖ / ‖(1 : ℂ) - z / (p : ℂ)‖
      ≤ ((θ + 3 / (A : ℝ)) * (θ / (p : ℝ))) / (1 / 2) := by
        apply div_le_div₀ (by positivity) hnum_norm (by norm_num) hden_ge
    _ = 2 * (θ + 3 / (A : ℝ)) * (θ / (p : ℝ)) := by ring

lemma norm_blockProd_sub_neg_one {A B : ℕ} (hA : 100 ≤ A) (hAB : A < B)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hlo : Real.pi ≤ θ * ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)))
    (hhi : θ * ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)) ≤ Real.pi + θ / (A : ℝ)) :
    ‖(∏ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        eulerFactor p (Complex.exp ((θ : ℂ) * Complex.I))) - (-1)‖ ≤
      8 * θ + 25 / (A : ℝ) := by
  let P := (Finset.Ioc A B).filter Nat.Prime
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let s : ℝ := θ * ∑ p ∈ P, (1 / (p : ℝ))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hA_ge : (100 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hprod_exp :
      (∏ p ∈ P, Complex.exp (((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((s : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    dsimp only [s]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have htele :
      ‖(∏ p ∈ P, eulerFactor p z) - Complex.exp ((s : ℂ) * Complex.I)‖ ≤
        2 * (θ + 3 / (A : ℝ)) * s := by
    rw [← hprod_exp]
    calc ‖(∏ p ∈ P, eulerFactor p z) -
            (∏ p ∈ P, Complex.exp (((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I))‖
        ≤ ∑ p ∈ P, ‖eulerFactor p z - Complex.exp (((θ / (p : ℝ) : ℝ) : ℂ) * Complex.I)‖ := by
          refine norm_prod_sub_prod_le P _ _ ?_ ?_
          · intro p hp
            have hpp : p.Prime := (Finset.mem_filter.mp hp).2
            exact norm_eulerFactor_le_one hpp.two_le (Complex.norm_exp_ofReal_mul_I θ)
          · intro p _
            exact (Complex.norm_exp_ofReal_mul_I (θ / (p : ℝ))).le
      _ ≤ ∑ p ∈ P, 2 * (θ + 3 / (A : ℝ)) * (θ / (p : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hAp : A < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact norm_eulerFactor_sub_exp_le hA hAp hθ0.le hθ1
      _ = 2 * (θ + 3 / (A : ℝ)) * s := by
          dsimp only [s]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
  have hexp_diff : ‖Complex.exp ((s : ℂ) * Complex.I) - (-1)‖ ≤ θ / (A : ℝ) := by
    have heq : Complex.exp ((s : ℂ) * Complex.I) - (-1) =
        -(Complex.exp (Complex.I * ((s - Real.pi : ℝ) : ℂ)) - 1) := by
      have hmul : Complex.exp (Complex.I * ((s - Real.pi : ℝ) : ℂ)) =
          Complex.exp ((s : ℂ) * Complex.I) * Complex.exp (-((Real.pi : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hmul, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    rw [heq, norm_neg]
    calc ‖Complex.exp (Complex.I * ((s - Real.pi : ℝ) : ℂ)) - 1‖
        ≤ ‖s - Real.pi‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = s - Real.pi := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ θ / (A : ℝ) := by linarith
  have hs_le4 : s ≤ 4 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hθA : θ / (A : ℝ) ≤ 1 / 10 := by
      rw [div_le_iff₀ hA_pos]
      nlinarith
    have hs_hi : s ≤ Real.pi + θ / (A : ℝ) := hhi
    linarith
  have hθA_le : θ / (A : ℝ) ≤ 1 / (A : ℝ) := by gcongr; linarith
  calc ‖(∏ p ∈ P, eulerFactor p z) - (-1)‖
      = ‖((∏ p ∈ P, eulerFactor p z) - Complex.exp ((s : ℂ) * Complex.I)) +
          (Complex.exp ((s : ℂ) * Complex.I) - (-1))‖ := by ring_nf
    _ ≤ ‖(∏ p ∈ P, eulerFactor p z) - Complex.exp ((s : ℂ) * Complex.I)‖ +
        ‖Complex.exp ((s : ℂ) * Complex.I) - (-1)‖ := norm_add_le _ _
    _ ≤ 2 * (θ + 3 / (A : ℝ)) * s + θ / (A : ℝ) := add_le_add htele hexp_diff
    _ ≤ 2 * (θ + 3 / (A : ℝ)) * 4 + 1 / (A : ℝ) := by
        have hnonneg : 0 ≤ 2 * (θ + 3 / (A : ℝ)) := by positivity
        nlinarith
    _ = 8 * θ + 25 / (A : ℝ) := by ring

/-- Block angle `θ_k = 1 / (200 * 2^k)`. -/
noncomputable def theta (k : ℕ) : ℝ := 1 / (200 * (2 : ℝ) ^ k)

/-- Bundled inductive stage `k` of the oscillating counterexample. -/
structure Stage (k : ℕ) where
  A : ℕ
  u : ℕ → ℂ
  S : Finset ℕ
  hA : 1000 * 2 ^ k ≤ A
  hu_norm : ∀ p, p.Prime → ‖u p‖ = 1
  hS_prime : ∀ p ∈ S, p.Prime
  hS_le : ∀ p ∈ S, p ≤ A
  hu_one : ∀ p, p.Prime → p ∉ S → u p = 1
  hprod : ‖(∏ p ∈ S, eulerFactor p (u p)) - (-1 : ℂ) ^ k‖ ≤
            ∑ j ∈ Finset.range k, (8 * theta j + 25 / (1000 * (2 : ℝ) ^ j))
  hclose : ‖OMA.S_mo_334464.logAvg (extMul u) A - (∏ p ∈ S, eulerFactor p (u p))‖ < 1 / 4

noncomputable def stageZero : Stage 0 := by
  have ht : Tendsto (OMA.S_mo_334464.logAvg (extMul (fun _ => 1))) atTop (𝓝 1) := by
    have h := tendsto_logAvg_finSupp ∅ (fun _ => 1) (fun _ _ => by simp) (fun _ h => by simp at h)
      (fun _ _ _ => rfl)
    simpa using h
  rw [Metric.tendsto_atTop] at ht
  have hex : ∃ A : ℕ, 1000 ≤ A ∧ ‖OMA.S_mo_334464.logAvg (extMul (fun _ => 1)) A - 1‖ < 1 / 4 := by
    obtain ⟨N, hN⟩ := ht (1 / 4) (by norm_num)
    refine ⟨max N 1000, le_max_right _ _, ?_⟩
    simpa [dist_eq_norm] using hN (max N 1000) (le_max_left _ _)
  exact
    { A := Classical.choose hex
      u := fun _ => 1
      S := ∅
      hA := by simpa using (Classical.choose_spec hex).1
      hu_norm := fun _ _ => norm_one
      hS_prime := fun _ h => by simp at h
      hS_le := fun _ h => by simp at h
      hu_one := fun _ _ _ => rfl
      hprod := by simp
      hclose := by simpa using (Classical.choose_spec hex).2 }

lemma exists_nextStage {k : ℕ} (st : Stage k) :
    ∃ st' : Stage (k + 1), st.A < st'.A ∧ ∀ p ≤ st.A, st'.u p = st.u p := by
  classical
  have hθ_pos : 0 < theta k := by unfold theta; positivity
  have hθ_le : theta k ≤ 1 / 10 := by
    unfold theta
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hA100 : 100 ≤ st.A := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have := st.hA
    omega
  obtain ⟨B, hAB, hlo, hhi⟩ := exists_prime_block st.A (by omega) (theta k) hθ_pos
  let P : Finset ℕ := (Finset.Ioc st.A B).filter Nat.Prime
  let S' : Finset ℕ := st.S ∪ P
  let u' : ℕ → ℂ := fun p => if p ∈ P then Complex.exp ((theta k : ℂ) * Complex.I) else st.u p
  have hdisj : Disjoint st.S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    have hle : p ≤ st.A := st.hS_le p hpS
    have hgt : st.A < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1
    omega
  have hu'_norm : ∀ p, p.Prime → ‖u' p‖ = 1 := by
    intro p hp
    dsimp only [u']
    split_ifs
    · exact Complex.norm_exp_ofReal_mul_I (theta k)
    · exact st.hu_norm p hp
  have hS'_prime : ∀ p ∈ S', p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact st.hS_prime p h
    · exact (Finset.mem_filter.mp h).2
  have hu'_one : ∀ p, p.Prime → p ∉ S' → u' p = 1 := by
    intro p hp hpS'
    have hpS : p ∉ st.S := fun h => hpS' (Finset.mem_union_left P h)
    have hpP : p ∉ P := fun h => hpS' (Finset.mem_union_right st.S h)
    simp [u', hpP, st.hu_one p hp hpS]
  have hprod_split :
      ∏ p ∈ S', eulerFactor p (u' p) =
        (∏ p ∈ st.S, eulerFactor p (st.u p)) *
        (∏ p ∈ P, eulerFactor p (Complex.exp ((theta k : ℂ) * Complex.I))) := by
    rw [Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      have hpP : p ∉ P := Finset.disjoint_left.mp hdisj hp
      simp [u', hpP]
    · apply Finset.prod_congr rfl
      intro p hp
      simp [u', hp]
  have hprod_bound :
      ‖(∏ p ∈ S', eulerFactor p (u' p)) - (-1 : ℂ) ^ (k + 1)‖ ≤
        ∑ j ∈ Finset.range (k + 1), (8 * theta j + 25 / (1000 * (2 : ℝ) ^ j)) := by
    rw [hprod_split, Finset.sum_range_succ, pow_succ]
    let L : ℂ := ∏ p ∈ st.S, eulerFactor p (st.u p)
    let M : ℂ := ∏ p ∈ P, eulerFactor p (Complex.exp ((theta k : ℂ) * Complex.I))
    have hL_norm : ‖L‖ ≤ 1 := by
      dsimp only [L]
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun p hp =>
        norm_eulerFactor_le_one (st.hS_prime p hp).two_le (st.hu_norm p (st.hS_prime p hp)))
    have hM_bound : ‖M - (-1)‖ ≤ 8 * theta k + 25 / (1000 * (2 : ℝ) ^ k) := by
      have h1 := norm_blockProd_sub_neg_one hA100 hAB hθ_pos hθ_le hlo hhi
      have h2 : (1000 * (2 : ℝ) ^ k) ≤ (st.A : ℝ) := by exact_mod_cast st.hA
      have h3 : 25 / (st.A : ℝ) ≤ 25 / (1000 * (2 : ℝ) ^ k) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
      linarith
    have halg : L * M - (-1 : ℂ) ^ k * (-1) = L * (M - (-1)) + (L - (-1 : ℂ) ^ k) * (-1) := by ring
    change ‖L * M - (-1 : ℂ) ^ k * (-1)‖ ≤ _
    rw [halg]
    calc ‖L * (M - (-1)) + (L - (-1 : ℂ) ^ k) * (-1)‖
        ≤ ‖L * (M - (-1))‖ + ‖(L - (-1 : ℂ) ^ k) * (-1)‖ := norm_add_le _ _
      _ = ‖L‖ * ‖M - (-1)‖ + ‖L - (-1 : ℂ) ^ k‖ * 1 := by rw [norm_mul, norm_mul, norm_neg, norm_one]
      _ ≤ 1 * ‖M - (-1)‖ + ‖L - (-1 : ℂ) ^ k‖ * 1 := by gcongr
      _ ≤ (∑ j ∈ Finset.range k, (8 * theta j + 25 / (1000 * (2 : ℝ) ^ j))) +
          (8 * theta k + 25 / (1000 * (2 : ℝ) ^ k)) := by linarith [st.hprod]
  have ht := tendsto_logAvg_finSupp S' u' hu'_norm hS'_prime hu'_one
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (1 / 4) (by norm_num)
  let A' : ℕ := max N (max (B + 1) (1000 * 2 ^ (k + 1)))
  have hA'_ge_N : N ≤ A' := le_max_left _ _
  have hA'_ge_B : B + 1 ≤ A' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA'_ge_pow : 1000 * 2 ^ (k + 1) ≤ A' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hS'_le : ∀ p ∈ S', p ≤ A' := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · have := st.hS_le p h; omega
    · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2; omega
  have hclose' : ‖OMA.S_mo_334464.logAvg (extMul u') A' - ∏ p ∈ S', eulerFactor p (u' p)‖ < 1 / 4 := by
    simpa [dist_eq_norm] using hN A' hA'_ge_N
  refine ⟨⟨A', u', S', hA'_ge_pow, hu'_norm, hS'_prime, hS'_le, hu'_one, hprod_bound, hclose'⟩,
          by dsimp only; omega, ?_⟩
  intro p hp
  have hpP : p ∉ P := by
    simp only [P, Finset.mem_filter, Finset.mem_Ioc]
    omega
  simp [u', hpP]

noncomputable def nextStage {k : ℕ} (st : Stage k) : Stage (k + 1) :=
  Classical.choose (exists_nextStage st)

lemma nextStage_A_gt {k : ℕ} (st : Stage k) : st.A < (nextStage st).A :=
  (Classical.choose_spec (exists_nextStage st)).1

lemma nextStage_u_eq {k : ℕ} (st : Stage k) {p : ℕ} (hp : p ≤ st.A) :
    (nextStage st).u p = st.u p :=
  (Classical.choose_spec (exists_nextStage st)).2 p hp

noncomputable def seq : (k : ℕ) → Stage k
  | 0 => stageZero
  | k + 1 => nextStage (seq k)

lemma seq_A_strictMono : StrictMono (fun k => (seq k).A) :=
  strictMono_nat_of_lt_succ (fun k => nextStage_A_gt (seq k))

lemma seq_u_agree : ∀ {k m : ℕ}, k ≤ m → ∀ p ≤ (seq k).A, (seq m).u p = (seq k).u p := by
  intro k m hkm
  induction hkm with
  | refl => intro p _; rfl
  | @step m hkm ih =>
    intro p hp
    have hle : (seq k).A ≤ (seq m).A := seq_A_strictMono.monotone hkm
    rw [seq, nextStage_u_eq (seq m) (hp.trans hle), ih p hp]

noncomputable def uFinal (p : ℕ) : ℂ := (seq p).u p

lemma uFinal_norm (p : ℕ) (hp : p.Prime) : ‖uFinal p‖ = 1 :=
  (seq p).hu_norm p hp

lemma uFinal_eq_seq (k p : ℕ) (hp : p ≤ (seq k).A) : uFinal p = (seq k).u p := by
  dsimp only [uFinal]
  have hpA : p ≤ (seq p).A := by
    have h1 : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
    have h2 := (seq p).hA
    omega
  rcases le_total p k with hpk | hkp
  · exact (seq_u_agree hpk p hpA).symm
  · exact seq_u_agree hkp p hp

lemma geom_error_bound (k : ℕ) :
    ∑ j ∈ Finset.range k, (8 * theta j + 25 / (1000 * (2 : ℝ) ^ j)) < 1 / 4 := by
  have hterm : ∀ j, 8 * theta j + 25 / (1000 * (2 : ℝ) ^ j) = (65 / 1000 : ℝ) * (1 / 2 : ℝ) ^ j := by
    intro j
    unfold theta
    rw [one_div_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hsimp : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k := by ring
    rw [hsimp]
    linarith
  linarith

lemma logAvg_uFinal_close (k : ℕ) :
    ‖OMA.S_mo_334464.logAvg (extMul uFinal) (seq k).A - (-1 : ℂ) ^ k‖ < 1 / 2 := by
  have heq : OMA.S_mo_334464.logAvg (extMul uFinal) (seq k).A =
      OMA.S_mo_334464.logAvg (extMul (seq k).u) (seq k).A := by
    simp only [OMA.S_mo_334464.logAvg]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [extMul_eq_of_eq_on_le (fun p hp _ => uFinal_eq_seq k p hp) hn.2]
  rw [heq]
  let L := ∏ p ∈ (seq k).S, eulerFactor p ((seq k).u p)
  calc ‖OMA.S_mo_334464.logAvg (extMul (seq k).u) (seq k).A - (-1 : ℂ) ^ k‖
      = ‖(OMA.S_mo_334464.logAvg (extMul (seq k).u) (seq k).A - L) + (L - (-1 : ℂ) ^ k)‖ := by
        ring_nf
    _ ≤ ‖OMA.S_mo_334464.logAvg (extMul (seq k).u) (seq k).A - L‖ + ‖L - (-1 : ℂ) ^ k‖ :=
        norm_add_le _ _
    _ < 1 / 4 + 1 / 4 := by
        have h1 := (seq k).hclose
        have h2 := lt_of_le_of_lt (seq k).hprod (geom_error_bound k)
        linarith
    _ = 1 / 2 := by norm_num

end MO334464Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334464.main) := by
  intro hmain
  let f : ℕ → ℂ := MO334464Disproof.extMul MO334464Disproof.uFinal
  have hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n :=
    fun _ _ hm hn => MO334464Disproof.extMul_mul MO334464Disproof.uFinal hm hn
  have hnorm : ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1 :=
    fun _ hn => MO334464Disproof.norm_extMul MO334464Disproof.uFinal_norm hn
  obtain ⟨L, hL⟩ := hmain f hmul hnorm
  have hsub : Filter.Tendsto (fun k => OMA.S_mo_334464.logAvg f (MO334464Disproof.seq k).A)
      Filter.atTop (nhds L) :=
    hL.comp MO334464Disproof.seq_A_strictMono.tendsto_atTop
  rw [Metric.tendsto_atTop] at hsub
  obtain ⟨K, hK⟩ := hsub (1 / 2) (by norm_num)
  have heven_L : ‖OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K)).A - L‖ < 1 / 2 := by
    simpa [dist_eq_norm] using hK (2 * K) (by omega)
  have hodd_L : ‖OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K + 1)).A - L‖ < 1 / 2 := by
    simpa [dist_eq_norm] using hK (2 * K + 1) (by omega)
  have heven_1 : ‖OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K)).A - 1‖ < 1 / 2 := by
    have h := MO334464Disproof.logAvg_uFinal_close (2 * K)
    simpa [f, pow_mul] using h
  have hodd_neg1 : ‖OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K + 1)).A - (-1)‖ < 1 / 2 := by
    have h := MO334464Disproof.logAvg_uFinal_close (2 * K + 1)
    simpa [f, pow_succ, pow_mul] using h
  have hL1 : ‖L - 1‖ < 1 := by
    calc ‖L - 1‖
        = ‖(OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K)).A - 1) -
            (OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K)).A - L)‖ := by ring_nf
      _ ≤ ‖OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K)).A - 1‖ +
          ‖OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K)).A - L‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add heven_1 heven_L
      _ = 1 := by norm_num
  have hLneg1 : ‖L - (-1)‖ < 1 := by
    calc ‖L - (-1)‖
        = ‖(OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K + 1)).A - (-1)) -
            (OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K + 1)).A - L)‖ := by ring_nf
      _ ≤ ‖OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K + 1)).A - (-1)‖ +
          ‖OMA.S_mo_334464.logAvg f (MO334464Disproof.seq (2 * K + 1)).A - L‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hodd_neg1 hodd_L
      _ = 1 := by norm_num
  have h2 : (2 : ℝ) < 2 := by
    have hnorm2 : ‖(1 : ℂ) - (-1)‖ = 2 := by norm_num
    calc (2 : ℝ) = ‖(1 : ℂ) - (-1)‖ := hnorm2.symm
      _ = ‖(L - (-1)) - (L - 1)‖ := by ring_nf
      _ ≤ ‖L - (-1)‖ + ‖L - 1‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add hLneg1 hL1
      _ = 2 := by norm_num
  exact lt_irrefl _ h2
