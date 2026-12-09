import OMAStatements.S_mo_418747

/-- Elementary real estimate: for `0 ≤ t ≤ R` the quantity `t (1 - t^2/R^2)^(2N)` is at most
`R δ` for a suitable `N`. -/
lemma mo418747_real_bound (R δ : ℝ) (hR : 0 < R) (hδ0 : 0 < δ) :
    ∃ N : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ R → t * ((1 - t ^ 2 / R ^ 2) ^ N) ^ 2 ≤ R * δ := by
  have hq1 : 1 - δ ^ 2 < 1 := by nlinarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ0 hq1
  refine ⟨N, fun t ht0 htR => ?_⟩
  have hR2 : 0 < R ^ 2 := by positivity
  have htt : t ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one hR2]
    exact pow_le_pow_left₀ ht0 htR 2
  have hq0 : 0 ≤ 1 - t ^ 2 / R ^ 2 := by linarith
  have hqle : 1 - t ^ 2 / R ^ 2 ≤ 1 := by
    have : 0 ≤ t ^ 2 / R ^ 2 := by positivity
    linarith
  have hpow0 : 0 ≤ (1 - t ^ 2 / R ^ 2) ^ N := pow_nonneg hq0 N
  have hpow1 : (1 - t ^ 2 / R ^ 2) ^ N ≤ 1 := pow_le_one₀ hq0 hqle
  have hsq1 : ((1 - t ^ 2 / R ^ 2) ^ N) ^ 2 ≤ 1 := pow_le_one₀ hpow0 hpow1
  have hsq0 : 0 ≤ ((1 - t ^ 2 / R ^ 2) ^ N) ^ 2 := by positivity
  by_cases hcase : t ≤ R * δ
  · calc t * ((1 - t ^ 2 / R ^ 2) ^ N) ^ 2 ≤ t * 1 := mul_le_mul_of_nonneg_left hsq1 ht0
      _ ≤ R * δ := by linarith
  · push Not at hcase
    have hδt : δ ≤ t / R := by
      rw [le_div_iff₀ hR]
      linarith
    have hδ2 : δ ^ 2 ≤ t ^ 2 / R ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ hδ0.le hδt 2
    have hqδ : 1 - t ^ 2 / R ^ 2 ≤ 1 - δ ^ 2 := by linarith
    have hpowδ : (1 - t ^ 2 / R ^ 2) ^ N ≤ (1 - δ ^ 2) ^ N := pow_le_pow_left₀ hq0 hqδ N
    have hsqle : ((1 - t ^ 2 / R ^ 2) ^ N) ^ 2 ≤ δ := by
      calc ((1 - t ^ 2 / R ^ 2) ^ N) ^ 2 = (1 - t ^ 2 / R ^ 2) ^ N * (1 - t ^ 2 / R ^ 2) ^ N := by
            ring
        _ ≤ (1 - t ^ 2 / R ^ 2) ^ N * 1 := mul_le_mul_of_nonneg_left hpow1 hpow0
        _ ≤ δ := by linarith
    calc t * ((1 - t ^ 2 / R ^ 2) ^ N) ^ 2 ≤ R * δ := mul_le_mul htR hsqle hsq0 hR.le

theorem OMA.solution : type_of% @OMA.S_mo_418747.main := by
  intro A _ s _ hsc hss M I _ _ hIM hIc hIl hIr x hx y hy z hz
  -- the positive element a = y* y
  obtain ⟨a, ha⟩ : ∃ a : A, a = star y * y := ⟨_, rfl⟩
  have haSA : IsSelfAdjoint a := by rw [ha]; exact IsSelfAdjoint.star_mul_self y
  have hyM : y ∈ M := hIM hy
  -- Step 1: w a^2 ∈ I for every w ∈ M
  have key1 : ∀ w ∈ M, w * (a * a) ∈ I := by
    intro w hw
    have h1 : w * star y * y * s ∈ I := hIr w hw y hyM y hy
    have h2 : w * star y * y * s * star y * y * s ∈ I := hIr _ (hIM h1) y hyM y hy
    have e : w * star y * y * s * star y * y * s = w * (a * a) := by
      calc w * star y * y * s * star y * y * s
          = w * star y * y * (s * star y) * y * s := by simp only [mul_assoc]
        _ = w * star y * y * (star y * s) * y * s := by rw [hsc]
        _ = w * star y * y * star y * (s * y) * s := by simp only [mul_assoc]
        _ = w * star y * y * star y * (y * s) * s := by rw [hsc]
        _ = w * star y * y * star y * y * (s * s) := by simp only [mul_assoc]
        _ = w * (a * a) := by rw [hss, mul_one, ha]; simp only [mul_assoc]
    rw [← e]
    exact h2
  -- the scale
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖a‖ + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (R ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : A, E = 1 - c • (a * a) := ⟨_, rfl⟩
  -- Step 2: w (1 - E^n) ∈ I for every w ∈ M
  have key2 : ∀ n : ℕ, ∀ w ∈ M, w * (1 - E ^ n) ∈ I := by
    intro n
    induction n with
    | zero =>
      intro w _
      simp
    | succ n ih =>
      intro w hw
      have e : w * (1 - E ^ (n + 1)) =
          w * (1 - E ^ n) + c • (w * (a * a) - w * (1 - E ^ n) * (a * a)) := by
        rw [pow_succ, hEdef]
        simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_sub, mul_assoc]
        abel
      rw [e]
      refine I.add_mem (ih w hw) (Submodule.smul_of_tower_mem I c (I.sub_mem (key1 w hw) ?_))
      exact key1 _ (hIM (ih w hw))
  -- Step 3: x (1 - E^n) y* z s ∈ I
  have key3 : ∀ n : ℕ, x * (1 - E ^ n) * star y * z * s ∈ I := fun n =>
    hIl _ (key2 n x hx) y hyM z hz
  -- functional calculus description of E
  have hE : E = cfc (fun t : ℝ => 1 - c * t ^ 2) a := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => c * t ^ 2) a (by fun_prop) (by fun_prop),
      cfc_const_one ℝ a haSA, cfc_const_mul c (fun t : ℝ => t ^ 2) a (by fun_prop),
      cfc_pow_id a 2 haSA, hEdef, sq]
  have hEn : ∀ n : ℕ, E ^ n = cfc (fun t : ℝ => (1 - c * t ^ 2) ^ n) a := by
    intro n
    rw [cfc_pow (fun t : ℝ => 1 - c * t ^ 2) n a (by fun_prop) haSA, ← hE]
  have hEnSA : ∀ n : ℕ, IsSelfAdjoint (E ^ n) := by
    intro n
    rw [hEn n]
    exact cfc_predicate _ a
  have hEaE : ∀ n : ℕ, E ^ n * a * E ^ n =
      cfc (fun t : ℝ => (1 - c * t ^ 2) ^ n * t * (1 - c * t ^ 2) ^ n) a := by
    intro n
    rw [cfc_mul (fun t : ℝ => (1 - c * t ^ 2) ^ n * t) (fun t : ℝ => (1 - c * t ^ 2) ^ n) a
        (by fun_prop) (by fun_prop),
      cfc_mul (fun t : ℝ => (1 - c * t ^ 2) ^ n) (fun t : ℝ => t) a (by fun_prop) (by fun_prop),
      cfc_id' ℝ a haSA, ← hEn n]
  -- spectrum of a lies in [0, R]
  have hspec : ∀ t ∈ spectrum ℝ a, 0 ≤ t ∧ t ≤ R := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [ha] at ht
      exact spectrum_star_mul_self_nonneg t ht
    rcases subsingleton_or_nontrivial A with hA | hA
    · exfalso
      rw [spectrum.of_subsingleton] at ht
      exact ht
    · have := spectrum.norm_le_norm_of_mem ht
      rw [Real.norm_eq_abs] at this
      have := le_abs_self t
      linarith
  -- Step 4: the norm estimate ‖E^n y*‖^2 ≤ R δ
  have hnorm : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ‖E ^ N * star y‖ ^ 2 ≤ R * δ := by
    intro δ hδ0
    obtain ⟨N, hN⟩ := mo418747_real_bound R δ hR hδ0
    refine ⟨N, ?_⟩
    have hcs : ‖E ^ N * star y‖ ^ 2 = ‖E ^ N * a * E ^ N‖ := by
      rw [sq, ← CStarRing.norm_self_mul_star, star_mul, star_star, (hEnSA N).star_eq, ha]
      simp only [mul_assoc]
    rw [hcs, hEaE N]
    refine norm_cfc_le (mul_pos hR hδ0).le ?_
    intro t ht
    obtain ⟨ht0, htR⟩ := hspec t ht
    have hval : (1 - c * t ^ 2) ^ N * t * (1 - c * t ^ 2) ^ N =
        t * ((1 - t ^ 2 / R ^ 2) ^ N) ^ 2 := by
      rw [hcdef]
      ring
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
    exact hN t ht0 htR
  -- Step 5: approximation and closedness of I
  suffices hcl : x * star y * z * s ∈ closure (I : Set A) by
    rw [hIc.closure_eq] at hcl
    exact hcl
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ‖x‖ * ‖z‖ * ‖s‖ := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / 2) (ε ^ 2 / (2 * (K ^ 2 * R + 1))) := ⟨_, rfl⟩
  have hKR : 0 ≤ K ^ 2 * R := mul_nonneg (sq_nonneg K) hR.le
  have hden : 0 < 2 * (K ^ 2 * R + 1) := by linarith
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by norm_num) (div_pos hε2 hden)
  obtain ⟨N, hN⟩ := hnorm δ hδ0
  refine ⟨x * (1 - E ^ N) * star y * z * s, key3 N, ?_⟩
  rw [dist_eq_norm]
  have halg : x * star y * z * s - x * (1 - E ^ N) * star y * z * s =
      x * (E ^ N * star y) * z * s := by
    noncomm_ring
  rw [halg]
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ‖E ^ N * star y‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact norm_nonneg _
  have hle : ‖x * (E ^ N * star y) * z * s‖ ≤ K * B := by
    calc ‖x * (E ^ N * star y) * z * s‖ ≤ ‖x * (E ^ N * star y) * z‖ * ‖s‖ := norm_mul_le _ _
      _ ≤ ‖x * (E ^ N * star y)‖ * ‖z‖ * ‖s‖ := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ ‖x‖ * B * ‖z‖ * ‖s‖ := by
          rw [hBdef]
          gcongr
          exact norm_mul_le _ _
      _ = K * B := by rw [hKdef]; ring
  have hδle : δ ≤ ε ^ 2 / (2 * (K ^ 2 * R + 1)) := by rw [hδdef]; exact min_le_right _ _
  have hKRδ : K ^ 2 * R * δ ≤ ε ^ 2 / 2 := by
    have h1 : K ^ 2 * R * δ ≤ (K ^ 2 * R + 1) * δ := by nlinarith
    have h2 : (K ^ 2 * R + 1) * δ ≤ (K ^ 2 * R + 1) * (ε ^ 2 / (2 * (K ^ 2 * R + 1))) :=
      mul_le_mul_of_nonneg_left hδle (by linarith)
    have hne : K ^ 2 * R + 1 ≠ 0 := by linarith
    have h3 : (K ^ 2 * R + 1) * (ε ^ 2 / (2 * (K ^ 2 * R + 1))) = ε ^ 2 / 2 := by
      field_simp
    linarith
  have hKB2 : (K * B) ^ 2 < ε ^ 2 := by
    have : (K * B) ^ 2 = K ^ 2 * B ^ 2 := by ring
    rw [this]
    have h4 : K ^ 2 * B ^ 2 ≤ K ^ 2 * (R * δ) := by
      rw [hBdef]; exact mul_le_mul_of_nonneg_left hN (sq_nonneg K)
    have h5 : 0 < ε ^ 2 := hε2
    nlinarith
  have hKB : K * B < ε := by
    by_contra hcon
    push Not at hcon
    have := pow_le_pow_left₀ hε.le hcon 2
    linarith
  linarith
