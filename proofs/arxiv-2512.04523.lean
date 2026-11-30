import OMAStatements.S_arxiv_2512_04523

open OMA.S_arxiv_2512_04523
open scoped InnerProductSpace

private lemma prox_optimality {n : ℕ} {m : Space n → ℝ} {M : ℝ} {y p : Space n}
    (hm_conv : ConvexOn ℝ Set.univ m) (hM : 0 < M)
    (hmin : ∀ u, m p + M / 2 * ‖p - y‖ ^ 2 ≤ m u + M / 2 * ‖u - y‖ ^ 2)
    (v : Space n) :
    m p - m v ≤ M * ⟪p - y, v - p⟫_ℝ := by
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      m p - m v ≤ M * ⟪p - y, v - p⟫_ℝ + (M / 2 * ‖v - p‖ ^ 2) * t := by
    intro t ht0 ht1
    let u := (1 - t) • p + t • v
    have hconv : m u ≤ (1 - t) * m p + t * m v :=
      hm_conv.2 (Set.mem_univ p) (Set.mem_univ v) (by linarith) (by linarith) (by ring)
    have hu_sub : u - y = (p - y) + t • (v - p) := by
      dsimp only [u]
      module
    have hnorm : ‖u - y‖ ^ 2 = ‖p - y‖ ^ 2 + 2 * t * ⟪p - y, v - p⟫_ℝ + t ^ 2 * ‖v - p‖ ^ 2 := by
      rw [hu_sub, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht0), mul_pow]
      ring
    have hopt := hmin u
    rw [hnorm] at hopt
    have hmul : t * (m p - m v) ≤ t * (M * ⟪p - y, v - p⟫_ℝ + (M / 2 * ‖v - p‖ ^ 2) * t) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (m p - m v) - M * ⟪p - y, v - p⟫_ℝ
  have hε : 0 < ε := sub_pos.mpr hlt
  set C : ℝ := M / 2 * ‖v - p‖ ^ 2
  have hC : 0 ≤ C := by positivity
  set t : ℝ := min (1 / 2) (ε / (2 * (C + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le : t ≤ ε / (2 * (C + 1)) := min_le_right _ _
  have hCt : C * t ≤ ε / 2 := by
    have h1 : C * t ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left ht_le hC
    have h2 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
      have hpos : 0 < 2 * (C + 1) := by positivity
      rw [← mul_div_assoc, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact le_trans h1 h2
  have := hstep t ht0 ht1
  dsimp only [ε, C] at hCt this
  linarith

private lemma exists_seriousStep {n : ℕ} {f : Space n → ℝ} {g : Space n → Space n}
    {M : ℝ} (hM : 0 < M) (hsm : SmoothConvex f g M)
    {y : Space n} {m : Space n → ℝ} (hm : ModelAt f g y m) :
    ∃ p : Space n, SeriousStep f m M (1 / 2) y p := by
  have hm_cont : Continuous m :=
    continuousOn_univ.mp (by simpa [interior_univ] using hm.1.continuousOn_interior)
  let φ : Space n → ℝ := fun u => m u + M / 2 * ‖u - y‖ ^ 2
  have hφ_cont : Continuous φ :=
    hm_cont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  set R : ℝ := 2 * ‖g y‖ / M + 1
  have hR_pos : 0 < R := by positivity
  have hcompact : IsCompact (Metric.closedBall y R) := isCompact_closedBall y R
  have hnonempty : (Metric.closedBall y R).Nonempty := ⟨y, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩
  obtain ⟨p, hp_mem, hp_min⟩ := hcompact.exists_isMinOn hnonempty hφ_cont.continuousOn
  have hmin : ∀ u : Space n, φ p ≤ φ u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall y R
    · exact hp_min hu
    · have hdist : R < ‖u - y‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hu
        exact hu
      have hφy : φ p ≤ φ y := hp_min (Metric.mem_closedBall_self (le_of_lt hR_pos))
      have hmy : φ y ≤ f y := by
        dsimp only [φ]
        simpa using (hm.2 y).2
      have hcs : -‖g y‖ * ‖u - y‖ ≤ ⟪g y, u - y⟫_ℝ := by
        have := abs_real_inner_le_norm (g y) (u - y)
        linarith [(abs_le.mp this).1]
      have hquad : 0 ≤ (M / 2 * ‖u - y‖ - ‖g y‖) * ‖u - y‖ := by
        have h1 : ‖g y‖ ≤ M / 2 * ‖u - y‖ := by
          have : 2 * ‖g y‖ / M < ‖u - y‖ := by dsimp only [R] at hdist; linarith
          have h2 : 2 * ‖g y‖ < ‖u - y‖ * M := (div_lt_iff₀ hM).mp this
          linarith
        exact mul_nonneg (by linarith) (norm_nonneg _)
      have hφu : f y ≤ φ u := by
        dsimp only [φ]
        have := (hm.2 u).1
        nlinarith
      exact le_trans hφy (le_trans hmy hφu)
  refine ⟨p, hmin, ?_⟩
  have hopt_y := prox_optimality hm.1 hM hmin y
  have hinner_y : ⟪p - y, y - p⟫_ℝ = -‖p - y‖ ^ 2 := by
    rw [show y - p = -(p - y) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [hinner_y] at hopt_y
  have hmy_le : m y ≤ f y := (hm.2 y).2
  have hfp_le : f p ≤ m p + M / 2 * ‖p - y‖ ^ 2 := by
    have h1 := (hsm y p).2
    have h2 := (hm.2 p).1
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_04523.main := by
  let a : ℕ → ℝ := fun k => ((k : ℝ) + 1) / 2
  let A : ℕ → ℝ := fun k => (k : ℝ) * ((k : ℝ) + 1) / 4
  refine ⟨A, a, 1 / 2, by simp [A], by norm_num, by norm_num, ?_, ?_⟩
  · intro k
    refine ⟨by dsimp only [a]; positivity, ?_⟩
    dsimp only [A, a]
    push_cast
    ring
  · intro n f g M hM hsm x₀ model hmodel
    have hA_pos : ∀ k : ℕ, 0 < A (k + 1) := by
      intro k
      dsimp only [A]
      push_cast
      positivity
    have ha_pos : ∀ k : ℕ, 0 < a k := by
      intro k
      dsimp only [a]
      positivity
    have hA_rec : ∀ k : ℕ, A (k + 1) = A k + a k := by
      intro k
      dsimp only [A, a]
      push_cast
      ring
    have hA_nonneg : ∀ k : ℕ, 0 ≤ A k := by
      intro k
      dsimp only [A]
      positivity
    have ha_sq_le : ∀ k : ℕ, a k ^ 2 ≤ A (k + 1) := by
      intro k
      dsimp only [A, a]
      push_cast
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    let stepFn : ℕ → Space n × Space n → Space n × Space n := fun k st =>
      let yk := (A k / A (k + 1)) • st.1 + (a k / A (k + 1)) • st.2
      let p := Classical.choose (exists_seriousStep hM hsm (hmodel k yk))
      (p, st.2 - a k • (yk - p))
    let state : ℕ → Space n × Space n := fun k => Nat.rec (x₀, x₀) stepFn k
    let x : ℕ → Space n := fun k => (state k).1
    let z : ℕ → Space n := fun k => (state k).2
    let y : ℕ → Space n := fun k => (A k / A (k + 1)) • x k + (a k / A (k + 1)) • z k
    have hx0 : x 0 = x₀ := rfl
    have hz0 : z 0 = x₀ := rfl
    have hstep : ∀ k, y k = (A k / A (k + 1)) • x k + (a k / A (k + 1)) • z k ∧
        SeriousStep f (model k (y k)) M (1 / 2) (y k) (x (k + 1)) ∧
        z (k + 1) = z k - a k • (y k - x (k + 1)) := by
      intro k
      refine ⟨rfl, ?_, rfl⟩
      exact Classical.choose_spec (exists_seriousStep hM hsm (hmodel k (y k)))
    refine ⟨x, z, y, hx0, hz0, hstep, ?_⟩
    intro u hu
    let Φ : ℕ → ℝ := fun k => A k * (f (x k) - f u) + M / 2 * ‖z k - u‖ ^ 2
    have hΦ_mono : ∀ k : ℕ, Φ (k + 1) ≤ Φ k := by
      intro k
      have hk := hstep k
      have hser := hk.2.1
      have hz_eq := hk.2.2
      have hm := hmodel k (y k)
      have hA1 : 0 < A (k + 1) := hA_pos k
      have hA1_ne : A (k + 1) ≠ 0 := ne_of_gt hA1
      let w : Space n := (A k / A (k + 1)) • x k + (a k / A (k + 1)) • u
      have hw_conv : model k (y k) w ≤
          (A k / A (k + 1)) * model k (y k) (x k) + (a k / A (k + 1)) * model k (y k) u := by
        refine hm.1.2 (Set.mem_univ (x k)) (Set.mem_univ u)
          (div_nonneg (hA_nonneg k) (le_of_lt hA1))
          (div_nonneg (le_of_lt (ha_pos k)) (le_of_lt hA1)) ?_
        rw [← add_div, ← hA_rec k, div_self hA1_ne]
      have hmw_le : model k (y k) w ≤ (A k / A (k + 1)) * f (x k) + (a k / A (k + 1)) * f u := by
        have h1 := (hm.2 (x k)).2
        have h2 := (hm.2 u).2
        have c1 : 0 ≤ A k / A (k + 1) := div_nonneg (hA_nonneg k) (le_of_lt hA1)
        have c2 : 0 ≤ a k / A (k + 1) := div_nonneg (le_of_lt (ha_pos k)) (le_of_lt hA1)
        nlinarith
      have hopt := prox_optimality hm.1 hM hser.1 w
      have hfp_le : f (x (k + 1)) ≤ model k (y k) (x (k + 1)) + M / 2 * ‖x (k + 1) - y k‖ ^ 2 := by
        have h1 := (hsm (y k) (x (k + 1))).2
        have h2 := (hm.2 (x (k + 1))).1
        linarith
      have hinner_split : ⟪x (k + 1) - y k, w - x (k + 1)⟫_ℝ =
          ⟪x (k + 1) - y k, w - y k⟫_ℝ - ‖x (k + 1) - y k‖ ^ 2 := by
        rw [show w - x (k + 1) = (w - y k) - (x (k + 1) - y k) by abel,
          inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hinner_split] at hopt
      have hwy : w - y k = (a k / A (k + 1)) • (u - z k) := by
        dsimp only [w, y]
        module
      have hinner_wy : ⟪x (k + 1) - y k, w - y k⟫_ℝ =
          (a k / A (k + 1)) * ⟪x (k + 1) - y k, u - z k⟫_ℝ := by
        rw [hwy, real_inner_smul_right]
      rw [hinner_wy] at hopt
      have hf_diff : f (x (k + 1)) - ((A k / A (k + 1)) * f (x k) + (a k / A (k + 1)) * f u) ≤
          M * (a k / A (k + 1)) * ⟪x (k + 1) - y k, u - z k⟫_ℝ -
            M / 2 * ‖x (k + 1) - y k‖ ^ 2 := by
        nlinarith
      have hf_scaled : A (k + 1) * (f (x (k + 1)) - f u) - A k * (f (x k) - f u) ≤
          M * a k * ⟪x (k + 1) - y k, u - z k⟫_ℝ -
            M / 2 * A (k + 1) * ‖x (k + 1) - y k‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hf_diff (le_of_lt hA1)
        have hL : A (k + 1) * (f (x (k + 1)) - ((A k / A (k + 1)) * f (x k) + (a k / A (k + 1)) * f u)) =
            A (k + 1) * (f (x (k + 1)) - f u) - A k * (f (x k) - f u) := by
          field_simp [hA1_ne]
          rw [hA_rec k]
          ring
        have hR : A (k + 1) * (M * (a k / A (k + 1)) * ⟪x (k + 1) - y k, u - z k⟫_ℝ -
              M / 2 * ‖x (k + 1) - y k‖ ^ 2) =
            M * a k * ⟪x (k + 1) - y k, u - z k⟫_ℝ -
              M / 2 * A (k + 1) * ‖x (k + 1) - y k‖ ^ 2 := by
          field_simp [hA1_ne]
        linarith
      have hz_sub : z (k + 1) - u = (z k - u) + a k • (x (k + 1) - y k) := by
        rw [hz_eq]
        module
      have hz_norm : ‖z (k + 1) - u‖ ^ 2 - ‖z k - u‖ ^ 2 =
          -2 * a k * ⟪x (k + 1) - y k, u - z k⟫_ℝ + a k ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
        have hcomm : ⟪z k - u, x (k + 1) - y k⟫_ℝ = -⟪x (k + 1) - y k, u - z k⟫_ℝ := by
          rw [real_inner_comm, show z k - u = -(u - z k) by abel, inner_neg_right]
        rw [hz_sub, norm_add_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (le_of_lt (ha_pos k)), mul_pow, hcomm]
        ring
      have hsq_term : (a k ^ 2 - A (k + 1)) * ‖x (k + 1) - y k‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [ha_sq_le k]) (sq_nonneg _)
      dsimp only [Φ]
      nlinarith
    have hΦ_le : ∀ k : ℕ, Φ k ≤ Φ 0 := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact le_trans (hΦ_mono k) ih
    intro k _
    have hΦk := hΦ_le k
    dsimp only [Φ] at hΦk
    have hA0 : A 0 = 0 := by simp [A]
    rw [hA0, zero_mul, zero_add, hz0] at hΦk
    have hAk_ge : (k : ℝ) ^ 2 / 4 ≤ A k := by
      dsimp only [A]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hf_nn : 0 ≤ f (x k) - f u := sub_nonneg.mpr (hu (x k))
    have hnorm_nn : 0 ≤ M / 2 * ‖z k - u‖ ^ 2 := by positivity
    nlinarith
