import OMAStatements.S_arxiv_2606_28850

namespace OMA.S_arxiv_2606_28850

private noncomputable def scaled (a b c p t : ℝ) : ℝ :=
  -a / t ^ (2 : ℕ) - c / 4 + t ^ (2 : ℕ) / 16 + (2 * b / (p + 2)) * t ^ (p - 2)

private lemma turning_eq_sq_mul_scaled {a b c p t : ℝ} (ht : 0 < t) :
    turning a b c p t = t ^ (2 : ℕ) * scaled a b c p t := by
  unfold turning scaled
  have ht2 : t ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 ht.ne'
  have hrpow : t ^ (2 : ℕ) * t ^ (p - 2) = t ^ p := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    congr 1
    norm_num
  calc
    -a - c / 4 * t ^ (2 : ℕ) + t ^ (4 : ℕ) / 16 + 2 * b / (p + 2) * t ^ p
      = -a - c / 4 * t ^ (2 : ℕ) + t ^ (4 : ℕ) / 16 +
        2 * b / (p + 2) * (t ^ (2 : ℕ) * t ^ (p - 2)) := by rw [hrpow]
    _ = t ^ (2 : ℕ) * (-a / t ^ (2 : ℕ) - c / 4 + t ^ (2 : ℕ) / 16 +
        2 * b / (p + 2) * t ^ (p - 2)) := by
        field_simp [ht2]

private lemma strictMonoOn_scaled {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 4 ≤ p) :
    StrictMonoOn (scaled a b c p) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  unfold scaled
  have hx2 : 0 < x ^ (2 : ℕ) := sq_pos_of_pos hx0
  have hsq : x ^ (2 : ℕ) < y ^ (2 : ℕ) := by nlinarith
  have h1 : -a / x ^ (2 : ℕ) ≤ -a / y ^ (2 : ℕ) := by
    have hdiv : a / y ^ (2 : ℕ) ≤ a / x ^ (2 : ℕ) :=
      div_le_div_of_nonneg_left ha hx2 hsq.le
    linarith [neg_div (x ^ (2 : ℕ)) a, neg_div (y ^ (2 : ℕ)) a]
  have h2 : x ^ (2 : ℕ) / 16 < y ^ (2 : ℕ) / 16 := by linarith
  have h3 : (2 * b / (p + 2)) * x ^ (p - 2) ≤ (2 * b / (p + 2)) * y ^ (p - 2) := by
    apply mul_le_mul_of_nonneg_left
    · exact Real.rpow_le_rpow hx0.le hxy.le (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
  linarith

private lemma continuousOn_scaled {a b c p t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    ContinuousOn (scaled a b c p) (Set.Icc t₁ t₂) := by
  unfold scaled
  have hne : ∀ t ∈ Set.Icc t₁ t₂, t ^ (2 : ℕ) ≠ 0 :=
    fun t ht => pow_ne_zero 2 (lt_of_lt_of_le ht₁ ht.1).ne'
  have hne0 : ∀ t ∈ Set.Icc t₁ t₂, t ≠ 0 :=
    fun t ht => (lt_of_lt_of_le ht₁ ht.1).ne'
  refine (((continuousOn_const.div (continuousOn_pow 2) hne).sub continuousOn_const).add
    ((continuousOn_pow 2).div_const 16)).add ?_
  exact continuousOn_const.mul
    (continuousOn_id.rpow_const fun t ht => Or.inl (hne0 t ht))

end OMA.S_arxiv_2606_28850

open OMA.S_arxiv_2606_28850 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hac
  dsimp only
  set a : ℝ := ω - c ^ (2 : ℕ) / 4
  have ha : 0 ≤ a := by
    rcases hac with ha_pos | ⟨ha0, _, _⟩
    · exact ha_pos.le
    · exact ha0.ge
  have hp2 : 0 < p + 2 := by linarith
  have hcoeff_nn : 0 ≤ 2 * b / (p + 2) := div_nonneg (by linarith) hp2.le
  constructor
  · have hex_neg : ∃ t₁ : ℝ, 0 < t₁ ∧ scaled a b c p t₁ < 0 := by
      rcases hac with ha_pos | ⟨ha0, _, hc_pos⟩
      · set M : ℝ := |c| / 4 + 1 / 16 + 2 * b / (p + 2) + 1 with hM_def
        have hM : 0 < M := by
          have : 0 ≤ |c| := abs_nonneg c
          linarith
        set t₁ : ℝ := min 1 (a / (2 * M))
        have ht₁_pos : 0 < t₁ := lt_min one_pos (div_pos ha_pos (by linarith))
        have ht₁_le1 : t₁ ≤ 1 := min_le_left _ _
        have ht₁_le : t₁ ≤ a / (2 * M) := min_le_right _ _
        have hsq_le : t₁ ^ (2 : ℕ) ≤ a / (2 * M) := by nlinarith
        have hdiv : 2 * M ≤ a / t₁ ^ (2 : ℕ) := by
          rw [le_div_iff₀ (sq_pos_of_pos ht₁_pos)]
          have hmul := mul_le_mul_of_nonneg_left hsq_le (show (0 : ℝ) ≤ 2 * M by linarith)
          have hcancel : 2 * M * (a / (2 * M)) = a := by field_simp [hM.ne']
          linarith
        have hrpow1 : t₁ ^ (p - 2) ≤ 1 := Real.rpow_le_one ht₁_pos.le ht₁_le1 (by linarith)
        have hneg_c : -c / 4 ≤ |c| / 4 := by
          have := neg_le_abs c
          linarith
        refine ⟨t₁, ht₁_pos, ?_⟩
        unfold scaled
        have h1 : t₁ ^ (2 : ℕ) / 16 ≤ 1 / 16 := by nlinarith
        have h2 : (2 * b / (p + 2)) * t₁ ^ (p - 2) ≤ 2 * b / (p + 2) := by nlinarith
        have h3 : -a / t₁ ^ (2 : ℕ) = -(a / t₁ ^ (2 : ℕ)) := neg_div _ _
        linarith
      · set K : ℝ := 1 / 16 + 2 * b / (p + 2) + 1 with hK_def
        have hK : 0 < K := by linarith
        set t₁ : ℝ := min 1 (c / (8 * K))
        have ht₁_pos : 0 < t₁ := lt_min one_pos (div_pos hc_pos (by linarith))
        have ht₁_le1 : t₁ ≤ 1 := min_le_left _ _
        have ht₁_le : t₁ ≤ c / (8 * K) := min_le_right _ _
        have hsq_le : t₁ ^ (2 : ℕ) ≤ c / (8 * K) := by nlinarith
        have hrpow_le : t₁ ^ (p - 2) ≤ t₁ ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast t₁ 2]
          exact Real.rpow_le_rpow_of_exponent_ge ht₁_pos ht₁_le1 (by norm_num; linarith)
        refine ⟨t₁, ht₁_pos, ?_⟩
        unfold scaled
        rw [ha0]
        have hmul : K * t₁ ^ (2 : ℕ) ≤ c / 8 := by
          have := mul_le_mul_of_nonneg_left hsq_le hK.le
          have hcancel : K * (c / (8 * K)) = c / 8 := by field_simp [hK.ne']
          linarith
        have hterm : (2 * b / (p + 2)) * t₁ ^ (p - 2) ≤ (2 * b / (p + 2)) * t₁ ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left hrpow_le hcoeff_nn
        have hneg0 : -(0 : ℝ) / t₁ ^ (2 : ℕ) = 0 := by simp
        rw [hneg0]
        have hK_mul : (1 / 16 + 2 * b / (p + 2)) * t₁ ^ (2 : ℕ) ≤ K * t₁ ^ (2 : ℕ) := by
          have hsq_nn : 0 ≤ t₁ ^ (2 : ℕ) := sq_nonneg t₁
          nlinarith
        linarith
    rcases hex_neg with ⟨t₁, ht₁_pos, ht₁_neg⟩
    set t₂ : ℝ := max (t₁ + 1) (16 * (a + |c| / 4 + 1) + 1)
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht₂_ge1 : 1 ≤ t₂ := by
      have : 0 ≤ |c| := abs_nonneg c
      have : 16 * (a + |c| / 4 + 1) + 1 ≤ t₂ := le_max_right _ _
      linarith
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le zero_lt_one ht₂_ge1
    have ht₂_pos_val : 0 < scaled a b c p t₂ := by
      unfold scaled
      have hsq_ge : t₂ ≤ t₂ ^ (2 : ℕ) := by nlinarith
      have hdiv_ge : a / t₂ ^ (2 : ℕ) ≤ a := by
        have h1 : 1 ≤ t₂ ^ (2 : ℕ) := by nlinarith
        exact div_le_self ha h1
      have hneg_a : -a ≤ -a / t₂ ^ (2 : ℕ) := by
        rw [neg_div]
        linarith
      have hrpow_nn : 0 ≤ (2 * b / (p + 2)) * t₂ ^ (p - 2) :=
        mul_nonneg hcoeff_nn (Real.rpow_nonneg ht₂_pos.le _)
      have hc_le : c / 4 ≤ |c| / 4 := by
        have := le_abs_self c
        linarith
      have ht₂_big : 16 * (a + |c| / 4 + 1) + 1 ≤ t₂ := le_max_right _ _
      linarith
    have hivt : (0 : ℝ) ∈ scaled a b c p '' Set.Icc t₁ t₂ :=
      intermediate_value_Icc ht₁_lt_t₂.le (continuousOn_scaled ht₁_pos)
        ⟨ht₁_neg.le, ht₂_pos_val.le⟩
    rcases hivt with ⟨k, hk_mem, hk_zero⟩
    have hk_pos : 0 < k := lt_of_lt_of_le ht₁_pos hk_mem.1
    have hmono := strictMonoOn_scaled (c := c) ha hb hp
    refine ⟨k, ⟨hk_pos, ?_⟩, ?_⟩
    · rw [turning_eq_sq_mul_scaled hk_pos, hk_zero, mul_zero]
    · rintro k' ⟨hk'_pos, hk'_turn⟩
      have hk'_zero : scaled a b c p k' = 0 := by
        rw [turning_eq_sq_mul_scaled hk'_pos] at hk'_turn
        exact (mul_eq_zero.mp hk'_turn).resolve_left (pow_ne_zero 2 hk'_pos.ne')
      exact hmono.injOn hk'_pos hk_pos (hk'_zero.trans hk_zero.symm)
  · intro k hk hturn
    have hrel : reaction a b c p k - 2 * k * turning a b c p k =
        a * k + k ^ (5 : ℕ) / 16 + b * ((p - 2) / (p + 2)) * (k ^ p * k) := by
      unfold reaction turning
      rw [Real.rpow_add_one hk.ne']
      field_simp [hp2.ne']
      ring
    rw [hturn, mul_zero, sub_zero] at hrel
    have h1 : 0 ≤ a * k := mul_nonneg ha hk.le
    have h2 : 0 < k ^ (5 : ℕ) / 16 := div_pos (pow_pos hk 5) (by norm_num)
    have h3 : 0 ≤ b * ((p - 2) / (p + 2)) * (k ^ p * k) :=
      mul_nonneg (mul_nonneg hb (div_nonneg (by linarith) hp2.le))
        (mul_nonneg (Real.rpow_nonneg hk.le _) hk.le)
    linarith
