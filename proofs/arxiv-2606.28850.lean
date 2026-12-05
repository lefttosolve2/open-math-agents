import OMAStatements.S_arxiv_2606_28850

namespace OMA.X_arxiv_2606_28850

open OMA.S_arxiv_2606_28850

noncomputable def Gf (a b c p t : ℝ) : ℝ :=
  -a / t ^ (2 : ℕ) - c / 4 + t ^ (2 : ℕ) / 16 + (2 * b / (p + 2)) * t ^ (p - 2)

theorem turning_eq (a b c p t : ℝ) (ht : 0 < t) :
    turning a b c p t = t ^ (2 : ℕ) * Gf a b c p t := by
  unfold turning Gf
  have h1 : t ^ (p - 2) = t ^ p / t ^ (2 : ℕ) := by
    rw [Real.rpow_sub ht, Real.rpow_two]
  rw [h1]
  have h2 : t ^ (2 : ℕ) ≠ 0 := by positivity
  field_simp

theorem Gf_mono (a b c p x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 4 ≤ p)
    (hx : 0 < x) (hxy : x < y) : Gf a b c p x < Gf a b c p y := by
  unfold Gf
  have hy : 0 < y := hx.trans hxy
  have h2 : x ^ (2 : ℕ) < y ^ (2 : ℕ) := pow_lt_pow_left₀ hxy hx.le (by norm_num)
  have h3 : a / y ^ (2 : ℕ) ≤ a / x ^ (2 : ℕ) :=
    div_le_div_of_nonneg_left ha (by positivity) h2.le
  have h4 : x ^ (p - 2) ≤ y ^ (p - 2) := Real.rpow_le_rpow hx.le hxy.le (by linarith)
  have hβ : 0 ≤ 2 * b / (p + 2) := div_nonneg (by linarith) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 hβ
  have h6 : -a / y ^ (2 : ℕ) = -(a / y ^ (2 : ℕ)) := neg_div _ _
  have h7 : -a / x ^ (2 : ℕ) = -(a / x ^ (2 : ℕ)) := neg_div _ _
  rw [h6, h7]
  linarith

theorem turning_zero (a b c p : ℝ) (hp : 4 ≤ p) : turning a b c p 0 = -a := by
  unfold turning
  rw [Real.zero_rpow (by linarith)]
  ring

theorem turning_cont (a b c p : ℝ) (hp : 4 ≤ p) : Continuous (turning a b c p) := by
  have hc : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const (by linarith)
  unfold turning
  fun_prop

theorem turning_big (a b c p T : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 4 ≤ p)
    (hT : T = 3 + |c| + a) : 0 < turning a b c p T := by
  unfold turning
  have hT0 : 0 < T := by rw [hT]; positivity
  have hβ : 0 ≤ 2 * b / (p + 2) * T ^ p :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hT0.le _)
  have hv : 1 + |c| + a ≤ T ^ 2 / 4 := by
    rw [hT]; nlinarith [abs_nonneg c]
  have hcv : c * (T ^ 2 / 4) ≤ |c| * (T ^ 2 / 4) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have hv1 : 1 ≤ T ^ 2 / 4 := by nlinarith [abs_nonneg c]
  have key : a + c * (T ^ 2 / 4) < (T ^ 2 / 4) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ T ^ 2 / 4 by positivity),
      abs_nonneg c]
  have e : -a - c / 4 * T ^ (2 : ℕ) + T ^ (4 : ℕ) / 16 = (T ^ 2 / 4) ^ 2 - (a + c * (T ^ 2 / 4)) := by
    ring
  linarith

theorem turning_small (b c p : ℝ) (hb : 0 ≤ b) (hp : 4 ≤ p) (hc : 0 < c) :
    ∃ t0, 0 < t0 ∧ t0 ≤ 1 ∧ turning 0 b c p t0 < 0 := by
  set β := 2 * b / (p + 2) with hβdef
  have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  refine ⟨min 1 (c / (8 * (1 + β))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  set t := min 1 (c / (8 * (1 + β))) with htdef
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htc : t ≤ c / (8 * (1 + β)) := min_le_right _ _
  have htc' : t * (8 * (1 + β)) ≤ c := by
    rwa [le_div_iff₀ (by positivity)] at htc
  rw [turning_eq 0 b c p t ht]
  apply mul_neg_of_pos_of_neg (by positivity)
  unfold Gf
  have h1 : t ^ (p - 2) ≤ t ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  rw [Real.rpow_one] at h1
  have h2 : t ^ (2 : ℕ) ≤ t := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  rw [← hβdef]
  have h4 : -(0 : ℝ) / t ^ (2 : ℕ) = 0 := by simp
  rw [h4]
  nlinarith

end OMA.X_arxiv_2606_28850

open OMA.X_arxiv_2606_28850 OMA.S_arxiv_2606_28850 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hcase
  intro a
  have hcase' : 0 < a ∨ (a = 0 ∧ 0 < c) := by
    rcases hcase with h | ⟨h, _, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h3⟩
  clear_value a
  clear hcase
  have ha : 0 ≤ a := by
    rcases hcase' with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
  refine ⟨?_, ?_⟩
  · -- existence and uniqueness
    have hex : ∃ k, 0 < k ∧ turning a b c p k = 0 := by
      set T := 3 + |c| + a with hTdef
      have hTpos := turning_big a b c p T ha hb hp hTdef
      have hcont := (turning_cont a b c p hp).continuousOn (s := Set.Icc 0 T)
      rcases hcase' with h | ⟨h, hc⟩
      · have hT0 : (0 : ℝ) ≤ T := by rw [hTdef]; positivity
        have hmem : (0 : ℝ) ∈ Set.Icc (turning a b c p 0) (turning a b c p T) := by
          rw [turning_zero a b c p hp]
          exact ⟨by linarith, hTpos.le⟩
        obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc hT0 hcont hmem
        refine ⟨k, ?_, hk0⟩
        rcases hk.1.eq_or_lt with h' | h'
        · rw [← h', turning_zero a b c p hp] at hk0
          linarith
        · exact h'
      · subst h
        obtain ⟨t0, ht0, ht01, ht0neg⟩ := turning_small b c p hb hp hc
        have hT1 : t0 ≤ T := by rw [hTdef]; linarith [abs_nonneg c]
        have hcont' := (turning_cont 0 b c p hp).continuousOn (s := Set.Icc t0 T)
        have hmem : (0 : ℝ) ∈ Set.Icc (turning 0 b c p t0) (turning 0 b c p T) :=
          ⟨ht0neg.le, hTpos.le⟩
        obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc hT1 hcont' hmem
        exact ⟨k, ht0.trans_le hk.1, hk0⟩
    obtain ⟨k, hk, hk0⟩ := hex
    refine ⟨k, ⟨hk, hk0⟩, ?_⟩
    rintro y ⟨hy, hy0⟩
    have gk : Gf a b c p k = 0 := by
      rw [turning_eq a b c p k hk] at hk0
      rcases mul_eq_zero.mp hk0 with h | h
      · exact absurd h (by positivity)
      · exact h
    have gy : Gf a b c p y = 0 := by
      rw [turning_eq a b c p y hy] at hy0
      rcases mul_eq_zero.mp hy0 with h | h
      · exact absurd h (by positivity)
      · exact h
    rcases lt_trichotomy y k with h | h | h
    · have := Gf_mono a b c p y k ha hb hp hy h
      linarith
    · exact h
    · have := Gf_mono a b c p k y ha hb hp hk h
      linarith
  · intro k hk hk0
    have e : reaction a b c p k = 2 * k * turning a b c p k +
        (a * k + k ^ (5 : ℕ) / 16 + b * (1 - 4 / (p + 2)) * k ^ (p + 1)) := by
      unfold reaction turning
      have h1 : k ^ (p + 1) = k ^ p * k := by rw [Real.rpow_add hk, Real.rpow_one]
      rw [h1]
      have hp2 : p + 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [e, hk0, mul_zero, zero_add]
    have h1 : 0 ≤ b * (1 - 4 / (p + 2)) * k ^ (p + 1) := by
      apply mul_nonneg (mul_nonneg hb ?_) (Real.rpow_nonneg hk.le _)
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have h2 : 0 < k ^ (5 : ℕ) / 16 := by positivity
    have h3 : 0 ≤ a * k := mul_nonneg ha hk.le
    linarith
