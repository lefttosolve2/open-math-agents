import OMAStatements.S_arxiv_2606_28850
import Mathlib

open OMA.S_arxiv_2606_28850 in
lemma OMA.turn_aux (a b c p : ℝ) (hb : 0 ≤ b) (hp : 4 ≤ p) (ha : 0 < a ∨ (a = 0 ∧ 0 < c)) :
    (∃! k : ℝ, 0 < k ∧ turning a b c p k = 0) ∧
    (∀ k > 0, turning a b c p k = 0 → 0 < reaction a b c p k) := by
  have ha0 : 0 ≤ a := by rcases ha with h | ⟨h, _⟩ <;> linarith
  have hp2 : 0 < p + 2 := by linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 * b / (p + 2) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact div_nonneg (by linarith) hp2.le
  have hB1 : 2 * B ≤ b := by
    have e : b - 2 * (2 * b / (p + 2)) = b * (p - 2) / (p + 2) := by field_simp; ring
    have h0 : 0 ≤ b * (p - 2) / (p + 2) := div_nonneg (mul_nonneg hb (by linarith)) hp2.le
    rw [hBdef]; linarith
  have hf : ∀ k, turning a b c p k = -a - c / 4 * k ^ 2 + k ^ 4 / 16 + B * k ^ p := by
    intro k; rw [hBdef]; rfl
  have huniq : ∀ k1 k2 : ℝ, 0 < k1 → k1 < k2 → turning a b c p k1 = 0 →
      turning a b c p k2 = 0 → False := by
    intro k1 k2 h1 h12 e1 e2
    have h2 : 0 < k2 := h1.trans h12
    have hP : ∀ k : ℝ, 0 < k → k ^ p = k ^ 2 * k ^ (p - 2) := by
      intro k hk
      rw [← Real.rpow_natCast k 2, ← Real.rpow_add hk]; congr 1; push_cast; ring
    have hQ : k1 ^ (p - 2) ≤ k2 ^ (p - 2) := Real.rpow_le_rpow h1.le h12.le (by linarith)
    rw [hf, hP k1 h1] at e1
    rw [hf, hP k2 h2] at e2
    have hd : 0 < k2 ^ 2 - k1 ^ 2 := by nlinarith
    have t1 : 0 ≤ a * (k2 ^ 2 - k1 ^ 2) := mul_nonneg ha0 hd.le
    have t2 : 0 < k1 ^ 2 * k2 ^ 2 * (k2 ^ 2 - k1 ^ 2) :=
      mul_pos (mul_pos (pow_pos h1 2) (pow_pos h2 2)) hd
    have t3 : 0 ≤ B * (k1 ^ 2 * k2 ^ 2) * (k2 ^ (p - 2) - k1 ^ (p - 2)) :=
      mul_nonneg (mul_nonneg hB0 (by positivity)) (by linarith)
    have key : (-a - c / 4 * k1 ^ 2 + k1 ^ 4 / 16 + B * (k1 ^ 2 * k1 ^ (p - 2))) * k2 ^ 2 -
        (-a - c / 4 * k2 ^ 2 + k2 ^ 4 / 16 + B * (k2 ^ 2 * k2 ^ (p - 2))) * k1 ^ 2 =
        -(a * (k2 ^ 2 - k1 ^ 2)) - k1 ^ 2 * k2 ^ 2 * (k2 ^ 2 - k1 ^ 2) / 16 -
        B * (k1 ^ 2 * k2 ^ 2) * (k2 ^ (p - 2) - k1 ^ (p - 2)) := by ring
    rw [e1, e2] at key
    linarith
  have hpart2 : ∀ k > 0, turning a b c p k = 0 → 0 < reaction a b c p k := by
    intro k hk e
    rw [hf] at e
    have hr : reaction a b c p k = k * (a + k ^ 4 / 16 + (b - 2 * B) * k ^ p) := by
      unfold reaction
      rw [Real.rpow_add_one hk.ne']
      linear_combination (2 * k) * e
    rw [hr]
    have hPnn : 0 ≤ k ^ p := Real.rpow_nonneg hk.le p
    have h1 := mul_nonneg (sub_nonneg.mpr hB1) hPnn
    have h2 : 0 < k ^ 4 / 16 := by positivity
    exact mul_pos hk (by linarith)
  have hcont : Continuous (fun k : ℝ => turning a b c p k) := by
    have h1 : Continuous (fun k : ℝ => k ^ p) := Real.continuous_rpow_const (by linarith)
    simp only [hf]
    exact (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
      ((continuous_pow 4).div_const 16)).add (continuous_const.mul h1))
  obtain ⟨lo, hlo0, hlo4, hflo⟩ : ∃ lo : ℝ, 0 ≤ lo ∧ lo ≤ 4 ∧ turning a b c p lo < 0 := by
    rcases ha with ha | ⟨ha, hc⟩
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      rw [hf, Real.zero_rpow (by linarith : p ≠ 0)]
      simpa using ha
    · have hd : 0 < 1 + 16 * b := by linarith
      have hε0 : 0 < min 1 (c / (1 + 16 * b)) := lt_min one_pos (div_pos hc hd)
      have hε1 : min 1 (c / (1 + 16 * b)) ≤ 1 := min_le_left _ _
      have hε2 : min 1 (c / (1 + 16 * b)) * (1 + 16 * b) ≤ c := by
        have h0 : min 1 (c / (1 + 16 * b)) ≤ c / (1 + 16 * b) := min_le_right _ _
        rwa [le_div_iff₀ hd] at h0
      obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min 1 (c / (1 + 16 * b)) := ⟨_, rfl⟩
      rw [← hεdef] at hε0 hε1 hε2
      refine ⟨ε, hε0.le, by linarith, ?_⟩
      have hpow : ε ^ p ≤ ε ^ 4 := by
        have h0 := Real.rpow_le_rpow_of_exponent_ge hε0 hε1
          (by exact_mod_cast hp : ((4:ℕ):ℝ) ≤ p)
        rwa [Real.rpow_natCast] at h0
      rw [hf, ha]
      have hBb : B ≤ b := by linarith
      have h1 : B * ε ^ p ≤ b * ε ^ 4 := mul_le_mul hBb hpow (Real.rpow_nonneg hε0.le p) hb
      have h2 : ε ^ 4 ≤ ε ^ 3 := by
        calc ε ^ 4 = ε ^ 3 * ε := by ring
          _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
          _ = ε ^ 3 := mul_one _
      have h3 : ε ^ 3 * (1 + 16 * b) ≤ ε ^ 2 * c := by
        calc ε ^ 3 * (1 + 16 * b) = ε ^ 2 * (ε * (1 + 16 * b)) := by ring
          _ ≤ ε ^ 2 * c := mul_le_mul_of_nonneg_left hε2 (by positivity)
      have h4 : 0 < ε ^ 2 * c := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 1 / 16 + b)]
  have hc' : c ≤ |c| := le_abs_self c
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |c| + 4 * a + 4 := ⟨_, rfl⟩
  have hK4 : 4 ≤ K := by have := abs_nonneg c; linarith
  have hfK : 0 < turning a b c p K := by
    rw [hf]
    have hPK : 0 ≤ B * K ^ p := mul_nonneg hB0 (Real.rpow_nonneg (by linarith) p)
    have hm1 : K ≤ K ^ 2 / 4 := by nlinarith
    have h5 : 4 * (4 * a + 4) ≤ (K ^ 2 / 4) * (K ^ 2 / 4 - c) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    nlinarith
  have hloK : lo ≤ K := by linarith
  have hivt := intermediate_value_Icc hloK hcont.continuousOn
  obtain ⟨k, ⟨hk1, hk2⟩, hk0⟩ := hivt (show (0:ℝ) ∈
    Set.Icc (turning a b c p lo) (turning a b c p K) from ⟨hflo.le, hfK.le⟩)
  have hk0' : turning a b c p k = 0 := hk0
  have hkpos : 0 < k := by
    rcases (hlo0.trans hk1).eq_or_lt with h | h
    · exfalso
      subst h
      have hl : lo = 0 := le_antisymm hk1 hlo0
      rw [hl] at hflo
      linarith
    · exact h
  refine ⟨⟨k, ⟨hkpos, hk0'⟩, ?_⟩, hpart2⟩
  rintro k' ⟨hk'pos, hk'0⟩
  rcases lt_trichotomy k' k with h | h | h
  · exact (huniq k' k hk'pos h hk'0 hk0').elim
  · exact h
  · exact (huniq k k' hkpos h hk0' hk'0).elim

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp h
  exact OMA.turn_aux _ b c p hb hp (by
    rcases h with h | ⟨h1, _, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h3⟩)
