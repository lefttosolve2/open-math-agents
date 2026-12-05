import OMAStatements.S_arxiv_2106_06668
import Mathlib

theorem OMA.aux_2106_06668 (X Y u T e D : ℝ) (hD : D * D = 1) (hu : 0 ≤ u)
    (he : e * e = 1 / 3)
    (h1 : (X ^ 2 + Y ^ 2 + u) ^ 2 + T ^ 2 = 16 / 9)
    (h2 : ((X + 2 * D) ^ 2 + Y ^ 2 + u) ^ 2 + (T - D * (8 * e + 4 * Y)) ^ 2 = 16 / 9) :
    False := by
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = X ^ 2 + Y ^ 2 + u := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = (X + 2 * D) ^ 2 + Y ^ 2 + u := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = D * (8 * e + 4 * Y) := ⟨_, rfl⟩
  rw [← hA₁] at h1
  rw [← hA₂, ← hδdef] at h2
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  have hi : 2 + 2 * Y ^ 2 ≤ A₁ + A₂ := by
    rw [hA₁, hA₂]
    nlinarith [sq_nonneg (X + D)]
  have h3 : (2 + 2 * Y ^ 2) ^ 2 ≤ (A₁ + A₂) ^ 2 := pow_le_pow_left₀ (by positivity) hi 2
  have hii : 2 * (1 + Y ^ 2) ^ 2 ≤ A₁ ^ 2 + A₂ ^ 2 := by
    nlinarith [sq_nonneg (A₁ - A₂)]
  have hδ : δ ^ 2 = 64 / 3 + 64 * e * Y + 16 * Y ^ 2 := by
    have h : δ ^ 2 = (D * D) * (64 * (e * e) + 64 * e * Y + 16 * Y ^ 2) := by
      rw [hδdef]; ring
    rw [h, hD, he]; ring
  have hiii : δ ^ 2 / 2 ≤ T ^ 2 + (T - δ) ^ 2 := by
    nlinarith [sq_nonneg (2 * T - δ)]
  have hsum : 2 * (1 + Y ^ 2) ^ 2 + (64 / 3 + 64 * e * Y + 16 * Y ^ 2) / 2 ≤ 32 / 9 := by
    rw [← hδ]; linarith
  nlinarith [sq_nonneg (Y + 4 / 3 * e), sq_nonneg (Y ^ 2)]

theorem OMA.aux0_2106_06668 (a b u T : ℝ) (hu : 0 ≤ u)
    (h : (a ^ 2 + b ^ 2 + u) ^ 2 + T ^ 2 = 16 / 9) : a ^ 2 ≤ 4 / 3 := by
  have hA : 0 ≤ a ^ 2 + b ^ 2 + u := by positivity
  have hA2 : a ^ 2 + b ^ 2 + u ≤ 4 / 3 := by
    by_contra hcon
    push_neg at hcon
    nlinarith [sq_nonneg T]
  nlinarith [sq_nonneg b]

theorem OMA.aux2_2106_06668 (j k : ℤ) (hjk : j ≠ k) (a b : ℝ) (ha : a ^ 2 ≤ 4 / 3)
    (hb : b ^ 2 ≤ 4 / 3) (hab : b - a = 2 * ((k : ℝ) - (j : ℝ))) :
    ((k : ℝ) - (j : ℝ)) * ((k : ℝ) - (j : ℝ)) = 1 := by
  have h1 : (2 * ((k : ℝ) - (j : ℝ))) ^ 2 ≤ 16 / 3 := by
    rw [← hab]; nlinarith [sq_nonneg (a + b)]
  have h2 : ((k - j : ℤ) : ℝ) ^ 2 < 4 := by
    push_cast; nlinarith
  have h3 : (k - j) ^ 2 < 4 := by exact_mod_cast h2
  have h4 : -2 < k - j ∧ k - j < 2 := by constructor <;> nlinarith
  have h5 : k - j = 1 ∨ k - j = -1 := by omega
  rcases h5 with h | h
  · have h6 : (k : ℝ) - (j : ℝ) = 1 := by exact_mod_cast h
    rw [h6]; norm_num
  · have h6 : (k : ℝ) - (j : ℝ) = -1 := by exact_mod_cast h
    rw [h6]; norm_num

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main := by
  have hss : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hss' : (-(Real.sqrt 3)⁻¹) * (-(Real.sqrt 3)⁻¹) = 1 / 3 := by
    rw [neg_mul_neg]; exact hss
  constructor
  · intro j k hjk
    refine Set.disjoint_left.mpr ?_
    rintro ⟨x, y, t, u⟩ hj hk
    have hj' : 0 ≤ u ∧ (((x + 2 * (j : ℝ)) ^ 2 + y ^ 2 + u) ^ 2 +
        (t - 8 * (j : ℝ) / Real.sqrt 3 - 4 * (j : ℝ) * y) ^ 2 = 16 / 9) := hj
    have hk' : 0 ≤ u ∧ (((x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u) ^ 2 +
        (t - 8 * (k : ℝ) / Real.sqrt 3 - 4 * (k : ℝ) * y) ^ 2 = 16 / 9) := hk
    obtain ⟨hu, hj1⟩ := hj'
    obtain ⟨-, hk1⟩ := hk'
    have hD := OMA.aux2_2106_06668 j k hjk (x + 2 * (j : ℝ)) (x + 2 * (k : ℝ))
      (OMA.aux0_2106_06668 _ _ _ _ hu hj1) (OMA.aux0_2106_06668 _ _ _ _ hu hk1) (by ring)
    refine OMA.aux_2106_06668 (x + 2 * (j : ℝ)) y u
      (t - 8 * (j : ℝ) * (Real.sqrt 3)⁻¹ - 4 * (j : ℝ) * y) (Real.sqrt 3)⁻¹
      ((k : ℝ) - (j : ℝ)) hD hu hss ?_ ?_
    · linear_combination hj1
    · linear_combination hk1
  · intro j k hjk
    refine Set.disjoint_left.mpr ?_
    rintro ⟨x, y, t, u⟩ hj hk
    have hj' : 0 ≤ u ∧ (((x + 2 * (j : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) ^ 2 +
        (t - 4 * (j : ℝ) * y + 4 * x / Real.sqrt 3) ^ 2 = 16 / 9) := hj
    have hk' : 0 ≤ u ∧ (((x + 2 * (k : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) ^ 2 +
        (t - 4 * (k : ℝ) * y + 4 * x / Real.sqrt 3) ^ 2 = 16 / 9) := hk
    obtain ⟨hu, hj1⟩ := hj'
    obtain ⟨-, hk1⟩ := hk'
    have hD := OMA.aux2_2106_06668 j k hjk (x + 2 * (j : ℝ)) (x + 2 * (k : ℝ))
      (OMA.aux0_2106_06668 _ _ _ _ hu hj1) (OMA.aux0_2106_06668 _ _ _ _ hu hk1) (by ring)
    refine OMA.aux_2106_06668 (x + 2 * (j : ℝ)) (y + 2 * (Real.sqrt 3)⁻¹) u
      (t - 4 * (j : ℝ) * y + 4 * x * (Real.sqrt 3)⁻¹) (-(Real.sqrt 3)⁻¹)
      ((k : ℝ) - (j : ℝ)) hD hu hss' ?_ ?_
    · linear_combination hj1
    · linear_combination hk1
