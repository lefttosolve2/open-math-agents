import OMAStatements.S_mo_483584

namespace OMA.X_mo_483584

open OMA.S_mo_483584

private instance (a b : ℕ) : Decidable (tree a b) := by
  unfold tree
  infer_instance

private theorem finiteLower : ∀ a b : Fin 11, tree a b →
    ((a : ℕ)^2 + (b : ℕ)^2 < 9 → (1 : ℤ) ≤ (0*(a : ℕ) - (b : ℕ))^2) ∧
    ((a : ℕ)^2 + (b : ℕ)^2 < 17 → (9 : ℤ) ≤ ((a : ℕ) - 5*(b : ℕ))^2) ∧
    ((a : ℕ)^2 + (b : ℕ)^2 < 37 → (9 : ℤ) ≤ ((a : ℕ) - 7*(b : ℕ))^2) ∧
    ((a : ℕ)^2 + (b : ℕ)^2 < 101 → (9 : ℤ) ≤ ((a : ℕ) - 9*(b : ℕ))^2) := by
  decide +kernel

private theorem bounded (m a b : ℕ) (hm : m ≤ 101) (h : a^2+b^2 < m) :
    a < 11 ∧ b < 11 := by
  constructor <;> by_contra! hh
  · nlinarith [Nat.mul_le_mul hh hh]
  · nlinarith [Nat.mul_le_mul hh hh]

private theorem farFromThird (a b : ℕ) (h : tree a b) :
    (1/10 : ℝ) * (1 + (1/3 : ℝ)^2) ≤ ((a : ℝ)*(1/3)-b)^2 := by
  have hab : a ≠ 3*b := by
    intro he
    rcases h.2 with hP|⟨rfl,hP,_⟩
    · have hf : a^2+b^2 = (2*b)*(5*b) := by rw [he]; ring
      rw [hf, Nat.prime_mul_iff] at hP
      omega
    · norm_num at he
      exact hP.ne_zero he
  have hi : (a : ℤ) - 3*(b : ℤ) ≠ 0 := by
    intro he
    apply hab
    exact_mod_cast (sub_eq_zero.1 he)
  have hpos : (1 : ℤ) ≤ |(a : ℤ)-3*(b : ℤ)| := by
    have hh := abs_pos.2 hi
    omega
  have hr : (1 : ℝ) ≤ |(a : ℝ)-3*(b : ℝ)| := by exact_mod_cast hpos
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg _)).2 hr
  rw [sq_abs] at hs
  nlinarith only [hs]

private theorem upperCell (R r t c l u : ℝ) (a b : ℕ) (htree : tree a b)
    (hR : (a : ℝ)^2 + (b : ℝ)^2 ≤ R^2) (hr : c ≤ r^2) (hc : c ≤ (a : ℝ)^2)
    (hl : ((a : ℝ)*l-b)^2 ≤ c*(1+l^2)) (hu : ((a : ℝ)*u-b)^2 ≤ c*(1+u^2))
    (hlt : l ≤ t) (htu : t ≤ u) (hlu : l < u) :
    ∃ a b : ℕ, tree a b ∧ (a : ℝ)^2 + (b : ℝ)^2 ≤ R^2 ∧
        ((a : ℝ)*t-b)^2 ≤ r^2*(1+t^2) := by
  refine ⟨a,b,htree,hR,?_⟩
  let q (x : ℝ) := ((a : ℝ)*x-b)^2-c*(1+x^2)
  have he : (u-l)*q t = (u-t)*q l + (t-l)*q u -
      (u-l)*((a : ℝ)^2-c)*(t-l)*(u-t) := by
    dsimp [q]
    ring
  have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 htu) (sub_nonpos.2 hl)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hlt) (sub_nonpos.2 hu)
  have h3 := mul_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.2 hlu.le) (sub_nonneg.2 hc)) (sub_nonneg.2 hlt))
    (sub_nonneg.2 htu)
  have hq : q t ≤ 0 := nonpos_of_mul_nonpos_right (he.trans_le (by
    change (u-t)*q l + (t-l)*q u - _ ≤ 0
    change (u-t)*q l ≤ 0 at h1
    change (t-l)*q u ≤ 0 at h2
    linarith only [h1,h2,h3])) (sub_pos.2 hlu)
  exact (sub_nonpos.1 hq).trans (mul_le_mul_of_nonneg_right hr (by positivity))

private theorem cover2 (R r : ℝ) (hR : 2 ≤ R^2) (hr : 1 ≤ r^2) :
    blocked R r := by
  intro t ht₀ ht₁
  exact upperCell R r t 1 0 1 1 1
      (by decide) (by norm_num; exact hR) hr (by norm_num)
      (by norm_num) (by norm_num) ht₀ ht₁ (by norm_num)

private theorem cover9 (R r : ℝ) (hR : 9 ≤ R^2) (hr : (9/26) ≤ r^2) :
    blocked R r := by
  intro t ht₀ ht₁
  by_cases h1 : t ≤ (1/5)
  · exact upperCell R r t (9/26) 0 (1/5) 3 0
      (by decide) (by norm_num; exact hR) hr (by norm_num)
      (by norm_num) (by norm_num) ht₀ h1 (by norm_num)
  by_cases h2 : t ≤ (2/3)
  · exact upperCell R r t (9/26) (1/5) (2/3) 2 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2 (by norm_num)
  exact upperCell R r t (9/26) (2/3) 1 1 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h2)) ht₁ (by norm_num)

private theorem cover17 (R r : ℝ) (hR : 17 ≤ R^2) (hr : (9/50) ≤ r^2) :
    blocked R r := by
  intro t ht₀ ht₁
  by_cases h1 : t ≤ (1/7)
  · exact upperCell R r t (9/50) 0 (1/7) 3 0
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) ht₀ h1 (by norm_num)
  by_cases h2 : t ≤ (1/3)
  · exact upperCell R r t (9/50) (1/7) (1/3) 4 1
      (by decide) (by norm_num; exact hR) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2 (by norm_num)
  by_cases h3 : t ≤ (2/3)
  · exact upperCell R r t (9/50) (1/3) (2/3) 2 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h2)) h3 (by norm_num)
  exact upperCell R r t (9/50) (2/3) 1 1 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h3)) ht₁ (by norm_num)

private theorem cover37 (R r : ℝ) (hR : 37 ≤ R^2) (hr : (9/82) ≤ r^2) :
    blocked R r := by
  intro t ht₀ ht₁
  by_cases h1 : t ≤ (1/9)
  · exact upperCell R r t (9/82) 0 (1/9) 3 0
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) ht₀ h1 (by norm_num)
  by_cases h2 : t ≤ (1/5)
  · exact upperCell R r t (9/82) (1/9) (1/5) 6 1
      (by decide) (by norm_num; exact hR) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2 (by norm_num)
  by_cases h3 : t ≤ (1/3)
  · exact upperCell R r t (9/82) (1/5) (1/3) 4 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h2)) h3 (by norm_num)
  by_cases h4 : t ≤ (2/3)
  · exact upperCell R r t (9/82) (1/3) (2/3) 2 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h3)) h4 (by norm_num)
  exact upperCell R r t (9/82) (2/3) 1 1 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h4)) ht₁ (by norm_num)

private theorem cover101 (R r : ℝ) (hR : 101 ≤ R^2) (hr : (1/10) ≤ r^2) :
    blocked R r := by
  intro t ht₀ ht₁
  by_cases h1 : t ≤ (1/13)
  · exact upperCell R r t (1/10) 0 (1/13) 3 0
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) ht₀ h1 (by norm_num)
  by_cases h2 : t ≤ (1/8)
  · exact upperCell R r t (1/10) (1/13) (1/8) 10 1
      (by decide) (by norm_num; exact hR) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2 (by norm_num)
  by_cases h3 : t ≤ (1/5)
  · exact upperCell R r t (1/10) (1/8) (1/5) 6 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h2)) h3 (by norm_num)
  by_cases h4 : t ≤ (1/3)
  · exact upperCell R r t (1/10) (1/5) (1/3) 4 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h3)) h4 (by norm_num)
  by_cases h5 : t ≤ (2/3)
  · exact upperCell R r t (1/10) (1/3) (2/3) 2 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h4)) h5 (by norm_num)
  exact upperCell R r t (1/10) (2/3) 1 1 1
      (by decide) (by norm_num; linarith only [hR]) hr (by norm_num)
      (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge h5)) ht₁ (by norm_num)

private theorem lower2 (R r : ℝ) (hR : R^2 < 9) (h : blocked R r) : 1 ≤ r^2 := by
  obtain ⟨a,b,ht,ha,hb⟩ := h 0 (by norm_num) (by norm_num)
  have hs : a^2+b^2 < 9 := by
    exact_mod_cast (ha.trans_lt hR)
  obtain ⟨ha',hb'⟩ := bounded 9 a b (by decide) hs
  have hv := (finiteLower ⟨a,ha'⟩ ⟨b,hb'⟩ ht).1 hs
  have he : (1 : ℝ) ≤ (0*(a : ℝ)-b)^2 := by exact_mod_cast hv
  nlinarith only [he, hb]

private theorem lower9 (R r : ℝ) (hR : R^2 < 17) (h : blocked R r) : (9/26) ≤ r^2 := by
  obtain ⟨a,b,ht,ha,hb⟩ := h (1/5) (by norm_num) (by norm_num)
  have hs : a^2+b^2 < 17 := by
    exact_mod_cast (ha.trans_lt hR)
  obtain ⟨ha',hb'⟩ := bounded 17 a b (by decide) hs
  have hv := (finiteLower ⟨a,ha'⟩ ⟨b,hb'⟩ ht).2.1 hs
  have he : (9 : ℝ) ≤ ((a : ℝ)-5*b)^2 := by exact_mod_cast hv
  norm_num at hb
  nlinarith only [hb, he]

private theorem lower17 (R r : ℝ) (hR : R^2 < 37) (h : blocked R r) : (9/50) ≤ r^2 := by
  obtain ⟨a,b,ht,ha,hb⟩ := h (1/7) (by norm_num) (by norm_num)
  have hs : a^2+b^2 < 37 := by
    exact_mod_cast (ha.trans_lt hR)
  obtain ⟨ha',hb'⟩ := bounded 37 a b (by decide) hs
  have hv := (finiteLower ⟨a,ha'⟩ ⟨b,hb'⟩ ht).2.2.1 hs
  have he : (9 : ℝ) ≤ ((a : ℝ)-7*b)^2 := by exact_mod_cast hv
  norm_num at hb
  nlinarith only [hb, he]

private theorem lower37 (R r : ℝ) (hR : R^2 < 101) (h : blocked R r) : (9/82) ≤ r^2 := by
  obtain ⟨a,b,ht,ha,hb⟩ := h (1/9) (by norm_num) (by norm_num)
  have hs : a^2+b^2 < 101 := by
    exact_mod_cast (ha.trans_lt hR)
  obtain ⟨ha',hb'⟩ := bounded 101 a b (by decide) hs
  have hv := (finiteLower ⟨a,ha'⟩ ⟨b,hb'⟩ ht).2.2.2 hs
  have he : (9 : ℝ) ≤ ((a : ℝ)-9*b)^2 := by exact_mod_cast hv
  norm_num at hb
  nlinarith only [hb, he]

private theorem lower101 (R r : ℝ) (h : blocked R r) : (1/10) ≤ r^2 := by
  obtain ⟨a,b,ht,ha,hb⟩ := h (1/3) (by norm_num) (by norm_num)
  have he := farFromThird a b ht
  norm_num at he hb
  nlinarith only [hb, he]

theorem result : type_of% @OMA.S_mo_483584.main := by
  intro R r hR hr
  have hmin (h : blocked R r) : 2 ≤ R^2 := by
    obtain ⟨a,b,ht,ha,_⟩ := h 0 le_rfl (by norm_num)
    have hn : 2 ≤ a^2+b^2 := by
      rcases ht.2 with hp|⟨rfl,hp,_⟩
      · exact hp.two_le
      · have he := Nat.mul_le_mul hp.two_le hp.two_le
        nlinarith
    exact (by exact_mod_cast hn : (2 : ℝ) ≤ (a : ℝ)^2+(b : ℝ)^2).trans ha
  rw [criticalSq]
  split_ifs with h9 h17 h37 h101
  · exact ⟨fun h ↦ ⟨hmin h, lower2 R r h9 h⟩,
      fun ⟨h₂,hc⟩ ↦ cover2 R r h₂ hc⟩
  · exact ⟨fun h ↦ ⟨hmin h, lower9 R r h17 h⟩,
      fun ⟨h₂,hc⟩ ↦ cover9 R r (le_of_not_gt h9) hc⟩
  · exact ⟨fun h ↦ ⟨hmin h, lower17 R r h37 h⟩,
      fun ⟨h₂,hc⟩ ↦ cover17 R r (le_of_not_gt h17) hc⟩
  · exact ⟨fun h ↦ ⟨hmin h, lower37 R r h101 h⟩,
      fun ⟨h₂,hc⟩ ↦ cover37 R r (le_of_not_gt h37) hc⟩
  · exact ⟨fun h ↦ ⟨hmin h, lower101 R r h⟩,
      fun ⟨_,hc⟩ ↦ cover101 R r (le_of_not_gt h101) hc⟩

end OMA.X_mo_483584

theorem OMA.solution : type_of% @OMA.S_mo_483584.main := OMA.X_mo_483584.result
