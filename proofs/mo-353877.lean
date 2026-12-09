import OMAStatements.S_mo_353877

open OMA.S_mo_353877

lemma sq_mod8 (w : ℤ) : w ^ 2 % 8 = 0 ∨ w ^ 2 % 8 = 1 ∨ w ^ 2 % 8 = 4 := by
  have h : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨ w % 8 = 4 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨
      w % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

lemma coprime_odd (j : ℤ) (hj : j % 2 = 1) : IsCoprime j 16 := by
  have h2 : IsCoprime j 2 := by
    refine ⟨1, -(j / 2), ?_⟩
    omega
  have := h2.pow_right (n := 4)
  norm_num at this
  exact this

lemma coprime_odd_add (j c : ℤ) (hj : j % 2 = 1) : IsCoprime j (j * c + 16) := by
  obtain ⟨a, b, hab⟩ := coprime_odd j hj
  exact ⟨a - b * c, b, by linear_combination hab⟩

/-- the 3-adic and 2-adic obstruction when 3 divides x, discriminant 1 -/
lemma caseA3 (j z : ℤ) (hj : j % 2 = 1) (h7 : j * (27 * j ^ 2 + 36 * j + 16) = z ^ 2) : False := by
  have hcop : IsCoprime (27 * j ^ 2 + 36 * j + 16) j := by
    have := coprime_odd_add j (27 * j + 36) hj
    have h' : j * (27 * j + 36) + 16 = 27 * j ^ 2 + 36 * j + 16 := by ring
    rw [h'] at this
    exact this.symm
  have hgcd := Int.isCoprime_iff_gcd_eq_one.1 hcop
  have hpos : 0 < 27 * j ^ 2 + 36 * j + 16 := by nlinarith [sq_nonneg (3 * j + 2)]
  obtain ⟨w, hw⟩ := Int.sq_of_gcd_eq_one hgcd (by rw [mul_comm]; exact h7)
  have hw' : 27 * j ^ 2 + 36 * j + 16 = w ^ 2 := by
    rcases hw with hw | hw
    · exact hw
    · nlinarith [sq_nonneg w]
  obtain ⟨n, hn⟩ : ∃ n, j = 2 * n + 1 := ⟨j / 2, by omega⟩
  obtain ⟨c, hc⟩ := Int.even_mul_succ_self n
  have : w ^ 2 = 8 * (13 * n ^ 2 + 22 * n + 9) + 4 * (n * (n + 1)) + 7 := by
    rw [← hw', hn]; ring
  have h8 := sq_mod8 w
  rw [hc] at this
  omega

lemma caseB3 (j z : ℤ) (hj : j % 2 = 1) (h7 : j * (27 * j ^ 2 - 36 * j + 16) = z ^ 2) : False := by
  have hcop : IsCoprime (27 * j ^ 2 - 36 * j + 16) j := by
    have := coprime_odd_add j (27 * j - 36) hj
    have h' : j * (27 * j - 36) + 16 = 27 * j ^ 2 - 36 * j + 16 := by ring
    rw [h'] at this
    exact this.symm
  have hgcd := Int.isCoprime_iff_gcd_eq_one.1 hcop
  have hpos : 0 < 27 * j ^ 2 - 36 * j + 16 := by nlinarith [sq_nonneg (3 * j - 2)]
  obtain ⟨w, hw⟩ := Int.sq_of_gcd_eq_one hgcd (by rw [mul_comm]; exact h7)
  have hw' : 27 * j ^ 2 - 36 * j + 16 = w ^ 2 := by
    rcases hw with hw | hw
    · exact hw
    · nlinarith [sq_nonneg w]
  obtain ⟨n, hn⟩ : ∃ n, j = 2 * n + 1 := ⟨j / 2, by omega⟩
  obtain ⟨c, hc⟩ := Int.even_mul_succ_self n
  have : w ^ 2 = 8 * (13 * n ^ 2 + 4 * n) + 4 * (n * (n + 1)) + 7 := by
    rw [← hw', hn]; ring
  have h8 := sq_mod8 w
  rw [hc] at this
  omega

lemma mordellA (x y : ℤ) (hx : x % 2 = 1) (h : y ^ 2 = x ^ 3 - 1728) : False := by
  have hb : 0 < x ^ 2 + 12 * x + 144 := by nlinarith [sq_nonneg (x + 6)]
  have hf : (x - 12) * (x ^ 2 + 12 * x + 144) = y ^ 2 := by linear_combination (-1 : ℤ) * h
  by_cases h3 : (3 : ℤ) ∣ x
  · obtain ⟨x', rfl⟩ := h3
    have h3y : (3 : ℤ) ∣ y := by
      have : (3 : ℤ) ∣ y ^ 2 := ⟨9 * x' ^ 3 - 576, by linear_combination h⟩
      exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨y1, rfl⟩ := h3y
    have h1 : y1 ^ 2 = 3 * x' ^ 3 - 192 := by
      have : 9 * (y1 ^ 2 - (3 * x' ^ 3 - 192)) = 0 := by linear_combination h
      linarith
    have h3y1 : (3 : ℤ) ∣ y1 := by
      have : (3 : ℤ) ∣ y1 ^ 2 := ⟨x' ^ 3 - 64, by linear_combination h1⟩
      exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨y2, rfl⟩ := h3y1
    have h2 : 3 * y2 ^ 2 = x' ^ 3 - 64 := by
      have : 3 * (3 * y2 ^ 2 - (x' ^ 3 - 64)) = 0 := by linear_combination h1
      linarith
    obtain ⟨u, rfl⟩ : ∃ u, x' = u + 4 := ⟨x' - 4, by ring⟩
    have h4 : u * (u ^ 2 + 12 * u + 48) = 3 * y2 ^ 2 := by linear_combination (-1 : ℤ) * h2
    have hu3 : (3 : ℤ) ∣ u := by
      have hd : (3 : ℤ) ∣ u * (u ^ 2 + 12 * u + 48) := ⟨y2 ^ 2, h4⟩
      rcases Int.prime_three.dvd_or_dvd hd with h' | h'
      · exact h'
      · have : (3 : ℤ) ∣ u ^ 2 := by
          have e : u ^ 2 = (u ^ 2 + 12 * u + 48) - 3 * (4 * u + 16) := by ring
          rw [e]
          exact dvd_sub h' (dvd_mul_right _ _)
        exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨k, rfl⟩ := hu3
    have h5 : 3 * k * (3 * k ^ 2 + 12 * k + 16) = y2 ^ 2 := by
      have : 3 * (3 * k * (3 * k ^ 2 + 12 * k + 16)) = 3 * y2 ^ 2 := by linear_combination h4
      linarith
    have hy2 : (3 : ℤ) ∣ y2 := by
      have : (3 : ℤ) ∣ y2 ^ 2 := ⟨k * (3 * k ^ 2 + 12 * k + 16), by rw [← h5]; ring⟩
      exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨z, rfl⟩ := hy2
    have h6 : k * (3 * k ^ 2 + 12 * k + 16) = 3 * z ^ 2 := by
      have : 3 * (k * (3 * k ^ 2 + 12 * k + 16)) = 3 * (3 * z ^ 2) := by linear_combination h5
      linarith
    have hk3 : (3 : ℤ) ∣ k := by
      have hd : (3 : ℤ) ∣ k * (3 * k ^ 2 + 12 * k + 16) := ⟨z ^ 2, h6⟩
      rcases Int.prime_three.dvd_or_dvd hd with h' | h'
      · exact h'
      · exfalso
        have : (3 : ℤ) ∣ 16 := by
          have e : (16 : ℤ) = (3 * k ^ 2 + 12 * k + 16) - 3 * (k ^ 2 + 4 * k) := by ring
          rw [e]
          exact dvd_sub h' (dvd_mul_right _ _)
        omega
    obtain ⟨j, rfl⟩ := hk3
    have h7 : j * (27 * j ^ 2 + 36 * j + 16) = z ^ 2 := by
      have : 3 * (j * (27 * j ^ 2 + 36 * j + 16)) = 3 * z ^ 2 := by linear_combination h6
      linarith
    have hj : j % 2 = 1 := by omega
    exact caseA3 j z hj h7
  · have hc2 : IsCoprime (x - 12) 2 := ⟨1, -((x - 12) / 2), by omega⟩
    have hc3 : IsCoprime (x - 12) 3 := by
      have := (Int.prime_three.irreducible.coprime_iff_not_dvd (n := x - 12)).2 (by omega)
      exact this.symm
    have hc432 : IsCoprime (x - 12) 432 := by
      have := (hc2.pow_right (n := 4)).mul_right (hc3.pow_right (n := 3))
      norm_num at this
      exact this
    have hcop : IsCoprime (x - 12) (x ^ 2 + 12 * x + 144) := by
      obtain ⟨a, c, hac⟩ := hc432
      exact ⟨a - c * (x + 24), c, by linear_combination hac⟩
    have hge : 0 ≤ x - 12 := by
      by_contra hlt
      push Not at hlt
      nlinarith [sq_nonneg y, mul_neg_of_neg_of_pos hlt hb]
    obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1 hcop) hf
    have hs' : x - 12 = s ^ 2 := by
      rcases hs with hs | hs
      · exact hs
      · exfalso
        have : s ^ 2 = 0 := by nlinarith [sq_nonneg s]
        have : x = 12 := by nlinarith
        omega
    obtain ⟨t, ht⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1 hcop.symm)
      (by rw [mul_comm]; exact hf)
    have ht' : x ^ 2 + 12 * x + 144 = t ^ 2 := by
      rcases ht with ht | ht
      · exact ht
      · nlinarith [sq_nonneg t]
    obtain ⟨u, hu0, hu⟩ : ∃ u : ℤ, 0 ≤ u ∧ t ^ 2 = u ^ 2 := ⟨|t|, abs_nonneg _, (sq_abs t).symm⟩
    have hx12 : x = s ^ 2 + 12 := by linarith
    have hu2 : u ^ 2 = (s ^ 2 + 18) ^ 2 + 108 := by
      rw [← hu, ← ht', hx12]; ring
    have hum : s ^ 2 + 18 + 1 ≤ u := by
      by_contra hlt
      push Not at hlt
      nlinarith [sq_nonneg s]
    have hs5 : s ^ 2 ≤ 35 := by nlinarith
    have hs6 : -5 ≤ s ∧ s ≤ 5 := by constructor <;> nlinarith
    have hu50 : u ≤ 50 := by nlinarith
    obtain ⟨hs6a, hs6b⟩ := hs6
    interval_cases s <;> interval_cases u <;> norm_num at hu2

lemma mordellB (x y : ℤ) (hx : x % 2 = 1) (h : y ^ 2 = x ^ 3 + 1728) : False := by
  have hb : 0 < x ^ 2 - 12 * x + 144 := by nlinarith [sq_nonneg (x - 6)]
  have hf : (x + 12) * (x ^ 2 - 12 * x + 144) = y ^ 2 := by linear_combination (-1 : ℤ) * h
  by_cases h3 : (3 : ℤ) ∣ x
  · obtain ⟨x', rfl⟩ := h3
    have h3y : (3 : ℤ) ∣ y := by
      have : (3 : ℤ) ∣ y ^ 2 := ⟨9 * x' ^ 3 + 576, by linear_combination h⟩
      exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨y1, rfl⟩ := h3y
    have h1 : y1 ^ 2 = 3 * x' ^ 3 + 192 := by
      have : 9 * (y1 ^ 2 - (3 * x' ^ 3 + 192)) = 0 := by linear_combination h
      linarith
    have h3y1 : (3 : ℤ) ∣ y1 := by
      have : (3 : ℤ) ∣ y1 ^ 2 := ⟨x' ^ 3 + 64, by linear_combination h1⟩
      exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨y2, rfl⟩ := h3y1
    have h2 : 3 * y2 ^ 2 = x' ^ 3 + 64 := by
      have : 3 * (3 * y2 ^ 2 - (x' ^ 3 + 64)) = 0 := by linear_combination h1
      linarith
    obtain ⟨u, rfl⟩ : ∃ u, x' = u - 4 := ⟨x' + 4, by ring⟩
    have h4 : u * (u ^ 2 - 12 * u + 48) = 3 * y2 ^ 2 := by linear_combination (-1 : ℤ) * h2
    have hu3 : (3 : ℤ) ∣ u := by
      have hd : (3 : ℤ) ∣ u * (u ^ 2 - 12 * u + 48) := ⟨y2 ^ 2, h4⟩
      rcases Int.prime_three.dvd_or_dvd hd with h' | h'
      · exact h'
      · have : (3 : ℤ) ∣ u ^ 2 := by
          have e : u ^ 2 = (u ^ 2 - 12 * u + 48) + 3 * (4 * u - 16) := by ring
          rw [e]
          exact dvd_add h' (dvd_mul_right _ _)
        exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨k, rfl⟩ := hu3
    have h5 : 3 * k * (3 * k ^ 2 - 12 * k + 16) = y2 ^ 2 := by
      have : 3 * (3 * k * (3 * k ^ 2 - 12 * k + 16)) = 3 * y2 ^ 2 := by linear_combination h4
      linarith
    have hy2 : (3 : ℤ) ∣ y2 := by
      have : (3 : ℤ) ∣ y2 ^ 2 := ⟨k * (3 * k ^ 2 - 12 * k + 16), by rw [← h5]; ring⟩
      exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨z, rfl⟩ := hy2
    have h6 : k * (3 * k ^ 2 - 12 * k + 16) = 3 * z ^ 2 := by
      have : 3 * (k * (3 * k ^ 2 - 12 * k + 16)) = 3 * (3 * z ^ 2) := by linear_combination h5
      linarith
    have hk3 : (3 : ℤ) ∣ k := by
      have hd : (3 : ℤ) ∣ k * (3 * k ^ 2 - 12 * k + 16) := ⟨z ^ 2, h6⟩
      rcases Int.prime_three.dvd_or_dvd hd with h' | h'
      · exact h'
      · exfalso
        have : (3 : ℤ) ∣ 16 := by
          have e : (16 : ℤ) = (3 * k ^ 2 - 12 * k + 16) - 3 * (k ^ 2 - 4 * k) := by ring
          rw [e]
          exact dvd_sub h' (dvd_mul_right _ _)
        omega
    obtain ⟨j, rfl⟩ := hk3
    have h7 : j * (27 * j ^ 2 - 36 * j + 16) = z ^ 2 := by
      have : 3 * (j * (27 * j ^ 2 - 36 * j + 16)) = 3 * z ^ 2 := by linear_combination h6
      linarith
    have hj : j % 2 = 1 := by omega
    exact caseB3 j z hj h7
  · have hc2 : IsCoprime (x + 12) 2 := ⟨1, -((x + 12) / 2), by omega⟩
    have hc3 : IsCoprime (x + 12) 3 := by
      have := (Int.prime_three.irreducible.coprime_iff_not_dvd (n := x + 12)).2 (by omega)
      exact this.symm
    have hc432 : IsCoprime (x + 12) 432 := by
      have := (hc2.pow_right (n := 4)).mul_right (hc3.pow_right (n := 3))
      norm_num at this
      exact this
    have hcop : IsCoprime (x + 12) (x ^ 2 - 12 * x + 144) := by
      obtain ⟨a, c, hac⟩ := hc432
      exact ⟨a - c * (x - 24), c, by linear_combination hac⟩
    have hge : 0 ≤ x + 12 := by
      by_contra hlt
      push Not at hlt
      nlinarith [sq_nonneg y, mul_neg_of_neg_of_pos hlt hb]
    obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1 hcop) hf
    have hs' : x + 12 = s ^ 2 := by
      rcases hs with hs | hs
      · exact hs
      · exfalso
        have : s ^ 2 = 0 := by nlinarith [sq_nonneg s]
        have : x = -12 := by nlinarith
        omega
    obtain ⟨t, ht⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1 hcop.symm)
      (by rw [mul_comm]; exact hf)
    have ht' : x ^ 2 - 12 * x + 144 = t ^ 2 := by
      rcases ht with ht | ht
      · exact ht
      · nlinarith [sq_nonneg t]
    obtain ⟨u, hu0, hu⟩ : ∃ u : ℤ, 0 ≤ u ∧ t ^ 2 = u ^ 2 := ⟨|t|, abs_nonneg _, (sq_abs t).symm⟩
    have hx12 : x = s ^ 2 - 12 := by linarith
    have hu2 : u ^ 2 = (s ^ 2 - 18) ^ 2 + 108 := by
      rw [← hu, ← ht', hx12]; ring
    have hs5 : s ^ 2 ≤ 71 := by
      by_contra hlt
      push Not at hlt
      have hum : s ^ 2 - 18 + 1 ≤ u := by
        by_contra hlt2
        push Not at hlt2
        nlinarith [sq_nonneg s]
      nlinarith
    have hs6 : -8 ≤ s ∧ s ≤ 8 := by constructor <;> nlinarith
    have h64 : s ^ 2 ≤ 64 := by nlinarith
    have hsq := sq_nonneg s
    have hm2 : (s ^ 2 - 18) ^ 2 ≤ 2116 := by nlinarith
    have hu50 : u ≤ 50 := by nlinarith
    obtain ⟨hs6a, hs6b⟩ := hs6
    interval_cases s <;> interval_cases u <;> norm_num at hu2

theorem OMA.solution : type_of% @OMA.S_mo_353877.main := by
  intro W hW
  have hΔ := Int.isUnit_iff.1 hW
  have hrel := W.c_relation
  by_cases hb2 : W.b₂ % 2 = 1
  · have hx : W.c₄ % 2 = 1 := by
      obtain ⟨m, hm⟩ : ∃ m, W.b₂ = 2 * m + 1 := ⟨W.b₂ / 2, by omega⟩
      have : W.c₄ = 2 * (2 * m ^ 2 + 2 * m - 12 * W.b₄) + 1 := by
        simp only [WeierstrassCurve.c₄]
        rw [hm]; ring
      omega
    rcases hΔ with hΔ | hΔ
    · apply mordellA W.c₄ W.c₆ hx
      rw [hΔ] at hrel
      linarith
    · apply mordellB W.c₄ W.c₆ hx
      rw [hΔ] at hrel
      linarith
  · have hev : W.a₁ % 2 = 0 := by
      by_contra hne
      obtain ⟨e, he⟩ : ∃ e, W.a₁ = 2 * e + 1 := ⟨W.a₁ / 2, by omega⟩
      have : W.b₂ = 2 * (2 * e ^ 2 + 2 * e + 2 * W.a₂) + 1 := by
        simp only [WeierstrassCurve.b₂]
        rw [he]; ring
      omega
    obtain ⟨e, he⟩ : ∃ e, W.a₁ = 2 * e := ⟨W.a₁ / 2, by omega⟩
    have hc4 : W.c₄ = 16 * ((e ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + e * W.a₃)) := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      rw [he]; ring
    have hc6 : W.c₆ = 8 * (-8 * (e ^ 2 + W.a₂) ^ 3 + 36 * (e ^ 2 + W.a₂) * (W.a₄ + e * W.a₃)
        - 27 * (W.a₃ ^ 2 + 4 * W.a₆)) := by
      simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
      rw [he]; ring
    generalize ((e ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + e * W.a₃)) = x1 at hc4
    generalize (-8 * (e ^ 2 + W.a₂) ^ 3 + 36 * (e ^ 2 + W.a₂) * (W.a₄ + e * W.a₃)
        - 27 * (W.a₃ ^ 2 + 4 * W.a₆)) = y1 at hc6
    rw [hc4, hc6] at hrel
    have h27 : y1 ^ 2 = 64 * x1 ^ 3 - 27 * W.Δ := by
      have : 64 * (y1 ^ 2 - (64 * x1 ^ 3 - 27 * W.Δ)) = 0 := by linear_combination hrel
      linarith
    have h8 := sq_mod8 y1
    generalize y1 ^ 2 = A at h27 h8
    generalize x1 ^ 3 = B at h27
    rcases hΔ with hΔ | hΔ <;> rw [hΔ] at h27 <;> omega
