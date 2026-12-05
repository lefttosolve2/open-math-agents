import OMAStatements.S_arxiv_2508_17485

open Polynomial

private lemma exists_cube_root (z : ℂ) : ∃ w : ℂ, w ^ 3 = z := by
  have hdeg : (X ^ 3 - C z : Polynomial ℂ).degree ≠ 0 := by
    have h3 : (X ^ 3 - C z : Polynomial ℂ).natDegree = 3 := by
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      rw [h0] at h3
      simp at h3)]
    rw [h3]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 3 - C z : Polynomial ℂ) hdeg
  refine ⟨w, ?_⟩
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hw
  exact sub_eq_zero.mp hw

private lemma exists_prim_cube_root : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 ∧ ω ^ 3 = 1 ∧ ω ≠ 1 := by
  have hdeg : (X ^ 2 + X + 1 : Polynomial ℂ).degree ≠ 0 := by
    have h2 : (X ^ 2 + X + 1 : Polynomial ℂ).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      rw [h0] at h2
      simp at h2)]
    rw [h2]
    decide
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : Polynomial ℂ) hdeg
  rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one] at hω
  refine ⟨ω, hω, ?_, ?_⟩
  · linear_combination (ω - 1) * hω
  · intro h1
    rw [h1] at hω
    norm_num at hω

private lemma isCoprime_linear_comb {p q : Polynomial ℂ} (hpq : IsCoprime p q)
    {a b : ℂ} (hab : a ≠ b) : IsCoprime (p + C a * q) (p + C b * q) := by
  obtain ⟨u, v, huv⟩ := hpq
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hq : C (a - b)⁻¹ * ((p + C a * q) - (p + C b * q)) = q := by
    have : (p + C a * q) - (p + C b * q) = C (a - b) * q := by
      rw [map_sub]
      ring
    rw [this, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
  have hp : (p + C a * q) - C a * q = p := by ring
  refine ⟨u + (v - u * C a) * C (a - b)⁻¹, -(v - u * C a) * C (a - b)⁻¹, ?_⟩
  calc
    (u + (v - u * C a) * C (a - b)⁻¹) * (p + C a * q) +
        -(v - u * C a) * C (a - b)⁻¹ * (p + C b * q)
        = u * (p + C a * q) + (v - u * C a) * (C (a - b)⁻¹ * ((p + C a * q) - (p + C b * q))) := by
          ring
    _ = u * (p + C a * q) + (v - u * C a) * q := by rw [hq]
    _ = u * p + v * q := by ring
    _ = 1 := huv

private lemma isUnit_gcd_of_isCoprime {a b : Polynomial ℂ} (h : IsCoprime a b) :
    IsUnit (gcd a b) := by
  obtain ⟨u, v, huv⟩ := h
  refine isUnit_of_dvd_one ?_
  rw [← huv]
  exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left a b) u) (dvd_mul_of_dvd_right (gcd_dvd_right a b) v)

private lemma is_cube_of_associated_cube {f g : Polynomial ℂ} (h : Associated (g ^ 3) f) :
    ∃ u : Polynomial ℂ, f = u ^ 3 := by
  obtain ⟨ε, hε⟩ := h
  have hunit : IsUnit (ε : Polynomial ℂ) := ε.isUnit
  rw [Polynomial.isUnit_iff] at hunit
  obtain ⟨c, _, hc⟩ := hunit
  obtain ⟨α, hα⟩ := exists_cube_root c
  refine ⟨g * C α, ?_⟩
  rw [← hε, ← hc, mul_pow, ← map_pow, hα]

private lemma isCoprime_of_pow_dvd {p q : Polynomial ℂ} (hpq : IsCoprime p q)
    {u v : Polynomial ℂ} (hu : p = u ^ 3) (hv : q = v ^ 3) : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := hpq
  rw [hu, hv] at hab
  refine ⟨a * u ^ 2, b * v ^ 2, ?_⟩
  linear_combination hab

private lemma natDegree_eq_zero_of_cubic :
    ∀ n : ℕ, ∀ p q r : Polynomial ℂ,
      IsCoprime p q → r ≠ 0 → p ^ 3 + q ^ 3 = r ^ 3 →
      max p.natDegree (max q.natDegree r.natDegree) ≤ n →
      p.natDegree = 0 ∧ q.natDegree = 0 ∧ r.natDegree = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p q r hpq hr hsum hdeg
    by_cases hp0 : p = 0
    · rw [hp0] at hpq hsum
      have hqu : IsUnit q := isCoprime_zero_left.mp hpq
      have hqd : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hrd : r.natDegree = 0 := by
        have h3 : (r ^ 3).natDegree = (q ^ 3).natDegree := by
          rw [← hsum]
          simp
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hqd] at h3
        omega
      simp [hp0, hqd, hrd]
    by_cases hq0 : q = 0
    · rw [hq0] at hpq hsum
      have hpu : IsUnit p := isCoprime_zero_right.mp hpq
      have hpd : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hpu
      have hrd : r.natDegree = 0 := by
        have h3 : (r ^ 3).natDegree = (p ^ 3).natDegree := by
          rw [← hsum]
          simp
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hpd] at h3
        omega
      simp [hq0, hpd, hrd]
    by_cases hn0 : max p.natDegree (max q.natDegree r.natDegree) = 0
    · omega
    obtain ⟨ω, hω2, hω3, hω1⟩ := exists_prim_cube_root
    have hω2_ne_1 : ω ^ 2 ≠ 1 := by
      intro h
      have : ω = 1 := by linear_combination hω3 - ω * h
      exact hω1 this
    have hω_ne_ω2 : ω ≠ ω ^ 2 := by
      intro h
      have hω0 : ω ≠ 0 := by
        intro h0
        rw [h0] at hω3
        norm_num at hω3
      apply hω1
      exact mul_left_cancel₀ hω0 (by linear_combination -h)
    have hfac : (p + C (1 : ℂ) * q) * ((p + C ω * q) * (p + C (ω ^ 2) * q)) = r ^ 3 := by
      rw [← hsum]
      have hC1 : C (1 + ω + ω ^ 2) = (0 : Polynomial ℂ) := by
        have : (1 + ω + ω ^ 2 : ℂ) = 0 := by linear_combination hω2
        rw [this, map_zero]
      have hC2 : C (ω + ω ^ 2 + ω ^ 3) = (0 : Polynomial ℂ) := by
        have : (ω + ω ^ 2 + ω ^ 3 : ℂ) = 0 := by linear_combination hω2 + hω3
        rw [this, map_zero]
      have hC3 : C (ω ^ 3) = (1 : Polynomial ℂ) := by rw [hω3, map_one]
      have hexp :
          (p + C (1 : ℂ) * q) * ((p + C ω * q) * (p + C (ω ^ 2) * q)) =
            p ^ 3 + C (1 + ω + ω ^ 2) * p ^ 2 * q +
              C (ω + ω ^ 2 + ω ^ 3) * p * q ^ 2 + C (ω ^ 3) * q ^ 3 := by
        simp only [map_add, map_mul, map_pow, map_one]
        ring
      rw [hexp, hC1, hC2, hC3]
      ring
    have hc12 : IsCoprime (p + C (1 : ℂ) * q) (p + C ω * q) :=
      isCoprime_linear_comb hpq hω1.symm
    have hc13 : IsCoprime (p + C (1 : ℂ) * q) (p + C (ω ^ 2) * q) :=
      isCoprime_linear_comb hpq hω2_ne_1.symm
    have hc23 : IsCoprime (p + C ω * q) (p + C (ω ^ 2) * q) :=
      isCoprime_linear_comb hpq hω_ne_ω2
    have h1_assoc : ∃ d, Associated (d ^ 3) (p + C (1 : ℂ) * q) :=
      exists_associated_pow_of_mul_eq_pow (isUnit_gcd_of_isCoprime (hc12.mul_right hc13)) hfac
    have h2_assoc : ∃ d, Associated (d ^ 3) (p + C ω * q) := by
      have hfac2 : (p + C ω * q) * ((p + C (1 : ℂ) * q) * (p + C (ω ^ 2) * q)) = r ^ 3 := by
        linear_combination hfac
      exact exists_associated_pow_of_mul_eq_pow (isUnit_gcd_of_isCoprime (hc12.symm.mul_right hc23)) hfac2
    have h3_assoc : ∃ d, Associated (d ^ 3) (p + C (ω ^ 2) * q) := by
      have hfac3 : (p + C (ω ^ 2) * q) * ((p + C (1 : ℂ) * q) * (p + C ω * q)) = r ^ 3 := by
        linear_combination hfac
      exact exists_associated_pow_of_mul_eq_pow (isUnit_gcd_of_isCoprime (hc13.symm.mul_right hc23.symm)) hfac3
    obtain ⟨d1, hd1⟩ := h1_assoc
    obtain ⟨d2, hd2⟩ := h2_assoc
    obtain ⟨d3, hd3⟩ := h3_assoc
    obtain ⟨u, hu⟩ := is_cube_of_associated_cube hd1
    obtain ⟨v, hv⟩ := is_cube_of_associated_cube hd2
    obtain ⟨w, hw⟩ := is_cube_of_associated_cube hd3
    obtain ⟨α, hα⟩ := exists_cube_root ω
    obtain ⟨β, hβ⟩ := exists_cube_root (-(ω ^ 2))
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0] at hα
      have : ω = 0 := by simpa using hα.symm
      rw [this] at hω3
      norm_num at hω3
    have hβ0 : β ≠ 0 := by
      intro h0
      rw [h0] at hβ
      have : ω ^ 2 = 0 := by linear_combination hβ
      have : ω ^ 3 = 0 := by linear_combination ω * this
      rw [hω3] at this
      norm_num at this
    have hrel : u ^ 3 + (C α * v) ^ 3 = (C β * w) ^ 3 := by
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hα, hβ, ← hu, ← hv, ← hw]
      have hC1 : C (1 + ω + ω ^ 2) = (0 : Polynomial ℂ) := by
        have : (1 + ω + ω ^ 2 : ℂ) = 0 := by linear_combination hω2
        rw [this, map_zero]
      have hC2 : C (1 + ω ^ 2 + ω ^ 4) = (0 : Polynomial ℂ) := by
        have : (1 + ω ^ 2 + ω ^ 4 : ℂ) = 0 := by linear_combination hω2 + ω * hω3
        rw [this, map_zero]
      have hlin :
          (p + C (1 : ℂ) * q) + C ω * (p + C ω * q) + C (ω ^ 2) * (p + C (ω ^ 2) * q) = 0 := by
        have :
            (p + C (1 : ℂ) * q) + C ω * (p + C ω * q) + C (ω ^ 2) * (p + C (ω ^ 2) * q) =
              C (1 + ω + ω ^ 2) * p + C (1 + ω ^ 2 + ω ^ 4) * q := by
          simp only [map_add, map_mul, map_pow, map_one]
          ring
        rw [this, hC1, hC2]
        ring
      simp only [map_neg]
      linear_combination hlin
    have hcop_uv : IsCoprime u v := isCoprime_of_pow_dvd hc12 hu hv
    have hcop_uαv : IsCoprime u (C α * v) := by
      obtain ⟨cu, cv, hcuv⟩ := hcop_uv
      refine ⟨cu, cv * C α⁻¹, ?_⟩
      calc
        cu * u + cv * C α⁻¹ * (C α * v)
            = cu * u + cv * (C α⁻¹ * C α) * v := by ring
        _ = cu * u + cv * C (α⁻¹ * α) * v := by rw [← map_mul]
        _ = cu * u + cv * v := by rw [inv_mul_cancel₀ hα0, map_one, mul_one]
        _ = 1 := hcuv
    have hw0 : C β * w ≠ 0 := by
      intro h0
      have hwz : w = 0 := by
        have := mul_eq_zero.mp h0
        rcases this with hC | hwz
        · exact absurd (C_eq_zero.mp hC) hβ0
        · exact hwz
      rw [hwz] at hw
      have hr0 : r ^ 3 = 0 := by
        rw [← hfac, hw]
        ring
      exact hr (eq_zero_of_pow_eq_zero hr0)
    have hM_ge : 1 ≤ max p.natDegree (max q.natDegree r.natDegree) := by omega
    have hdeg_lin : ∀ c : ℂ, (p + C c * q).natDegree ≤ max p.natDegree q.natDegree := fun c =>
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (le_max_left _ _) (le_trans (Polynomial.natDegree_C_mul_le c q) (le_max_right _ _)))
    have hdu : 3 * u.natDegree ≤ max p.natDegree q.natDegree := by
      rw [← Polynomial.natDegree_pow, ← hu]
      exact hdeg_lin 1
    have hdv : 3 * (C α * v).natDegree ≤ max p.natDegree q.natDegree := by
      rw [Polynomial.natDegree_C_mul hα0, ← Polynomial.natDegree_pow, ← hv]
      exact hdeg_lin ω
    have hdw : 3 * (C β * w).natDegree ≤ max p.natDegree q.natDegree := by
      rw [Polynomial.natDegree_C_mul hβ0, ← Polynomial.natDegree_pow, ← hw]
      exact hdeg_lin (ω ^ 2)
    have hlt : max u.natDegree (max (C α * v).natDegree (C β * w).natDegree) < n := by omega
    obtain ⟨hu0, hv0, hw0'⟩ := ih _ hlt u (C α * v) (C β * w) hcop_uαv hw0 hrel le_rfl
    have h1_0 : (p + C (1 : ℂ) * q).natDegree = 0 := by
      rw [hu, Polynomial.natDegree_pow, hu0]
    have h2_0 : (p + C ω * q).natDegree = 0 := by
      rw [hv, Polynomial.natDegree_pow]
      rw [Polynomial.natDegree_C_mul hα0] at hv0
      simp [hv0]
    have hq_deg : q.natDegree = 0 := by
      have hdiff : C (1 - ω) * q = (p + C (1 : ℂ) * q) - (p + C ω * q) := by
        rw [map_sub, map_one]
        ring
      have h1ω : (1 - ω : ℂ) ≠ 0 := sub_ne_zero.mpr hω1.symm
      have hle : (C (1 - ω) * q).natDegree ≤ 0 := by
        rw [hdiff]
        exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) (by omega))
      rw [Polynomial.natDegree_C_mul h1ω] at hle
      omega
    have hp_deg : p.natDegree = 0 := by
      have hp_eq : p = (p + C (1 : ℂ) * q) - C (1 : ℂ) * q := by ring
      have hle : p.natDegree ≤ 0 := by
        rw [hp_eq]
        exact le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (by omega) (le_trans (Polynomial.natDegree_C_mul_le (1 : ℂ) q) (by omega)))
      omega
    have hr_deg : r.natDegree = 0 := by
      have hle : (r ^ 3).natDegree ≤ 0 := by
        rw [← hsum]
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by rw [Polynomial.natDegree_pow, hp_deg]) (by rw [Polynomial.natDegree_pow, hq_deg]))
      rw [Polynomial.natDegree_pow] at hle
      omega
    exact ⟨hp_deg, hq_deg, hr_deg⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17485.main := by
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := exists_cube_root (1 - z ^ 3)
    refine ⟨algebraMap ℂ (RatFunc ℂ) w, ?_⟩
    rw [← map_pow, ← map_pow, ← map_add, hw, add_sub_cancel, map_one]
  · rintro ⟨y, hxy⟩
    set nx : Polynomial ℂ := x.num
    set dx : Polynomial ℂ := x.denom
    set ny : Polynomial ℂ := y.num
    set dy : Polynomial ℂ := y.denom
    have hdx0 : dx ≠ 0 := RatFunc.denom_ne_zero x
    have hdy0 : dy ≠ 0 := RatFunc.denom_ne_zero y
    have halg_ne : ∀ f : Polynomial ℂ, f ≠ 0 → algebraMap (Polynomial ℂ) (RatFunc ℂ) f ≠ 0 := by
      intro f hf h0
      exact hf (RatFunc.algebraMap_injective ℂ (by simpa using h0))
    have hDx : algebraMap (Polynomial ℂ) (RatFunc ℂ) dx ≠ 0 := halg_ne dx hdx0
    have hDy : algebraMap (Polynomial ℂ) (RatFunc ℂ) dy ≠ 0 := halg_ne dy hdy0
    have hx_eq : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) nx /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) dx := (RatFunc.num_div_denom x).symm
    have hy_eq : y = algebraMap (Polynomial ℂ) (RatFunc ℂ) ny /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) dy := (RatFunc.num_div_denom y).symm
    have hx' : algebraMap (Polynomial ℂ) (RatFunc ℂ) nx =
        x * algebraMap (Polynomial ℂ) (RatFunc ℂ) dx := by
      rw [hx_eq, div_mul_cancel₀ _ hDx]
    have hy' : algebraMap (Polynomial ℂ) (RatFunc ℂ) ny =
        y * algebraMap (Polynomial ℂ) (RatFunc ℂ) dy := by
      rw [hy_eq, div_mul_cancel₀ _ hDy]
    set A : Polynomial ℂ := nx * dy
    set B : Polynomial ℂ := ny * dx
    set D : Polynomial ℂ := dx * dy
    have hD0 : D ≠ 0 := mul_ne_zero hdx0 hdy0
    have hAB_eq : A ^ 3 + B ^ 3 = D ^ 3 := by
      apply RatFunc.algebraMap_injective ℂ
      rw [map_add, map_pow, map_pow, map_pow]
      simp only [A, B, D, map_mul, hx', hy']
      calc
        (x * algebraMap (Polynomial ℂ) (RatFunc ℂ) dx *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) dy) ^ 3 +
          (y * algebraMap (Polynomial ℂ) (RatFunc ℂ) dy *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) dx) ^ 3
            = (x ^ 3 + y ^ 3) * (algebraMap (Polynomial ℂ) (RatFunc ℂ) dx *
                algebraMap (Polynomial ℂ) (RatFunc ℂ) dy) ^ 3 := by ring
        _ = (algebraMap (Polynomial ℂ) (RatFunc ℂ) dx *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) dy) ^ 3 := by rw [hxy, one_mul]
    set g : Polynomial ℂ := EuclideanDomain.gcd A B
    have hg0 : g ≠ 0 := by
      intro h0
      have hA0 : A = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hB0 : B = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      rw [hA0, hB0] at hAB_eq
      exact hD0 (by simpa using hAB_eq.symm)
    obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right A B
    have hg3_dvd : g ^ 3 ∣ D ^ 3 := by
      refine ⟨p ^ 3 + q ^ 3, ?_⟩
      have hp' : A = g * p := hp
      have hq' : B = g * q := hq
      calc
        D ^ 3 = A ^ 3 + B ^ 3 := hAB_eq.symm
        _ = (g * p) ^ 3 + (g * q) ^ 3 := by rw [hp', hq']
        _ = g ^ 3 * (p ^ 3 + q ^ 3) := by ring
    have hg_dvd_D : g ∣ D := by
      set d : Polynomial ℂ := EuclideanDomain.gcd g D
      have hd0 : d ≠ 0 := by
        intro h0
        exact hg0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_left g D
      obtain ⟨D', hD'⟩ := EuclideanDomain.gcd_dvd_right g D
      have hcop : IsCoprime g' D' := by
        refine ⟨EuclideanDomain.gcdA g D, EuclideanDomain.gcdB g D, ?_⟩
        apply mul_left_cancel₀ hd0
        calc
          d * (EuclideanDomain.gcdA g D * g' + EuclideanDomain.gcdB g D * D')
              = (d * g') * EuclideanDomain.gcdA g D + (d * D') * EuclideanDomain.gcdB g D := by ring
          _ = g * EuclideanDomain.gcdA g D + D * EuclideanDomain.gcdB g D := by rw [← hg', ← hD']
          _ = d := (EuclideanDomain.gcd_eq_gcd_ab g D).symm
          _ = d * 1 := (mul_one d).symm
      have hg'3_dvd : g' ^ 3 ∣ D' ^ 3 := by
        obtain ⟨k, hk⟩ := hg3_dvd
        refine ⟨k, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero 3 hd0)
        calc
          d ^ 3 * D' ^ 3 = (d * D') ^ 3 := by ring
          _ = D ^ 3 := by rw [← hD']
          _ = g ^ 3 * k := hk
          _ = (d * g') ^ 3 * k := by rw [hg']
          _ = d ^ 3 * (g' ^ 3 * k) := by ring
      have hcop3 : IsCoprime (g' ^ 3) (D' ^ 3) := (hcop.pow_left).pow_right
      obtain ⟨u, v, huv⟩ := hcop3
      obtain ⟨k, hk⟩ := hg'3_dvd
      have hu_g' : IsUnit g' := by
        refine isUnit_of_dvd_one ?_
        refine ⟨g' ^ 2 * (u + v * k), ?_⟩
        calc
          1 = u * g' ^ 3 + v * D' ^ 3 := huv.symm
          _ = u * g' ^ 3 + v * (g' ^ 3 * k) := by rw [hk]
          _ = g' * (g' ^ 2 * (u + v * k)) := by ring
      obtain ⟨uinv, huinv⟩ := hu_g'.exists_right_inv
      refine ⟨uinv * D', ?_⟩
      calc
        D = d * D' := hD'
        _ = d * (g' * uinv) * D' := by rw [huinv, mul_one]
        _ = (d * g') * (uinv * D') := by ring
        _ = g * (uinv * D') := by rw [← hg']
    obtain ⟨r, hr⟩ := hg_dvd_D
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact hD0 hr
    have hpqr : p ^ 3 + q ^ 3 = r ^ 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hg0)
      calc
        g ^ 3 * (p ^ 3 + q ^ 3) = (g * p) ^ 3 + (g * q) ^ 3 := by ring
        _ = A ^ 3 + B ^ 3 := by rw [← hp, ← hq]
        _ = D ^ 3 := hAB_eq
        _ = (g * r) ^ 3 := by rw [hr]
        _ = g ^ 3 * r ^ 3 := by ring
    have hpq_cop : IsCoprime p q := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
      refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
      apply mul_left_cancel₀ hg0
      calc
        g * (EuclideanDomain.gcdA A B * p + EuclideanDomain.gcdB A B * q)
            = (g * p) * EuclideanDomain.gcdA A B + (g * q) * EuclideanDomain.gcdB A B := by ring
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hp, ← hq]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    obtain ⟨hp_deg, _, hr_deg⟩ :=
      natDegree_eq_zero_of_cubic (max p.natDegree (max q.natDegree r.natDegree))
        p q r hpq_cop hr0 hpqr le_rfl
    have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
    have hrC : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
    refine ⟨p.coeff 0 / r.coeff 0, ?_⟩
    have hx_pr : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) r := by
      have hg_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) g ≠ 0 := halg_ne g hg0
      have hr_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) r ≠ 0 := halg_ne r hr0
      rw [eq_div_iff hr_ne]
      have h1 : x * algebraMap (Polynomial ℂ) (RatFunc ℂ) D =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) A := by
        simp only [A, D, map_mul, hx']
        ring
      rw [hp, hr, map_mul, map_mul] at h1
      apply mul_left_cancel₀ hg_ne
      linear_combination h1
    rw [hx_pr, hpC, hrC]
    have halgC : ∀ c : ℂ, algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c) =
        algebraMap ℂ (RatFunc ℂ) c := fun _ => rfl
    rw [halgC, halgC, map_div₀]
    simp
