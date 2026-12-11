import OMAReductions.R_mo_431454_R1

/-!
# Proof of mo-431454.R1.H1 (degree at most 2)

For a bivariate complex polynomial `f ∈ ℂ[x][y]` of `y`-degree at most `2` whose constant
term, leading coefficient, and `y`-discriminant are nonzero monomials in `x`, `f` is weighted
homogeneous.

- For `natDegree = 0`, all nonzero terms lie at `(k₀, 0)` (weights `(1, 0)`).
- For `natDegree = 1`, all nonzero terms lie at `(k₀, 0)` and `(k₁, 1)` (weights `(1, k₀ - k₁)`).
- For `natDegree = 2`, `f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 * f.coeff 2`, so `g ^ 2` is a
  sum of two nonzero monomials `monomial (k₀ + k₂) (4 * c₀ * c₂) + monomial kd cd`. If `g` had
  at least two distinct nonzero exponents, taking its minimum exponent `u`, second smallest
  exponent `w`, and maximum exponent `v` would yield three distinct nonzero coefficients of
  `g ^ 2` at `2 * u < u + w < 2 * v`, contradiction. Thus every nonzero exponent `i` of `g`
  satisfies `2 * i = k₀ + k₂`, and weights `(2, k₀ - k₂)` make `f` weighted homogeneous.
-/

open Polynomial

private lemma coeff_sq_min {g : Polynomial ℂ} {u : ℕ}
    (hu : g.coeff u ≠ 0) (hmin : ∀ t, g.coeff t ≠ 0 → u ≤ t) :
    (g ^ 2).coeff (2 * u) ≠ 0 := by
  rw [sq, Polynomial.coeff_mul]
  have hmem : (u, u) ∈ Finset.HasAntidiagonal.antidiagonal (2 * u) := by
    simp [two_mul]
  rw [Finset.sum_eq_single (u, u)]
  · exact mul_ne_zero hu hu
  · intro x hx hne
    have hsum : x.1 + x.2 = 2 * u := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_contra hmul
    have h1 : g.coeff x.1 ≠ 0 := left_ne_zero_of_mul hmul
    have h2 : g.coeff x.2 ≠ 0 := right_ne_zero_of_mul hmul
    have hu1 : u ≤ x.1 := hmin x.1 h1
    have hu2 : u ≤ x.2 := hmin x.2 h2
    exact hne (Prod.ext (by omega) (by omega))
  · intro hnot
    exact (hnot hmem).elim

private lemma coeff_sq_max {g : Polynomial ℂ} {v : ℕ}
    (hv : g.coeff v ≠ 0) (hmax : ∀ t, g.coeff t ≠ 0 → t ≤ v) :
    (g ^ 2).coeff (2 * v) ≠ 0 := by
  rw [sq, Polynomial.coeff_mul]
  have hmem : (v, v) ∈ Finset.HasAntidiagonal.antidiagonal (2 * v) := by
    simp [two_mul]
  rw [Finset.sum_eq_single (v, v)]
  · exact mul_ne_zero hv hv
  · intro x hx hne
    have hsum : x.1 + x.2 = 2 * v := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_contra hmul
    have h1 : g.coeff x.1 ≠ 0 := left_ne_zero_of_mul hmul
    have h2 : g.coeff x.2 ≠ 0 := right_ne_zero_of_mul hmul
    have hv1 : x.1 ≤ v := hmax x.1 h1
    have hv2 : x.2 ≤ v := hmax x.2 h2
    exact hne (Prod.ext (by omega) (by omega))
  · intro hnot
    exact (hnot hmem).elim

private lemma coeff_sq_min_add_second {g : Polynomial ℂ} {u w : ℕ}
    (hu : g.coeff u ≠ 0) (hw : g.coeff w ≠ 0) (huw : u < w)
    (hmin : ∀ t, g.coeff t ≠ 0 → u ≤ t)
    (hsec : ∀ t, g.coeff t ≠ 0 → t ≠ u → w ≤ t) :
    (g ^ 2).coeff (u + w) ≠ 0 := by
  rw [sq, Polynomial.coeff_mul]
  have hne : (u, w) ≠ (w, u) := by
    intro h
    have : u = w := congrArg Prod.fst h
    omega
  have hsub : ({(u, w), (w, u)} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal (u + w) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [add_comm]
  have hzero : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (u + w),
      x ∉ ({(u, w), (w, u)} : Finset (ℕ × ℕ)) → g.coeff x.1 * g.coeff x.2 = 0 := by
    intro x hx hnot
    have hsum : x.1 + x.2 = u + w := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_contra hmul
    have h1 : g.coeff x.1 ≠ 0 := left_ne_zero_of_mul hmul
    have h2 : g.coeff x.2 ≠ 0 := right_ne_zero_of_mul hmul
    have hu1 : u ≤ x.1 := hmin x.1 h1
    have hu2 : u ≤ x.2 := hmin x.2 h2
    by_cases hx1 : x.1 = u
    · apply hnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (Prod.ext hx1 (by omega))
    · have hw1 : w ≤ x.1 := hsec x.1 h1 hx1
      apply hnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Prod.ext (by omega) (by omega))
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hne]
  have h2 : g.coeff u * g.coeff w + g.coeff w * g.coeff u = 2 * (g.coeff u * g.coeff w) := by ring
  rw [h2]
  exact mul_ne_zero (by norm_num) (mul_ne_zero hu hw)

private lemma sq_eq_add_monomials (g : Polynomial ℂ) (m₁ m₂ : ℕ) (A B : ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (heq : g ^ 2 = Polynomial.monomial m₁ A + Polynomial.monomial m₂ B) :
    ∀ i : ℕ, g.coeff i ≠ 0 → 2 * i = m₁ := by
  intro i hi
  have hS : g.support.Nonempty := ⟨i, Polynomial.mem_support_iff.mpr hi⟩
  let u := g.support.min' hS
  let v := g.support.max' hS
  have hu_mem : u ∈ g.support := Finset.min'_mem g.support hS
  have hv_mem : v ∈ g.support := Finset.max'_mem g.support hS
  have hu : g.coeff u ≠ 0 := Polynomial.mem_support_iff.mp hu_mem
  have hv : g.coeff v ≠ 0 := Polynomial.mem_support_iff.mp hv_mem
  have hmin : ∀ t, g.coeff t ≠ 0 → u ≤ t := fun t ht =>
    Finset.min'_le g.support t (Polynomial.mem_support_iff.mpr ht)
  have hmax : ∀ t, g.coeff t ≠ 0 → t ≤ v := fun t ht =>
    Finset.le_max' g.support t (Polynomial.mem_support_iff.mpr ht)
  have hsupp_sq : ∀ k, (g ^ 2).coeff k ≠ 0 → k = m₁ ∨ k = m₂ := by
    intro k hk
    rw [heq, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_monomial] at hk
    by_contra h
    push Not at h
    rw [if_neg h.1.symm, if_neg h.2.symm, add_zero] at hk
    exact hk rfl
  by_cases huv : u < v
  · exfalso
    let T := g.support.erase u
    have hT : T.Nonempty := ⟨v, Finset.mem_erase.mpr ⟨by omega, hv_mem⟩⟩
    let w := T.min' hT
    have hw_mem : w ∈ T := Finset.min'_mem T hT
    have hwu : w ≠ u := (Finset.mem_erase.mp hw_mem).1
    have hw : g.coeff w ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_erase.mp hw_mem).2
    have huw : u < w := lt_of_le_of_ne (hmin w hw) hwu.symm
    have hwv : w ≤ v := hmax w hw
    have hsec : ∀ t, g.coeff t ≠ 0 → t ≠ u → w ≤ t := fun t ht htu =>
      Finset.min'_le T t (Finset.mem_erase.mpr ⟨htu, Polynomial.mem_support_iff.mpr ht⟩)
    have h1 := hsupp_sq (2 * u) (coeff_sq_min hu hmin)
    have h2 := hsupp_sq (u + w) (coeff_sq_min_add_second hu hw huw hmin hsec)
    have h3 := hsupp_sq (2 * v) (coeff_sq_max hv hmax)
    omega
  · have huv_eq : u = v := le_antisymm (hmin v hv) (not_lt.mp huv)
    have hi_eq : i = u := le_antisymm (huv_eq ▸ hmax i hi) (hmin i hi)
    subst hi_eq
    have hg_mono : g = Polynomial.monomial u (g.coeff u) := by
      ext t
      rw [Polynomial.coeff_monomial]
      by_cases ht : u = t
      · subst ht; simp
      · rw [if_neg ht]
        by_contra hne
        have h1 : u ≤ t := hmin t hne
        have h2 : t ≤ u := huv_eq ▸ hmax t hne
        exact ht (by omega)
    have hsq : g ^ 2 = Polynomial.monomial (2 * u) (g.coeff u * g.coeff u) := by
      calc g ^ 2 = g * g := sq g
        _ = Polynomial.monomial u (g.coeff u) * Polynomial.monomial u (g.coeff u) := by
          rw [← hg_mono]
        _ = Polynomial.monomial (2 * u) (g.coeff u * g.coeff u) := by
          rw [Polynomial.monomial_mul_monomial, two_mul]
    rw [hsq] at heq
    have hm12 : m₁ = m₂ := by
      by_contra hne
      have hc1 : (Polynomial.monomial (2 * u) (g.coeff u * g.coeff u)).coeff m₁ =
          (Polynomial.monomial m₁ A + Polynomial.monomial m₂ B).coeff m₁ :=
        congrArg (fun p => p.coeff m₁) heq
      rw [Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
        Polynomial.coeff_monomial, if_pos rfl, if_neg (Ne.symm hne), add_zero] at hc1
      have hm1 : 2 * u = m₁ := by
        by_contra h1
        rw [if_neg h1] at hc1
        exact hA hc1.symm
      have hc2 : (Polynomial.monomial (2 * u) (g.coeff u * g.coeff u)).coeff m₂ =
          (Polynomial.monomial m₁ A + Polynomial.monomial m₂ B).coeff m₂ :=
        congrArg (fun p => p.coeff m₂) heq
      rw [Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
        Polynomial.coeff_monomial, if_neg hne, if_pos rfl, zero_add] at hc2
      have hm2 : 2 * u = m₂ := by
        by_contra h2
        rw [if_neg h2] at hc2
        exact hB hc2.symm
      exact hne (hm1.symm.trans hm2)
    subst hm12
    have hc : (Polynomial.monomial (2 * u) (g.coeff u * g.coeff u)).coeff (2 * u) =
        (Polynomial.monomial m₁ A + Polynomial.monomial m₁ B).coeff (2 * u) :=
      congrArg (fun p => p.coeff (2 * u)) heq
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial, if_pos rfl] at hc
    by_contra hne
    simp [Ne.symm hne] at hc
    exact hu hc

theorem OMA.solution : OMA.R_mo_431454_R1.H1 := by
  intro f hdeg h0 hl hd
  rcases h0 with ⟨k₀, c₀, hc₀, hf₀⟩
  rcases hl with ⟨kₙ, cₙ, hcₙ, hfl⟩
  rcases hd with ⟨kd, cd, hcd, hfd⟩
  interval_cases hn : f.natDegree
  · refine ⟨1, 0, (k₀ : ℤ), Or.inl (by decide), ?_⟩
    intro i j hij
    have hj : j = 0 := by
      by_contra hj0
      have hlt : f.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_zero] at hij
      exact hij rfl
    subst hj
    rw [hf₀, Polynomial.coeff_monomial] at hij
    have hik : k₀ = i := by
      by_contra hne
      rw [if_neg hne] at hij
      exact hij rfl
    subst hik
    ring
  · refine ⟨1, (k₀ : ℤ) - (kₙ : ℤ), (k₀ : ℤ), Or.inl (by decide), ?_⟩
    intro i j hij
    have hj_le : j ≤ 1 := by
      by_contra hgt
      have hlt : f.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_zero] at hij
      exact hij rfl
    interval_cases j
    · rw [hf₀, Polynomial.coeff_monomial] at hij
      have hik : k₀ = i := by
        by_contra hne
        rw [if_neg hne] at hij
        exact hij rfl
      subst hik
      ring
    · have hf1 : f.coeff 1 = Polynomial.monomial kₙ cₙ := by
        rw [← hn]
        exact hfl
      rw [hf1, Polynomial.coeff_monomial] at hij
      have hik : kₙ = i := by
        by_contra hne
        rw [if_neg hne] at hij
        exact hij rfl
      subst hik
      ring
  · have hfnz : f ≠ 0 := by
      intro hf0
      rw [hf0, Polynomial.leadingCoeff_zero] at hfl
      have hc := congrArg (fun p => p.coeff kₙ) hfl
      rw [Polynomial.coeff_zero, Polynomial.coeff_monomial, if_pos rfl] at hc
      exact hcₙ hc.symm
    have hdeg2 : f.degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hfnz, hn]
      rfl
    have hdiscr := Polynomial.discr_of_degree_eq_two hdeg2
    have hf2 : f.coeff 2 = Polynomial.monomial kₙ cₙ := by
      rw [← hn]
      exact hfl
    have hsq : f.coeff 1 ^ 2 =
        Polynomial.monomial (k₀ + kₙ) (4 * c₀ * cₙ) + Polynomial.monomial kd cd := by
      have h4 : (4 : Polynomial ℂ) * f.coeff 0 * f.coeff 2 =
          Polynomial.monomial (k₀ + kₙ) (4 * c₀ * cₙ) := by
        rw [hf₀, hf2, show (4 : Polynomial ℂ) = Polynomial.C 4 from rfl,
          Polynomial.C_mul_monomial, Polynomial.monomial_mul_monomial, mul_assoc]
      calc
        f.coeff 1 ^ 2 = f.discr + 4 * f.coeff 0 * f.coeff 2 := by
          rw [hdiscr]
          ring
        _ = Polynomial.monomial (k₀ + kₙ) (4 * c₀ * cₙ) + Polynomial.monomial kd cd := by
          rw [hfd, h4, add_comm]
    have hA : (4 : ℂ) * c₀ * cₙ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc₀) hcₙ
    have hmid := sq_eq_add_monomials (f.coeff 1) (k₀ + kₙ) kd (4 * c₀ * cₙ) cd hA hcd hsq
    refine ⟨2, (k₀ : ℤ) - (kₙ : ℤ), 2 * (k₀ : ℤ), Or.inl (by decide), ?_⟩
    intro i j hij
    have hj_le : j ≤ 2 := by
      by_contra hgt
      have hlt : f.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_zero] at hij
      exact hij rfl
    interval_cases j
    · rw [hf₀, Polynomial.coeff_monomial] at hij
      have hik : k₀ = i := by
        by_contra hne
        rw [if_neg hne] at hij
        exact hij rfl
      subst hik
      ring
    · have hi2 : 2 * i = k₀ + kₙ := hmid i hij
      have hi2z : (2 : ℤ) * (i : ℤ) = (k₀ : ℤ) + (kₙ : ℤ) := by exact_mod_cast hi2
      push_cast
      linarith
    · rw [hf2, Polynomial.coeff_monomial] at hij
      have hik : kₙ = i := by
        by_contra hne
        rw [if_neg hne] at hij
        exact hij rfl
      subst hik
      ring
