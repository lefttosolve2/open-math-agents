import OMAStatements.S_mo_78210

open OMA.S_mo_78210

lemma key78210 {R : Type} [CommRing R] [IsLocalRing R] (p : ℕ)
    (hpm : (p : R) ∈ IsLocalRing.maximalIdeal R) (k : ℕ) (hk : 1 ≤ k) (x : R)
    (hx : x - 1 ∈ IsLocalRing.maximalIdeal R ^ k) :
    x ^ p - 1 ∈ IsLocalRing.maximalIdeal R ^ (k + 1) := by
  have hx1 : x - 1 ∈ IsLocalRing.maximalIdeal R :=
    Ideal.pow_le_self (by omega) hx
  have hS : (∑ i ∈ Finset.range p, x ^ i) ∈ IsLocalRing.maximalIdeal R := by
    have h1 : (∑ i ∈ Finset.range p, x ^ i) = (∑ i ∈ Finset.range p, (x ^ i - 1)) + (p : R) := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [h1]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => ?_) hpm
    obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one x i
    rw [hc]
    exact Ideal.mul_mem_right _ _ hx1
  rw [← geom_sum_mul, pow_succ']
  exact Ideal.mul_mem_mul hS hx

lemma odd78210 (R : Type) [CommRing R] [IsLocalRing R] [IsPrincipalIdealRing R]
    (χ : Rˣ →* ℂˣ) (n m : ℕ) (hn : IsCondExp χ n) (hm : IsCondExp (χ ^ 2) m) :
    m ≤ n ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → (p : R) ∈ IsLocalRing.maximalIdeal R → 2 ≤ n → m = n := by
  have hle : m ≤ n := by
    apply hm.2
    intro u hu
    have := hn.1 u hu
    simp [this]
  refine ⟨hle, ?_⟩
  intro p hp hp2 hpm hn2
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hmem : (n - 1) ∈ {m : ℕ | ∀ u : Rˣ, (u : R) - 1 ∈ IsLocalRing.maximalIdeal R ^ m → χ u = 1} := by
    intro u hu
    have h2 : (χ ^ 2) u = 1 := hm.1 u (Ideal.pow_le_pow_right (by omega) hu)
    have h2' : (χ u) ^ 2 = 1 := by simpa using h2
    have hup : (u : R) ^ p - 1 ∈ IsLocalRing.maximalIdeal R ^ n := by
      have := key78210 p hpm (n - 1) (by omega) u hu
      have e : n - 1 + 1 = n := by omega
      rwa [e] at this
    have h3 : χ (u ^ p) = 1 := hn.1 (u ^ p) (by simpa using hup)
    have h3' : (χ u) ^ p = 1 := by simpa using h3
    have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
    exact (pow_eq_one_iff_of_coprime hc).1 ⟨h3', h2'⟩
  have := hn.2 hmem
  omega

lemma memM78210 (k : ℕ) (x : ℤ_[2]) :
    x ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ k ↔ ‖x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.maximalIdeal_eq_span_p (p := 2), Ideal.span_singleton_pow]
  have := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) x k
  simpa using this.symm

lemma sqrt78210 (j : ℕ) (hj : 2 ≤ j) (w : ℤ_[2])
    (hw : w - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ (j + 1)) :
    ∃ v : ℤ_[2], v ^ 2 = w ∧ v - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ j := by
  have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    have := PadicInt.norm_p (p := 2)
    simpa using this
  have hw' := (memM78210 (j + 1) _).1 hw
  have hpow : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ 1 / 8 := by
    have : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(3 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this.trans (by norm_num)
  have hnorm : ‖(Polynomial.X ^ 2 - Polynomial.C w : Polynomial ℤ_[2]).aeval (1 : ℤ_[2])‖ <
      ‖(Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C w : Polynomial ℤ_[2])).aeval
        (1 : ℤ_[2])‖ ^ 2 := by
    have e1 : (Polynomial.X ^ 2 - Polynomial.C w : Polynomial ℤ_[2]).aeval (1 : ℤ_[2]) = 1 - w := by
      simp
    have e2 : (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C w : Polynomial ℤ_[2])).aeval
        (1 : ℤ_[2]) = 2 := by
      simp only [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero]
      simp
    rw [e1, e2, h2, norm_sub_rev]
    have : ‖w - 1‖ ≤ 1 / 8 := hw'.trans hpow
    nlinarith
  obtain ⟨z, hz, hzd, -, -⟩ := hensels_lemma hnorm
  have hzsq : z ^ 2 = w := by
    have : z ^ 2 - w = 0 := by simpa using hz
    exact sub_eq_zero.1 this
  refine ⟨z, hzsq, ?_⟩
  have e2 : (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C w : Polynomial ℤ_[2])).aeval
        (1 : ℤ_[2]) = 2 := by
    simp only [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero]
    simp
  rw [e2, h2] at hzd
  have hne : ‖(2 : ℤ_[2])‖ ≠ ‖z - 1‖ := by
    rw [h2]; exact ne_of_gt hzd
  have hz1 : ‖z + 1‖ = 1 / 2 := by
    have : z + 1 = 2 + (z - 1) := by ring
    rw [this, PadicInt.norm_add_eq_max_of_ne hne, h2]
    exact max_eq_left hzd.le
  have hprod : (z - 1) * (z + 1) = w - 1 := by rw [← hzsq]; ring
  have hnp : ‖z - 1‖ * ‖z + 1‖ = ‖w - 1‖ := by rw [← norm_mul, hprod]
  rw [hz1] at hnp
  rw [memM78210]
  have hh : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(j : ℤ)) / 2 := by
    rw [show (-((j + 1 : ℕ) : ℤ)) = -(j : ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num)]
    simp
  have : ‖z - 1‖ * (1 / 2) ≤ (2 : ℝ) ^ (-(j : ℤ)) / 2 := by
    rw [hnp, ← hh]; exact hw'
  linarith

lemma two78210 (u : ℤ_[2]ˣ) :
    (u : ℤ_[2]) ^ 2 - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ 3 := by
  have hu : ‖(u : ℤ_[2])‖ = 1 := PadicInt.norm_units u
  have hker : ∀ x : ℤ_[2], x ∈ IsLocalRing.maximalIdeal ℤ_[2] ↔ PadicInt.toZMod x = 0 := by
    intro x
    rw [← PadicInt.ker_toZMod (p := 2)]
    rfl
  have hm2 : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    have := PadicInt.p_nonunit (p := 2)
    simpa using this
  have h1 : (u : ℤ_[2]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [hker]
    have hne : PadicInt.toZMod (u : ℤ_[2]) ≠ 0 := by
      intro h
      have := (hker (u : ℤ_[2])).2 h
      exact (IsLocalRing.mem_maximalIdeal _).1 this (Units.isUnit u)
    have : ∀ y : ZMod 2, y ≠ 0 → y - 1 = 0 := by decide
    simpa using this _ hne
  rw [PadicInt.maximalIdeal_eq_span_p (p := 2), Ideal.mem_span_singleton] at h1
  obtain ⟨a, ha⟩ := h1
  have hmem : a * (a + 1) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [hker]
    have : ∀ y : ZMod 2, y * (y + 1) = 0 := by decide
    simpa using this (PadicInt.toZMod a)
  have e : (u : ℤ_[2]) ^ 2 - 1 = 2 * 2 * (a * (a + 1)) := by
    have : (u : ℤ_[2]) = 1 + 2 * a := by
      have h' : (u : ℤ_[2]) - 1 = (2 : ℕ) * a := by simpa using ha
      push_cast at h'
      linear_combination h'
    rw [this]; ring
  rw [e, pow_succ, pow_succ, pow_one]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hm2 hm2) hmem

lemma sq78210 (k : ℕ) (hk : 1 ≤ k) (x : ℤ_[2])
    (hx : x - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ k) :
    x ^ 2 - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ (k + 1) := by
  have hm2 : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    have := PadicInt.p_nonunit (p := 2)
    simpa using this
  have hx1 : x - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] := Ideal.pow_le_self (by omega) hx
  have : x ^ 2 - 1 = (x + 1) * (x - 1) := by ring
  rw [this, pow_succ']
  refine Ideal.mul_mem_mul ?_ hx
  have : x + 1 = (x - 1) + 2 := by ring
  rw [this]
  exact Ideal.add_mem _ hx1 hm2

lemma two_case78210 (χ : ℤ_[2]ˣ →* ℂˣ) (n m : ℕ) (hn : IsCondExp χ n) (hm : IsCondExp (χ ^ 2) m) :
    (n ≤ 3 → m = 0) ∧ (4 ≤ n → m + 1 = n) := by
  constructor
  · intro h3
    apply Nat.le_zero.1
    apply hm.2
    intro u _
    have h := hn.1 (u ^ 2) (by
      have := two78210 u
      have h' : (((u ^ 2 : ℤ_[2]ˣ)) : ℤ_[2]) - 1 = (u : ℤ_[2]) ^ 2 - 1 := by simp
      rw [h']
      exact Ideal.pow_le_pow_right h3 this)
    simpa using h
  · intro h4
    have hup : m ≤ n - 1 := by
      apply hm.2
      intro u hu
      have h := hn.1 (u ^ 2) (by
        have := sq78210 (n - 1) (by omega) (u : ℤ_[2]) hu
        have e : n - 1 + 1 = n := by omega
        rw [e] at this
        simpa using this)
      simpa using h
    by_contra hne
    have hlt : m < n - 1 := by omega
    have hnot : ¬ ∀ u : ℤ_[2]ˣ, (u : ℤ_[2]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ (n - 1) → χ u = 1 := by
      intro hall
      have := hn.2 hall
      omega
    push Not at hnot
    obtain ⟨w, hw, hχ⟩ := hnot
    have hw' : (w : ℤ_[2]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ ((n - 2) + 1) := by
      have e : n - 2 + 1 = n - 1 := by omega
      rwa [e]
    obtain ⟨v, hv, hv1⟩ := sqrt78210 (n - 2) (by omega) w hw'
    have hvu : IsUnit v := by
      have : IsUnit (v * v) := by
        rw [← sq, hv]; exact Units.isUnit w
      exact isUnit_of_mul_isUnit_left this
    have := hm.1 hvu.unit (by
      have : ((hvu.unit : ℤ_[2]ˣ) : ℤ_[2]) = v := rfl
      rw [this]
      exact Ideal.pow_le_pow_right (by omega) hv1)
    have e : hvu.unit ^ 2 = w := by
      apply Units.ext
      simp [hv]
    simp only [MonoidHom.pow_apply, ← map_pow, e] at this
    exact hχ this

theorem OMA.solution : type_of% @OMA.S_mo_78210.main := by
  refine ⟨?_, ?_⟩
  · intro R _ _ _ χ n m hn hm
    exact odd78210 R χ n m hn hm
  · intro χ n m hn hm
    exact two_case78210 χ n m hn hm
