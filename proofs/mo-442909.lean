import OMAStatements.S_mo_442909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442909.main := by
  classical
  intro p _ Γ₀ _ v hv hopen
  have hp_prime : p.Prime := Fact.out
  have hmul_le : ∀ a b : Γ₀, b ≤ 1 → a * b ≤ a := by
    intro a b hb
    calc
      a * b ≤ a * 1 := by gcongr
      _ = a := mul_one a
  have hunit : ∀ x : ℤ_[p], IsUnit x → v x = 1 := by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    have h₁ : v (u : ℤ_[p]) ≤ 1 := hv _
    have h₂ : v ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ≤ 1 := hv _
    have heq : v (u : ℤ_[p]) * v ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← v.map_mul]
      simp
    apply le_antisymm h₁
    calc
      1 = v (u : ℤ_[p]) * v ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := heq.symm
      _ ≤ v (u : ℤ_[p]) := hmul_le _ _ h₂
  have hunitval : ∀ x : ℤ_[p], IsUnit x → x.valuation = 0 := by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    have h := PadicInt.valuation_mul (Units.ne_zero u) (Units.ne_zero u⁻¹)
    simp at h
    omega
  have hfactor : ∀ x : ℤ_[p], ¬IsUnit x → (p : ℤ_[p]) ∣ x := by
    intro x hx
    exact (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hx)
  have hzero_mem : (0 : ℤ_[p]) ∈ {x | v x < 1} := by
    simp
  have hp_norm : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp_prime.one_lt
  have hp_tendsto : Filter.Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp_norm
  have hevent : ∀ᶠ n : ℕ in Filter.atTop,
      (p : ℤ_[p]) ^ n ∈ {x | v x < 1} :=
    hp_tendsto.eventually (hopen.mem_nhds hzero_mem)
  obtain ⟨n, hn⟩ := hevent.exists
  change v ((p : ℤ_[p]) ^ n) < 1 at hn
  have hc : v (p : ℤ_[p]) < 1 := by
    refine lt_of_le_of_ne (hv _) ?_
    intro hcp
    rw [v.map_pow, hcp] at hn
    simp at hn
  have hp0 : (p : ℤ_[p]) ≠ 0 := by
    exact_mod_cast hp_prime.ne_zero
  by_cases hcp0 : v (p : ℤ_[p]) = 0
  · have hnonunit_zero : ∀ x : ℤ_[p], ¬IsUnit x → v x = 0 := by
      intro x hx
      rcases hfactor x hx with ⟨y, rfl⟩
      rw [v.map_mul, hcp0, zero_mul]
    right
    intro x y
    by_cases hy : IsUnit y
    · rw [hunit y hy]
      simp only [hy, true_or, iff_true]
      exact hv x
    · by_cases hx : IsUnit x
      · have hvx := hunit x hx
        have hvy := hnonunit_zero y hy
        simp [hvx, hvy, hx, hy]
      · have hvx := hnonunit_zero x hx
        have hvy := hnonunit_zero y hy
        simp [hvx, hvy, hx, hy]
  · have hnonunit_lt : ∀ x : ℤ_[p], ¬IsUnit x → v x < 1 := by
      intro x hx
      rcases hfactor x hx with ⟨y, rfl⟩
      rw [v.map_mul]
      exact lt_of_le_of_lt (hmul_le _ _ (hv y)) hc
    have hval_aux : ∀ n : ℕ, ∀ x : ℤ_[p], x.valuation = n → x ≠ 0 →
        v x = (v (p : ℤ_[p])) ^ x.valuation := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro x hxn hx0
          by_cases hxu : IsUnit x
          · have hn0 : x.valuation = 0 := hunitval x hxu
            rw [hunit x hxu, hn0, pow_zero]
          · rcases hfactor x hxu with ⟨y, rfl⟩
            have hy0 : y ≠ 0 := by
              intro hy
              apply hx0
              simp [hy]
            have hvalmul := PadicInt.valuation_mul hp0 hy0
            rw [PadicInt.valuation_p] at hvalmul
            have hylt : y.valuation < n := by
              rw [← hxn, hvalmul]
              omega
            have hyih := ih y.valuation hylt y rfl hy0
            rw [v.map_mul, hyih, hvalmul, pow_add, pow_one]
    have hval : ∀ x : ℤ_[p], x ≠ 0 →
        v x = (v (p : ℤ_[p])) ^ x.valuation := by
      intro x hx
      exact hval_aux x.valuation x rfl hx
    have hnonzero : ∀ x : ℤ_[p], x ≠ 0 → v x ≠ 0 := by
      intro x hx
      rw [hval x hx]
      exact pow_ne_zero _ hcp0
    have hdvd_aux : ∀ n : ℕ, ∀ x : ℤ_[p], x.valuation = n → x ≠ 0 →
        ∀ y : ℤ_[p], ‖y‖ ≤ ‖x‖ → x ∣ y := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro x hxn hx0 y hxy
          by_cases hxu : IsUnit x
          · exact hxu.dvd
          · rcases hfactor x hxu with ⟨a, rfl⟩
            have ha0 : a ≠ 0 := by
              intro ha
              apply hx0
              simp [ha]
            have hvalmul := PadicInt.valuation_mul hp0 ha0
            rw [PadicInt.valuation_p] at hvalmul
            have hlt : a.valuation < n := by
              rw [← hxn, hvalmul]
              omega
            have hxnorm : ‖(p : ℤ_[p]) * a‖ < 1 :=
              PadicInt.not_isUnit_iff.mp hxu
            have hynorm : ‖y‖ < 1 := lt_of_le_of_lt hxy hxnorm
            obtain ⟨b, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd y).mp hynorm
            have hpR : 0 < (p : ℝ)⁻¹ := by
              apply inv_pos.mpr
              exact_mod_cast hp_prime.pos
            have hnorm : ‖b‖ ≤ ‖a‖ := by
              have hxy' : (p : ℝ)⁻¹ * ‖b‖ ≤ (p : ℝ)⁻¹ * ‖a‖ := by
                simpa only [norm_mul, PadicInt.norm_p] using hxy
              exact le_of_mul_le_mul_left hxy' hpR
            have hab : a ∣ b := ih a.valuation hlt a rfl ha0 b hnorm
            exact mul_dvd_mul_left (p : ℤ_[p]) hab
    have hdvd : ∀ {x y : ℤ_[p]}, x ≠ 0 → ‖y‖ ≤ ‖x‖ → x ∣ y := by
      intro x y hx hxy
      exact hdvd_aux x.valuation x rfl hx y hxy
    left
    intro x y
    constructor
    · intro hxy
      by_contra hnot
      have hlt : ‖y‖ < ‖x‖ := lt_of_not_ge hnot
      have hx0 : x ≠ 0 := by
        intro hx
        subst x
        rw [norm_zero] at hlt
        exact (not_lt_of_ge (norm_nonneg y)) hlt
      have hyx : x ∣ y := hdvd hx0 hlt.le
      obtain ⟨z, rfl⟩ := hyx
      have hz : ¬IsUnit z := by
        intro hz
        have hz1 : ‖z‖ = 1 := PadicInt.isUnit_iff.mp hz
        rw [norm_mul, hz1, mul_one] at hlt
        exact lt_irrefl _ hlt
      have hxv : 0 < v x := (pos_iff_ne_zero).mpr (hnonzero x hx0)
      have hstrict : v (x * z) < v x := by
        rw [v.map_mul]
        calc
          v x * v z < v x * 1 := mul_lt_mul_of_pos_left (hnonunit_lt z hz) hxv
          _ = v x := mul_one _
      exact (not_lt_of_ge hxy) hstrict
    · intro hxy
      have hyx : y ∣ x := by
        by_cases hy0 : y = 0
        · subst y
          have hx0 : x = 0 := by
            apply norm_eq_zero.mp
            apply le_antisymm
            · simpa using hxy
            · exact norm_nonneg x
          subst x
          exact dvd_rfl
        · exact hdvd hy0 hxy
      obtain ⟨z, rfl⟩ := hyx
      rw [v.map_mul]
      exact hmul_le _ _ (hv z)
