import OMAStatements.S_oeis_a393866

open PowerSeries OMA.S_oeis_a393866 Finset

private lemma frob (P : Polynomial ℤ) {p j : ℕ} (hp : p.Prime) (hj : 0 < j) (hlt : j < p) :
    (p : ℤ) ∣ (P ^ p).coeff j := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) _ = 0
  rw [← Polynomial.coeff_map, Polynomial.map_pow, ← ZMod.expand_card, Polynomial.coeff_expand hp.pos]
  simp [show ¬ p ∣ j from fun h => hlt.not_ge (Nat.le_of_dvd hj h)]

-- Factor the difference of powers. The geometric sum has constant coefficient p.
private lemma expansion (A g : PowerSeries ℚ) (n p : ℕ)
    (ha : constantCoeff A = 1) (hg : constantCoeff g = 1)
    (he : ∀ i < n, coeff i A = coeff i g) :
    (∀ j < n, coeff j (A ^ p) = coeff j (g ^ p)) ∧
      coeff n (A ^ p) - coeff n (g ^ p) = p * (coeff n A - coeff n g) := by
  have hd := (X_pow_dvd_iff (φ := A - g) (n := n)).mpr (fun i hi => by simp [he i hi])
  obtain ⟨h, hh⟩ := hd
  let s := ∑ i ∈ range p, A ^ i * g ^ (p - 1 - i)
  have hs : constantCoeff s = p := by simp [s, ha, hg]
  have e : A ^ p - g ^ p = X ^ n * (s * h) := by
    rw [← geom_sum₂_mul, hh]; ring
  refine ⟨fun j hj => sub_eq_zero.mp ?_, ?_⟩
  · rw [← map_sub, e, coeff_X_pow_mul', if_neg hj.not_ge]
  · rw [← map_sub, ← map_sub, e, hh]
    simp [coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, hs]

private lemma newton (A : PowerSeries ℚ) (ha : constantCoeff A = 1) (p m : ℕ) (hp : 0 < p) :
    coeff (m + 1) (A ^ p) * ((m : ℚ) + 1) =
      p * ∑ k ∈ range (m + 1), coeff k (derivative ℚ A * A⁻¹) * coeff (m - k) (A ^ p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have e : derivative ℚ (A ^ (q + 1)) =
      C ((q + 1 : ℕ) : ℚ) * ((derivative ℚ A * A⁻¹) * A ^ (q + 1)) := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul,
      show derivative ℚ A * A⁻¹ * A ^ (q + 1) = derivative ℚ A * A ^ q * (A⁻¹ * A) by ring,
      PowerSeries.inv_mul_cancel _ (by simp [ha]), map_natCast]
    ring
  have h := congrArg (coeff m) e
  rw [coeff_derivative, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa using h

private def IntegralCoeff (x : ℚ) := ∃ z : ℤ, x = z

theorem OMA.solution : type_of% @OMA.S_oeis_a393866.main := by
  intro a ha rel n hn
  let A := ser a
  let L := derivative ℚ A * A⁻¹
  have h0 : coeff 0 A = 1 := by simpa [A, ser] using ha
  have hA : constantCoeff A = 1 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  have step (m : ℕ) (h : ∀ i < m + 1, IntegralCoeff (coeff i A))
      (l : ∀ i < m, IntegralCoeff (coeff i L)) :
      IntegralCoeff (coeff (m + 1) A) ∧ IntegralCoeff (coeff m L) ∧
      (0 < m → ∃ z : ℤ, coeff m L = pr (m + 1) * (z : ℚ)) := by
    let p := pr (m + 1)
    have hp : p.Prime := Nat.prime_nth_prime _
    have hmp : m + 2 ≤ p := by
      simpa [p, pr, Nat.nth_prime_zero_eq_two] using
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat m 0
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    -- Truncate A to its known integral coefficients and apply Frobenius modulo p.
    let P : Polynomial ℤ := ∑ i ∈ range (m + 1), Polynomial.monomial i ⌊coeff i A⌋
    let g : PowerSeries ℚ := ↑(P.map (Int.castRingHom ℚ))
    have hg (i) : coeff i g = if i < m + 1 then coeff i A else 0 := by
      rw [Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, sum_ite_eq', mem_range]
      split_ifs with hi
      · obtain ⟨z, hz⟩ := h i hi
        simp [hz]
      · simp
    have hgp (i) : coeff i (g ^ p) = ((P ^ p).coeff i : ℚ) := by
      rw [← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_pow, Polynomial.coeff_map]
      rfl
    obtain ⟨hl, he⟩ := expansion A g (m + 1) p hA
      (by rw [← coeff_zero_eq_constantCoeff_apply, hg]; simpa using h0)
      (fun i hi => by simp [hg, hi])
    simp only [hg, lt_irrefl, if_false, sub_zero, hgp] at he
    let B (i) : ℤ := (P ^ p).coeff i
    have hb (i) (hi : i ≤ m) : coeff i (A ^ p) = (B i : ℚ) := (hl i (by omega)).trans (hgp i)
    have hd (i) (hi : 0 < i) (hi' : i ≤ m + 1) : ∃ c : ℤ, (B i : ℚ) = p * (c : ℚ) := by
      obtain ⟨c, hc⟩ := frob P hp hi (show i < p by omega)
      exact ⟨c, by exact_mod_cast hc⟩
    have hr := rel (m + 1) (by omega)
    change coeff (m + 1) (A ^ p * (1 - C (p : ℚ) * X)) = 0 at hr
    rw [mul_sub, mul_one, map_sub, ← mul_assoc, coeff_succ_mul_X, coeff_mul_C, sub_eq_zero] at hr
    obtain ⟨c, hc⟩ := hd (m + 1) (by omega) le_rfl
    have hm := hb m le_rfl
    refine ⟨⟨B m - c, ?_⟩, ?_⟩
    · apply mul_left_cancel₀ hp0
      change coeff (m + 1) (A ^ p) - (B (m + 1) : ℚ) = _ at he
      rw [hc] at he
      push_cast
      linear_combination -he + hr + (p : ℚ) * hm
    -- The lower terms in the logarithmic derivative recurrence are multiples of p.
    have hw := newton A hA p m hp.pos
    have hz : coeff 0 (A ^ p) = 1 := by simp [coeff_zero_eq_constantCoeff_apply, hA]
    rw [sum_range_succ, Nat.sub_self, hz, mul_one] at hw
    let S := ∑ k ∈ range m, coeff k L * coeff (m - k) (A ^ p)
    have hS : ∃ z : ℤ, S = p * (z : ℚ) := by
      apply sum_induction _ (fun x : ℚ => ∃ z : ℤ, x = p * (z : ℚ))
      · rintro x y ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u + v, by push_cast; ring⟩
      · exact ⟨0, by simp⟩
      · intro k hk
        have hk := mem_range.mp hk
        obtain ⟨u, hu⟩ := l k hk
        obtain ⟨v, hv⟩ := hd (m - k) (by omega) (by omega)
        exact ⟨u * v, by rw [hu, hb _ (by omega), hv]; push_cast; ring⟩
    obtain ⟨s, hs⟩ := hS
    have hL : coeff m L = (B m : ℚ) * (m + 1) - p * (s : ℚ) := by
      change coeff (m + 1) (A ^ p) * _ = _ * (S + coeff m L) at hw
      apply mul_left_cancel₀ hp0
      rw [← hs, ← hm]
      linear_combination -hw + ((m : ℚ) + 1) * hr
    refine ⟨⟨B m * (m + 1) - p * s, by exact_mod_cast hL⟩, fun hm' => ?_⟩
    obtain ⟨v, hv⟩ := hd m hm' (by omega)
    exact ⟨v * (m + 1) - s, by rw [hL, hv]; push_cast; ring⟩
  have H (m : ℕ) : (∀ i < m + 1, IntegralCoeff (coeff i A)) ∧ (∀ k < m, IntegralCoeff (coeff k L)) := by
    induction m with
    | zero => exact ⟨by simpa [IntegralCoeff] using (⟨1, by simpa using h0⟩ : IntegralCoeff (coeff 0 A)), by simp⟩
    | succ m ih =>
      obtain ⟨u, v, _⟩ := step m ih.1 ih.2
      grind
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simpa [L, A, mul_assoc, coeff_succ_X_mul] using (step m (H m).1 (H m).2).2.2 (by omega)
