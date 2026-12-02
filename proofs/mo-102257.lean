import OMAStatements.S_mo_102257

lemma OMA.periodic_aux (f : Polynomial ℚ) (q : ℕ) (hq : q.Prime) :
    ∃ t : ℕ, ∀ x y y' : ℤ, f.eval (x : ℚ) = (y : ℚ) →
      f.eval (((x + (q : ℤ) ^ t : ℤ)) : ℚ) = (y' : ℚ) → (q : ℤ) ∣ y' - y := by
  obtain ⟨b, hbm, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  obtain ⟨g, hg⟩ : ∃ g : Polynomial ℤ, g.map (algebraMap ℤ ℚ) = (b : ℤ) • f := ⟨_, hb⟩
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hbm
  obtain ⟨e, n', hn', he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hb0) q hq.ne_one
  refine ⟨e + 1, ?_⟩
  intro x y y' hy hy'
  have key : ∀ z w : ℤ, f.eval (z : ℚ) = (w : ℚ) → g.eval z = (b : ℤ) * w := by
    intro z w hw
    have h1 : (g.map (algebraMap ℤ ℚ)).eval (z : ℚ) = ((b : ℤ) • f).eval (z : ℚ) := by rw [hg]
    rw [Polynomial.eval_intCast_map, Polynomial.eval_smul, hw] at h1
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h1
    exact_mod_cast h1
  have e1 := key x y hy
  have e2 := key _ y' hy'
  have hd := Polynomial.sub_dvd_eval_sub (x + (q : ℤ) ^ (e + 1)) x g
  rw [e1, e2, add_sub_cancel_left, ← mul_sub] at hd
  have hd2 : q ^ (e + 1) ∣ ((b : ℤ) * (y' - y)).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa using this
  rw [Int.natAbs_mul, he, pow_succ, mul_assoc] at hd2
  have hd3 : q ∣ n' * (y' - y).natAbs :=
    (mul_dvd_mul_iff_left (pow_ne_zero e hq.ne_zero)).mp hd2
  have hd4 : q ∣ (y' - y).natAbs := (hq.dvd_mul.mp hd3).resolve_left hn'
  exact Int.natCast_dvd.mpr hd4

theorem OMA.solution : type_of% @OMA.S_mo_102257.main := by
  intro n m hn hm h
  have claim : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ m → p = q := by
    intro p q hp hq hpn hqm
    by_contra hne
    obtain ⟨f, hf⟩ := h (fun i => if i = 1 then 1 else 0)
    obtain ⟨t, ht⟩ := OMA.periodic_aux f q hq
    obtain ⟨y1, hy1, hc1⟩ := hf 1
    obtain ⟨y2, hy2, hc2⟩ := hf (1 + (q : ℤ) ^ t)
    have hdiv : (q : ℤ) ∣ y2 - y1 := ht 1 y1 y2 hy1 hy2
    have hnot : ¬ n ∣ q ^ t := by
      intro hd
      have h3 : p ∣ q := hp.dvd_of_dvd_pow (hpn.trans hd)
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h3)
    have h1 : y1 ≡ 1 [ZMOD (m : ℤ)] := by
      have h4 := hc1 1 le_rfl hn.le (by simp)
      simpa using h4
    have h2 : y2 ≡ 0 [ZMOD (m : ℤ)] := by
      have hi : q ^ t % n ≠ 0 := fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)
      have hlt : q ^ t % n < n := Nat.mod_lt _ (by omega)
      have h5 := hc2 (q ^ t % n + 1) (by omega) (by omega) (by
        push_cast
        have h6 : ((q : ℤ) ^ t % (n : ℤ)) ≡ (q : ℤ) ^ t [ZMOD (n : ℤ)] := Int.mod_modEq _ _
        have h7 := (h6.symm.add_left 1)
        rw [add_comm 1 ((q : ℤ) ^ t % (n : ℤ))] at h7
        exact h7)
      simpa [hi] using h5
    have hqm' : (q : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hqm
    have e1 : (q : ℤ) ∣ y1 - 1 := hqm'.trans (Int.ModEq.dvd h1.symm)
    have e2 : (q : ℤ) ∣ y2 := by
      have h8 := hqm'.trans (Int.ModEq.dvd h2.symm)
      simpa using h8
    have h9 : (q : ℤ) ∣ 1 := by
      have h10 := dvd_sub (dvd_sub e2 hdiv) e1
      have e : y2 - (y2 - y1) - (y1 - 1) = 1 := by ring
      rwa [e] at h10
    have h11 : q ∣ 1 := by
      have h12 : (q : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h9
      exact Int.natCast_dvd_natCast.mp h12
    exact hq.one_lt.ne' (Nat.dvd_one.mp h11)
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hpq : p = q := claim p q hp hq hpn hqm
  refine ⟨p, n.primeFactorsList.length, m.primeFactorsList.length, hp, ?_, ?_⟩
  · exact Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      (fun {d} hd hdn => (claim d q hd hq hdn hqm).trans hpq.symm)
  · exact Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      (fun {d} hd hdm => (claim p d hp hd hpn hdm).symm)
