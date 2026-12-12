import OMAStatements.S_mse_698138

private lemma factor_mod_six (n u v : ℤ) (hn : n % 6 = 1 ∨ n % 6 = 5)
    (hu : 1 < u) (hv : 1 < v) (huv : u * v = n) :
    (∃ a : ℤ, 0 < a ∧ (u = 6 * a + 1 ∨ u = 6 * a - 1)) ∧
    (∃ b : ℤ, 0 < b ∧ (v = 6 * b + 1 ∨ v = 6 * b - 1)) := by
  have helper : ∀ x y : ℤ, 1 < x → x * y = n →
      ∃ a : ℤ, 0 < a ∧ (x = 6 * a + 1 ∨ x = 6 * a - 1) := by
    intro x y hx hxy
    set q := x / 6
    have hdiv : 6 * q + x % 6 = x := by omega
    have hr0 : 0 ≤ x % 6 := Int.emod_nonneg x (by norm_num)
    have hr6 : x % 6 < 6 := Int.emod_lt_of_pos x (by norm_num)
    by_cases h1 : x % 6 = 1
    · refine ⟨q, by omega, Or.inl (by omega)⟩
    · by_cases h5 : x % 6 = 5
      · refine ⟨q + 1, by omega, Or.inr (by omega)⟩
      · exfalso
        have hcases : x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 := by omega
        rcases hcases with h0 | h2 | h3 | h4
        · have hx0 : x = 6 * q := by omega
          have h6 : n = 6 * (q * y) := by rw [← hxy, hx0]; ring
          omega
        · have hx2 : x = 2 * (3 * q + 1) := by omega
          have h2' : n = 2 * ((3 * q + 1) * y) := by rw [← hxy, hx2]; ring
          omega
        · have hx3 : x = 3 * (2 * q + 1) := by omega
          have h3' : n = 3 * ((2 * q + 1) * y) := by rw [← hxy, hx3]; ring
          omega
        · have hx4 : x = 2 * (3 * q + 2) := by omega
          have h4' : n = 2 * ((3 * q + 2) * y) := by rw [← hxy, hx4]; ring
          omega
  exact ⟨helper u v hu huv, helper v u hv (by rw [mul_comm]; exact huv)⟩

private lemma split_composite (n : ℤ) (hn : 1 < n) (hnp : ¬ Prime n) :
    ∃ u v : ℤ, 1 < u ∧ 1 < v ∧ u * v = n := by
  have hna : ¬ Nat.Prime n.natAbs := by
    intro hp
    exact hnp (Int.prime_iff_natAbs_prime.mpr hp)
  have hm2 : 2 ≤ n.natAbs := by omega
  set m := n.natAbs
  set p := m.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ m := Nat.minFac_dvd m
  have hp2 : 2 ≤ p := hp.two_le
  have hpm : p < m := by
    rcases Nat.eq_or_lt_of_le (Nat.minFac_le (Nat.lt_of_lt_of_le (by decide : 0 < 2) hm2)) with heq | hlt
    · exfalso; exact hna (heq ▸ hp)
    · exact hlt
  have hq2 : 2 ≤ m / p := by
    have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
    nlinarith
  refine ⟨(p : ℤ), ((m / p : ℕ) : ℤ),
    by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hp2,
    by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hq2, ?_⟩
  have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
  have hcast : ((p : ℤ) * ((m / p : ℕ) : ℤ)) = (m : ℤ) := by
    exact_mod_cast hmul
  rw [hcast]
  omega

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨a, b, ha, hb, hform⟩
    rcases hform with h1 | h2 | h3 | h4
    · have hprod : 6 * k + 1 = (6 * a + 1) * (6 * b + 1) := by linarith
      rw [hprod] at hp2
      rcases hp2.irreducible.isUnit_or_isUnit rfl with hu | hu
      · rcases Int.isUnit_iff.mp hu with h | h <;> omega
      · rcases Int.isUnit_iff.mp hu with h | h <;> omega
    · have hprod : 6 * k + 1 = (6 * a - 1) * (6 * b - 1) := by linarith
      rw [hprod] at hp2
      rcases hp2.irreducible.isUnit_or_isUnit rfl with hu | hu
      · rcases Int.isUnit_iff.mp hu with h | h <;> omega
      · rcases Int.isUnit_iff.mp hu with h | h <;> omega
    · have hprod : 6 * k - 1 = (6 * a - 1) * (6 * b + 1) := by linarith
      rw [hprod] at hp1
      rcases hp1.irreducible.isUnit_or_isUnit rfl with hu | hu
      · rcases Int.isUnit_iff.mp hu with h | h <;> omega
      · rcases Int.isUnit_iff.mp hu with h | h <;> omega
    · have hprod : 6 * k - 1 = (6 * a + 1) * (6 * b - 1) := by linarith
      rw [hprod] at hp1
      rcases hp1.irreducible.isUnit_or_isUnit rfl with hu | hu
      · rcases Int.isUnit_iff.mp hu with h | h <;> omega
      · rcases Int.isUnit_iff.mp hu with h | h <;> omega
  · intro hnot
    by_contra hnp
    rw [not_and_or] at hnp
    rcases hnp with hnp1 | hnp2
    · obtain ⟨u, v, hu, hv, huv⟩ := split_composite (6 * k - 1) (by omega) hnp1
      have hmod : (6 * k - 1) % 6 = 1 ∨ (6 * k - 1) % 6 = 5 := Or.inr (by omega)
      obtain ⟨⟨a, ha, ha_form⟩, ⟨b, hb, hb_form⟩⟩ := factor_mod_six (6 * k - 1) u v hmod hu hv huv
      apply hnot
      refine ⟨a, b, ha, hb, ?_⟩
      rcases ha_form with rfl | rfl <;> rcases hb_form with rfl | rfl
      · exfalso; have h1 : (6 * a + 1) * (6 * b + 1) = 6 * (6 * a * b + a + b) + 1 := by ring
        rw [h1] at huv; omega
      · right; right; right; linarith
      · right; right; left; linarith
      · exfalso; have h1 : (6 * a - 1) * (6 * b - 1) = 6 * (6 * a * b - a - b) + 1 := by ring
        rw [h1] at huv; omega
    · obtain ⟨u, v, hu, hv, huv⟩ := split_composite (6 * k + 1) (by omega) hnp2
      have hmod : (6 * k + 1) % 6 = 1 ∨ (6 * k + 1) % 6 = 5 := Or.inl (by omega)
      obtain ⟨⟨a, ha, ha_form⟩, ⟨b, hb, hb_form⟩⟩ := factor_mod_six (6 * k + 1) u v hmod hu hv huv
      apply hnot
      refine ⟨a, b, ha, hb, ?_⟩
      rcases ha_form with rfl | rfl <;> rcases hb_form with rfl | rfl
      · left; linarith
      · exfalso; have h1 : (6 * a + 1) * (6 * b - 1) = 6 * (6 * a * b - a + b) - 1 := by ring
        rw [h1] at huv; omega
      · exfalso; have h1 : (6 * a - 1) * (6 * b + 1) = 6 * (6 * a * b + a - b) - 1 := by ring
        rw [h1] at huv; omega
      · right; left; linarith
