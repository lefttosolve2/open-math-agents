import OMAStatements.S_oeis_a240239

namespace OMA.Aux240239

theorem four_sq : IsSquare ((4 : ℕ) : ZMod 5) := ⟨2, by decide⟩

theorem apparition (q : ℕ) (hq : q.Prime) (h : q % 5 = 4) : q ∣ Nat.fib (q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at h
  have hsq5 : IsSquare ((q : ℕ) : ZMod 5) := by
    have : ((q : ℕ) : ZMod 5) = ((q % 5 : ℕ) : ZMod 5) := by
      rw [ZMod.natCast_mod]
    rw [this, h]
    exact four_sq
  have hsq : IsSquare ((5 : ℕ) : ZMod q) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by norm_num) hq2).mp hsq5
  obtain ⟨s, hs0⟩ := hsq
  have hs : s * s = 5 := by rw [← hs0]; norm_num
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff (ZMod q) q] at h1
    have := Nat.le_of_dvd (by norm_num) h1
    have := hq.two_le
    omega
  have hsne : s ≠ 0 := by
    intro h0
    have h1 : ((5 : ℕ) : ZMod q) = 0 := by rw [hs0, h0]; ring
    rw [CharP.cast_eq_zero_iff (ZMod q) q] at h1
    have h5 := Nat.le_of_dvd (by norm_num) h1
    have := hq.two_le
    interval_cases q <;> omega
  obtain ⟨i2, h2⟩ : ∃ i2 : ZMod q, 2 * i2 = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2ne⟩
  set a : ZMod q := i2 * (1 + s) with hadef
  set b : ZMod q := i2 * (1 - s) with hbdef
  have ha : a ^ 2 = a + 1 := by
    rw [hadef]; linear_combination (i2 ^ 2) * hs + (i2 * (3 + s) + 1) * h2
  have hb : b ^ 2 = b + 1 := by
    rw [hbdef]; linear_combination (i2 ^ 2) * hs + (i2 * (3 - s) + 1) * h2
  have hprod : a * b = -1 := by
    rw [hadef, hbdef]; linear_combination (-i2 ^ 2) * hs + (-(2 * i2 + 1)) * h2
  have hdiff : a - b = s := by
    rw [hadef, hbdef]; linear_combination s * h2
  have binet : ∀ n : ℕ, ((Nat.fib n : ℕ) : ZMod q) * s = a ^ n - b ^ n ∧
      ((Nat.fib (n + 1) : ℕ) : ZMod q) * s = a ^ (n + 1) - b ^ (n + 1) := by
    intro n
    induction n with
    | zero => refine ⟨by simp, ?_⟩; simp; linear_combination -hdiff
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two]
      push_cast
      linear_combination ih.1 + ih.2 - a ^ n * ha + b ^ n * hb
  have hm1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hane : a ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact hm1 hprod.symm
  have hbne : b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact hm1 hprod.symm
  have e := (binet (q - 1)).1
  rw [ZMod.pow_card_sub_one_eq_one hane, ZMod.pow_card_sub_one_eq_one hbne, sub_self] at e
  have e2 : ((Nat.fib (q - 1) : ℕ) : ZMod q) = 0 := by
    rcases mul_eq_zero.mp e with h0 | h0
    · exact h0
    · exact absurd h0 hsne
  exact (CharP.cast_eq_zero_iff (ZMod q) q _).mp e2

end OMA.Aux240239

theorem OMA.solution : type_of% @OMA.S_oeis_a240239.main := by
  rintro q p k ⟨hp, -, hq, hdvd⟩ hform hk5 
  have : Fact q.Prime := ⟨hq⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : q ∣ 1 := by simpa using hdvd
    have := Nat.dvd_one.mp h1
    have := hq.two_le
    omega
  have hp2le := hp.two_le
  have hq2le := hq.two_le
  obtain ⟨n, hn⟩ : ∃ n, p = 2 * n + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨p / 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, k = 10 * j + 5 := ⟨k / 10, by omega⟩
  have hT : 2 * k * p = 40 * (j * n) + 20 * j + 20 * n + 10 := by
    rw [hn, hj]; ring
  rcases hform with hf | hf
  · -- q = 2kp+1, so q % 4 = 3
    have hq4 : q % 4 = 3 := by omega
    have h0 : ((Nat.fib p : ℕ) : ZMod q) = 0 := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hdvd
    rw [hn, Nat.fib_two_mul_add_one] at h0
    push_cast at h0
    have hxy : ((Nat.fib (n + 1) : ℕ) : ZMod q) ^ 2 = -((Nat.fib n : ℕ) : ZMod q) ^ 2 := by
      linear_combination h0
    have hy : ((Nat.fib n : ℕ) : ZMod q) ≠ 0 := by
      intro hy0
      have hx0 : ((Nat.fib (n + 1) : ℕ) : ZMod q) = 0 := by
        rw [hy0] at hxy
        have : ((Nat.fib (n + 1) : ℕ) : ZMod q) ^ 2 = 0 := by rw [hxy]; ring
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have d1 : q ∣ Nat.fib n := (CharP.cast_eq_zero_iff (ZMod q) q _).mp hy0
      have d2 : q ∣ Nat.fib (n + 1) := (CharP.cast_eq_zero_iff (ZMod q) q _).mp hx0
      have d3 : q ∣ Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) := Nat.dvd_gcd d1 d2
      rw [Nat.Coprime.gcd_eq_one (Nat.fib_coprime_fib_succ n)] at d3
      have := Nat.dvd_one.mp d3
      omega
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hxy hq4
  · -- q = 2kp-1, so q % 5 = 4
    have hq5 : q % 5 = 4 := by omega
    have d1 : q ∣ Nat.fib (q - 1) := OMA.Aux240239.apparition q hq hq5
    have hcop : Nat.Coprime p (q - 1) := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have e : q - 1 + 2 = 2 * k * p := by omega
      have hd2 : p ∣ q - 1 + 2 := by rw [e]; exact Dvd.intro_left _ rfl
      have hd3 : p ∣ 2 := (Nat.dvd_add_right hd).mp hd2
      have := Nat.le_of_dvd (by norm_num) hd3
      omega
    have d3 : q ∣ Nat.gcd (Nat.fib p) (Nat.fib (q - 1)) := Nat.dvd_gcd hdvd d1
    rw [← Nat.fib_gcd, Nat.Coprime.gcd_eq_one hcop] at d3
    have h1 : q ∣ 1 := by simpa using d3
    have := Nat.dvd_one.mp h1
    omega
