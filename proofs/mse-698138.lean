import OMAStatements.S_mse_698138

open OMA.S_mse_698138

private lemma not_prime_of_factor {p x y : ℤ} (hp : Prime p)
    (h : p = x * y) (hx : 1 < x) (hy : 1 < y) : False := by
  rcases hp.irreducible.isUnit_or_isUnit h with hu | hu
  · rw [Int.isUnit_iff] at hu
    omega
  · rw [Int.isUnit_iff] at hu
    omega

private lemma mod_six_unit {N m c : ℕ} (h : N = m * c)
    (hN : N % 6 = 1 ∨ N % 6 = 5) : m % 6 = 1 ∨ m % 6 = 5 := by
  have hm : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hc : c % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hmul : N % 6 = (m % 6 * (c % 6)) % 6 := by
    rw [h, Nat.mul_mod]
  interval_cases hmr : m % 6 <;> simp at hmul <;> omega

private lemma factor_mod_six {N m c : ℕ} (h : N = m * c)
    (hN : N % 6 = 1 ∨ N % 6 = 5) :
    (m % 6 = 1 ∧ c % 6 = 1) ∨
    (m % 6 = 1 ∧ c % 6 = 5) ∨
    (m % 6 = 5 ∧ c % 6 = 1) ∨
    (m % 6 = 5 ∧ c % 6 = 5) := by
  have hmres : m % 6 = 1 ∨ m % 6 = 5 := mod_six_unit h hN
  have hcres : c % 6 = 1 ∨ c % 6 = 5 :=
    mod_six_unit (N := N) (m := c) (c := m)
      (by simpa [Nat.mul_comm] using h) hN
  rcases hmres with hm | hm <;> rcases hcres with hc | hc
  · exact Or.inl ⟨hm, hc⟩
  · exact Or.inr (Or.inl ⟨hm, hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hm, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hm, hc⟩))

private lemma excluded_of_not_prime {k n : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hform : n = 6 * k + 1 ∨ n = 6 * k - 1) (hp : ¬ Prime n) : excluded k := by
  lift n to ℕ using hn.le with N
  have hnp : ¬ Nat.Prime N := by
    intro h
    apply hp
    exact Int.prime_iff_natAbs_prime.mpr (by simpa using h)
  have hN1 : 1 < N := by
    rcases hform with h | h <;> omega
  obtain ⟨m, hmdiv, hm1, hmN⟩ :=
    Nat.exists_dvd_of_not_prime (by omega) hnp
  obtain ⟨c, hc⟩ := hmdiv
  have hmpos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst m
    simp at hc
    omega
  have hcpos : 0 < c := by
    by_contra h
    have hc0 : c = 0 := by omega
    subst c
    simp at hc
    omega
  have hc1 : c ≠ 1 := by
    intro h
    subst c
    simp at hc
    exact hmN hc.symm
  have hm2 : 2 ≤ m := by omega
  have hc2 : 2 ≤ c := by omega
  have hprod : (N : ℤ) = (m : ℤ) * (c : ℤ) := by
    exact_mod_cast hc
  have hmodprod : N % 6 = (m % 6 * (c % 6)) % 6 := by
    rw [hc, Nat.mul_mod]
  have hNmod : N % 6 = 1 ∨ N % 6 = 5 := by
    rcases hform with h | h
    · left
      omega
    · right
      omega
  have hres := factor_mod_six hc hNmod
  have hmdecomp := Nat.mod_add_div m 6
  have hcdecomp := Nat.mod_add_div c 6
  rcases hform with hplus | hminus
  · have hN1mod : N % 6 = 1 := by omega
    rcases hres with h11 | h15 | h51 | h55
    · rcases h11 with ⟨hm, hc6⟩
      have hmeq : (m : ℤ) = 6 * ((m / 6 : ℕ) : ℤ) + 1 := by omega
      have hceq : (c : ℤ) = 6 * ((c / 6 : ℕ) : ℤ) + 1 := by omega
      refine ⟨((m / 6 : ℕ) : ℤ), ((c / 6 : ℕ) : ℤ),
        by omega, by omega, Or.inl ?_⟩
      have hfac : 6 * k + 1 =
          (6 * ((m / 6 : ℕ) : ℤ) + 1) *
            (6 * ((c / 6 : ℕ) : ℤ) + 1) := by
        calc
          6 * k + 1 = (N : ℤ) := hplus.symm
          _ = (m : ℤ) * (c : ℤ) := hprod
          _ = _ := by rw [hmeq, hceq]
      nlinarith [hfac]
    · exfalso
      rcases h15 with ⟨hm, hc6⟩
      simp [hN1mod, hm, hc6] at hmodprod
    · exfalso
      rcases h51 with ⟨hm, hc6⟩
      simp [hN1mod, hm, hc6] at hmodprod
    · rcases h55 with ⟨hm, hc6⟩
      have hmeq : (m : ℤ) = 6 * ((m / 6 + 1 : ℕ) : ℤ) - 1 := by omega
      have hceq : (c : ℤ) = 6 * ((c / 6 + 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨((m / 6 + 1 : ℕ) : ℤ), ((c / 6 + 1 : ℕ) : ℤ),
        by omega, by omega, Or.inr (Or.inl ?_)⟩
      have hfac : 6 * k + 1 =
          (6 * ((m / 6 + 1 : ℕ) : ℤ) - 1) *
            (6 * ((c / 6 + 1 : ℕ) : ℤ) - 1) := by
        calc
          6 * k + 1 = (N : ℤ) := hplus.symm
          _ = (m : ℤ) * (c : ℤ) := hprod
          _ = _ := by rw [hmeq, hceq]
      nlinarith [hfac]
  · have hN5mod : N % 6 = 5 := by omega
    rcases hres with h11 | h15 | h51 | h55
    · exfalso
      rcases h11 with ⟨hm, hc6⟩
      simp [hN5mod, hm, hc6] at hmodprod
    · rcases h15 with ⟨hm, hc6⟩
      have hmeq : (m : ℤ) = 6 * ((m / 6 : ℕ) : ℤ) + 1 := by omega
      have hceq : (c : ℤ) = 6 * ((c / 6 + 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨((m / 6 : ℕ) : ℤ), ((c / 6 + 1 : ℕ) : ℤ),
        by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
      have hfac : 6 * k - 1 =
          (6 * ((m / 6 : ℕ) : ℤ) + 1) *
            (6 * ((c / 6 + 1 : ℕ) : ℤ) - 1) := by
        calc
          6 * k - 1 = (N : ℤ) := hminus.symm
          _ = (m : ℤ) * (c : ℤ) := hprod
          _ = _ := by rw [hmeq, hceq]
      nlinarith [hfac]
    · rcases h51 with ⟨hm, hc6⟩
      have hmeq : (m : ℤ) = 6 * ((m / 6 + 1 : ℕ) : ℤ) - 1 := by omega
      have hceq : (c : ℤ) = 6 * ((c / 6 : ℕ) : ℤ) + 1 := by omega
      refine ⟨((m / 6 + 1 : ℕ) : ℤ), ((c / 6 : ℕ) : ℤ),
        by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
      have hfac : 6 * k - 1 =
          (6 * ((m / 6 + 1 : ℕ) : ℤ) - 1) *
            (6 * ((c / 6 : ℕ) : ℤ) + 1) := by
        calc
          6 * k - 1 = (N : ℤ) := hminus.symm
          _ = (m : ℤ) * (c : ℤ) := hprod
          _ = _ := by rw [hmeq, hceq]
      nlinarith [hfac]
    · exfalso
      rcases h55 with ⟨hm, hc6⟩
      simp [hN5mod, hm, hc6] at hmodprod

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨hpm, hpp⟩ ⟨a, b, ha, hb, hf⟩
    rcases hf with hf | hf | hf | hf
    · exact not_prime_of_factor hpp (x := 6 * a + 1) (y := 6 * b + 1)
        (by rw [hf]; ring) (by omega) (by omega)
    · exact not_prime_of_factor hpp (x := 6 * a - 1) (y := 6 * b - 1)
        (by rw [hf]; ring) (by omega) (by omega)
    · exact not_prime_of_factor hpm (x := 6 * a - 1) (y := 6 * b + 1)
        (by rw [hf]; ring) (by omega) (by omega)
    · exact not_prime_of_factor hpm (x := 6 * a + 1) (y := 6 * b - 1)
        (by rw [hf]; ring) (by omega) (by omega)
  · intro h
    constructor
    · by_contra hp
      exact h (excluded_of_not_prime (n := 6 * k - 1) hk (by omega)
        (Or.inr rfl) hp)
    · by_contra hp
      exact h (excluded_of_not_prime (n := 6 * k + 1) hk (by omega)
        (Or.inl rfl) hp)
