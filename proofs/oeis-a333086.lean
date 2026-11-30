import OMAStatements.S_oeis_a333086

open OMA.S_oeis_a333086 (entry IsPrimitive)

-- This row starts at index 55 in Vsemirnov's prime-free recurrence.
private abbrev row : ℕ := 5381684723742272612570

private theorem row_floor :
    ⌊(row : ℝ) * ((1 + Real.sqrt 5) / 2)⌋₊ = 8707748799751085288495 := by
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : (12033812875759897964420 : ℝ) ≤ (row : ℝ) * Real.sqrt 5 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, hsq]
    norm_num [row]
  have hhi : (row : ℝ) * Real.sqrt 5 < 12033812875759897964422 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow, hsq]
    norm_num [row]
  apply (Nat.floor_eq_iff (by positivity)).2
  push_cast
  constructor
  · nlinarith only [hlo, show (row : ℝ) = 5381684723742272612570 by norm_num [row]]
  · nlinarith only [hhi, show (row : ℝ) = 5381684723742272612570 by norm_num [row]]

private theorem row_entry (c : ℕ) :
    entry row c = Nat.fib (c + 2) * 8707748799751085288495 +
      5381684723742272612569 * Nat.fib (c + 1) := by
  unfold entry
  rw [row_floor]
  norm_num [row]

private theorem entry_shift (n c d : ℕ) :
    entry n (c + (d + 1)) =
      Nat.fib d * entry n c + Nat.fib (d + 1) * entry n (c + 1) := by
  unfold entry
  rw [show c + (d + 1) + 2 = d + (c + 2) + 1 by omega,
      show c + (d + 1) + 1 = d + (c + 1) + 1 by omega,
      Nat.fib_add d (c + 2), Nat.fib_add d (c + 1)]
  ring

private theorem row_primitive : IsPrimitive row := by
  intro c
  induction c with
  | zero =>
      norm_num [row_entry, Nat.Coprime]
  | succ c ih =>
      change (entry row (c + 1)).Coprime (entry row (c + 2))
      have hr : entry row (c + 2) = entry row c + entry row (c + 1) := by
        simpa using entry_shift row c 1
      rw [hr, Nat.coprime_add_self_right]
      exact ih.symm

private theorem entry_dvd_of_mod {n p m r c : ℕ} (hm : 0 < m)
    (hf : p ∣ Nat.fib m) (hbase : p ∣ entry n r) (hr : c % m = r) :
    p ∣ entry n c := by
  have aux (k : ℕ) : p ∣ entry n (r + k * m) := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
        have hpred : m - 1 + 1 = m := by omega
        rw [show r + (k + 1) * m = (r + k * m) + (m - 1 + 1) by
              rw [Nat.add_mul, Nat.one_mul, hpred, Nat.add_assoc],
            entry_shift]
        exact dvd_add (dvd_mul_of_dvd_right ih _)
          (dvd_mul_of_dvd_left (by rwa [hpred]) _)
  have hc := Nat.mod_add_div c m
  rw [hr, mul_comm m] at hc
  exact hc ▸ aux (c / m)

private theorem row_large (c : ℕ) : 2521 < entry row c := by
  have hf : 1 ≤ Nat.fib (c + 2) := Nat.fib_pos.mpr (by omega)
  have h := Nat.mul_le_mul_right 8707748799751085288495 hf
  simp only [one_mul] at h
  rw [row_entry]
  omega


private theorem mod_of_mod_eq {c m M r : ℕ} (h : c % M = r) (hm : m ∣ M) :
    c % m = r % m := by
  rw [← Nat.mod_mod_of_dvd c hm, h]

-- Vsemirnov's covering congruences, shifted by 55 columns.
private theorem modulus_cover (c : ℕ) {P : Prop}
    (factor3 : c % 4 = 0 → P) (factor2 : c % 3 = 0 → P)
    (factor5 : c % 5 = 4 → P) (factor7 : c % 8 = 6 → P)
    (factor17 : c % 9 = 1 → P) (factor11 : c % 10 = 1 → P)
    (factor47 : c % 16 = 2 → P) (factor19 : c % 18 = 13 → P)
    (factor61 : c % 15 = 2 → P) (factor23 : c % 24 = 10 → P)
    (factor107 : c % 36 = 25 → P) (factor31 : c % 30 = 5 → P)
    (factor1103 : c % 48 = 26 → P) (factor181 : c % 90 = 25 → P)
    (factor41 : c % 20 = 3 → P) (factor541 : c % 90 = 7 → P)
    (factor2521 : c % 60 = 53 → P) : P := by
  have h2 : c % 2 = 0 ∨ c % 2 = 1 := by
    omega
  rcases h2 with h2 | h2
  · have h4 : c % 4 = 0 ∨ c % 4 = 2 := by
      have h := Nat.mod_mod_of_dvd c (by norm_num : 2 ∣ 4)
      rw [h2] at h
      omega
    rcases h4 with h4 | h4
    · exact factor3 h4
    · have h8 : c % 8 = 2 ∨ c % 8 = 6 := by
        have h := Nat.mod_mod_of_dvd c (by norm_num : 4 ∣ 8)
        rw [h4] at h
        omega
      rcases h8 with h8 | h8
      · have h16 : c % 16 = 2 ∨ c % 16 = 10 := by
          have h := Nat.mod_mod_of_dvd c (by norm_num : 8 ∣ 16)
          rw [h8] at h
          omega
        rcases h16 with h16 | h16
        · exact factor47 h16
        · have h48 : c % 48 = 10 ∨ c % 48 = 26 ∨ c % 48 = 42 := by
            have h := Nat.mod_mod_of_dvd c (by norm_num : 16 ∣ 48)
            rw [h16] at h
            omega
          rcases h48 with h48 | h48 | h48
          · exact factor23 (mod_of_mod_eq (m := 24) h48 (by norm_num))
          · exact factor1103 h48
          · exact factor2 (mod_of_mod_eq (m := 3) h48 (by norm_num))
      · exact factor7 h8
  · have h6 : c % 6 = 1 ∨ c % 6 = 3 ∨ c % 6 = 5 := by
      have h := Nat.mod_mod_of_dvd c (by norm_num : 2 ∣ 6)
      rw [h2] at h
      omega
    rcases h6 with h6 | h6 | h6
    · have h18 : c % 18 = 1 ∨ c % 18 = 7 ∨ c % 18 = 13 := by
        have h := Nat.mod_mod_of_dvd c (by norm_num : 6 ∣ 18)
        rw [h6] at h
        omega
      rcases h18 with h18 | h18 | h18
      · exact factor17 (mod_of_mod_eq (m := 9) h18 (by norm_num))
      · have h36 : c % 36 = 7 ∨ c % 36 = 25 := by
          have h := Nat.mod_mod_of_dvd c (by norm_num : 18 ∣ 36)
          rw [h18] at h
          omega
        rcases h36 with h36 | h36
        · have h180 : c % 180 = 7 ∨ c % 180 = 43 ∨ c % 180 = 79 ∨
              c % 180 = 115 ∨ c % 180 = 151 := by
            have h := Nat.mod_mod_of_dvd c (by norm_num : 36 ∣ 180)
            rw [h36] at h
            omega
          rcases h180 with h180 | h180 | h180 | h180 | h180
          · exact factor541 (mod_of_mod_eq (m := 90) h180 (by norm_num))
          · exact factor41 (mod_of_mod_eq (m := 20) h180 (by norm_num))
          · exact factor5 (mod_of_mod_eq (m := 5) h180 (by norm_num))
          · exact factor181 (mod_of_mod_eq (m := 90) h180 (by norm_num))
          · exact factor11 (mod_of_mod_eq (m := 10) h180 (by norm_num))
        · exact factor107 h36
      · exact factor19 h18
    · exact factor2 (mod_of_mod_eq (m := 3) h6 (by norm_num))
    · have h30 : c % 30 = 5 ∨ c % 30 = 11 ∨ c % 30 = 17 ∨ c % 30 = 23 ∨ c % 30 = 29 := by
        have h := Nat.mod_mod_of_dvd c (by norm_num : 6 ∣ 30)
        rw [h6] at h
        omega
      rcases h30 with h30 | h30 | h30 | h30 | h30
      · exact factor31 h30
      · exact factor11 (mod_of_mod_eq (m := 10) h30 (by norm_num))
      · exact factor61 (mod_of_mod_eq (m := 15) h30 (by norm_num))
      · have h60 : c % 60 = 23 ∨ c % 60 = 53 := by
          have h := Nat.mod_mod_of_dvd c (by norm_num : 30 ∣ 60)
          rw [h30] at h
          omega
        rcases h60 with h60 | h60
        · exact factor41 (mod_of_mod_eq (m := 20) h60 (by norm_num))
        · exact factor2521 h60
      · exact factor5 (mod_of_mod_eq (m := 5) h30 (by norm_num))

private theorem row_factor (c : ℕ) : ∃ p, 1 < p ∧ p ≤ 2521 ∧ p ∣ entry row c := by
  have fromResidue (p m r : ℕ) (hp : 1 < p) (hp' : p ≤ 2521) (hm : 0 < m)
      (hf : p ∣ Nat.fib m) (hr : p ∣ entry row r) (hc : c % m = r) :
      ∃ p, 1 < p ∧ p ≤ 2521 ∧ p ∣ entry row c :=
    ⟨p, hp, hp', entry_dvd_of_mod hm hf hr hc⟩
  apply modulus_cover c
  · exact fromResidue 3 4 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 2 3 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 5 5 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 7 8 6 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 17 9 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 11 10 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 47 16 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 19 18 13 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 61 15 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 23 24 10 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 107 36 25 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 31 30 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 1103 48 26 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 181 90 25 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 41 20 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 541 90 7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])
  · exact fromResidue 2521 60 53 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [row_entry])

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a333086.main) := by
  intro h
  apply h.2 row (by norm_num [row]) row_primitive
  have hempty : {c : ℕ | Nat.Prime (entry row c)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c hc
    change (entry row c).Prime at hc
    obtain ⟨p, hp, hbound, hdvd⟩ := row_factor c
    rcases hc.eq_one_or_self_of_dvd p hdvd with heq | heq
    · omega
    · have hl := row_large c
      omega
  rw [hempty]
  exact Set.finite_empty
