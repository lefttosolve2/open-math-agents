import OMAStatements.S_oeis_a342309

open OMA.S_oeis_a342309

private theorem progression (n m q p : ℕ)
    (found : ∀ j < m, Nat.Prime (q + j * n))
    (upper : ∀ a, ¬ (∀ j < m + 1, Nat.Prime (a + j * n)))
    (least : ∀ a < q, ¬ (∀ j < m, Nat.Prime (a + j * n)))
    (primeP : p.Prime ∧ ¬ p ∣ n)
    (leastP : ∀ a < p, ¬ (a.Prime ∧ ¬ a ∣ n)) :
    A342309 n = q ∧ A053669 n = p := by
  have hm : A123556 n = m := by
    unfold A123556
    apply IsGreatest.csSup_eq
    refine ⟨⟨q, found⟩, ?_⟩
    intro k hk
    obtain ⟨a, ha⟩ := hk
    by_contra! h
    exact upper a (fun j hj => ha j (by omega))
  constructor
  · unfold A342309
    rw [hm]
    apply IsLeast.csInf_eq
    refine ⟨found, ?_⟩
    intro a ha
    by_contra! h
    exact least a h ha
  · unfold A053669
    apply IsLeast.csInf_eq
    refine ⟨primeP, ?_⟩
    intro a ha
    by_contra! h
    exact leastP a h ha

private theorem row1 : A342309 1 = 2 ∧ A053669 1 = 2 := by
  apply progression 1 2 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 2 * 1)) (ha 2 (by decide))
    · have hd : 2 ∣ a + 1 * 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 1)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 1)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row2 : A342309 2 = 3 ∧ A053669 2 = 3 := by
  apply progression 2 3 3 3
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h0 | h1 | h2
    · have hd : 3 ∣ a + 0 * 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 3 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (3 + 3 * 2)) (ha 3 (by decide))
    · have hd : 3 ∣ a + 1 * 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 3 ∣ a + 2 * 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 2)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 2)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 2)) (ha 1 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row3 : A342309 3 = 2 ∧ A053669 3 = 2 := by
  apply progression 3 2 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 3 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 2 * 3)) (ha 2 (by decide))
    · have hd : 2 ∣ a + 1 * 3 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 3)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 3)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row4 : A342309 4 = 3 ∧ A053669 4 = 3 := by
  apply progression 4 3 3 3
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h0 | h1 | h2
    · have hd : 3 ∣ a + 0 * 4 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 3 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (3 + 3 * 4)) (ha 3 (by decide))
    · have hd : 3 ∣ a + 2 * 4 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 3 ∣ a + 1 * 4 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 4)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 4)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 4)) (ha 1 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row5 : A342309 5 = 2 ∧ A053669 5 = 2 := by
  apply progression 5 2 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 5 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 2 * 5)) (ha 2 (by decide))
    · have hd : 2 ∣ a + 1 * 5 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 5)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 5)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row6 : A342309 6 = 5 ∧ A053669 6 = 5 := by
  apply progression 6 5 5 5
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases h with h0 | h1 | h2 | h3 | h4
    · have hd : 5 ∣ a + 0 * 6 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 5 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (5 + 5 * 6)) (ha 5 (by decide))
    · have hd : 5 ∣ a + 4 * 6 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 4 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 3 * 6 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 3 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 2 * 6 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 1 * 6 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 6)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 6)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 6)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (3 + 1 * 6)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (4 + 0 * 6)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row7 : A342309 7 = 2 ∧ A053669 7 = 2 := by
  apply progression 7 1 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 7 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 1 * 7)) (ha 1 (by decide))
    · have hd : 2 ∣ a + 1 * 7 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 7)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 7)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row8 : A342309 8 = 3 ∧ A053669 8 = 3 := by
  apply progression 8 3 3 3
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h0 | h1 | h2
    · have hd : 3 ∣ a + 0 * 8 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 3 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (3 + 3 * 8)) (ha 3 (by decide))
    · have hd : 3 ∣ a + 1 * 8 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 3 ∣ a + 2 * 8 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 8)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 8)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 8)) (ha 1 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row9 : A342309 9 = 2 ∧ A053669 9 = 2 := by
  apply progression 9 2 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 9 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 2 * 9)) (ha 2 (by decide))
    · have hd : 2 ∣ a + 1 * 9 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 9)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 9)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row10 : A342309 10 = 3 ∧ A053669 10 = 3 := by
  apply progression 10 3 3 3
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h0 | h1 | h2
    · have hd : 3 ∣ a + 0 * 10 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 3 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (3 + 3 * 10)) (ha 3 (by decide))
    · have hd : 3 ∣ a + 2 * 10 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 3 ∣ a + 1 * 10 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 10)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 10)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 10)) (ha 1 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row11 : A342309 11 = 2 ∧ A053669 11 = 2 := by
  apply progression 11 2 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 11 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 2 * 11)) (ha 2 (by decide))
    · have hd : 2 ∣ a + 1 * 11 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 11)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 11)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row12 : A342309 12 = 5 ∧ A053669 12 = 5 := by
  apply progression 12 5 5 5
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases h with h0 | h1 | h2 | h3 | h4
    · have hd : 5 ∣ a + 0 * 12 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 5 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (5 + 5 * 12)) (ha 5 (by decide))
    · have hd : 5 ∣ a + 2 * 12 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 4 * 12 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 4 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 1 * 12 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 3 * 12 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 3 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 12)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 12)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 12)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (3 + 1 * 12)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (4 + 0 * 12)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row13 : A342309 13 = 2 ∧ A053669 13 = 2 := by
  apply progression 13 1 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 13 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 1 * 13)) (ha 1 (by decide))
    · have hd : 2 ∣ a + 1 * 13 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 13)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 13)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row14 : A342309 14 = 3 ∧ A053669 14 = 3 := by
  apply progression 14 3 3 3
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h0 | h1 | h2
    · have hd : 3 ∣ a + 0 * 14 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 3 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (3 + 3 * 14)) (ha 3 (by decide))
    · have hd : 3 ∣ a + 1 * 14 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 3 ∣ a + 2 * 14 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 14)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 14)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 14)) (ha 1 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row15 : A342309 15 = 2 ∧ A053669 15 = 2 := by
  apply progression 15 2 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 15 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 2 * 15)) (ha 2 (by decide))
    · have hd : 2 ∣ a + 1 * 15 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 15)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 15)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row16 : A342309 16 = 3 ∧ A053669 16 = 3 := by
  apply progression 16 2 3 3
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h0 | h1 | h2
    · have hd : 3 ∣ a + 0 * 16 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 3 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (3 + 2 * 16)) (ha 2 (by decide))
    · have hd : 3 ∣ a + 2 * 16 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 3 ∣ a + 1 * 16 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 16)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 16)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 16)) (ha 1 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row17 : A342309 17 = 2 ∧ A053669 17 = 2 := by
  apply progression 17 2 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 17 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 2 * 17)) (ha 2 (by decide))
    · have hd : 2 ∣ a + 1 * 17 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 17)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 17)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row18 : A342309 18 = 5 ∧ A053669 18 = 5 := by
  apply progression 18 4 5 5
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases h with h0 | h1 | h2 | h3 | h4
    · have hd : 5 ∣ a + 0 * 18 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 5 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (5 + 4 * 18)) (ha 4 (by decide))
    · have hd : 5 ∣ a + 3 * 18 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 3 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 1 * 18 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 4 * 18 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 4 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 5 ∣ a + 2 * 18 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 18)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 18)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 18)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (3 + 1 * 18)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (4 + 0 * 18)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row19 : A342309 19 = 2 ∧ A053669 19 = 2 := by
  apply progression 19 1 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 19 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 1 * 19)) (ha 1 (by decide))
    · have hd : 2 ∣ a + 1 * 19 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 19)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 19)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row20 : A342309 20 = 3 ∧ A053669 20 = 3 := by
  apply progression 20 3 3 3
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h0 | h1 | h2
    · have hd : 3 ∣ a + 0 * 20 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 3 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (3 + 3 * 20)) (ha 3 (by decide))
    · have hd : 3 ∣ a + 1 * 20 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 3 ∣ a + 2 * 20 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 20)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 20)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 20)) (ha 1 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row21 : A342309 21 = 2 ∧ A053669 21 = 2 := by
  apply progression 21 2 2 2
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases h with h0 | h1
    · have hd : 2 ∣ a + 0 * 21 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 2 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (2 + 2 * 21)) (ha 2 (by decide))
    · have hd : 2 ∣ a + 1 * 21 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 21)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 21)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

private theorem row22 : A342309 22 = 7 ∧ A053669 22 = 3 := by
  apply progression 22 2 7 3
  · intro j hj
    interval_cases j <;> decide
  · intro a ha
    have ha2 := (ha 0 (by decide)).two_le
    have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h with h0 | h1 | h2
    · have hd : 3 ∣ a + 0 * 22 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 0 (by decide))).mp hd
      have hp : a = 3 := by rcases he with he | he <;> omega
      subst a
      exact (by decide : ¬ Nat.Prime (3 + 1 * 22)) (ha 1 (by decide))
    · have hd : 3 ∣ a + 2 * 22 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 2 (by decide))).mp hd
      rcases he with he | he <;> omega
    · have hd : 3 ∣ a + 1 * 22 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have he := (Nat.dvd_prime (ha 1 (by decide))).mp hd
      rcases he with he | he <;> omega
  · intro a hlt ha
    interval_cases a
    · exact (by decide : ¬ Nat.Prime (0 + 0 * 22)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (1 + 0 * 22)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (2 + 1 * 22)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (3 + 1 * 22)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (4 + 0 * 22)) (ha 0 (by decide))
    · exact (by decide : ¬ Nat.Prime (5 + 1 * 22)) (ha 1 (by decide))
    · exact (by decide : ¬ Nat.Prime (6 + 0 * 22)) (ha 0 (by decide))
  · decide
  · intro a ha
    interval_cases a <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a342309.main := by
  constructor
  · intro n hlo hhi
    interval_cases n
    · exact row1.1.trans row1.2.symm
    · exact row2.1.trans row2.2.symm
    · exact row3.1.trans row3.2.symm
    · exact row4.1.trans row4.2.symm
    · exact row5.1.trans row5.2.symm
    · exact row6.1.trans row6.2.symm
    · exact row7.1.trans row7.2.symm
    · exact row8.1.trans row8.2.symm
    · exact row9.1.trans row9.2.symm
    · exact row10.1.trans row10.2.symm
    · exact row11.1.trans row11.2.symm
    · exact row12.1.trans row12.2.symm
    · exact row13.1.trans row13.2.symm
    · exact row14.1.trans row14.2.symm
    · exact row15.1.trans row15.2.symm
    · exact row16.1.trans row16.2.symm
    · exact row17.1.trans row17.2.symm
    · exact row18.1.trans row18.2.symm
    · exact row19.1.trans row19.2.symm
    · exact row20.1.trans row20.2.symm
    · exact row21.1.trans row21.2.symm
  · exact row22
