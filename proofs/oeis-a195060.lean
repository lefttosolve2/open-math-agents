import OMAStatements.S_oeis_a195060

open OMA.S_oeis_a195060 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a195060.main := by
  let f : ℕ → ℕ := fun n => if n = 0 then 0 else
    let k := (n - 1) / 4
    match (n - 1) % 4 with
    | 0 => 3 * (k + 1) ^ 2 / 2
    | 1 => (k + 1) * (3 * k + 4) / 2
    | 2 => 3 * (k + 1) * (k + 2) / 2
    | _ => (k + 2) * (3 * k + 5) / 2
  have f0 : f 0 = 0 := rfl
  have fB : ∀ k, f (4 * k + 1) = 3 * (k + 1) ^ 2 / 2 := fun k => by
    dsimp [f]; rw [show 4 * k / 4 = k by omega, show 4 * k % 4 = 0 by omega]; rfl
  have fC : ∀ k, f (4 * k + 2) = (k + 1) * (3 * k + 4) / 2 := fun k => by
    dsimp [f]; rw [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega]; rfl
  have fD : ∀ k, f (4 * k + 3) = 3 * (k + 1) * (k + 2) / 2 := fun k => by
    dsimp [f]; rw [show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega]; rfl
  have fA : ∀ k, f (4 * k + 4) = (k + 2) * (3 * k + 5) / 2 := fun k => by
    dsimp [f]; rw [show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega]; rfl
  have ev1 (k : ℕ) : 2 * ((k + 2) * (3 * k + 5) / 2) = (k + 2) * (3 * k + 5) :=
    Nat.mul_div_cancel' <| by rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩; exact ⟨(t + 1) * (6 * t + 5), by ring⟩; exact ⟨(2 * t + 3) * (3 * t + 4), by ring⟩
  have ev2 (k : ℕ) : 2 * ((k + 1) * (3 * k + 4) / 2) = (k + 1) * (3 * k + 4) :=
    Nat.mul_div_cancel' <| by rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩; exact ⟨(t + 1) * (6 * t + 7), by ring⟩
  have ev3 (k : ℕ) : 2 * (3 * (k + 1) * (k + 2) / 2) = 3 * (k + 1) * (k + 2) :=
    Nat.mul_div_cancel' <| by rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩; exact ⟨3 * (2 * t + 1) * (t + 1), by ring⟩; exact ⟨3 * (t + 1) * (2 * t + 3), by ring⟩
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 := ⟨n / 4, by omega⟩
    · rcases k with _ | j; · decide
      rw [show 4 * (j + 1) = 4 * j + 4 by ring, show 4 * j + 4 + 1 = 4 * (j + 1) + 1 by ring, fA, fB]
      have e1 := ev1 j
      rw [show 3 * (j + 1 + 1) ^ 2 = (j + 2) * (3 * j + 5) + (j + 2) by ring]
      generalize (j + 2) * (3 * j + 5) = A at e1 ⊢; omega
    · rw [show 4 * k + 1 + 1 = 4 * k + 2 by ring, fB, fC]
      have e2 := ev2 k
      rw [show (k + 1) * (3 * k + 4) = 3 * (k + 1) ^ 2 + (k + 1) by ring] at e2 ⊢
      generalize 3 * (k + 1) ^ 2 = A at e2 ⊢; omega
    · rw [show 4 * k + 2 + 1 = 4 * k + 3 by ring, fC, fD]
      have e2 := ev2 k; have e3 := ev3 k
      rw [show 3 * (k + 1) * (k + 2) = (k + 1) * (3 * k + 4) + 2 * (k + 1) by ring] at e3 ⊢
      generalize (k + 1) * (3 * k + 4) = A at e2 e3 ⊢; omega
    · rw [show 4 * k + 3 + 1 = 4 * k + 4 by ring, fD, fA]
      have e3 := ev3 k; have e1 := ev1 k
      rw [show (k + 2) * (3 * k + 5) = 3 * (k + 1) * (k + 2) + 2 * (k + 2) by ring] at e1 ⊢
      generalize 3 * (k + 1) * (k + 2) = A at e3 e1 ⊢; omega
  have hall : ∀ i, IsGenPent (f i) ∨ IsConcHex (f i) ∨ IsTriMatch (f i) := fun i => by
    unfold IsGenPent IsConcHex IsTriMatch
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 := ⟨i / 4, by omega⟩
    · rcases k with _ | j; · exact Or.inl ⟨0, by simp [f0]⟩
      refine Or.inl ⟨(j : ℤ) + 2, ?_⟩
      rw [show 4 * (j + 1) = 4 * j + 4 by ring, fA]
      have e := ev1 j
      generalize (j + 2) * (3 * j + 5) / 2 = Y at e ⊢
      have h : ((2 * Y : ℕ) : ℤ) = (((j + 2) * (3 * j + 5) : ℕ) : ℤ) := congrArg Nat.cast e
      push_cast at h; linear_combination h
    · exact Or.inr (Or.inl ⟨k + 1, fB k⟩)
    · refine Or.inl ⟨-((k : ℤ) + 1), ?_⟩
      rw [fC]
      have e := ev2 k
      generalize (k + 1) * (3 * k + 4) / 2 = Y at e ⊢
      have h : ((2 * Y : ℕ) : ℤ) = (((k + 1) * (3 * k + 4) : ℕ) : ℤ) := congrArg Nat.cast e
      push_cast at h; linear_combination h
    · exact Or.inr (Or.inr ⟨k + 1, fD k⟩)
  have h0 : ∀ x, (IsGenPent x ∨ IsConcHex x ∨ IsTriMatch x) → x ∈ Set.range f := fun x hx => by
    unfold IsGenPent IsConcHex IsTriMatch at hx
    rcases hx with ⟨m, hm⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · obtain ⟨t, rfl | rfl⟩ := Int.eq_nat_or_neg m
      · rcases t with _ | _ | j
        · exact ⟨0, by rw [f0]; push_cast at hm; omega⟩
        · exact ⟨1, by rw [show f 1 = 1 by decide]; push_cast at hm; omega⟩
        · refine ⟨4 * j + 4, ?_⟩; rw [fA]
          have : 2 * x = (j + 2) * (3 * j + 5) := by exact_mod_cast (by push_cast at hm ⊢; linear_combination hm : ((2 * x : ℕ) : ℤ) = (((j + 2) * (3 * j + 5) : ℕ) : ℤ))
          omega
      · rcases t with _ | j
        · exact ⟨0, by rw [f0]; push_cast at hm; omega⟩
        · refine ⟨4 * j + 2, ?_⟩; rw [fC]
          have : 2 * x = (j + 1) * (3 * j + 4) := by exact_mod_cast (by push_cast at hm ⊢; linear_combination hm : ((2 * x : ℕ) : ℤ) = (((j + 1) * (3 * j + 4) : ℕ) : ℤ))
          omega
    · rcases n with _ | j; exact ⟨0, rfl⟩; exact ⟨4 * j + 1, fB j⟩
    · rcases n with _ | j; exact ⟨0, rfl⟩; exact ⟨4 * j + 3, fD j⟩
  have hinf : (Set.ofPred fun x => IsGenPent x ∨ IsConcHex x ∨ IsTriMatch x).Infinite :=
    (Set.infinite_range_of_injective hmono.injective).mono (by rintro _ ⟨i, rfl⟩; exact hall i)
  have ha : ∀ n, a n = f n := fun n => by
    have h := Nat.nth_comp_of_strictMono (p := fun x => IsGenPent x ∨ IsConcHex x ∨ IsTriMatch x) (n := n) hmono h0 (fun hfi => absurd hfi hinf)
    rw [Nat.nth_of_forall fun k _ => hall k] at h; exact h.symm
  have hD : ∀ m, 1 ≤ m → 2 * f (m + 8) = 2 * f m + 3 * m + (if m % 4 = 0 then 22 else if m % 4 = 2 then 20 else 21) := fun m hm => by
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 4 := ⟨m / 4 - 1, by omega⟩
      rw [if_pos h, show 4 * k + 4 + 8 = 4 * (k + 2) + 4 by ring, fA, fA]
      have e1 := ev1 (k + 2); have e2 := ev1 k
      have r : (k + 2 + 2) * (3 * (k + 2) + 5) = (k + 2) * (3 * k + 5) + (12 * k + 34) := by ring
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
      rw [if_neg (by omega), if_neg (by omega), show 4 * k + 1 + 8 = 4 * (k + 2) + 1 by ring, fB, fB,
        show 3 * (k + 2 + 1) ^ 2 = 3 * (k + 1) ^ 2 + 2 * (6 * k + 12) by ring]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
      rw [if_neg (by omega), if_pos h, show 4 * k + 2 + 8 = 4 * (k + 2) + 2 by ring, fC, fC]
      have e1 := ev2 (k + 2); have e2 := ev2 k
      have r : (k + 2 + 1) * (3 * (k + 2) + 4) = (k + 1) * (3 * k + 4) + (12 * k + 26) := by ring
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 3 := ⟨m / 4, by omega⟩
      rw [if_neg (by omega), if_neg (by omega), show 4 * k + 3 + 8 = 4 * (k + 2) + 3 by ring, fD, fD]
      have e1 := ev3 (k + 2); have e2 := ev3 k
      have r : 3 * (k + 2 + 1) * (k + 2 + 2) = 3 * (k + 1) * (k + 2) + (12 * k + 30) := by ring
      omega
  have hrec : ∀ n, 13 ≤ n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) -
      a (n - 4) + a (n - 8) - 2 * a (n - 9) + 2 * a (n - 10) - 2 * a (n - 11) + a (n - 12) := fun n hn => by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 13 := ⟨n - 13, by omega⟩
    simp only [show j + 13 - 1 = j + 4 + 8 by omega, show j + 13 - 2 = j + 3 + 8 by omega,
      show j + 13 - 3 = j + 2 + 8 by omega, show j + 13 - 4 = j + 1 + 8 by omega,
      show j + 13 - 8 = j + 5 by omega, show j + 13 - 9 = j + 4 by omega,
      show j + 13 - 10 = j + 3 by omega, show j + 13 - 11 = j + 2 by omega,
      show j + 13 - 12 = j + 1 by omega, show j + 13 = j + 5 + 8 by omega, ha]
    have e1 := hD (j + 1) (by omega); have e2 := hD (j + 2) (by omega); have e3 := hD (j + 3) (by omega)
    have e4 := hD (j + 4) (by omega); have e5 := hD (j + 5) (by omega)
    rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h <;>
      simp only [show (j + 1) % 4 = (j % 4 + 1) % 4 by omega, show (j + 2) % 4 = (j % 4 + 2) % 4 by omega,
        show (j + 3) % 4 = (j % 4 + 3) % 4 by omega, show (j + 4) % 4 = j % 4 by omega,
        show (j + 5) % 4 = (j % 4 + 1) % 4 by omega, h] at e1 e2 e3 e4 e5 <;>
      norm_num at e1 e2 e3 e4 e5 <;> omega
  refine ⟨hrec, ?_⟩
  set A : PowerSeries ℚ := mk fun n => (a n : ℚ)
  rw [show A * ((1 + X) * (X ^ 4 + 1) * (X ^ 2 + 1) ^ 2 * (X - 1) ^ 3) =
        C 2 * (A * X ^ 1) + C 2 * (A * X ^ 3) + A * X ^ 8 + C 2 * (A * X ^ 10) + A * X ^ 12
        - A - C 2 * (A * X ^ 2) - A * X ^ 4 - C 2 * (A * X ^ 9) - C 2 * (A * X ^ 11) by
        rw [map_ofNat]; ring,
      show (-X * (1 + X ^ 2 + X ^ 3 - X ^ 4 + X ^ 5 + X ^ 7 - 2 * X ^ 8 + X ^ 11 + 2 * X ^ 9 - 2 * X ^ 10) : PowerSeries ℚ) =
        X ^ 5 + X ^ 9 * C 2 + X ^ 11 * C 2 - X ^ 1 - X ^ 3 - X ^ 4 - X ^ 6 - X ^ 8 - X ^ 10 * C 2 - X ^ 12 by
        rw [map_ofNat]; ring]
  ext m
  rcases Nat.lt_or_ge m 13 with hm | hm
  · simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_mul_C, coeff_X_pow, ha]
    interval_cases m <;> norm_num [f]
  · have cA : ∀ r ≤ 12, coeff m (A * X ^ r) = (a (m - r) : ℚ) := fun r hr => by
      simp [A, coeff_mul_X_pow', show r ≤ m by omega]
    have cX : ∀ r ≤ 12, coeff m (X ^ r : PowerSeries ℚ) = 0 := fun r hr => by
      simp [coeff_X_pow, show m ≠ r by omega]
    have cA0 : coeff m A = (a m : ℚ) := by simp [A]
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, cA0,
      cA 1 (by decide), cA 2 (by decide), cA 3 (by decide), cA 4 (by decide), cA 8 (by decide),
      cA 9 (by decide), cA 10 (by decide), cA 11 (by decide), cA 12 (by decide),
      cX 1 (by decide), cX 3 (by decide), cX 4 (by decide), cX 5 (by decide), cX 6 (by decide),
      cX 8 (by decide), cX 9 (by decide), cX 10 (by decide), cX 11 (by decide), cX 12 (by decide)]
    have hq : (a m : ℚ) = 2 * a (m - 1) - 2 * a (m - 2) + 2 * a (m - 3) - a (m - 4) +
        a (m - 8) - 2 * a (m - 9) + 2 * a (m - 10) - 2 * a (m - 11) + a (m - 12) := by
      exact_mod_cast hrec m hm
    linarith
