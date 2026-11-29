import OMAStatements.S_mo_150048

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_150048.main := by
  intro x y hx hy hxy
  suffices hcard :
      ((Finset.range (3 * max (Nat.log 2 x + 1) (Nat.log 2 y + 1))).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)).card ≤
      max (Nat.log 2 x + 1) (Nat.log 2 y + 1) by
    set n := max (Nat.log 2 x + 1) (Nat.log 2 y + 1)
    have hn : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
    have h3n : (0 : ℚ) < (3 * n : ℕ) := by exact_mod_cast Nat.mul_pos (by norm_num) hn
    rw [div_le_iff₀ h3n]
    have hcard_q : (((Finset.range (3 * n)).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)).card : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast hcard
    push_cast
    linarith
  wlog hlt : x < y generalizing x y
  · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    have h := this y x hy hx hxy.symm hyx
    rw [max_comm]
    convert h using 2
    ext i
    simp [eq_comm]
  set n := max (Nat.log 2 x + 1) (Nat.log 2 y + 1)
  set S := (Finset.range (3 * n)).filter
      (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)
  set P := S.image (Nat.nth Nat.Prime)
  have hP_card : P.card = S.card :=
    Finset.card_image_of_injective S (Nat.nth_injective Nat.infinite_setOfPred_prime)
  have hP_prime : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hP_dvd : ∀ p ∈ P, p ∣ y - x := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hmod : x ≡ y [MOD Nat.nth Nat.Prime i] := (Finset.mem_filter.mp hi).2
    exact (Nat.modEq_iff_dvd' hlt.le).mp hmod
  have hprod_dvd : (∏ p ∈ P, p) ∣ y - x :=
    Finset.prod_primes_dvd (y - x) (fun p hp => (hP_prime p hp).prime) hP_dvd
  have hprod_le : ∏ p ∈ P, p ≤ y - x :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hprod_dvd
  have h2_le : 2 ^ P.card ≤ ∏ p ∈ P, p := by
    calc
      2 ^ P.card = ∏ _p ∈ P, 2 := by simp
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' (fun p hp => (hP_prime p hp).two_le)
  have hy_lt : y < 2 ^ n := by
    have h1 : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
    have h2 : 2 ^ (Nat.log 2 y + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    exact lt_of_lt_of_le h1 h2
  have hpow_lt : 2 ^ S.card < 2 ^ n := by
    calc
      2 ^ S.card = 2 ^ P.card := by rw [hP_card]
      _ ≤ ∏ p ∈ P, p := h2_le
      _ ≤ y - x := hprod_le
      _ ≤ y := Nat.sub_le y x
      _ < 2 ^ n := hy_lt
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt)
