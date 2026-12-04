import OMAReductions.R_oeis_a099468_R1

open OMA.S_oeis_a099468

private def noDivFrom (x d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if x < d * d then true
      else if x % d == 0 then false
      else noDivFrom x (d + 1) fuel

private lemma noDivFrom_sound (x : ℕ) :
    ∀ fuel d, noDivFrom x d fuel = true →
      ∀ p, d ≤ p → p < d + fuel → p * p ≤ x → ¬ (p ∣ x) := by
  intro fuel
  induction fuel with
  | zero =>
      intro d _ p hdp hlt
      omega
  | succ fuel ih =>
      intro d h p hdp hlt hsq hdvd
      unfold noDivFrom at h
      split at h
      · rename_i hlt_sq
        have : d * d ≤ p * p := Nat.mul_le_mul hdp hdp
        omega
      · split at h
        · contradiction
        · rename_i hmod
          by_cases heq : p = d
          · subst heq
            have h0 : x % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [h0] at hmod
          · exact ih (d + 1) h p (by omega) (by omega) hsq hdvd

private def isPrimeB (x : ℕ) : Bool :=
  decide (2 ≤ x) && noDivFrom x 2 27

private lemma isPrimeB_sound {x : ℕ} (hx : x ≤ 800) (h : isPrimeB x = true) : x.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h2, hnd⟩
  by_contra hnp
  have hx0 : x ≠ 0 := by omega
  have hx1 : x ≠ 1 := by omega
  set p := x.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hx1
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_dvd : p ∣ x := Nat.minFac_dvd x
  have hp_sq : p ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
  have hp_mul : p * p ≤ x := by simpa [sq] using hp_sq
  have hp_lt : p < 2 + 27 := by
    by_contra hge
    have h29 : 29 ≤ p := by omega
    have : 29 * 29 ≤ p * p := Nat.mul_le_mul h29 h29
    omega
  exact noDivFrom_sound x 27 2 hnd p hp2 hp_lt hp_mul hp_dvd

private def hasPrimeWitnessFrom (n k : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
      let val := m n k
      if decide (val < 2 * n) && isPrimeB val then true
      else hasPrimeWitnessFrom n (k + 1) fuel

private lemma hasPrimeWitnessFrom_sound (n : ℕ) (hn : n ≤ 400) :
    ∀ fuel k, hasPrimeWitnessFrom n k fuel = true → ¬ Good n := by
  intro fuel
  induction fuel with
  | zero =>
      intro k h
      simp [hasPrimeWitnessFrom] at h
  | succ fuel ih =>
      intro k h hgood
      unfold hasPrimeWitnessFrom at h
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hlt, hp⟩
        have hle800 : m n k ≤ 800 := by omega
        exact hgood k hlt (isPrimeB_sound hle800 hp)
      · exact ih (k + 1) h hgood

private def isKnownSmall (n : ℕ) : Bool :=
  n == 1 || n == 21 || n == 45 || n == 51 || n == 81 || n == 213 || n == 249 || n == 315

private lemma isKnownSmall_sound {n : ℕ} (h : isKnownSmall n = true) : n ∈ terms := by
  unfold isKnownSmall at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> subst h <;> decide

private def checkOdd (n : ℕ) : Bool :=
  if n % 2 == 0 then true
  else if isKnownSmall n then true
  else hasPrimeWitnessFrom n 0 16

private def checkUpTo : ℕ → Bool
  | 0 => checkOdd 0
  | n + 1 => checkOdd (n + 1) && checkUpTo n

private lemma checkUpTo_sound : ∀ N n, n ≤ N → checkUpTo N = true → checkOdd n = true := by
  intro N
  induction N with
  | zero =>
      intro n hn h
      have : n = 0 := by omega
      subst this
      exact h
  | succ N ih =>
      intro n hn h
      unfold checkUpTo at h
      simp only [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · exact h.1
      · exact ih n (by omega) h.2

private lemma checkUpTo_400 : checkUpTo 400 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro n hn hodd hgood
  have hchk : checkOdd n = true := checkUpTo_sound 400 n hn checkUpTo_400
  unfold checkOdd at hchk
  have hmod : n % 2 ≠ 0 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hbeq : (n % 2 == 0) = false := by
    simp [hmod]
  rw [hbeq] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  split at hchk
  · rename_i hknown
    exact isKnownSmall_sound hknown
  · exfalso
    exact hasPrimeWitnessFrom_sound n hn 16 0 hchk hgood
