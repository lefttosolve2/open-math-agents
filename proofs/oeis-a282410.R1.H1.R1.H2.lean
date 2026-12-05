import OMAReductions.R_oeis_a282410_R1_H1_R1

private def prodMod (m p : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (prodMod m p k * (p + (k + 1))) % m

private def factMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (factMod m k * (k + 1)) % m

private lemma prodMod_eq (m p k : ℕ) :
    prodMod m p k = (∏ i ∈ Finset.range k, (p + (i + 1))) % m := by
  induction k with
  | zero => simp [prodMod]
  | succ k ih =>
    rw [prodMod, Finset.prod_range_succ, ih, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma factMod_eq (m k : ℕ) :
    factMod m k = k.factorial % m := by
  induction k with
  | zero => simp [factMod]
  | succ k ih =>
    rw [factMod, Nat.factorial_succ, mul_comm, ih, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma descFact_eq_prod (p k : ℕ) :
    (p + k).descFactorial k = ∏ i ∈ Finset.range k, (p + (i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : p + (k + 1) = (p + k) + 1 := by omega
    rw [h1, Nat.succ_descFactorial_succ, Finset.prod_range_succ, ← ih, mul_comm, h1]

private def noDivUpTo (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 =>
    if d < p then
      if p % d = 0 then false else noDivUpTo p (d + 1) f
    else true

private lemma noDivUpTo_of_prime (p d f : ℕ) (hp : p.Prime) (hd : 2 ≤ d) :
    noDivUpTo p d f = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivUpTo
    split_ifs with hlt hmod
    · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
    · exact ih (d + 1) (by omega)
    · rfl

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 =>
    (if 5 ≤ p ∧ noDivUpTo p 2 32 = true then
      decide (prodMod (p ^ 4) p (p - 1) ≠ factMod (p ^ 4) (p - 1))
    else true) && checkRange (p + 1) k

private lemma checkRange_spec (s k : ℕ) (h : checkRange s k = true) :
    ∀ p, s ≤ p → p < s + k → 5 ≤ p → noDivUpTo p 2 32 = true →
      prodMod (p ^ 4) p (p - 1) ≠ factMod (p ^ 4) (p - 1) := by
  induction k generalizing s with
  | zero => intro p h1 h2; omega
  | succ k ih =>
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    intro p h1 h2 hp5 hnd
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · have h1' := h.1
      rw [if_pos ⟨hp5, hnd⟩] at h1'
      exact of_decide_eq_true h1'
    · exact ih (s + 1) h.2 p (by omega) (by omega) hp5 hnd

private lemma ok_0 : checkRange 5 250 = true := by decide +kernel
private lemma ok_1 : checkRange 255 250 = true := by decide +kernel
private lemma ok_2 : checkRange 505 250 = true := by decide +kernel
private lemma ok_3 : checkRange 755 250 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H2 := by
  intro p hp hp5 hp1000 hmod5
  have hnd : noDivUpTo p 2 32 = true := noDivUpTo_of_prime p 2 32 hp (by decide)
  have hne : prodMod (p ^ 4) p (p - 1) ≠ factMod (p ^ 4) (p - 1) := by
    by_cases h1 : p < 255
    · exact checkRange_spec 5 250 ok_0 p hp5 h1 hp5 hnd
    · by_cases h2 : p < 505
      · exact checkRange_spec 255 250 ok_1 p (by omega) h2 hp5 hnd
      · by_cases h3 : p < 755
        · exact checkRange_spec 505 250 ok_2 p (by omega) h3 hp5 hnd
        · exact checkRange_spec 755 250 ok_3 p (by omega) (by omega) hp5 hnd
  have hmod4 : Nat.choose (2 * p - 1) (p - 1) % p ^ 4 = 1 := by
    have hdvd : p ^ 4 ∣ p ^ 5 := ⟨p, by ring⟩
    have h1 := Nat.mod_mod_of_dvd (Nat.choose (2 * p - 1) (p - 1)) hdvd
    rw [hmod5] at h1
    have hp4 : 1 < p ^ 4 := by
      have : 2 ≤ p := by omega
      nlinarith [Nat.pow_le_pow_left this 4]
    rw [Nat.mod_eq_of_lt hp4] at h1
    exact h1.symm
  have hmul : Nat.choose (2 * p - 1) (p - 1) * (p - 1).factorial =
      ∏ i ∈ Finset.range (p - 1), (p + (i + 1)) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2p : 2 * p - 1 = p + (p - 1) := by omega
    rw [h2p, descFact_eq_prod]
  apply hne
  rw [prodMod_eq, factMod_eq, ← hmul, Nat.mul_mod, hmod4, one_mul, Nat.mod_mod]
