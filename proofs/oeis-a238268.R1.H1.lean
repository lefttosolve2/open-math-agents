import OMAReductions.R_oeis_a238268_R1

-- Step oeis-a238268.R1.H1: hypothesis H1 of reduction oeis-a238268.R1
-- Credit: @58trgrgy2s-oss
-- Bool search (decide +kernel) with proved-correct trial-division primality: each 4 <= n <= 300 is a + b with a, b prime or twice a prime.

namespace OMA.P_oeis_a238268_R1_H1

/-- Trial division primality test: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

/-- Bool primality test. -/
def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- `allB g c n` checks `g (n + i)` for all `i < c`. -/
def allB (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => g n && allB g c (n + 1)

theorem allB_spec (g : ℕ → Bool) : ∀ (c n : ℕ), allB g c n = true → ∀ i < c, g (n + i) = true := by
  intro c
  induction c with
  | zero => intro n _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [allB, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 1) h.2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

/-- `exB g c d`: some `i < c` has `g (d + i)`. -/
def exB (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | c + 1, d => g d || exB g c (d + 1)

theorem exB_spec (g : ℕ → Bool) : ∀ (c d : ℕ), exB g c d = true → ∃ i, g (d + i) = true := by
  intro c
  induction c with
  | zero => intro d h; simp [exB] at h
  | succ c ih =>
    intro d h
    simp only [exB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨i, hi⟩ := ih (d + 1) h
      exact ⟨i + 1, by rwa [show d + 1 + i = d + (i + 1) by omega] at hi⟩

/-- Bool test for "prime or twice a prime". -/
def ppB (m : ℕ) : Bool := ptest m || (m % 2 == 0 && ptest (m / 2))

theorem ppB_sound (m : ℕ) (h : ppB m = true) : OMA.S_oeis_a238268.PP m := by
  simp only [ppB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (ptest_sound m h)
  · exact Or.inr ⟨m / 2, ptest_sound _ h2, by omega⟩

theorem not_pp_zero : ¬ OMA.S_oeis_a238268.PP 0 := by
  rintro (h | ⟨p, hp, h⟩)
  · exact Nat.not_prime_zero h
  · have : p = 0 := by omega
    subst this; exact Nat.not_prime_zero hp

theorem check : allB (fun n => exB (fun a => ppB a && ppB (n - a)) n 0) 297 4 = true := by
  decide +kernel

end OMA.P_oeis_a238268_R1_H1

open OMA.P_oeis_a238268_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a238268_R1.H1 := by
  intro n h1 h2
  have h := allB_spec _ 297 4 check (n - 4) (by omega)
  rw [show 4 + (n - 4) = n by omega] at h
  obtain ⟨a, ha⟩ := exB_spec _ n 0 h
  simp only [Nat.zero_add, Bool.and_eq_true] at ha
  have hb := ppB_sound _ ha.2
  have hne : n - a ≠ 0 := fun h0 => not_pp_zero (h0 ▸ hb)
  exact ⟨a, n - a, ppB_sound _ ha.1, hb, by omega⟩
