import OMAReductions.R_oeis_a285796_R1

-- Step oeis-a285796.R1.H1: hypothesis H1 of reduction oeis-a285796.R1
-- Credit: @58trgrgy2s-oss
-- Kernel-checked search for each 82 < n <= 1000: n = a + b with a, b each 1 or p*q (distinct primes p < q, trial division), and mu(p*q) = mu(p) mu(q) = 1.

namespace OMA.P_oeis_a285796_R1_H1
/-- Trial division: no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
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

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- `allB f c n` checks `f (n + i)` for all `i < c`. -/
def allB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => f n && allB f c (n + 1)

theorem allB_spec (f : ℕ → Bool) : ∀ (c n : ℕ), allB f c n = true → ∀ i < c, f (n + i) = true := by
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

theorem allB_range (f : ℕ → Bool) (a b : ℕ) (h : allB f (b + 1 - a) a = true) :
    ∀ m, a ≤ m → m ≤ b → f m = true := by
  intro m h1 h2
  have := allB_spec f _ a h (m - a) (by omega)
  rwa [show a + (m - a) = m by omega] at this

/-- `anyB f c n`: some `f (n + i)` with `i < c` holds. -/
def anyB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | c + 1, n => f n || anyB f c (n + 1)

theorem anyB_spec (f : ℕ → Bool) : ∀ (c n : ℕ), anyB f c n = true → ∃ i, n ≤ i ∧ i < n + c ∧ f i = true := by
  intro c
  induction c with
  | zero => intro n h; simp [anyB] at h
  | succ c ih =>
    intro n h
    simp only [anyB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, le_refl _, by omega, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih (n + 1) h
      exact ⟨i, by omega, by omega, h3⟩

theorem mu_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ArithmeticFunction.moebius (p * q) = 1 := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    ((Nat.coprime_primes hp hq).mpr hpq), ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_prime hq]
  norm_num

def sp (a p : ℕ) : Bool := a % p == 0 && ptest p && ptest (a / p) && p < a / p

def semi (a : ℕ) : Bool := a == 1 || anyB (sp a) 32 2

theorem semi_sound (a : ℕ) (h : semi a = true) : ArithmeticFunction.moebius a = 1 := by
  simp only [semi, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · simp
  · obtain ⟨p, -, -, hp⟩ := anyB_spec _ _ _ h
    simp only [sp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    have hpa : a = p * (a / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
    rw [hpa]
    exact mu_pq (ptest_sound _ h2) (ptest_sound _ h3) (by omega)

def chk (n : ℕ) : Bool := anyB (fun a => semi a && semi (n - a)) (n - 1) 1

theorem chk_all : allB chk (1000 + 1 - 83) 83 = true := by decide +kernel

end OMA.P_oeis_a285796_R1_H1

open OMA.P_oeis_a285796_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a285796_R1.H1 := by
  intro n h1 h2
  have hc := allB_range chk 83 1000 chk_all n (by omega) h2
  obtain ⟨a, ha1, ha2, h⟩ := anyB_spec _ _ _ hc
  simp only [Bool.and_eq_true] at h
  exact ⟨a, n - a, by omega, by omega, by omega, semi_sound _ h.1, semi_sound _ h.2⟩
