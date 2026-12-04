import OMAReductions.R_oeis_a090530_R1
-- Step oeis-a090530.R1.H1: hypothesis H1 of reduction oeis-a090530.R1
-- Credit: @ehsanmok
-- For every 1 <= n <= 300 an explicit multiple k of n has k - 1 and k + 1 prime (certified by trial
-- division and decide +kernel); primes p <= 300 are a special case.

namespace OMA.Aoeis_a090530Tab


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 250 (enough for every number below 250 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 250 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 250 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

def W : List ℕ := [
  0, 4, 4, 6, 4, 30, 6, 42, 72, 18, 30, 198, 12, 312, 42, 30, 192, 102, 18, 228,
  60, 42, 198, 138, 72, 150, 312, 108, 420, 348, 30, 1302, 192, 198, 102, 420, 72, 1998, 228, 312,
  240, 1230, 42, 1032, 660, 180, 138, 282, 192, 882, 150, 102, 312, 6360, 108, 660, 2688, 228, 348, 1062,
  60, 15738, 1302, 882, 192, 1950, 198, 1608, 1020, 138, 420, 1278, 72, 6132, 1998, 150, 228, 462, 312, 10428,
  240, 810, 1230, 4482, 420, 1020, 1032, 348, 1320, 4272, 180, 1092, 828, 1302, 282, 570, 192, 11058, 882, 198,
  600, 4242, 102, 618, 312, 420, 6360, 642, 108, 5232, 660, 1998, 2688, 2712, 228, 5520, 348, 1872, 1062, 1428,
  240, 1452, 15738, 1230, 1488, 3000, 882, 18288, 1152, 1032, 1950, 3930, 660, 4788, 1608, 270, 3672, 822, 138, 1668,
  420, 282, 1278, 858, 432, 6090, 6132, 882, 6660, 1788, 150, 11778, 13680, 2142, 462, 2790, 312, 3768, 10428, 6360,
  3360, 1932, 810, 5868, 10332, 660, 4482, 5010, 2688, 2028, 1020, 4788, 1032, 9342, 348, 1050, 2112, 1062, 4272, 23628,
  180, 3258, 1092, 15738, 4968, 3330, 1302, 16830, 5640, 2268, 570, 17190, 192, 6948, 11058, 1950, 3528, 13002, 198, 3582,
  600, 1608, 4242, 6090, 1020, 1230, 618, 828, 1872, 6270, 420, 8862, 6360, 1278, 642, 1290, 432, 1302, 5232, 6132,
  660, 9282, 1998, 6690, 2688, 4050, 2712, 27240, 228, 6870, 5520, 462, 2088, 8388, 1872, 4230, 3540, 10428, 1428, 10038,
  240, 4338, 1452, 9720, 28548, 5880, 1230, 1482, 1488, 4482, 3000, 4518, 2268, 7590, 18288, 1020, 14592, 13878, 1032, 31080,
  2340, 522, 3930, 22092, 1320, 6360, 4788, 4272, 1608, 16140, 270, 3252, 12240, 1092, 822, 3300, 828, 58170, 1668, 2790,
  3360, 3372, 282, 1698, 4260, 570, 858, 1722, 1152, 3468, 6090, 11058, 6132, 17580, 882, 3540, 9768, 2970, 1788, 8970,
  600]

def good (n k : ℕ) : Bool := Nat.blt 0 k && Nat.beq (k % n) 0 && isPrimeB (k - 1) && isPrimeB (k + 1)

theorem check : (List.range 300).all (fun i => good (i + 1) (W.getD (i + 1) 0)) = true := by
  decide +kernel

end OMA.Aoeis_a090530Tab

open OMA.Aoeis_a090530Tab

theorem OMA.solution : OMA.R_oeis_a090530_R1.H1 := by
  intro p h300 hp
  have h := List.all_eq_true.mp check (p - 1) (List.mem_range.mpr (by have := hp.two_le; omega))
  rw [show p - 1 + 1 = p by have := hp.two_le; omega] at h
  simp only [good, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h0, hd⟩, h1⟩, h2⟩ := h
  exact ⟨_, h0, Nat.dvd_of_mod_eq_zero hd, isPrimeB_sound _ h1, isPrimeB_sound _ h2⟩
