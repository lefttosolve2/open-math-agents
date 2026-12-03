import OMAReductions.R_oeis_a095017_R1
-- Step oeis-a095017.R1.H1: hypothesis H1 of reduction oeis-a095017.R1
-- Credit: @ehsanmok
-- For 1 <= n <= 24, the first twin prime pair above 2 ^ n lies at most 2 ^ (n + 1); certified by
-- trial division and decide +kernel.

namespace OMA.Aoeis_a095017Tab


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 4100 (enough for every number below 4100 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 4100 2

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
  have hnd := noDiv_sound p 4100 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- First twin prime above `2 ^ (i + 1)` (index `i`). -/
def W : List ℕ := [
  3, 5, 11, 17, 41, 71, 137, 269, 521, 1031, 2081, 4127, 8219, 16451, 32801,
  65537, 131111, 262151, 524351, 1048889, 2097257, 4194581, 8388617, 16777289]

def good (n p : ℕ) : Bool :=
  Nat.blt (2 ^ n) p && Nat.ble p (2 ^ (n + 1)) && isPrimeB p && isPrimeB (p + 2)

theorem check : (List.range 24).all (fun i => good (i + 1) (W.getD i 0)) = true := by
  decide +kernel

end OMA.Aoeis_a095017Tab

open OMA.Aoeis_a095017Tab

theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 := by
  intro n h24 h1
  have h := List.all_eq_true.mp check (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega] at h
  simp only [good, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
  exact ⟨_, ha, hb, isPrimeB_sound _ hc, isPrimeB_sound _ hd⟩
