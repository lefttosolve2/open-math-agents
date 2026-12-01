import OMAReductions.R_oeis_a155904_R1
-- Step oeis-a155904.R1.H1: hypothesis H1 of reduction oeis-a155904.R1
-- Credit: @ehsanmok

namespace OMA.Aoeis_a155904Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 40 (enough for every number below 40 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 40 2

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
  have hnd := noDiv_sound p 40 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

def ok (m : ℕ) : Bool :=
  (List.range 10).any fun x => (List.range 8).any fun y =>
    Nat.ble 1 x && Nat.ble 1 y && Nat.blt (2 ^ x + 5 * 2 ^ y) m &&
      isPrimeB (m - 2 ^ x - 5 * 2 ^ y) && decide (m - 2 ^ x - 5 * 2 ^ y ≠ 2)

theorem check : (List.range 501).all (fun m => Nat.blt m 15 || Nat.beq (m % 2) 0 || ok m) = true := by
  decide +kernel

end OMA.Aoeis_a155904Tab

open OMA.Aoeis_a155904Tab

theorem OMA.solution : OMA.R_oeis_a155904_R1.H1 := by
  intro m hm h15 hodd
  have hodd' : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hc := check
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  rcases hc m (by omega) with (h | h) | h
  · omega
  · omega
  · simp only [ok, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
      decide_eq_true_eq] at h
    obtain ⟨x, -, y, -, ⟨⟨⟨hx, hy⟩, hlt⟩, hp⟩, hne⟩ := h
    exact ⟨m - 2 ^ x - 5 * 2 ^ y, x, y, isPrimeB_sound _ hp, hne, hx, hy, by omega⟩
