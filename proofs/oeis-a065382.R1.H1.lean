import OMAReductions.R_oeis_a065382_R1
-- Step oeis-a065382.R1.H1: hypothesis H1 of reduction oeis-a065382.R1
-- Credit: @ehsanmok
-- Finite check for 1 ≤ n ≤ 250: an explicit prime witness per n, each verified by the kernel
-- (decide +kernel) with a proven-correct trial-division primality test. Largest number tested: 31379.

namespace OMA.Aoeis_a065382Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 180 (enough for every number below 178 ^ 2;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 180 2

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
  have hnd := noDiv_sound p 180 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- Witness `p` works for `n`. -/
def good (n p : ℕ) : Bool :=
  Nat.blt (n * (n + 1) / 2) p && Nat.ble p ((n + 1) * (n + 2) / 2) && isPrimeB p

/-- `checkList n l`: entry `i` of `l` is a witness for `n + i`. -/
def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List ℕ) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

/-- Smallest prime above `n (n + 1) / 2`, for `n = 1, ..., 250`. -/
def wit : List ℕ := [2, 5, 7, 11, 17, 23, 29, 37, 47, 59, 67, 79, 97, 107, 127, 137, 157, 173, 191, 211, 233, 257, 277, 307, 331, 353, 379, 409, 439, 467, 499, 541, 563, 599, 631, 673, 709, 743, 787, 821, 863, 907, 947, 991, 1039, 1087, 1129, 1181, 1229, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1831, 1901, 1973, 2017, 2081, 2153, 2213, 2281, 2347, 2417, 2503, 2557, 2633, 2707, 2777, 2851, 2927, 3011, 3083, 3163, 3251, 3323, 3407, 3491, 3571, 3659, 3761, 3833, 3917, 4007, 4099, 4201, 4283, 4373, 4481, 4561, 4657, 4759, 4861, 4951, 5051, 5153, 5261, 5381, 5471, 5569, 5683, 5779, 5897, 6007, 6113, 6217, 6329, 6449, 6563, 6673, 6791, 6907, 7027, 7151, 7283, 7393, 7507, 7639, 7753, 7877, 8009, 8147, 8263, 8387, 8521, 8647, 8779, 8923, 9049, 9181, 9319, 9461, 9601, 9733, 9871, 10037, 10159, 10301, 10453, 10589, 10733, 10883, 11027, 11177, 11329, 11483, 11633, 11783, 11939, 12097, 12251, 12409, 12569, 12721, 12889, 13043, 13217, 13367, 13537, 13697, 13873, 14029, 14197, 14369, 14537, 14713, 14879, 15053, 15227, 15401, 15581, 15761, 15937, 16111, 16301, 16477, 16657, 16843, 17021, 17207, 17393, 17579, 17783, 17957, 18149, 18341, 18539, 18731, 18917, 19121, 19309, 19507, 19709, 19913, 20101, 20323, 20507, 20707, 20921, 21121, 21323, 21529, 21737, 21961, 22157, 22367, 22613, 22807, 23011, 23227, 23447, 23663, 23873, 24091, 24317, 24533, 24763, 24977, 25219, 25439, 25657, 25889, 26107, 26339, 26573, 26801, 27031, 27271, 27509, 27733, 27967, 28211, 28447, 28687, 28921, 29167, 29411, 29663, 29917, 30137, 30389, 30631, 30881, 31139, 31379]

theorem wit_length : wit.length = 250 := by decide +kernel

theorem wit_ok : checkList 1 wit = true := by decide +kernel

theorem finite_range (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 250) :
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
  obtain ⟨p, hp⟩ := checkList_sound wit 1 wit_ok (n - 1) (by rw [wit_length]; omega)
  rw [show 1 + (n - 1) = n by omega] at hp
  simp only [good, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hp
  exact ⟨p, isPrimeB_sound p hp.2, hp.1.1, hp.1.2⟩

end OMA.Aoeis_a065382Tab

theorem OMA.solution : OMA.R_oeis_a065382_R1.H1 :=
  fun n h1 h2 => OMA.Aoeis_a065382Tab.finite_range n h1 h2
