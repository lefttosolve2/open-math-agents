import OMAReductions.R_oeis_a091592_R1
-- Step oeis-a091592.R1.H1: hypothesis H1 of reduction oeis-a091592.R1
-- Credit: @ehsanmok
-- For 122 < n <= 400, the first twin prime pair above n ^ 2 lies below n ^ 2 + 2 n; certified by
-- trial division and decide +kernel.

namespace OMA.Aoeis_a091592Tab


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 401 (enough for every number below 401 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 401 2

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
  have hnd := noDiv_sound p 401 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- First twin prime above `(i + 123) ^ 2` (index `i`). -/
def W : List ℕ := [
  15137, 15581, 15641, 15887, 16139, 16451, 16649, 16901, 17189, 17489, 17747, 17957, 18251, 18521, 18911,
  19079, 19379, 19697, 19889, 20231, 20477, 20747, 21059, 21317, 21611, 22037, 22271, 22541, 22859, 23201,
  23537, 23741, 24107, 24371, 24917, 24977, 25301, 25601, 25931, 26249, 26681, 26951, 27239, 27581, 27917,
  28277, 28571, 29021, 29387, 29669, 30011, 30389, 30839, 31079, 31391, 31721, 32057, 32411, 32801, 33149,
  33587, 34031, 34259, 34649, 35051, 35447, 35729, 36107, 36527, 36899, 37307, 37691, 38237, 38447, 38921,
  39227, 39827, 40037, 40427, 40847, 41231, 41759, 42071, 42461, 42899, 43319, 43781, 44129, 44531, 45119,
  45587, 45821, 46271, 46679, 47147, 47657, 48119, 48407, 48857, 49331, 49739, 50261, 50891, 51131, 51719,
  52067, 52541, 52901, 53549, 53897, 54401, 54917, 55331, 55817, 56207, 56711, 57191, 57791, 58109, 58601,
  59051, 59627, 60089, 60647, 61151, 61559, 62129, 62927, 63029, 63587, 64151, 64577, 65027, 65537, 66107,
  66569, 67139, 67757, 68207, 68711, 69191, 69737, 70379, 70841, 71327, 71879, 72467, 73037, 73607, 74099,
  74609, 75167, 75707, 76259, 76829, 77417, 78137, 78437, 78977, 79559, 80147, 80669, 81281, 81899, 82469,
  83219, 83561, 84179, 84809, 85331, 85931, 86531, 87119, 87629, 88259, 88811, 89519, 90017, 90617, 91367,
  91811, 92459, 93131, 93701, 94307, 94949, 95789, 96179, 96737, 97367, 98009, 98639, 99257, 99989, 100517,
  101159, 101837, 102407, 103067, 103811, 104381, 105227, 105767, 106277, 106961, 107717, 108287, 108947, 109619, 110321,
  110921, 111731, 112247, 112919, 113621, 114599, 115019, 115601, 116531, 117041, 117671, 118409, 119087, 119771, 120689,
  121169, 121949, 122501, 123377, 124121, 124769, 125507, 126227, 126857, 127607, 128201, 128939, 129629, 130367, 131111,
  131777, 132527, 133277, 133979, 134837, 135431, 136397, 136949, 137867, 138401, 139199, 139967, 140627, 141497, 142157,
  142979, 143651, 144407, 145511, 145931, 146891, 147671, 148301, 149057, 149837, 150587, 151337, 152417, 152897, 153887,
  154571, 155381, 156059, 156899, 157637, 158747, 159347, 160031]

def good (n P : ℕ) : Bool :=
  Nat.blt (n ^ 2) P && Nat.blt (P + 2) (n ^ 2 + 2 * n) && isPrimeB P && isPrimeB (P + 2)

theorem check : (List.range 278).all (fun i => good (i + 123) (W.getD i 0)) = true := by
  decide +kernel

end OMA.Aoeis_a091592Tab

open OMA.Aoeis_a091592Tab

theorem OMA.solution : OMA.R_oeis_a091592_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp check (n - 123) (List.mem_range.mpr (by omega))
  rw [show n - 123 + 123 = n by omega] at h
  simp only [good, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
  exact ⟨_, ha, hb, isPrimeB_sound _ hc, isPrimeB_sound _ hd⟩
