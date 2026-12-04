import OMAReductions.R_oeis_a065382_R1

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => (n % d != 0) && noDivFrom n k (d + 1)

private lemma noDivFrom_spec (n k d : ℕ) (h : noDivFrom n k d = true) :
    ∀ m : ℕ, d ≤ m → m < d + k → ¬ m ∣ n := by
  induction k generalizing d with
  | zero => intro m h1 h2; omega
  | succ k ih =>
    simp only [noDivFrom, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    intro m h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · intro hdvd
      exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact ih (d + 1) h.2 m (by omega) (by omega)

private lemma prime_of_check (p : ℕ) (h2 : 2 ≤ p)
    (hdiv : noDivFrom p (Nat.sqrt p - 1) 2 = true) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm hmlt hdvd => ?_⟩
  rcases le_or_gt m (Nat.sqrt p) with hle | hgt
  · exact noDivFrom_spec p (Nat.sqrt p - 1) 2 hdiv m hm (by
      have hsq : 1 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
      omega) hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq; omega
      · simp at hq; omega
      · omega
    have hqle : q ≤ Nat.sqrt p := by
      by_contra hqgt
      push Not at hqgt
      have hmul : (Nat.sqrt p + 1) * (Nat.sqrt p + 1) ≤ m * q := Nat.mul_le_mul hgt hqgt
      have hsq : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
      omega
    have hqdvd : q ∣ p := ⟨m, by rw [mul_comm]; exact hq⟩
    exact noDivFrom_spec p (Nat.sqrt p - 1) 2 hdiv q hq2 (by
      have hsq : 1 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
      omega) hqdvd

private def witnesses : Array ℕ := #[2, 5, 7, 11, 17, 23, 29, 37, 47, 59, 67, 79, 97, 107, 127, 137, 157, 173, 191, 211, 233, 257, 277, 307, 331, 353, 379, 409, 439, 467, 499, 541, 563, 599, 631, 673, 709, 743, 787, 821, 863, 907, 947, 991, 1039, 1087, 1129, 1181, 1229, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1831, 1901, 1973, 2017, 2081, 2153, 2213, 2281, 2347, 2417, 2503, 2557, 2633, 2707, 2777, 2851, 2927, 3011, 3083, 3163, 3251, 3323, 3407, 3491, 3571, 3659, 3761, 3833, 3917, 4007, 4099, 4201, 4283, 4373, 4481, 4561, 4657, 4759, 4861, 4951, 5051, 5153, 5261, 5381, 5471, 5569, 5683, 5779, 5897, 6007, 6113, 6217, 6329, 6449, 6563, 6673, 6791, 6907, 7027, 7151, 7283, 7393, 7507, 7639, 7753, 7877, 8009, 8147, 8263, 8387, 8521, 8647, 8779, 8923, 9049, 9181, 9319, 9461, 9601, 9733, 9871, 10037, 10159, 10301, 10453, 10589, 10733, 10883, 11027, 11177, 11329, 11483, 11633, 11783, 11939, 12097, 12251, 12409, 12569, 12721, 12889, 13043, 13217, 13367, 13537, 13697, 13873, 14029, 14197, 14369, 14537, 14713, 14879, 15053, 15227, 15401, 15581, 15761, 15937, 16111, 16301, 16477, 16657, 16843, 17021, 17207, 17393, 17579, 17783, 17957, 18149, 18341, 18539, 18731, 18917, 19121, 19309, 19507, 19709, 19913, 20101, 20323, 20507, 20707, 20921, 21121, 21323, 21529, 21737, 21961, 22157, 22367, 22613, 22807, 23011, 23227, 23447, 23663, 23873, 24091, 24317, 24533, 24763, 24977, 25219, 25439, 25657, 25889, 26107, 26339, 26573, 26801, 27031, 27271, 27509, 27733, 27967, 28211, 28447, 28687, 28921, 29167, 29411, 29663, 29917, 30137, 30389, 30631, 30881, 31139, 31379]

private def checkOne (i : ℕ) : Bool :=
  let n := i + 1
  let p := witnesses.getD i 0
  decide (2 ≤ p) && noDivFrom p (Nat.sqrt p - 1) 2 &&
    decide (n * (n + 1) / 2 < p) && decide (p ≤ (n + 1) * (n + 2) / 2)

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne k && checkAll k

private lemma checkAll_spec (k : ℕ) (h : checkAll k = true) :
    ∀ i < k, checkOne i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro i hi
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 i hlt

private lemma all_ok : checkAll 250 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a065382_R1.H1 := by
  intro n hn1 hn250
  have h := checkAll_spec 250 all_ok (n - 1) (by omega)
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : n - 1 + 1 = n := by omega
  rw [hn] at h
  exact ⟨witnesses.getD (n - 1) 0, prime_of_check _ h.1.1.1 h.1.1.2, h.1.2, h.2⟩
