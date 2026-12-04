import OMAReductions.R_oeis_a307213_R1

open OMA.S_oeis_a307213

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

private lemma smallPrimes_cover : ∀ q < 215, q.Prime → q ∈ smallPrimes := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 46225) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 215 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private lemma start_eq (j : ℕ) : start j = 1 + j * (j + 5) / 2 := by
  unfold start
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hmul : (j + 1) * (j + 1 + 5) = j * (j + 5) + 2 * (j + 3) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]
    omega

private def witnesses : List ℕ := [
  2, 5, 11, 13, 19, 29, 37, 43, 53, 67, 79, 89, 103, 127, 137,
  151, 173, 191, 211, 229, 251, 277, 307, 331, 349, 379, 409, 433, 463, 499,
  541, 563, 593, 631, 673, 701, 739, 787, 821, 859, 907, 947, 991, 1033, 1087,
  1129, 1181, 1223, 1277, 1327, 1381, 1429, 1483, 1543, 1597, 1657, 1709, 1777, 1831, 1889,
  1951, 2017, 2081, 2143, 2213, 2281, 2347, 2417, 2503, 2557, 2633, 2699, 2777, 2851, 2927,
  3001, 3079, 3163, 3251, 3319, 3407, 3491, 3571, 3659, 3739, 3833, 3917, 4003, 4093, 4201,
  4283, 4373, 4463, 4561, 4657, 4751, 4861, 4951, 5051, 5153, 5261, 5381, 5471, 5563, 5669,
  5779, 5897, 6007, 6113, 6217, 6329, 6449, 6553, 6673, 6791, 6907, 7019, 7151, 7283, 7393,
  7507, 7639, 7753, 7873, 8009, 8147, 8263, 8387, 8513, 8647, 8779, 8923, 9043, 9181, 9319,
  9461, 9601, 9733, 9871, 10009, 10151, 10301, 10453, 10589, 10729, 10883, 11027, 11173, 11329, 11483,
  11633, 11779, 11933, 12097, 12251, 12401, 12569, 12721, 12889, 13043, 13217, 13367, 13537, 13693, 13859,
  14029, 14197, 14369, 14533, 14713, 14879, 15053, 15227, 15401, 15581, 15761, 15937, 16111, 16301, 16477,
  16651, 16843, 17021, 17203, 17389, 17579, 17783, 17957, 18143, 18341, 18539, 18719, 18913, 19121, 19309,
  19501, 19699, 19913, 20101, 20323, 20507, 20707, 20921, 21121, 21319, 21529, 21737, 21943, 22153, 22367,
  22613, 22807, 23003, 23227, 23447, 23663, 23869, 24091, 24317, 24533, 24763, 24977, 25219, 25423, 25657,
  25889, 26107, 26339, 26573, 26801, 27031, 27259, 27509, 27733, 27967, 28201, 28439, 28687, 28921, 29167,
  29401, 29663, 29917, 30133, 30389, 30631, 30881, 31123, 31379, 31627, 31883, 32141, 32401, 32647, 32909,
  33151, 33409, 33679, 33931, 34211, 34457, 34721, 34981, 35251, 35509, 35797, 36061, 36313, 36583, 36857,
  37139, 37409, 37691, 37951, 38231, 38501, 38783, 39079, 39341, 39619, 39901, 40189, 40471, 40759, 41039,
  41333, 41617, 41903, 42193, 42487, 42787, 43093, 43391, 43661, 43961, 44257, 44549, 44851, 45161, 45481,
  45751
]

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | j, p :: rest =>
    let s := 1 + j * (j + 5) / 2
    decide (s ≤ p ∧ p < s + (j + 3) ∧ p < 46225) && isPrimeB p && checkFrom (j + 1) rest

private lemma checkFrom_sound : ∀ (k : ℕ) (L : List ℕ),
    checkFrom k L = true →
    ∀ j : ℕ, k ≤ j → j < k + L.length →
      ∃ p : ℕ, p.Prime ∧ start j ≤ p ∧ p < start j + (j + 3) := by
  intro k L
  induction L generalizing k with
  | nil => intro _ j h1 h2; simp at h2; omega
  | cons p tl ih =>
    intro h j h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hle, hlt, hbd⟩, hpr⟩, hrest⟩
    by_cases hjk : j = k
    · subst hjk
      refine ⟨p, isPrimeB_sound p hbd hpr, ?_, ?_⟩
      · rw [start_eq]; exact hle
      · rw [start_eq]; exact hlt
    · simp only [List.length_cons] at h2
      exact ih (k + 1) hrest j (by omega) (by omega)

private lemma witnesses_ok : checkFrom 0 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 301 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a307213_R1.H1 := by
  intro j hle
  have h := checkFrom_sound 0 witnesses witnesses_ok j (Nat.zero_le j)
  rw [witnesses_len] at h
  exact h (by omega)
