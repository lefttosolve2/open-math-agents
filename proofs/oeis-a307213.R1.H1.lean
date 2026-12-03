import OMAReductions.R_oeis_a307213_R1

open OMA.S_oeis_a307213

private lemma two_mul_start (j : ℕ) : 2 * start j = j * j + 5 * j + 2 := by
  unfold start
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih]

private def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 =>
    if p < d * d then true
    else if p % d = 0 then false
    else noDiv p (d + 1) f

private lemma noDiv_spec (p d f : ℕ) (h : noDiv p d f = true) :
    ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  induction f generalizing d with
  | zero => simp [noDiv] at h
  | succ f ih =>
    unfold noDiv at h
    split_ifs at h with hlt hdvd
    · intro k hk1 hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · intro k hk1 hk2 hdiv
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · exact hdvd (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h k (by omega) hk2 hdiv

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && noDiv p 2 220

private lemma isPrimeFast_spec (p : ℕ) (h : isPrimeFast p = true) : p.Prime := by
  unfold isPrimeFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmlt hdiv => ?_⟩
  by_cases hsq : m * m ≤ p
  · exact noDiv_spec p 2 220 h.2 m hm2 hsq hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by nlinarith
    have hqsq : q * q ≤ p := by nlinarith
    exact noDiv_spec p 2 220 h.2 q hq2 hqsq ⟨m, by rw [mul_comm]; exact hq⟩

private def witnesses : Array ℕ :=
  #[2, 5, 11, 13, 19, 29, 37, 43, 53, 67, 79, 89, 103, 127, 137,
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
    45751]

private def allOk : Bool :=
  (List.range 301).all fun j =>
    let p := witnesses.getD j 0
    isPrimeFast p && decide (j * j + 5 * j + 2 ≤ 2 * p) && decide (2 * p < j * j + 7 * j + 8)

private lemma allOk_true : allOk = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a307213_R1.H1 := by
  intro j hj
  have hmem : j ∈ List.range 301 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp allOk_true j hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := two_mul_start j
  exact ⟨witnesses.getD j 0, isPrimeFast_spec _ h.1.1, by omega, by omega⟩
