import OMAReductions.R_oeis_a038664_R1

private def isPrime800 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 800).all (fun d => d * d > p || p % d != 0)

private theorem isPrime800_sound {p : ℕ} (hp : p ≤ 640000) (h : isPrime800 p = true) :
    p.Prime := by
  simp only [isPrime800, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
  have hm_lt : p.minFac < 802 := by nlinarith
  have hm_mem : p.minFac ∈ List.range' 2 800 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod

private def checkInterval (p : ℕ) (divs : List ℕ) : Bool :=
  let rec go (q : ℕ) : List ℕ → Bool
    | [] => true
    | d :: ds => 1 < d && d < q && q % d == 0 && go (q + 1) ds
  go (p + 1) divs

private theorem checkInterval_go_sound (q : ℕ) (divs : List ℕ)
    (h : checkInterval.go q divs = true) :
    ∀ k : ℕ, k < divs.length → ¬Nat.Prime (q + k) := by
  induction divs generalizing q with
  | nil => intro k hk; simp at hk
  | cons d ds ih =>
    intro k hk
    simp only [checkInterval.go, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hd1, hdq⟩, hdvd⟩, htail⟩
    cases k with
    | zero =>
      have hdvd' : d ∣ q := Nat.dvd_of_mod_eq_zero hdvd
      exact Nat.not_prime_of_dvd_of_lt hdvd' hd1 hdq
    | succ k' =>
      simp only [List.length_cons] at hk
      have hrec := ih (q + 1) htail k' (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec

private theorem checkInterval_sound {p n : ℕ} (divs : List ℕ)
    (hlen : divs.length = 2 * n - 1)
    (h : checkInterval p divs = true) :
    ∀ q : ℕ, p < q → q < p + 2 * n → ¬Nat.Prime q := by
  intro q hpq hqlt
  have hq : q = (p + 1) + (q - (p + 1)) := by omega
  rw [hq]
  apply checkInterval_go_sound (p + 1) divs h (q - (p + 1))
  omega

private def certRow (row : ℕ × List ℕ) (n : ℕ) : Bool :=
  let p := row.1
  let divs := row.2
  p ≤ 630000 && divs.length == 2 * n - 1 && isPrime800 p && isPrime800 (p + 2 * n) && checkInterval p divs

private theorem certRow_sound {row : ℕ × List ℕ} {n : ℕ} (hn : 1 ≤ n) (hn40 : n ≤ 40)
    (h : certRow row n = true) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * n) ∧ ∀ q : ℕ, p < q → q < p + 2 * n → ¬Nat.Prime q := by
  simp only [certRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hp_le, hlen⟩, hp⟩, hpn⟩, hint⟩
  refine ⟨row.1, isPrime800_sound (by omega) hp, isPrime800_sound (by omega) hpn, ?_⟩
  exact checkInterval_sound row.2 hlen hint

private def witnessTable : List (ℕ × List ℕ) := [
  (3, [2]),
  (7, [2, 3, 2]),
  (23, [2, 5, 2, 3, 2]),
  (89, [2, 7, 2, 3, 2, 5, 2]),
  (139, [2, 3, 2, 11, 2, 5, 2, 3, 2]),
  (199, [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2]),
  (113, [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2]),
  (1831, [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2]),
  (523, [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2]),
  (887, [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2]),
  (1129, [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2]),
  (1669, [2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2]),
  (2477, [2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2]),
  (2971, [2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2]),
  (4297, [2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2]),
  (5591, [2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2]),
  (1327, [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2]),
  (9551, [2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2]),
  (30593, [2, 5, 2, 3, 2, 37, 2, 71, 2, 3, 2, 5, 2, 127, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 67, 2, 3, 2, 113, 2, 5, 2, 3, 2, 109, 2]),
  (19333, [2, 3, 2, 61, 2, 83, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 37, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 17, 2, 3, 2, 107, 2, 7, 2, 3, 2]),
  (16141, [2, 3, 2, 5, 2, 67, 2, 3, 2, 31, 2, 29, 2, 3, 2, 107, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2]),
  (15683, [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41, 2, 3, 2, 113, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2]),
  (81463, [2, 3, 2, 41, 2, 257, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 227, 2, 3, 2, 13, 2, 11, 2, 3, 2, 149, 2, 5, 2, 3, 2]),
  (28229, [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 31, 2, 61, 2, 3, 2, 47, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 23, 2, 3, 2, 17, 2, 7, 2, 3, 2]),
  (31907, [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 137, 2, 3, 2, 5, 2, 7, 2, 3, 2, 37, 2, 11, 2, 3, 2, 109, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 43, 2, 89, 2, 3, 2, 5, 2]),
  (19609, [2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 67, 2, 29, 2, 3, 2, 73, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 11, 2, 3, 2]),
  (35617, [2, 3, 2, 179, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 157, 2, 29, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 101, 2, 3, 2, 181, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 53, 2]),
  (82073, [2, 5, 2, 3, 2, 211, 2, 79, 2, 3, 2, 5, 2, 23, 2, 3, 2, 103, 2, 11, 2, 3, 2, 53, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 157, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 41, 2, 3, 2, 17, 2]),
  (44293, [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 127, 2, 3, 2, 19, 2, 97, 2, 3, 2, 43, 2, 5, 2, 3, 2, 101, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2]),
  (43331, [2, 17, 2, 3, 2, 7, 2, 19, 2, 3, 2, 89, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2, 191, 2, 3, 2, 131, 2, 103, 2, 3, 2, 17, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 43, 2, 3, 2]),
  (34061, [2, 23, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 53, 2, 173, 2, 3, 2, 5, 2, 89, 2, 3, 2, 73, 2, 103, 2, 3, 2, 7, 2, 13, 2, 3, 2, 67, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 109, 2, 3, 2, 149, 2]),
  (89689, [2, 3, 2, 257, 2, 5, 2, 3, 2, 19, 2, 271, 2, 3, 2, 5, 2, 109, 2, 3, 2, 283, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 53, 2, 61, 2, 3, 2, 5, 2, 19, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2]),
  (162143, [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 167, 2, 3, 2, 31, 2, 17, 2, 3, 2, 257, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 127, 2, 157, 2, 3, 2, 5, 2, 79, 2, 3, 2, 59, 2, 241, 2, 3, 2, 7, 2, 61, 2, 3, 2, 19, 2, 5, 2, 3, 2]),
  (134513, [2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 19, 2, 3, 2, 83, 2, 5, 2, 3, 2, 157, 2, 197, 2, 3, 2, 5, 2, 239, 2, 3, 2, 7, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2, 23, 2, 5, 2, 3, 2, 59, 2]),
  (173359, [2, 3, 2, 53, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 281, 2, 3, 2, 13, 2, 7, 2, 3, 2, 83, 2, 41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 317, 2, 59, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 19, 2, 3, 2, 17, 2, 37, 2, 3, 2, 61, 2, 5, 2, 3, 2]),
  (31397, [2, 17, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 89, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 53, 2, 3, 2, 17, 2, 5, 2, 3, 2, 149, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 71, 2, 3, 2, 83, 2, 163, 2, 3, 2, 73, 2, 5, 2, 3, 2]),
  (404597, [2, 13, 2, 3, 2, 271, 2, 5, 2, 3, 2, 401, 2, 311, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 47, 2, 3, 2, 239, 2, 41, 2, 3, 2, 293, 2, 5, 2, 3, 2, 23, 2, 167, 2, 3, 2, 5, 2, 173, 2, 3, 2, 13, 2, 113, 2, 3, 2, 11, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2]),
  (212701, [2, 3, 2, 5, 2, 11, 2, 3, 2, 347, 2, 37, 2, 3, 2, 281, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 199, 2, 3, 2, 5, 2, 7, 2, 3, 2, 229, 2, 19, 2, 3, 2, 79, 2, 41, 2, 3, 2, 31, 2, 5, 2, 3, 2, 151, 2, 137, 2, 3, 2, 5, 2, 263, 2, 3, 2, 13, 2, 11, 2, 3, 2]),
  (188029, [2, 3, 2, 59, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 173, 2, 383, 2, 3, 2, 89, 2, 181, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 19, 2, 7, 2, 3, 2, 127, 2, 11, 2, 3, 2, 239, 2, 5, 2, 3, 2, 79, 2, 137, 2, 3, 2, 5, 2]),
  (542603, [2, 5, 2, 3, 2, 73, 2, 281, 2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 17, 2, 3, 2, 163, 2, 431, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 71, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 421, 2, 127, 2, 3, 2, 5, 2, 29, 2, 3, 2, 661, 2])
]

private theorem table_ok :
    ((List.range' 1 40).zip witnessTable).all (fun x => certRow x.2 x.1) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n hn1 hn40
  have hall := List.all_eq_true.mp table_ok
  have hlen_w : witnessTable.length = 40 := by decide
  have hidx : n - 1 < ((List.range' 1 40).zip witnessTable).length := by
    rw [List.length_zip, List.length_range', hlen_w]
    omega
  have hmem := List.getElem_mem hidx
  have hrow := hall _ hmem
  have hzip : ((List.range' 1 40).zip witnessTable)[n - 1] =
      ((List.range' 1 40)[n - 1]'(by rw [List.length_range']; omega), witnessTable[n - 1]'(by omega)) := by
    simp [List.getElem_zip]
  rw [hzip, List.getElem_range'] at hrow
  dsimp only at hrow
  have hns : 1 + 1 * (n - 1) = n := by omega
  rw [hns] at hrow
  exact certRow_sound hn1 hn40 hrow
