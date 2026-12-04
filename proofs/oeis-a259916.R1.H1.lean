import OMAReductions.R_oeis_a259916_R1

namespace OMA.R_oeis_a259916_R1.H1Proof

private def prodOfFact : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodOfFact rest

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => p ^ (e + 1) + sigmaPow p e

private def prodSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => sigmaPow p e * prodSigma rest

private def prodPhi : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => (p - 1) * p ^ (e - 1) * prodPhi rest

private def validFact (primes : List ℕ) (prev : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    decide (prev < p) && decide (0 < e) && primes.contains p && validFact primes p rest

private def certPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 127, 199, 337, 1151, 1249, 1451, 13121]

private def checkEntry (n : ℕ) (fk fkn : List (ℕ × ℕ)) (r1 r2 : ℕ) : Bool :=
  validFact certPrimes 0 fk &&
  validFact certPrimes 0 fkn &&
  (prodOfFact fkn == prodOfFact fk * n) &&
  (prodSigma fk == r1 * r1) &&
  (prodPhi fkn == r2 * r2)

private def checkTable : ℕ → List (List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (fk, fkn, r1, r2) :: rest => checkEntry n fk fkn r1 r2 && checkTable (n + 1) rest

private def certTable : List (List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ) := [
  ([], [], 1, 1),
  ([], [(2, 1)], 1, 1),
  ([(2, 1), (3, 1), (5, 1), (7, 1)], [(2, 1), (3, 2), (5, 1), (7, 1)], 24, 12),
  ([(3, 1)], [(2, 2), (3, 1)], 2, 2),
  ([], [(5, 1)], 1, 2),
  ([(2, 1), (5, 1), (17, 1)], [(2, 2), (3, 1), (5, 1), (17, 1)], 18, 16),
  ([(3, 4)], [(3, 4), (7, 1)], 11, 18),
  ([], [(2, 3)], 1, 2),
  ([(2, 1), (5, 1), (7, 1)], [(2, 1), (3, 2), (5, 1), (7, 1)], 12, 12),
  ([], [(2, 1), (5, 1)], 1, 2),
  ([(2, 4), (5, 2)], [(2, 4), (5, 2), (11, 1)], 31, 40),
  ([], [(2, 2), (3, 1)], 1, 2),
  ([(2, 1), (3, 1), (5, 1), (7, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)], 24, 24),
  ([(3, 4)], [(2, 1), (3, 4), (7, 1)], 11, 18),
  ([(3, 1), (7, 1), (17, 1)], [(3, 2), (5, 1), (7, 1), (17, 1)], 24, 48),
  ([(3, 1)], [(2, 4), (3, 1)], 2, 4),
  ([], [(17, 1)], 1, 4),
  ([(7, 1), (17, 1)], [(2, 1), (3, 2), (7, 1), (17, 1)], 12, 24),
  ([(3, 1)], [(3, 1), (19, 1)], 2, 6),
  ([(3, 1)], [(2, 2), (3, 1), (5, 1)], 2, 4),
  ([(3, 1)], [(3, 2), (7, 1)], 2, 6),
  ([(3, 1), (7, 1), (31, 1)], [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1)], 32, 60),
  ([(2, 1), (5, 1), (199, 1)], [(2, 1), (5, 1), (23, 1), (199, 1)], 60, 132),
  ([(2, 1), (5, 1), (17, 1)], [(2, 4), (3, 1), (5, 1), (17, 1)], 18, 32),
  ([(2, 1), (3, 1), (11, 1)], [(2, 1), (3, 1), (5, 2), (11, 1)], 12, 20),
  ([(2, 1), (5, 1), (7, 1)], [(2, 2), (5, 1), (7, 1), (13, 1)], 12, 24),
  ([(2, 1), (3, 1), (5, 1), (7, 1)], [(2, 1), (3, 4), (5, 1), (7, 1)], 24, 36),
  ([(2, 2), (13, 1), (17, 1)], [(2, 4), (7, 1), (13, 1), (17, 1)], 42, 96),
  ([(2, 1), (3, 1), (5, 1), (127, 1)], [(2, 1), (3, 1), (5, 1), (29, 1), (127, 1)], 96, 168),
  ([(3, 1), (7, 1), (17, 1)], [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)], 24, 48),
  ([(2, 1), (13, 1), (41, 1)], [(2, 1), (13, 1), (31, 1), (41, 1)], 42, 120),
  ([], [(2, 5)], 1, 4),
  ([(7, 1), (31, 1)], [(3, 1), (7, 1), (11, 1), (31, 1)], 16, 60),
  ([], [(2, 1), (17, 1)], 1, 4),
  ([(3, 4)], [(3, 4), (5, 1), (7, 1)], 11, 36),
  ([(3, 1)], [(2, 2), (3, 3)], 2, 6),
  ([], [(37, 1)], 1, 6),
  ([(3, 1)], [(2, 1), (3, 1), (19, 1)], 2, 6),
  ([(2, 1), (5, 1), (7, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)], 12, 24),
  ([], [(2, 3), (5, 1)], 1, 4),
  ([(2, 1), (11, 1)], [(2, 1), (11, 1), (41, 1)], 6, 20),
  ([(3, 1)], [(2, 1), (3, 2), (7, 1)], 2, 6),
  ([(2, 3), (7, 1), (29, 1)], [(2, 3), (7, 1), (29, 1), (43, 1)], 60, 168),
  ([(7, 1), (31, 1)], [(2, 2), (7, 1), (11, 1), (31, 1)], 16, 60),
  ([(7, 1), (17, 1)], [(3, 2), (5, 1), (7, 1), (17, 1)], 12, 48),
  ([(17, 1), (199, 1)], [(2, 1), (17, 1), (23, 1), (199, 1)], 60, 264),
  ([(2, 1), (5, 1), (1151, 1)], [(2, 1), (5, 1), (47, 1), (1151, 1)], 144, 460),
  ([], [(2, 4), (3, 1)], 1, 4),
  ([(2, 2), (7, 1), (13, 1)], [(2, 2), (7, 3), (13, 1)], 28, 84),
  ([(2, 1), (11, 1)], [(2, 2), (5, 2), (11, 1)], 6, 20),
  ([(2, 1), (3, 1), (5, 1), (7, 1)], [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)], 24, 48),
  ([(3, 4)], [(2, 2), (3, 4), (13, 1)], 11, 36),
  ([(7, 1), (1249, 1)], [(7, 1), (53, 1), (1249, 1)], 100, 624),
  ([(2, 1), (5, 1), (17, 1)], [(2, 2), (3, 3), (5, 1), (17, 1)], 18, 48),
  ([(2, 1), (3, 1), (5, 1), (17, 1)], [(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)], 36, 80),
  ([(3, 4)], [(2, 3), (3, 4), (7, 1)], 11, 36),
  ([], [(3, 1), (19, 1)], 1, 6),
  ([(2, 1), (5, 1), (127, 1)], [(2, 2), (5, 1), (29, 1), (127, 1)], 48, 168),
  ([(2, 1), (1451, 1)], [(2, 1), (59, 1), (1451, 1)], 66, 290),
  ([], [(2, 2), (3, 1), (5, 1)], 1, 4),
  ([(5, 1), (7, 1), (11, 1)], [(5, 1), (7, 1), (11, 1), (61, 1)], 24, 120),
  ([(3, 1), (5, 1), (7, 1), (11, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1)], 48, 120),
  ([], [(3, 2), (7, 1)], 1, 6),
  ([(3, 1)], [(2, 6), (3, 1)], 2, 8),
  ([(3, 1), (7, 1), (17, 1)], [(3, 1), (5, 1), (7, 1), (13, 1), (17, 1)], 24, 96),
  ([(7, 1), (31, 1)], [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1)], 16, 60),
  ([(2, 1), (3, 1), (7, 1), (23, 1)], [(2, 1), (3, 1), (7, 1), (23, 1), (67, 1)], 48, 132),
  ([(3, 1)], [(2, 2), (3, 1), (17, 1)], 2, 8),
  ([(3, 1), (7, 1), (199, 1)], [(3, 2), (7, 1), (23, 1), (199, 1)], 80, 396),
  ([(3, 4)], [(2, 1), (3, 4), (5, 1), (7, 1)], 11, 36),
  ([(31, 1), (337, 1)], [(31, 1), (71, 1), (337, 1)], 104, 840),
  ([(7, 1), (17, 1)], [(2, 3), (3, 2), (7, 1), (17, 1)], 12, 48),
  ([(3, 1)], [(3, 1), (73, 1)], 2, 12),
  ([], [(2, 1), (37, 1)], 1, 6),
  ([(2, 1), (11, 1)], [(2, 1), (3, 1), (5, 2), (11, 1)], 6, 20),
  ([], [(2, 2), (19, 1)], 1, 6),
  ([(2, 1), (3, 1), (5, 1), (31, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1)], 48, 120),
  ([(7, 1), (17, 1)], [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)], 12, 48),
  ([(2, 1), (7, 1), (53, 1)], [(2, 1), (7, 1), (53, 1), (79, 1)], 36, 156),
  ([(3, 1)], [(2, 4), (3, 1), (5, 1)], 2, 8),
  ([(2, 1), (5, 1), (7, 1)], [(2, 1), (3, 4), (5, 1), (7, 1)], 12, 36),
  ([(2, 1), (3, 1), (11, 1)], [(2, 2), (3, 1), (11, 1), (41, 1)], 12, 40),
  ([(5, 1), (11, 1), (13121, 1)], [(5, 1), (11, 1), (83, 1), (13121, 1)], 972, 6560),
  ([(2, 1), (3, 1), (5, 1), (17, 1)], [(2, 3), (3, 2), (5, 1), (7, 1), (17, 1)], 36, 96),
  ([], [(5, 1), (17, 1)], 1, 8),
  ([(3, 1), (7, 1), (127, 1)], [(2, 1), (3, 1), (7, 1), (43, 1), (127, 1)], 64, 252),
  ([(2, 1), (5, 1), (127, 1)], [(2, 1), (3, 1), (5, 1), (29, 1), (127, 1)], 48, 168),
  ([(3, 1), (7, 1), (31, 1)], [(2, 3), (3, 1), (7, 1), (11, 1), (31, 1)], 32, 120),
  ([(5, 1), (23, 1)], [(5, 1), (23, 1), (89, 1)], 12, 88),
  ([(7, 1), (17, 1)], [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)], 12, 48),
  ([(3, 1)], [(3, 1), (7, 1), (13, 1)], 2, 12),
  ([(2, 1), (5, 1), (199, 1)], [(2, 3), (5, 1), (23, 1), (199, 1)], 60, 264),
  ([(5, 1), (7, 1), (11, 1)], [(3, 1), (5, 1), (7, 1), (11, 1), (31, 1)], 24, 120),
  ([(17, 1), (1151, 1)], [(2, 1), (17, 1), (47, 1), (1151, 1)], 144, 920),
  ([(3, 1)], [(3, 1), (5, 1), (19, 1)], 2, 12),
  ([(2, 1), (5, 1), (17, 1)], [(2, 6), (3, 1), (5, 1), (17, 1)], 18, 64),
  ([(2, 1), (5, 1), (7, 1)], [(2, 1), (5, 1), (7, 1), (97, 1)], 12, 48),
  ([(7, 1), (97, 1)], [(2, 1), (7, 3), (97, 1)], 28, 168),
  ([(3, 1), (7, 1), (31, 1)], [(3, 3), (7, 1), (11, 1), (31, 1)], 32, 180),
  ([(2, 1), (3, 1), (11, 1)], [(2, 3), (3, 1), (5, 2), (11, 1)], 12, 40)
]

private lemma certPrimes_prime : ∀ p ∈ certPrimes, Nat.Prime p := by
  intro p hp
  simp only [certPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma validFact_mono {primes : List ℕ} {a b : ℕ} (hab : a ≤ b)
    {fs : List (ℕ × ℕ)} (h : validFact primes b fs = true) :
    validFact primes a fs = true := by
  cases fs with
  | nil => rfl
  | cons pe rest =>
    rcases pe with ⟨p, e⟩
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨Nat.lt_of_le_of_lt hab h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩

private lemma coprime_of_validFact {primes : List ℕ}
    (hprimes : ∀ q ∈ primes, Nat.Prime q)
    (p : ℕ) (hp : Nat.Prime p) : ∀ (fs : List (ℕ × ℕ)),
    validFact primes p fs = true → Nat.Coprime p (prodOfFact fs)
  | [], _ => Nat.coprime_one_right p
  | (q, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hval
    have hq : Nat.Prime q := hprimes q hval.1.2
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hval.1.1.1)
    have hrest : validFact primes p rest = true := validFact_mono (Nat.le_of_lt hval.1.1.1) hval.2
    exact Nat.Coprime.mul_right (hcop_pq.pow_right e) (coprime_of_validFact hprimes p hp rest hrest)

private lemma prodOfFact_pos {primes : List ℕ}
    (hprimes : ∀ q ∈ primes, Nat.Prime q) :
    ∀ (prev : ℕ) (fs : List (ℕ × ℕ)), validFact primes prev fs = true → 0 < prodOfFact fs
  | _, [], _ => Nat.one_pos
  | _, (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hval
    have hp : 0 < p := (hprimes p hval.1.2).pos
    exact Nat.mul_pos (Nat.pow_pos hp) (prodOfFact_pos hprimes p rest hval.2)

private lemma sigmaPow_eq_sum (p : ℕ) : ∀ e : ℕ, sigmaPow p e = ∑ i ∈ Finset.range (e + 1), p ^ i
  | 0 => by simp [sigmaPow]
  | e + 1 => by
    rw [sigmaPow, sigmaPow_eq_sum p e, Finset.sum_range_succ (fun i => p ^ i) (e + 1), Nat.add_comm]

private lemma sigma_prodOfFact {primes : List ℕ}
    (hprimes : ∀ q ∈ primes, Nat.Prime q) :
    ∀ (prev : ℕ) (fs : List (ℕ × ℕ)), validFact primes prev fs = true →
    ArithmeticFunction.sigma 1 (prodOfFact fs) = prodSigma fs
  | _, [], _ => by simp [prodOfFact, prodSigma]
  | _, (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hval
    have hp : Nat.Prime p := hprimes p hval.1.2
    have hcop : Nat.Coprime (p ^ e) (prodOfFact rest) :=
      (coprime_of_validFact hprimes p hp rest hval.2).pow_left e
    simp only [prodOfFact, prodSigma]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    rw [sigma_prodOfFact hprimes p rest hval.2]
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    simp [sigmaPow_eq_sum]

private lemma totient_prodOfFact {primes : List ℕ}
    (hprimes : ∀ q ∈ primes, Nat.Prime q) :
    ∀ (prev : ℕ) (fs : List (ℕ × ℕ)), validFact primes prev fs = true →
    Nat.totient (prodOfFact fs) = prodPhi fs
  | _, [], _ => by simp [prodOfFact, prodPhi]
  | _, (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hval
    have hp : Nat.Prime p := hprimes p hval.1.2
    have hcop : Nat.Coprime (p ^ e) (prodOfFact rest) :=
      (coprime_of_validFact hprimes p hp rest hval.2).pow_left e
    simp only [prodOfFact, prodPhi]
    rw [Nat.totient_mul hcop, totient_prodOfFact hprimes p rest hval.2]
    rw [Nat.totient_prime_pow hp hval.1.1.2, Nat.mul_comm (p ^ (e - 1)) (p - 1)]

private lemma checkTable_sound :
    ∀ (start : ℕ) (tbl : List (List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ)),
    checkTable start tbl = true →
    ∀ n : ℕ, start ≤ n → n < start + tbl.length →
    ∃ fk fkn r1 r2, checkEntry n fk fkn r1 r2 = true
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | start, (fk, fkn, r1, r2) :: rest, hchk, n, hlo, hhi => by
    simp only [checkTable, Bool.and_eq_true] at hchk
    by_cases h : n = start
    · subst h; exact ⟨fk, fkn, r1, r2, hchk.1⟩
    · simp only [List.length_cons] at hhi
      exact checkTable_sound (start + 1) rest hchk.2 n (by omega) (by omega)

private lemma certTable_ok : checkTable 1 certTable = true := by decide +kernel
private lemma certTable_len : certTable.length = 100 := by decide +kernel

end OMA.R_oeis_a259916_R1.H1Proof

theorem OMA.solution : OMA.R_oeis_a259916_R1.H1 := by
  intro n hn1 hn2
  have hex := OMA.R_oeis_a259916_R1.H1Proof.checkTable_sound 1
    OMA.R_oeis_a259916_R1.H1Proof.certTable
    OMA.R_oeis_a259916_R1.H1Proof.certTable_ok n hn1
    (by rw [OMA.R_oeis_a259916_R1.H1Proof.certTable_len]; omega)
  rcases hex with ⟨fk, fkn, r1, r2, hchk⟩
  simp only [OMA.R_oeis_a259916_R1.H1Proof.checkEntry, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hfk, hfkn⟩, hmul⟩, hsig⟩, hphi⟩
  refine ⟨OMA.R_oeis_a259916_R1.H1Proof.prodOfFact fk, ?_, ?_, ?_⟩
  · exact OMA.R_oeis_a259916_R1.H1Proof.prodOfFact_pos
      OMA.R_oeis_a259916_R1.H1Proof.certPrimes_prime 0 fk hfk
  · refine ⟨r1, ?_⟩
    have h1 := OMA.R_oeis_a259916_R1.H1Proof.sigma_prodOfFact
      OMA.R_oeis_a259916_R1.H1Proof.certPrimes_prime 0 fk hfk
    rw [ArithmeticFunction.sigma_apply] at h1
    simp only [pow_one] at h1
    rw [h1, hsig]
  · refine ⟨r2, ?_⟩
    rw [← hmul, OMA.R_oeis_a259916_R1.H1Proof.totient_prodOfFact
      OMA.R_oeis_a259916_R1.H1Proof.certPrimes_prime 0 fkn hfkn, hphi]
