import OMAReductions.R_oeis_a079629_R1

/-!
Proof of `OMA.R_oeis_a079629_R1.H1`: between `p^2` and `(p + 2)^2` for every twin prime pair
`(p, p + 2)` with `p ≤ 300`, there exists another twin prime pair `(r, r + 2)`.
-/

private def primesLt19 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17]

private def primesLt301 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private lemma primesLt301_prime : ∀ p ∈ primesLt301, Nat.Prime p := by
  decide +kernel

private lemma primesLt301_complete : ∀ p ∈ Finset.range 301, Nat.Prime p → p ∈ primesLt301 := by
  decide +kernel

private def isPrimeWith (ps : List ℕ) (n : ℕ) : Bool :=
  1 < n && ps.all (fun p => n < p * p || n % p != 0)

private lemma isPrime19_of_prime (n : ℕ) (hn : n ≤ 302) :
    Nat.Prime n → isPrimeWith primesLt19 n = true := by
  intro hp
  simp only [isPrimeWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.one_lt, fun p hmem => ?_⟩
  by_cases hlt : n < p * p
  · exact Or.inl hlt
  · right
    intro hmod
    have hps : ∀ q ∈ primesLt19, Nat.Prime q := by decide +kernel
    have hp_p := hps p hmem
    rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · exact hp_p.ne_one rfl
    · have := hp.two_le; nlinarith

private lemma prime_of_isPrime301 (n : ℕ) (hn : n ≤ 90600) :
    isPrimeWith primesLt301 n = true → Nat.Prime n := by
  intro hb
  simp only [isPrimeWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
  rcases hb with ⟨hn1, hall⟩
  by_contra hnp
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hsq : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp301 : p < 301 := by nlinarith
  have hmem := primesLt301_complete p (Finset.mem_range.mpr hp301) hp
  rcases hall p hmem with hlt | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def wits079 : List (ℕ × ℕ) :=
  [(3, 11), (5, 29), (11, 137), (17, 311), (29, 857), (41, 1697), (59, 3527), (71, 5099), (101, 10271), (107, 11489), (137, 18911), (149, 22271), (179, 32057), (191, 36527), (197, 38921), (227, 51719), (239, 57191), (269, 72467), (281, 78977)]

private def checkTwins079 : Bool :=
  (List.range 301).all fun p =>
    !(isPrimeWith primesLt19 p && isPrimeWith primesLt19 (p + 2)) ||
      wits079.any (fun pr => pr.1 == p)

private def checkWits079 : Bool :=
  wits079.all fun pr =>
    let p := pr.1
    let r := pr.2
    r + 2 ≤ 90600 && isPrimeWith primesLt301 r && isPrimeWith primesLt301 (r + 2) &&
      p ^ 2 < r && r + 2 < (p + 2) ^ 2

private lemma checkTwins079_ok : checkTwins079 = true := by decide +kernel
private lemma checkWits079_ok : checkWits079 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a079629_R1.H1 := by
  intro p hp300 hp_p hp2_p
  have hmem := List.all_eq_true.mp checkTwins079_ok p (List.mem_range.mpr (by omega))
  have hb1 := isPrime19_of_prime p (by omega) hp_p
  have hb2 := isPrime19_of_prime (p + 2) (by omega) hp2_p
  simp only [hb1, hb2, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
    beq_iff_eq] at hmem
  obtain ⟨⟨p', r⟩, hpr_mem, rfl⟩ := hmem
  have hw := List.all_eq_true.mp checkWits079_ok (p', r) hpr_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨⟨⟨hr_le, hr_b⟩, hr2_b⟩, hlo⟩, hhi⟩
  exact ⟨r, prime_of_isPrime301 r (by omega) hr_b,
    prime_of_isPrime301 (r + 2) hr_le hr2_b, hlo, hhi⟩
