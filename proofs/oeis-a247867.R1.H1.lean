import OMAReductions.R_oeis_a247867_R1

/-!
Proof of `OMA.R_oeis_a247867_R1.H1`: every twin prime pair `(k, k + 2)` with `5 ≤ k ≤ 1000`
has a prime `p` with `k^3 ≤ p^2 ≤ k^2 * (k + 2)`, proved via certified trial division and
an explicit witness list for all 34 such `k`.
-/

private def primesLt32 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def primesLt170 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

private lemma primesLt170_prime : ∀ p ∈ primesLt170, Nat.Prime p := by
  decide +kernel

private lemma primesLt32_complete : ∀ p ∈ Finset.range 32, Nat.Prime p → p ∈ primesLt32 := by
  decide +kernel

private lemma primesLt170_complete : ∀ p ∈ Finset.range 170, Nat.Prime p → p ∈ primesLt170 := by
  decide +kernel

private def isPrimeWith (ps : List ℕ) (n : ℕ) : Bool :=
  1 < n && ps.all (fun p => n < p * p || n % p != 0)

private lemma isPrime32_of_prime (n : ℕ) (hn : n ≤ 1002) :
    Nat.Prime n → isPrimeWith primesLt32 n = true := by
  intro hp
  simp only [isPrimeWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.one_lt, fun p hmem => ?_⟩
  by_cases hlt : n < p * p
  · exact Or.inl hlt
  · right
    intro hmod
    have hps : ∀ q ∈ primesLt32, Nat.Prime q := by decide +kernel
    have hp_p := hps p hmem
    rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · exact hp_p.ne_one rfl
    · have := hp.two_le; nlinarith

private lemma prime_of_isPrime170 (n : ℕ) (hn : n ≤ 28000) :
    isPrimeWith primesLt170 n = true → Nat.Prime n := by
  intro hb
  simp only [isPrimeWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
  rcases hb with ⟨hn1, hall⟩
  by_contra hnp
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hsq : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp170 : p < 170 := by nlinarith
  have hmem := primesLt170_complete p (Finset.mem_range.mpr hp170) hp
  rcases hall p hmem with hlt | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def wits247 : List (ℕ × ℕ) :=
  [(5, 13), (11, 37), (17, 71), (29, 157), (41, 263), (59, 457), (71, 599), (101, 1019),
   (107, 1109), (137, 1607), (149, 1823), (179, 2399), (191, 2647), (197, 2767), (227, 3433),
   (239, 3697), (269, 4421), (281, 4721), (311, 5501), (347, 6469), (419, 8581), (431, 8951),
   (461, 9901), (521, 11897), (569, 13577), (599, 14669), (617, 15329), (641, 16229),
   (659, 16921), (809, 23011), (821, 23531), (827, 23789), (857, 25097), (881, 26153)]

private def checkTwins : Bool :=
  (List.range 996).all fun i =>
    let k := i + 5
    !(isPrimeWith primesLt32 k && isPrimeWith primesLt32 (k + 2)) ||
      wits247.any (fun kp => kp.1 == k)

private def checkWits247 : Bool :=
  wits247.all fun kp =>
    let k := kp.1
    let p := kp.2
    p ≤ 28000 && isPrimeWith primesLt170 p && k ^ 3 ≤ p ^ 2 && p ^ 2 ≤ k ^ 2 * (k + 2)

private lemma checkTwins_ok : checkTwins = true := by decide +kernel
private lemma checkWits247_ok : checkWits247 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := by
  intro k hk1000 hkp hk2p hk5
  have hmem := List.all_eq_true.mp checkTwins_ok (k - 5) (List.mem_range.mpr (by omega))
  have hk_eq : k - 5 + 5 = k := by omega
  rw [hk_eq] at hmem
  have hp1 := isPrime32_of_prime k (by omega) hkp
  have hp2 := isPrime32_of_prime (k + 2) (by omega) hk2p
  simp only [hp1, hp2, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
    beq_iff_eq] at hmem
  obtain ⟨⟨k', p⟩, hkp_mem, rfl⟩ := hmem
  have hw := List.all_eq_true.mp checkWits247_ok (k', p) hkp_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨⟨hp_le, hp_b⟩, hlo⟩, hhi⟩
  exact ⟨p, prime_of_isPrime170 p hp_le hp_b, hlo, hhi⟩
