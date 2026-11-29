import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1

/-!
The support product bounds its cardinality in terms of each marked prime.
The dyadic congruence and finite modular certificates eliminate all marked
primes below 22273, and distinguish the fixed Fermat divisor 274177.
-/

namespace OMA.Erdos1052MarkedDyadic

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1 (square_in_seed)

/-- The smaller binary sum divides the full seed, and LTE gives a square
divisor in the full unitary perfect number. -/
theorem seed_dvd_for_marked_prime {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hDyadic : padicValNat 2 n % 128 = 64) :
    let a := padicValNat 2 n
    let G := a.primeFactors.filter (fun p => p % 3 = 2 ∧ p ∣ 2 ^ a + 1)
    let M := ∏ p ∈ a.primeFactors \ G, p ^ a.factorization p
    let P := M.primeFactors.filter (fun p => p ∣ 2 ^ M + 1)
    t ∈ P → t.Prime ∧ t ≠ 2 ∧ t ∣ 2 ^ a + 1 ∧ t ^ 2 ∣ n := by
  intro a G M P htP
  have ha : 0 < a := by change 0 < padicValNat 2 n; omega
  have hM : 0 < M := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors
    (mem_sdiff.mp hp).1).pos _
  have haEq : a = M * ∏ p ∈ G, p ^ a.factorization p :=
    (Nat.prod_primeFactors_pow_factorization ha.ne').trans (prod_sdiff (filter_subset _ _)).symm
  have hSeedOdd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha.ne').add_odd odd_one
  have hRemovedOdd : Odd (∏ p ∈ G, p ^ a.factorization p) := prod_induction _ Odd
    (fun _ _ => Odd.mul) odd_one (fun p hp => (hSeedOdd.of_dvd_nat (mem_filter.mp hp).2.2).pow)
  have hSmall : 2 ^ M + 1 ∣ 2 ^ a + 1 := by
    conv_rhs => rw [haEq, pow_mul]
    simpa only [one_pow] using hRemovedOdd.nat_add_dvd_pow_add_pow (2 ^ M) 1
  obtain ⟨htM, htSmall⟩ : t ∈ M.primeFactors ∧ t ∣ 2 ^ M + 1 := mem_filter.mp htP
  have ht := Nat.prime_of_mem_primeFactors htM
  have htSeed := htSmall.trans hSmall
  have htOdd := hSeedOdd.of_dvd_nat htSeed
  have ht2 : t ≠ 2 := fun he => (by decide : ¬ Odd (2 : ℕ)) (he ▸ htOdd)
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha
  have hTwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.2.ne'⟩
  have hBinary : 2 ^ a + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [Nat.factorization_def _ Nat.prime_two, a, add_comm] using
      dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hTwo
  have hSq := (square_in_seed hM ht htOdd (Nat.dvd_of_mem_primeFactors htM) htSmall).trans
    (hSmall.trans hBinary)
  exact ⟨ht, ht2, htSeed, (Nat.coprime_two_right.mpr htOdd).pow_left 2 |>.dvd_of_dvd_mul_left hSq⟩

/-- The dyadic order bound in the Fermat branch gives the modulus 256 at
level six. -/
theorem two_fifty_six_dvd_sub_one_of_seed {a t : ℕ} (ht : t.Prime)
    (hDyadic : a % 128 = 64) (hSeed : t ∣ 2 ^ a + 1) : 256 ∣ t - 1 := by
  have ha : 0 < a := by omega
  have ht2 : t ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ (2 : ℕ) ∣ 1)
      ((Nat.dvd_add_iff_right (dvd_pow_self 2 ha.ne')).mpr hSeed)
  obtain ⟨u, hu⟩ : 64 ∣ a := by omega
  exact _root_.seed_prime_dvd_sub_one (t := 6) (u := u) ht ht2 (by decide) (by
    change t ∣ 2 ^ (64 * u) + 1
    rwa [← hu])

end OMA.Erdos1052MarkedDyadic

namespace OMA.Erdos1052MarkedCutoff

open Finset

/-- Each member of the repeated support individually limits its cardinality. -/
theorem support_card_le_of_ratio {S : Finset ℕ} {t : ℕ} (ht : t ∈ S)
    (hSize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hProduct : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * t := by
  let ratio (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hDen (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have h := hSize z hz
    have cast : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast h
    linarith
  have hOne (z : ℕ) (hz : z ∈ S) : 1 ≤ ratio z := by
    apply (le_div_iff₀ (hDen z hz)).mpr
    have hc : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hSingle : ratio t ≤ ∏ z ∈ S, ratio z := by
    simpa only [prod_singleton] using
      prod_le_prod_of_subset_of_one_le (f := ratio) (singleton_subset_iff.mpr ht)
        (fun z hz => zero_le_one.trans (hOne z (singleton_subset_iff.mpr ht hz)))
        (fun z hz _ => hOne z hz)
  have hCut : ratio t ≤ (2101 / 2097 : ℚ) := hSingle.trans hProduct
  have hCross := (div_le_iff₀ (hDen t ht)).mp hCut
  have hRat : (2101 : ℚ) * (S.card : ℚ) + 6299 ≤ 4 * (t : ℚ) := by linarith
  exact_mod_cast hRat

private theorem exclude_by_power_certificate {t a e : ℕ}
    (hNe : (-1 : ZMod t) ≠ 1) (hDyadic : a % 128 = 64)
    (certificate : (Even e ∧ (2 : ZMod t) ^ (64 * e) = -1) ∨
      (Odd e ∧ (2 : ZMod t) ^ (64 * e) = 1)) : ¬ t ∣ 2 ^ a + 1 := by
  intro hSeed
  let k := a / 64
  have hk : a = 64 * k := by dsimp only [k]; omega
  have hOdd : Odd k := by
    apply Nat.odd_iff.mpr
    dsimp only [k]
    omega
  let y : ZMod t := (2 : ZMod t) ^ 64
  have hz : (((2 ^ a + 1 : ℕ) : ℕ) : ZMod t) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hSeed
  push_cast at hz
  have hY : y ^ k = -1 := by
    have hPow : y ^ k = (2 : ZMod t) ^ a := by
      dsimp only [y]
      rw [← pow_mul, ← hk]
    rw [hPow]
    exact eq_neg_iff_add_eq_zero.mpr hz
  have hSwap : (y ^ k) ^ e = (y ^ e) ^ k := calc
    _ = y ^ (k * e) := (pow_mul y k e).symm
    _ = y ^ (e * k) := congrArg (fun v : ℕ => y ^ v) (Nat.mul_comm k e)
    _ = _ := pow_mul y e k
  rcases certificate with ⟨he, hE⟩ | ⟨he, hE⟩
  · have hCert : y ^ e = -1 := by simpa only [y, ← pow_mul] using hE
    rw [hY, hCert, he.neg_one_pow, hOdd.neg_one_pow] at hSwap
    exact hNe hSwap.symm
  · have hCert : y ^ e = 1 := by simpa only [y, ← pow_mul] using hE
    rw [hY, hCert, he.neg_one_pow, one_pow] at hSwap
    exact hNe hSwap

private theorem composite_of_factor {q d : ℕ} (hd : 1 < d) (hdq : d < q)
    (hDvd : d ∣ q) : ¬ q.Prime := by
  intro hPrime
  rcases (Nat.dvd_prime hPrime).mp hDvd with h | h <;> omega

private theorem small_prime_table : ∀ j : Fin 29, 3 ≤ j.val → (768 * j.val + 1).Prime →
    768 * j.val + 1 = 7681 ∨ 768 * j.val + 1 = 10753 ∨ 768 * j.val + 1 = 12289 ∨
    768 * j.val + 1 = 14593 ∨ 768 * j.val + 1 = 15361 ∨ 768 * j.val + 1 = 18433 := by
  intro j hLow hPrime
  have hHigh := j.isLt
  have hCases :
      j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨
      j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨
      j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨
      j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 := by omega
  rcases hCases with h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h] at hPrime ⊢
  · exact (composite_of_factor (d := 5) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 7) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 23) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 11) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 19) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 5) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 31) (by decide) (by decide) (by decide) hPrime).elim
  · decide
  · exact (composite_of_factor (d := 7) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 13) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 5) (by decide) (by decide) (by decide) hPrime).elim
  · decide
  · exact (composite_of_factor (d := 41) (by decide) (by decide) (by decide) hPrime).elim
  · decide
  · exact (composite_of_factor (d := 11) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 5) (by decide) (by decide) (by decide) hPrime).elim
  · decide
  · decide
  · exact (composite_of_factor (d := 127) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 61) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 5) (by decide) (by decide) (by decide) hPrime).elim
  · decide
  · exact (composite_of_factor (d := 7) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 19) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 89) (by decide) (by decide) (by decide) hPrime).elim
  · exact (composite_of_factor (d := 5) (by decide) (by decide) (by decide) hPrime).elim

/-- The congruence class of the exponent leaves no eligible seed prime below 22273. -/
theorem marked_prime_ge_22273 {t a : ℕ} (hp : t.Prime) (hThree : t % 3 = 1)
    (hTwo : 256 ∣ t - 1) (hMin : 2100 ≤ t) (ha : a % 128 = 64) (hs : t ∣ 2 ^ a + 1) :
    22273 ≤ t := by
  by_contra! hSmall
  obtain ⟨u, hu⟩ := hTwo
  have hClass : t % 768 = 1 := by omega
  let j := t / 768
  have hBase : t = 768 * j + 1 := by
    have h := Nat.mod_add_div t 768
    dsimp only [j]
    omega
  have hj : j < 29 := by omega
  have hjLow : 3 ≤ j := by omega
  have hTypes := small_prime_table ⟨j, hj⟩ hjLow (hBase ▸ hp)
  have hCases : t = 7681 ∨ t = 10753 ∨ t = 12289 ∨ t = 14593 ∨ t = 15361 ∨ t = 18433 := by
    rw [hBase]
    exact hTypes
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_by_power_certificate (e := 30) (by decide) ha
      (Or.inl ⟨by decide, by norm_num only [Nat.reduceMul]; reduce_mod_char⟩) hs
  · exact exclude_by_power_certificate (e := 14) (by decide) ha
      (Or.inl ⟨by decide, by norm_num only [Nat.reduceMul]; reduce_mod_char⟩) hs
  · exact exclude_by_power_certificate (e := 48) (by decide) ha
      (Or.inl ⟨by decide, by norm_num only [Nat.reduceMul]; reduce_mod_char⟩) hs
  · exact exclude_by_power_certificate (e := 19) (by decide) ha
      (Or.inr ⟨by decide, by norm_num only [Nat.reduceMul]; reduce_mod_char⟩) hs
  · exact exclude_by_power_certificate (e := 30) (by decide) ha
      (Or.inl ⟨by decide, by norm_num only [Nat.reduceMul]; reduce_mod_char⟩) hs
  · exact exclude_by_power_certificate (e := 18) (by decide) ha
      (Or.inl ⟨by decide, by norm_num only [Nat.reduceMul]; reduce_mod_char⟩) hs

end OMA.Erdos1052MarkedCutoff

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H2_R1

open scoped BigOperators

/-- The fixed Fermat divisor in the marked exponent. -/
def H1 : Prop :=
  let t := 274177
  ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    let a:=padicValNat 2 n
    let G:=a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    let M := ∏ p ∈ a.primeFactors \ G, p ^ a.factorization p
    let P := M.primeFactors.filter (fun p => p ∣ 2^M+1)
    t ∈ P → M.factorization t ≤ V

/-- All other marked primes satisfy the dyadic and support restrictions. -/
def H2 : Prop :=
  ∀ t : ℕ, t.Prime → t % 3 = 1 → t ≠ 274177 → ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    256 ∣ t - 1 → 22273 ≤ t → 2 ≤ S.card → 2101 * S.card + 6299 ≤ 4 * t →
    let a:=padicValNat 2 n
    let G:=a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    let M := ∏ p ∈ a.primeFactors \ G, p ^ a.factorization p
    let P := M.primeFactors.filter (fun p => p ∣ 2^M+1)
    t ∈ P → M.factorization t ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1.H2 := by
  intro fixedPrime otherPrimes t ht hModThree
  by_cases hFixed : t = 274177
  · subst t
    exact fixedPrime
  · obtain ⟨V, hV⟩ := otherPrimes t ht hModThree hFixed
    refine ⟨V, ?_⟩
    intro n hn hSquarefree S hS hSize hRatio hFour hThree hFive hSeven hNineteen
      hEnlarge hSixteen hMod64 hThirtyOne hSmall hTwoTwentyThree hDyadic hForced a G M P hMarked
    obtain ⟨_, ht2, hSeed, htSq⟩ :=
      OMA.Erdos1052MarkedDyadic.seed_dvd_for_marked_prime hn hDyadic hMarked
    have htS : t ∈ S := (hS t).mpr ⟨ht, ht2, htSq⟩
    have hCard := OMA.Erdos1052MarkedCutoff.support_card_le_of_ratio htS
      (fun z hz => (hSize z hz).2) hRatio
    have hPos := Finset.card_pos.mpr ⟨t, htS⟩
    have hMin : 2100 ≤ t := by omega
    have h256 := OMA.Erdos1052MarkedDyadic.two_fifty_six_dvd_sub_one_of_seed ht hDyadic hSeed
    have hCut := OMA.Erdos1052MarkedCutoff.marked_prime_ge_22273 ht hModThree h256 hMin hDyadic hSeed
    have htAlt : t ≠ 137089 := by
      intro he
      subst t
      exact (by decide : ¬ 256 ∣ (137089 : ℕ) - 1) h256
    have hOther : ∃ z ∈ S, t ≠ z := hForced.elim
      (fun hz => ⟨274177, hz, hFixed⟩) (fun hz => ⟨137089, hz, htAlt⟩)
    obtain ⟨z, hzS, htz⟩ := hOther
    have hPair : ({t, z} : Finset ℕ) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨htS, Finset.singleton_subset_iff.mpr hzS⟩
    have hTwo : 2 ≤ S.card := by simpa only [Finset.card_pair htz] using Finset.card_le_card hPair
    exact hV n hn hSquarefree S hS hSize hRatio hFour hThree hFive hSeven hNineteen hEnlarge
      hSixteen hMod64 hThirtyOne hSmall hTwoTwentyThree hDyadic hForced h256 hCut hTwo hCard hMarked

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H2_R1
