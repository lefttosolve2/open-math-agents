import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
# Splitting fixed-core seed primes from `2^a + 1` primes via quadratic reciprocity

For a fixed odd powerful core `c`, set `U = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`.
Any prime `p ∈ S` dividing `(2^a + 1) * U` with `¬ 3 ∣ p + 1` falls into one of three regimes:
- `p ∣ U`: then `p ∈ U.primeFactors`, a fixed finite set depending only on `c`, contributing at
  most `U.primeFactors.card`.
- `p = 3`: contributes at most `1` (and is impossible when `a` is even since `2^(2k) + 1 ≡ 2 (mod 3)`).
- `¬ p ∣ U`, `p ≠ 3`, and `p ∣ 2^a + 1`: since `p ≥ 3` is prime and `¬ 3 ∣ p + 1`, we have
  `p % 3 = 1` and `p ≠ 2`. Applying the first and second supplements to quadratic reciprocity in
  `ZMod p`:
  - If `a` is even, `-1` is a square modulo `p`, so `p ≡ 1 (mod 4)`, hence `p ≡ 1 (mod 12)`.
  - If `a` is odd, `-2` is a square modulo `p`, ruling out both `p ≡ 5 (mod 8)` and
    `p ≡ 7 (mod 8)` and leaving `p ≡ 1 (mod 8)` or `p ≡ 3 (mod 8)`; combined with `p ≡ 1 (mod 3)`,
    this forces `p ≡ 1 (mod 24)` or `p ≡ 19 (mod 24)`.

Thus bounding the parent filter reduces to bounding the three disjoint residue-class filters on
primes `p ∈ S` with `¬ p ∣ U` and `p ∣ 2^a + 1`:
- `H1`: `Even a` and `p % 12 = 1`;
- `H2`: `Odd a` and `p % 24 = 1`;
- `H3`: `Odd a` and `p % 24 = 19`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1

/-- For a fixed odd powerful core `c`, bound the number of simple primes `p ∈ S` with `¬ p ∣ U`,
`p ∣ 2^a + 1`, and `p ≡ 1 (mod 12)` when `a` is even. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → Even a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2^a + 1 ∧ p % 12 = 1)).card ≤ K

/-- For a fixed odd powerful core `c`, bound the number of simple primes `p ∈ S` with `¬ p ∣ U`,
`p ∣ 2^a + 1`, and `p ≡ 1 (mod 24)` when `a` is odd. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2^a + 1 ∧ p % 24 = 1)).card ≤ K

/-- For a fixed odd powerful core `c`, bound the number of simple primes `p ∈ S` with `¬ p ∣ U`,
`p ∣ 2^a + 1`, and `p ≡ 19 (mod 24)` when `a` is odd. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2^a + 1 ∧ p % 24 = 19)).card ≤ K

/-- When `a` is even, `2^a + 1 ≡ 2 (mod 3)`, so `3 ∤ 2^a + 1`. -/
lemma not_three_dvd_two_pow_even_add_one {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  rcases ha with ⟨k, rfl⟩
  have hmod : 2 ^ (k + k) % 3 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod]
    have h4 : (2 ^ 2 : ℕ) % 3 = 1 := by decide
    rw [h4, one_pow]; rfl
  omega

/-- A prime `p ≠ 3` with `¬ 3 ∣ p + 1` satisfies `p ≡ 1 (mod 3)`. -/
lemma mod_three_eq_one_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hnot : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have hne0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hne2 : p % 3 ≠ 2 := by
    intro h2
    exact hnot (Nat.dvd_of_mod_eq_zero (by omega))
  omega

/-- An odd prime dividing `2^a + 1` with `a` even satisfies `p ≡ 1 (mod 4)`. -/
lemma mod_four_eq_one_of_even_dvd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Even a) (hd : p ∣ 2 ^ a + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  have h0 : ((2 ^ (k + k) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hpow : (2 : ZMod p) ^ (k + k) = -1 := eq_neg_of_add_eq_zero_left h0
  have hsq : IsSquare (-1 : ZMod p) :=
    ⟨(2 : ZMod p) ^ k, by rw [← pow_add, hpow]⟩
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  omega

/-- An odd prime dividing `2^a + 1` with `a` odd satisfies `p ≡ 1 (mod 8)` or `p ≡ 3 (mod 8)`,
ruling out both `p ≡ 5 (mod 8)` and `p ≡ 7 (mod 8)`. -/
lemma mod_eight_of_odd_dvd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hd : p ∣ 2 ^ a + 1) : p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hpow : (2 : ZMod p) ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_left h0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  let v : ZMod p := 2 * (2 : ZMod p) ^ k
  have hv : v * v = -2 := by
    calc
      v * v = 2 * ((2 : ZMod p) ^ (2 * k + 1)) := by
        dsimp [v]
        rw [pow_succ, two_mul k, pow_add]
        ring
      _ = 2 * (-1) := by rw [hpow]
      _ = -2 := by ring
  have hne7 : p % 8 ≠ 7 := by
    intro h7
    obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_two_iff (p := p) hp2).mpr (Or.inr h7)
    have hneg1 : IsSquare (-1 : ZMod p) := by
      refine ⟨v * u⁻¹, ?_⟩
      calc
        (-1 : ZMod p) = (-2) * (2 : ZMod p)⁻¹ := by rw [neg_mul, mul_inv_cancel₀ h2ne]
        _ = (v * v) * (u * u)⁻¹ := by rw [hv, ← hu]
        _ = (v * u⁻¹) * (v * u⁻¹) := by rw [mul_inv]; ring
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hneg1
    omega
  have hne5 : p % 8 ≠ 5 := by
    intro h5
    obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    have hsq2 : IsSquare (2 : ZMod p) := by
      refine ⟨v * i⁻¹, ?_⟩
      calc
        (2 : ZMod p) = (-2) * (-1 : ZMod p)⁻¹ := by simp
        _ = (v * v) * (i * i)⁻¹ := by rw [hv, ← hi]
        _ = (v * i⁻¹) * (v * i⁻¹) := by rw [mul_inv]; ring
    have h17 := (ZMod.exists_sq_eq_two_iff (p := p) hp2).mp hsq2
    omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1.H1 := by
  intro h1 h2 h3 c odd powerful outside
  obtain ⟨K1, hK1⟩ := h1 c odd powerful outside
  obtain ⟨K2, hK2⟩ := h2 c odd powerful outside
  obtain ⟨K3, hK3⟩ := h3 c odd powerful outside
  let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hU : U ≠ 0 := (Finset.prod_pos fun q _ => by omega).ne'
  refine ⟨U.primeFactors.card + 1 + max K1 (K2 + K3), ?_⟩
  intro a S ha hcard hrange hp E
  rcases Nat.even_or_odd a with heven | hodd
  · have hsub : S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p ∣ (2 ^ a + 1) * U) ⊆
        U.primeFactors ∪ S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 12 = 1) := by
      intro p hpF
      rcases Finset.mem_filter.mp hpF with ⟨hpS, hnot3, hdvd⟩
      have hprime : p.Prime := (hp p hpS).1
      have hp3ge : 3 ≤ p := (Finset.mem_Icc.mp (hrange hpS)).1
      have hp2 : p ≠ 2 := by omega
      by_cases hU_dvd : p ∣ U
      · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hprime, hU_dvd, hU⟩)
      · have h2a_dvd : p ∣ 2 ^ a + 1 := (hprime.dvd_mul.mp hdvd).resolve_right hU_dvd
        have hp3 : p ≠ 3 := by
          intro h3
          subst h3
          exact not_three_dvd_two_pow_even_add_one heven h2a_dvd
        have hmod3 : p % 3 = 1 := mod_three_eq_one_of_prime hprime hp3 hnot3
        have hmod4 : p % 4 = 1 := mod_four_eq_one_of_even_dvd hprime hp2 heven h2a_dvd
        have hmod12 : p % 12 = 1 := by omega
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpS, hU_dvd, h2a_dvd, hmod12⟩)
    have hbound1 : (S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 12 = 1)).card ≤ K1 :=
      hK1 a S ha heven hcard hrange hp E
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change (S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p ∣ (2 ^ a + 1) * U)).card ≤ _
    omega
  · have hsub : S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p ∣ (2 ^ a + 1) * U) ⊆
        ((U.primeFactors ∪ ({3} : Finset ℕ)) ∪
          S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 24 = 1)) ∪
          S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 24 = 19) := by
      intro p hpF
      rcases Finset.mem_filter.mp hpF with ⟨hpS, hnot3, hdvd⟩
      have hprime : p.Prime := (hp p hpS).1
      have hp3ge : 3 ≤ p := (Finset.mem_Icc.mp (hrange hpS)).1
      have hp2 : p ≠ 2 := by omega
      by_cases hU_dvd : p ∣ U
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hprime, hU_dvd, hU⟩)))
      · have h2a_dvd : p ∣ 2 ^ a + 1 := (hprime.dvd_mul.mp hdvd).resolve_right hU_dvd
        by_cases hp3 : p = 3
        · subst hp3
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self 3)))
        · have hmod3 : p % 3 = 1 := mod_three_eq_one_of_prime hprime hp3 hnot3
          rcases mod_eight_of_odd_dvd hprime hp2 hodd h2a_dvd with hmod1 | hmod3_8
          · have hmod24 : p % 24 = 1 := by omega
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hpS, hU_dvd, h2a_dvd, hmod24⟩))
          · have hmod24 : p % 24 = 19 := by omega
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hpS, hU_dvd, h2a_dvd, hmod24⟩)
    have hbound2 : (S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 24 = 1)).card ≤ K2 :=
      hK2 a S ha hodd hcard hrange hp E
    have hbound3 : (S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 24 = 19)).card ≤ K3 :=
      hK3 a S ha hodd hcard hrange hp E
    have h1u := Finset.card_le_card hsub
    have h2u := Finset.card_union_le
      ((U.primeFactors ∪ ({3} : Finset ℕ)) ∪
        S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 24 = 1))
      (S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 24 = 19))
    have h3u := Finset.card_union_le
      (U.primeFactors ∪ ({3} : Finset ℕ))
      (S.filter (fun p => ¬ p ∣ U ∧ p ∣ 2 ^ a + 1 ∧ p % 24 = 1))
    have h4u := Finset.card_union_le U.primeFactors ({3} : Finset ℕ)
    have hsing : ({3} : Finset ℕ).card = 1 := Finset.card_singleton 3
    change (S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p ∣ (2 ^ a + 1) * U)).card ≤ _
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1
