import OMAReductions.R_oeis_a332878_R1

-- Reduction oeis-a332878.R1.H2.R1 of step oeis-a332878.R1.H2
-- Credit: @rothsa

/-! The three claims about primes in A332878 are reduced to two statements about the growth of
the sequence.

An odd prime `p` can only be produced with driver `1 + Omega(previous) = p` (the driver `1` only
occurs at the start), and the first time this driver occurs the new term is `p` itself. So `p`
follows the first term with `Omega = p - 1`.

* `H1`: for an odd prime `p`, the first term with `Omega ≥ p - 1` is `2 ^ (p - 1)`.
  Numerically, the record values of `Omega` are attained at `2, 4, 12` and then exactly at the
  powers `2 ^ j`, `j ≥ 4` (checked for the first `6 * 10^5` terms).
* `H2`: for an odd prime `p`, each `2 * m` with `1 ≤ m < p` and `m` not an odd prime appears
  no later than `2 ^ (p - 1)`.

From these, the primes come in increasing order, `p` follows exactly `2 ^ (p - 1)`, and after `p`
the driver is `2` and the least unused even number is `2 * p` (each `2 * q` with `q < p` prime is
used right after `q`; `2 * p` can only be produced with a driver in `{2, p, 2p}`). The proof only
uses that the terms are distinct and minimal, which follows from the definition. -/

namespace OMA.R_oeis_a332878_R1_H2_R1
open OMA.S_oeis_a332878

/-- For an odd prime `p`, the first term with at least `p - 1` prime factors is `2 ^ (p - 1)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → p - 1 ≤ Omega (a n) →
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = 2 ^ (p - 1)

/-- For an odd prime `p`, every `2 * m` with `1 ≤ m < p`, `m` not an odd prime, is a term
at a position up to that of `2 ^ (p - 1)` (for `p = 3`, `2 * 2 = 2 ^ 2` itself). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ k : ℕ, 1 ≤ k → a k = 2 ^ (p - 1) →
    ∀ m : ℕ, 1 ≤ m → m < p → ¬ (m.Prime ∧ m ≠ 2) → ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = 2 * m

lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_stable (i : ℕ) :
    ∀ k, i ≤ k → (terms k).reverse.getD i 0 = (terms i).reverse.getD i 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by simp [terms_length]; omega), ih]

lemma getD_terms (i k : ℕ) (h : i ≤ k) : (terms k).reverse.getD i 0 = a (i + 1) := by
  rw [terms_stable i k h, a, Nat.add_sub_cancel, terms_stable i (i + 1) (by omega)]

lemma a_succ_succ (k : ℕ) : a (k + 2) = next (terms k) := by
  rw [← getD_terms (k + 1) (k + 1) le_rfl, terms, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by simp [terms_length])]
  simp [terms_length]

lemma a_one : a 1 = 1 := by
  simp [a, terms]

lemma head_terms (k : ℕ) : (terms k).headD 0 = a (k + 1) := by
  cases k with
  | zero => simp [terms, a_one]
  | succ k => simp [terms, a_succ_succ]

lemma mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ a i = m := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i ≤ k := by simp [terms_length] at hi; omega
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [← getD_terms i k hi', List.getD_eq_getElem _ _ hi]
  · rintro ⟨i, h1, h2, rfl⟩
    have hi : i - 1 < (terms k).reverse.length := by simp [terms_length]; omega
    refine ⟨i - 1, hi, ?_⟩
    rw [← List.getD_eq_getElem _ 0 hi, getD_terms (i - 1) k (by omega)]
    congr 1; omega

lemma next_spec (l : List ℕ) :
    0 < next l ∧ next l ∉ l ∧ (1 + Omega (l.headD 0)) ∣ next l ∧
      ∀ m, 0 < m → m ∉ l → (1 + Omega (l.headD 0)) ∣ m → next l ≤ m := by
  set d := 1 + Omega (l.headD 0)
  have hne : ({m | 0 < m ∧ m ∉ l ∧ d ∣ m} : Set ℕ).Nonempty := by
    refine ⟨d * (l.sum + 1), ?_, ?_, dvd_mul_right _ _⟩
    · positivity
    · intro hm
      have h1 := List.le_sum_of_mem hm
      have h2 : l.sum + 1 ≤ d * (l.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun m h1 h2 h3 => Nat.sInf_le ⟨h1, h2, h3⟩⟩

/-- The interface: positivity, freshness, divisibility and minimality, in terms of `a`. -/
lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases k with
  | zero => simp [a_one]
  | succ k => rw [a_succ_succ]; exact (next_spec _).1

lemma a_dvd (n : ℕ) (hn : 1 ≤ n) : (1 + Omega (a n)) ∣ a (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_succ_succ, ← head_terms]; exact (next_spec _).2.2.1

lemma a_fresh (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) : a i ≠ a (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro h
  apply (next_spec (terms k)).2.1
  rw [← a_succ_succ, mem_terms]
  exact ⟨i, hi1, hi2, h⟩

lemma a_min (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 0 < m) (hd : (1 + Omega (a n)) ∣ m)
    (hf : ∀ i, 1 ≤ i → i ≤ n → a i ≠ m) : a (n + 1) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_succ_succ]
  refine (next_spec (terms k)).2.2.2 m hm ?_ (by rw [head_terms]; exact hd)
  rw [mem_terms]
  rintro ⟨i, h1, h2, h3⟩
  exact hf i h1 h2 h3

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact a_fresh (j - 1) (by omega) i hi (by omega) (by rw [h]; congr 1; omega)
  · exact a_fresh (i - 1) (by omega) j hj (by omega) (by rw [← h]; congr 1; omega)

/-! Facts about `Omega`. -/

lemma Omega_eq_cardFactors (m : ℕ) : Omega m = ArithmeticFunction.cardFactors m := by
  rw [ArithmeticFunction.cardFactors_apply]; rfl

lemma Omega_eq_zero {m : ℕ} (hm : 0 < m) (h : Omega m = 0) : m = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hmem : p ∈ m.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hpd⟩
  unfold Omega at h
  rw [List.length_eq_zero_iff.mp h] at hmem
  simp at hmem

lemma Omega_prime {p : ℕ} (hp : p.Prime) : Omega p = 1 := by
  simp [Omega, Nat.primeFactorsList_prime hp]

lemma prime_of_Omega_eq_one {m : ℕ} (h : Omega m = 1) : m.Prime := by
  rw [Omega_eq_cardFactors] at h
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h

lemma Omega_two_pow (j : ℕ) : Omega (2 ^ j) = j := by
  simp [Omega, Nat.prime_two.primeFactorsList_pow]

/-! Small terms. -/

lemma a_two : a 2 = 2 := by
  have h1 : a 2 ≤ 2 := a_min 1 le_rfl 2 (by norm_num) (by simp [a_one, Omega])
    (fun i hi1 hi2 => by obtain rfl : i = 1 := by omega
                         simp [a_one])
  have h2 : a 1 ≠ a 2 := a_fresh 1 le_rfl 1 le_rfl le_rfl
  have h3 := a_pos 2 (by norm_num)
  rw [a_one] at h2
  omega

lemma a_three : a 3 = 4 := by
  have hd : (1 + Omega (a 2)) = 2 := by rw [a_two, Omega_prime Nat.prime_two]
  have h1 : a 3 ≤ 4 := a_min 2 (by norm_num) 4 (by norm_num) (by rw [hd]; norm_num)
    (fun i hi1 hi2 => by
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · simp [a_one]
      · simp [a_two])
  have h2 : a 1 ≠ a 3 := a_fresh 2 (by norm_num) 1 le_rfl (by norm_num)
  have h2' : a 2 ≠ a 3 := a_fresh 2 (by norm_num) 2 (by norm_num) le_rfl
  have h3 : 1 + Omega (a 2) ∣ a 3 := a_dvd 2 (by norm_num)
  have h4 := a_pos 3 (by norm_num)
  rw [hd] at h3
  rw [a_one] at h2
  rw [a_two] at h2'
  obtain ⟨c, hc⟩ := h3
  omega

/-! The derivation. -/

/-- The term before an odd prime `p` has `p - 1` prime factors. -/
lemma Omega_before_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp2 : 2 < p)
    (h : a (n + 1) = p) : Omega (a n) = p - 1 := by
  have hd := a_dvd n hn
  rw [h] at hd
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · have h0 : Omega (a n) = 0 := by omega
    have := a_inj hn le_rfl (Omega_eq_zero (a_pos n hn) h0 |>.trans a_one.symm)
    subst this
    rw [a_two] at h; omega
  · omega

/-- After a term with `p - 1` prime factors, if `p` is still unused, comes `p`. -/
lemma prime_after {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hO : Omega (a n) = p - 1)
    (hf : ∀ i, 1 ≤ i → i ≤ n → a i ≠ p) : a (n + 1) = p := by
  have hd : 1 + Omega (a n) = p := by have := hp.two_le; omega
  have h1 := a_min n hn p hp.pos (by rw [hd]) hf
  have h2 := a_dvd n hn
  rw [hd] at h2
  have h3 := Nat.le_of_dvd (a_pos (n + 1) (by omega)) h2
  omega

theorem main : H1 → H2 → OMA.R_oeis_a332878_R1.H2 := by
  intro hF hE
  -- claim (c), forward direction
  have cfwd : ∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k → a k = p → a (k - 1) = 2 ^ (p - 1) := by
    intro p k hp hp2 hk hak
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hO := Omega_before_prime (by omega) hp hp2 hak
    obtain ⟨i, hi1, hin, hai⟩ := hF p hp hp2 n (by omega) hO.ge
    simp only [Nat.add_sub_cancel]
    rcases eq_or_lt_of_le hin with rfl | hlt
    · exact hai
    · exfalso
      have hOi : Omega (a i) = p - 1 := by rw [hai, Omega_two_pow]
      have := prime_after hi1 hp hOi (fun j hj1 hj2 hj => by
        have := a_inj hj1 (by omega : 1 ≤ n + 1) (hj.trans hak.symm); omega)
      have := a_inj (by omega : 1 ≤ i + 1) (by omega : 1 ≤ n + 1) (this.trans hak.symm)
      omega
  -- claim (c), backward direction
  have cbwd : ∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k → a (k - 1) = 2 ^ (p - 1) → a k = p := by
    intro p k hp hp2 hk hak
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hak
    refine prime_after (by omega) hp (by rw [hak, Omega_two_pow]) ?_
    intro j hj1 hjn hj
    have hj2 : 2 ≤ j := by
      by_contra h
      obtain rfl : j = 1 := by omega
      rw [a_one] at hj; omega
    have := cfwd p j hp hp2 hj2 hj
    have := a_inj (by omega) (by omega) (this.trans hak.symm)
    omega
  -- claim (b)
  have cord : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j := by
    intro i j hi hj hpi hpj hlt
    by_contra hji
    push Not at hji
    rcases eq_or_lt_of_le hji with rfl | hji
    · omega
    have hj2 : 2 ≤ j := by
      by_contra h
      obtain rfl : j = 1 := by omega
      rw [a_one] at hpj; exact Nat.not_prime_one hpj
    rcases (show a i = 2 ∨ 2 < a i by have := hpi.two_le; omega) with h2 | h2
    · have := a_inj hi (by norm_num) (h2.trans a_two.symm)
      omega
    · have hqi := cfwd (a j) j hpj (by omega) hj2 rfl
      obtain ⟨i', hi'1, hi'2, hi'3⟩ := hF (a i) hpi h2 (j - 1) (by omega)
        (by rw [hqi, Omega_two_pow]; omega)
      have hpi' := cfwd (a i) i hpi h2 (by omega) rfl
      have := a_inj hi'1 (by omega) (hi'3.trans hpi'.symm)
      omega
  -- claim (d), by strong induction on the position
  have csucc : ∀ k p : ℕ, p.Prime → 2 < p → 2 ≤ k → a k = p → a (k + 1) = 2 * p := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro p hp hp2 hk hak
    have hpred := cfwd p k hp hp2 hk hak
    have hd : 1 + Omega (a k) = 2 := by rw [hak, Omega_prime hp]
    -- every even number below `2 * p` is a term at a position `≤ k`
    have hbelow : ∀ m, 1 ≤ m → m < p → ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = 2 * m := by
      intro m hm1 hmp
      by_cases hq : m.Prime ∧ m ≠ 2
      · obtain ⟨i', hi'1, hi'2, hi'3⟩ := hF m hq.1 (by have := hq.1.two_le; omega) (k - 1)
          (by omega) (by rw [hpred, Omega_two_pow]; omega)
        have hqm := cbwd m (i' + 1) hq.1 (by have := hq.1.two_le; omega) (by omega)
          (by simpa using hi'3)
        have hne : i' + 1 ≠ k := by intro h; rw [h] at hqm; omega
        exact ⟨i' + 2, by omega, by omega,
          ih (i' + 1) (by omega) m hq.1 (by have := hq.1.two_le; omega) (by omega) hqm⟩
      · obtain ⟨i, hi1, hi2, hi3⟩ := hE p hp hp2 (k - 1) (by omega) hpred m hm1 hmp hq
        exact ⟨i, hi1, by omega, hi3⟩
    -- `2 * p` is not a term at a position `≤ k`
    have hfresh : ∀ i, 1 ≤ i → i ≤ k → a i ≠ 2 * p := by
      intro i hi1 hik hai
      have hi2 : 2 ≤ i := by
        by_contra h
        obtain rfl : i = 1 := by omega
        rw [a_one] at hai; omega
      have hik' : i ≠ k := by intro h; rw [h, hak] at hai; omega
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      have hdn := a_dvd n (by omega)
      rw [hai] at hdn
      -- the driver divides `2 * p`
      have hcases : 1 + Omega (a n) = 1 ∨ 1 + Omega (a n) = 2 ∨ p ∣ 1 + Omega (a n) := by
        by_cases hpd : p ∣ 1 + Omega (a n)
        · exact Or.inr (Or.inr hpd)
        · have hcop : Nat.Coprime (1 + Omega (a n)) p :=
            (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
          have h2 : 1 + Omega (a n) ∣ 2 := hcop.dvd_of_dvd_mul_right hdn
          rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      rcases hcases with h1 | h2 | h3
      · have h0 : Omega (a n) = 0 := by omega
        have := a_inj (by omega) le_rfl (Omega_eq_zero (a_pos n (by omega)) h0 |>.trans a_one.symm)
        subst this
        rw [a_two] at hai; omega
      · have hO : Omega (a n) = 1 := by omega
        have hqn := prime_of_Omega_eq_one hO
        rcases (show a n = 2 ∨ 2 < a n by have := hqn.two_le; omega) with hq2 | hq2
        · have := a_inj (by omega) (by norm_num) (hq2.trans a_two.symm)
          subst this
          rw [a_three] at hai; omega
        · have := ih n (by omega) (a n) hqn hq2 (by
            by_contra h
            obtain rfl : n = 1 := by omega
            rw [a_one] at hq2; omega) rfl
          rw [hai] at this
          have := a_inj (by omega) (by omega) ((Nat.eq_of_mul_eq_mul_left (by norm_num) this).symm.trans
            hak.symm)
          omega
      · have hpos : 0 < 1 + Omega (a n) := by omega
        have := Nat.le_of_dvd hpos h3
        obtain ⟨i', hi'1, hi'2, hi'3⟩ := hF p hp hp2 n (by omega) (by omega)
        have := a_inj hi'1 (by omega) (hi'3.trans hpred.symm)
        omega
    have hle := a_min k (by omega) (2 * p) (by omega) (by rw [hd]; exact dvd_mul_right _ _) hfresh
    have hev := a_dvd k (by omega)
    rw [hd] at hev
    obtain ⟨c, hc⟩ := hev
    by_contra hne
    have hlt : c < p := by omega
    have hc1 : 1 ≤ c := by have := a_pos (k + 1) (by omega); rw [hc] at this; omega
    obtain ⟨i, hi1, hi2, hi3⟩ := hbelow c hc1 hlt
    exact a_fresh k (by omega) i hi1 hi2 (hi3.trans hc.symm)
  exact ⟨cord, fun p k hp hp2 hk => ⟨cfwd p k hp hp2 hk, cbwd p k hp hp2 hk⟩, fun p k => csucc k p⟩

end OMA.R_oeis_a332878_R1_H2_R1
