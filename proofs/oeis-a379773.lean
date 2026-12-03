import OMAStatements.S_oeis_a379773

/-!
Disproof of `OMA.S_oeis_a379773.main`.

Because `InA378767 0` holds (`¬ IsPrimePow 0` and `2 ^ 3 ∣ 0`), `IsRecord 0` holds with `count 0 = 0`.
Together with the 68 positive record setters up to `293388480000 = 2^9 * 3^5 * 5^4 * 7^3 * 11`,
we have `Nat.count IsRecord 293388480000 = 68` and `IsRecord 293388480000`, so
`a 69 = Nat.nth IsRecord 68 = 293388480000`. Since `11 ∣ 293388480000` and `¬ 11^2 ∣ 293388480000`,
`¬ InA286708 (a 69)`, contradicting `main 69 (by norm_num)`.

The proof has three self-contained parts:
1. Closed-form formula for `count k` (`k > 0`) in terms of the prime exponents of `k`.
2. Minimal-representative (rearrangement) bound showing every `k > 0` with `InA378767 k` and
   `k ≤ 293388480000` has a canonical representative `evalPrimes L ≤ k` with `L.length ≤ 11` and
   the same `count`.
3. Kernel-verified DFS domination over all 3,465 canonical exponent lists up to `293388480000`,
   characterizing `{k | k ≤ 293388480000 ∧ IsRecord k}` exactly.
-/

namespace OMA.A379773Disproof

open OMA.S_oeis_a379773

def BOUND : ℕ := 293388480000
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
def smallPrimes12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
def remPrimes : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31]

def zipPow (ps es : List ℕ) : ℕ := (List.zipWith (· ^ ·) ps es).prod
def evalPrimes (L : List ℕ) : ℕ := zipPow smallPrimes L

def formulaCount (L : List ℕ) : ℕ :=
  L.prod + (L.map (· / 2)).prod - (L.map (· - 1)).prod - (L.map (fun e => e / 2 + 1)).prod

/-! ### Part 1: Closed-form formula for `count k` -/

private lemma rad_dvd_iff {d q : ℕ} :
    rad d ∣ q ↔ ∀ p ∈ d.primeFactors, p ∣ q := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
  · intro h
    unfold rad
    exact Finset.prod_primes_dvd q (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h

private lemma factorization_add_div {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) (p : ℕ) :
    d.factorization p + (k / d).factorization p = k.factorization p := by
  have hd0 : d ≠ 0 := by
    intro h0; subst h0; simp at hd; omega
  have hq0 : k / d ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hd
    rw [h0, mul_zero] at this
    omega
  have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd
  have hf := Nat.factorization_mul hd0 hq0
  rw [hmul] at hf
  simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hf) p |>.symm

private lemma rad_dvd_div_iff {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) :
    rad d ∣ k / d ↔ ∀ p ∈ k.primeFactors, d.factorization p < k.factorization p := by
  have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd; omega
  have hq0 : k / d ≠ 0 := by
    intro h0; have := Nat.mul_div_cancel' hd; rw [h0, mul_zero] at this; omega
  rw [rad_dvd_iff]
  constructor
  · intro h p hp
    have hkp : 0 < k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    by_cases hdp : d.factorization p = 0
    · omega
    · have hp_d : p ∈ d.primeFactors := Finsupp.mem_support_iff.mpr hdp
      have hp_dvd_q : p ∣ k / d := h p hp_d
      have hqp : 0 < (k / d).factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hq0 hp_dvd_q
      have hsum := factorization_add_div hk hd p
      omega
  · intro h p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_k : p ∈ k.primeFactors :=
      Nat.primeFactors_mono hd (Nat.ne_of_gt hk) hp
    have hlt := h p hp_k
    have hsum := factorization_add_div hk hd p
    have hqp : 0 < (k / d).factorization p := by omega
    exact (Nat.Prime.dvd_iff_one_le_factorization hp_prime hq0).mpr hqp

private lemma rad_div_dvd_iff {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) :
    rad (k / d) ∣ d ↔ ∀ p ∈ k.primeFactors, 0 < d.factorization p := by
  have hq_dvd : k / d ∣ k := Nat.div_dvd_of_dvd hd
  have hdiv : k / (k / d) = d := Nat.div_div_self hd (Nat.ne_of_gt hk)
  have hiff := rad_dvd_div_iff hk hq_dvd
  rw [hdiv] at hiff
  rw [hiff]
  constructor <;> intro h p hp <;> have hsum := factorization_add_div hk hd p <;>
    have hlt := h p hp <;> omega

private abbrev condG (k d : ℕ) : Prop :=
  Nat.gcd d (k / d) ≠ 1 ∧ Nat.gcd d (k / d) ≠ d ∧ Nat.gcd d (k / d) ≠ k / d

private abbrev condA (k d : ℕ) : Prop :=
  rad d ∣ k / d ∧ ¬ rad (k / d) ∣ d

private abbrev condB (k d : ℕ) : Prop :=
  rad (k / d) ∣ d ∧ ¬ rad d ∣ k / d

private lemma count_eq_card_T {k : ℕ} :
    count k = (k.divisors.filter (fun d => condG k d ∧ condA k d)).card := by
  unfold count
  refine Finset.card_bij
    (fun d _ => if condA k d then d else k / d)
    (fun d hd => ?_)
    (fun d1 hd1 d2 hd2 heq => ?_)
    (fun d hd => ?_)
  · simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hd_dvd, hk0⟩, hlt, h1, h2, h3, hAB⟩
    by_cases hA : condA k d
    · rw [if_pos hA]
      exact ⟨⟨hd_dvd, hk0⟩, ⟨h1, h2, h3⟩, hA⟩
    · rw [if_neg hA]
      have hB : condB k d := hAB.resolve_left hA
      have hdiv : k / (k / d) = d := Nat.div_div_self hd_dvd hk0
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hk0⟩, ?_, ?_⟩
      · unfold condG
        rw [hdiv, Nat.gcd_comm]
        exact ⟨h1, h3, h2⟩
      · unfold condA
        rw [hdiv]
        exact hB
  · simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    rcases hd1 with ⟨⟨hd1_dvd, hk0⟩, hlt1, _, _, _, hAB1⟩
    rcases hd2 with ⟨⟨hd2_dvd, _⟩, hlt2, _, _, _, hAB2⟩
    by_cases hA1 : condA k d1 <;> by_cases hA2 : condA k d2
    · rw [if_pos hA1, if_pos hA2] at heq; exact heq
    · rw [if_pos hA1, if_neg hA2] at heq
      have hdiv2 : k / (k / d2) = d2 := Nat.div_div_self hd2_dvd hk0
      have : k / d1 = d2 := by rw [heq, hdiv2]
      omega
    · rw [if_neg hA1, if_pos hA2] at heq
      have hdiv1 : k / (k / d1) = d1 := Nat.div_div_self hd1_dvd hk0
      have : k / d2 = d1 := by rw [← heq, hdiv1]
      omega
    · rw [if_neg hA1, if_neg hA2] at heq
      have hdiv1 : k / (k / d1) = d1 := Nat.div_div_self hd1_dvd hk0
      have hdiv2 : k / (k / d2) = d2 := Nat.div_div_self hd2_dvd hk0
      rw [← hdiv1, heq, hdiv2]
  · simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hd_dvd, hk0⟩, ⟨h1, h2, h3⟩, hA⟩
    have hne : d ≠ k / d := by
      intro heq
      rcases hA with ⟨hr1, hr2⟩
      rw [← heq] at hr1 hr2
      exact hr2 hr1
    by_cases hlt : d < k / d
    · refine ⟨d, ?_, by simp [hA]⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hd_dvd, hk0⟩, hlt, h1, h2, h3, Or.inl hA⟩
    · have hgt : k / d < d := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
      have hdiv : k / (k / d) = d := Nat.div_div_self hd_dvd hk0
      have hB : condB k (k / d) := by unfold condB; rw [hdiv]; exact hA
      have hnotA : ¬ condA k (k / d) := by
        intro hAk; exact hAk.2 hB.1
      refine ⟨k / d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hk0⟩, ?_, ?_, ?_, ?_, Or.inr hB⟩
        · rw [hdiv]; exact hgt
        · rw [hdiv, Nat.gcd_comm]; exact h1
        · rw [hdiv, Nat.gcd_comm]; exact h3
        · rw [hdiv, Nat.gcd_comm]; exact h2
      · simp [hnotA, hdiv]

private lemma mem_T_iff {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) :
    (condG k d ∧ condA k d) ↔
      (∀ p ∈ k.primeFactors, d.factorization p < k.factorization p) ∧
      (∃ p ∈ k.primeFactors, d.factorization p = 0) ∧
      (∃ p ∈ k.primeFactors, k.factorization p < 2 * d.factorization p) := by
  have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd; omega
  have hq0 : k / d ≠ 0 := by
    intro h0; have := Nat.mul_div_cancel' hd; rw [h0, mul_zero] at this; omega
  have hq_dvd : k / d ∣ k := Nat.div_dvd_of_dvd hd
  constructor
  · rintro ⟨⟨_, hg2, _⟩, hA1, hA2⟩
    have hlt : ∀ p ∈ k.primeFactors, d.factorization p < k.factorization p :=
      (rad_dvd_div_iff hk hd).mp hA1
    have hex0 : ∃ p ∈ k.primeFactors, d.factorization p = 0 := by
      rw [rad_div_dvd_iff hk hd] at hA2
      push Not at hA2
      rcases hA2 with ⟨p, hp, hle⟩
      exact ⟨p, hp, Nat.eq_zero_of_le_zero hle⟩
    have hndvd : ¬ d ∣ k / d := by
      intro hdvd
      exact hg2 (Nat.gcd_eq_left hdvd)
    rw [← Nat.factorization_le_iff_dvd hd0 hq0] at hndvd
    have hex2 : ∃ p ∈ k.primeFactors, k.factorization p < 2 * d.factorization p := by
      rw [Finsupp.le_def] at hndvd
      push Not at hndvd
      rcases hndvd with ⟨p, hp⟩
      have hdp : d.factorization p ≠ 0 := by omega
      have hp_k : p ∈ k.primeFactors :=
        Nat.primeFactors_mono hd (Nat.ne_of_gt hk) (Finsupp.mem_support_iff.mpr hdp)
      have hsum := factorization_add_div hk hd p
      exact ⟨p, hp_k, by omega⟩
    exact ⟨hlt, hex0, hex2⟩
  · rintro ⟨hlt, ⟨p0, hp0, hdp0⟩, ⟨p1, hp1, hdp1⟩⟩
    have hA1 : rad d ∣ k / d := (rad_dvd_div_iff hk hd).mpr hlt
    have hA2 : ¬ rad (k / d) ∣ d := by
      rw [rad_div_dvd_iff hk hd]
      intro hall
      have := hall p0 hp0
      omega
    have hg3 : Nat.gcd d (k / d) ≠ k / d := by
      intro heq
      have hqd : k / d ∣ d := Nat.gcd_eq_right_iff_dvd.mp heq
      have hle := (Nat.factorization_le_iff_dvd hq0 hd0).mpr hqd p0
      have hsum := factorization_add_div hk hd p0
      have hkp0 : 0 < k.factorization p0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp0)
      omega
    have hg2 : Nat.gcd d (k / d) ≠ d := by
      intro heq
      have hdq : d ∣ k / d := Nat.gcd_eq_left_iff_dvd.mp heq
      have hle := (Nat.factorization_le_iff_dvd hd0 hq0).mpr hdq p1
      have hsum := factorization_add_div hk hd p1
      omega
    have hg1 : Nat.gcd d (k / d) ≠ 1 := by
      have hp1_prime : p1.Prime := Nat.prime_of_mem_primeFactors hp1
      have hlt1 := hlt p1 hp1
      have hsum1 := factorization_add_div hk hd p1
      have hp1_d : p1 ∣ d :=
        (Nat.Prime.dvd_iff_one_le_factorization hp1_prime hd0).mpr (by omega)
      have hp1_q : p1 ∣ k / d :=
        (Nat.Prime.dvd_iff_one_le_factorization hp1_prime hq0).mpr (by omega)
      have hp1_g : p1 ∣ Nat.gcd d (k / d) := Nat.dvd_gcd hp1_d hp1_q
      intro h1
      rw [h1] at hp1_g
      exact hp1_prime.not_dvd_one hp1_g
    exact ⟨⟨hg1, hg2, hg3⟩, hA1, hA2⟩

private lemma count_eq_formula {k : ℕ} (hk : 0 < k) :
    count k + (∏ p ∈ k.primeFactors, (k.factorization p - 1)) +
      (∏ p ∈ k.primeFactors, (k.factorization p / 2 + 1)) =
    (∏ p ∈ k.primeFactors, k.factorization p) +
      (∏ p ∈ k.primeFactors, (k.factorization p / 2)) := by
  let P := k.primeFactors
  let e : ℕ → ℕ := fun p => k.factorization p
  let U := P.pi (fun p => Finset.range (e p))
  let U1 := P.pi (fun p => Finset.Ico 1 (e p))
  let U2 := P.pi (fun p => Finset.range (e p / 2 + 1))
  have hT_card : count k = (U \ (U1 ∪ U2)).card := by
    rw [count_eq_card_T]
    refine Finset.card_bij
      (fun d _ => fun p _ => d.factorization p)
      (fun d hd => ?_)
      (fun d1 hd1 d2 hd2 heq => ?_)
      (fun g hg => ?_)
    · simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hGA⟩
      rw [mem_T_iff hk hd_dvd] at hGA
      rcases hGA with ⟨hlt, ⟨p0, hp0, hdp0⟩, ⟨p1, hp1, hdp1⟩⟩
      simp only [Finset.mem_sdiff, Finset.mem_union, U, U1, U2, Finset.mem_pi, Finset.mem_range,
        Finset.mem_Ico]
      refine ⟨fun p hp => hlt p hp, ?_⟩
      rintro (h1 | h2)
      · have := (h1 p0 hp0).1; omega
      · have := h2 p1 hp1; dsimp only [e] at this; omega
    · simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have hd1_0 : d1 ≠ 0 := by intro h0; subst h0; simp at hd1
      have hd2_0 : d2 ≠ 0 := by intro h0; subst h0; simp at hd2
      refine Nat.eq_of_factorization_eq hd1_0 hd2_0 (fun p => ?_)
      by_cases hp : p ∈ P
      · exact congrFun (congrFun heq p) hp
      · have h1 : d1.factorization p = 0 := by
          by_contra hne
          exact hp (Nat.primeFactors_mono hd1.1.1 (Nat.ne_of_gt hk) (Finsupp.mem_support_iff.mpr hne))
        have h2 : d2.factorization p = 0 := by
          by_contra hne
          exact hp (Nat.primeFactors_mono hd2.1.1 (Nat.ne_of_gt hk) (Finsupp.mem_support_iff.mpr hne))
        rw [h1, h2]
    · simp only [Finset.mem_sdiff, Finset.mem_union, U, U1, U2, Finset.mem_pi, Finset.mem_range,
        Finset.mem_Ico] at hg
      rcases hg with ⟨hgU, hgNot⟩
      push Not at hgNot
      rcases hgNot with ⟨⟨p0, hp0, hp0_bad⟩, ⟨p1, hp1, hp1_bad⟩⟩
      let d : ℕ := ∏ x ∈ P.attach, x.1 ^ g x.1 x.2
      have hd_pos : 0 < d := by
        refine Finset.prod_pos (fun x _ => ?_)
        exact pow_pos (Nat.prime_of_mem_primeFactors x.2).pos _
      have hd_fac : ∀ p, d.factorization p = if hp : p ∈ P then g p hp else 0 := by
        intro p
        have hnz : ∀ x ∈ P.attach, x.1 ^ g x.1 x.2 ≠ 0 := fun x _ =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors x.2).ne_zero
        have hf := Nat.factorization_prod hnz
        change (∏ x ∈ P.attach, x.1 ^ g x.1 x.2).factorization p = _
        rw [hf, Finsupp.finsetSum_apply]
        have hterm : ∀ x ∈ P.attach, (x.1 ^ g x.1 x.2).factorization p = if x.1 = p then g x.1 x.2 else 0 := by
          intro x _
          rw [(Nat.prime_of_mem_primeFactors x.2).factorization_pow, Finsupp.single_apply]
        rw [Finset.sum_congr rfl hterm]
        by_cases hp : p ∈ P
        · rw [dif_pos hp]
          rw [Finset.sum_eq_single ⟨p, hp⟩]
          · simp
          · intro x _ hne
            have hne1 : x.1 ≠ p := fun h => hne (Subtype.ext h)
            simp [hne1]
          · intro hmem; exact (hmem (Finset.mem_attach _ _)).elim
        · rw [dif_neg hp]
          refine Finset.sum_eq_zero (fun x _ => ?_)
          have hne1 : x.1 ≠ p := fun h => hp (h ▸ x.2)
          simp [hne1]
      have hd_dvd : d ∣ k := by
        rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hd_pos) (Nat.ne_of_gt hk)]
        intro p
        rw [hd_fac p]
        split_ifs with hp
        · exact le_of_lt (hgU p hp)
        · exact Nat.zero_le _
      refine ⟨d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨hd_dvd, Nat.ne_of_gt hk⟩, (mem_T_iff hk hd_dvd).mpr ?_⟩
        refine ⟨fun p hp => by rw [hd_fac p, dif_pos hp]; exact hgU p hp, ?_, ?_⟩
        · refine ⟨p0, hp0, ?_⟩
          rw [hd_fac p0, dif_pos hp0]
          have hlt0 := hgU p0 hp0
          dsimp only [e] at hlt0 hp0_bad
          omega
        · refine ⟨p1, hp1, ?_⟩
          rw [hd_fac p1, dif_pos hp1]
          dsimp only [e] at hp1_bad
          omega
      · funext p hp
        rw [hd_fac p, dif_pos hp]
  have hU1_sub : U1 ⊆ U := by
    intro f hf
    simp only [U, U1, Finset.mem_pi, Finset.mem_Ico, Finset.mem_range] at hf ⊢
    exact fun p hp => (hf p hp).2
  have hU2_sub : U2 ⊆ U := by
    intro f hf
    simp only [U, U2, Finset.mem_pi, Finset.mem_range] at hf ⊢
    intro p hp
    have hkp : 0 < e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have := hf p hp
    omega
  have hU12_sub : U1 ∪ U2 ⊆ U := Finset.union_subset hU1_sub hU2_sub
  have hU12_inter : U1 ∩ U2 = P.pi (fun p => Finset.Ico 1 (e p / 2 + 1)) := by
    ext f
    simp only [Finset.mem_inter, U1, U2, Finset.mem_pi, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩ p hp
      exact ⟨(h1 p hp).1, h2 p hp⟩
    · intro h
      refine ⟨fun p hp => ⟨(h p hp).1, ?_⟩, fun p hp => (h p hp).2⟩
      have hkp : 0 < e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have := (h p hp).2
      omega
  have hsdiff : (U \ (U1 ∪ U2)).card + (U1 ∪ U2).card = U.card :=
    Finset.card_sdiff_add_card_eq_card hU12_sub
  have hunion : (U1 ∪ U2).card + (U1 ∩ U2).card = U1.card + U2.card :=
    Finset.card_union_add_card_inter U1 U2
  have hU_card : U.card = ∏ p ∈ P, e p := by simp [U, Finset.card_pi]
  have hU1_card : U1.card = ∏ p ∈ P, (e p - 1) := by simp [U1, Finset.card_pi]
  have hU2_card : U2.card = ∏ p ∈ P, (e p / 2 + 1) := by simp [U2, Finset.card_pi]
  have hUi_card : (U1 ∩ U2).card = ∏ p ∈ P, (e p / 2) := by
    rw [hU12_inter]
    simp [Finset.card_pi]
  dsimp only [P, e] at hU_card hU1_card hU2_card hUi_card
  omega

private lemma count_eq_formulaCount {k : ℕ} (hk : 0 < k) {L : List ℕ}
    (hL : L.Perm (k.primeFactors.toList.map k.factorization)) :
    count k = formulaCount L := by
  have hform := count_eq_formula hk
  have hprod : ∀ f : ℕ → ℕ, (L.map f).prod = ∏ p ∈ k.primeFactors, f (k.factorization p) := by
    intro f
    rw [(hL.map f).prod_eq, List.map_map]
    simp [Function.comp_def]
  have h1 : L.prod = ∏ p ∈ k.primeFactors, k.factorization p := by
    simpa [List.map_id] using hprod id
  have h2 := hprod (· / 2)
  have h3 := hprod (· - 1)
  have h4 := hprod (fun e => e / 2 + 1)
  unfold formulaCount
  omega

/-! ### Part 2: Small primes, factorization of `zipPow`, and rearrangement bound -/

private lemma smallPrimes12_gap :
    ∀ i : Fin 11, ∀ q : ℕ,
      smallPrimes12[i.1]'(by simp [smallPrimes12]; omega) < q →
      q < smallPrimes12[i.1 + 1]'(by simp [smallPrimes12]; omega) → ¬ q.Prime := by
  intro i q h1 h2
  fin_cases i <;> simp [smallPrimes12] at h1 h2 <;> interval_cases q <;> decide

private lemma prime_ge_smallPrimes12 {ps : List ℕ}
    (hsorted : ps.Pairwise (· < ·)) (hprime : ∀ p ∈ ps, p.Prime) :
    ∀ i (hi : i < ps.length) (hi12 : i < 12),
      smallPrimes12[i]'(by simp [smallPrimes12]; omega) ≤ ps[i] := by
  intro i
  induction i with
  | zero =>
    intro hi _
    have hp : ps[0].Prime := hprime ps[0] (List.getElem_mem hi)
    exact hp.two_le
  | succ j ih =>
    intro hi hi12
    have hj : j < ps.length := by omega
    have hj12 : j < 12 := by omega
    have hprev := ih hj hj12
    have hlt : ps[j] < ps[j + 1] := List.pairwise_iff_getElem.mp hsorted j (j + 1) hj hi (by omega)
    have hgt : smallPrimes12[j]'(by simp [smallPrimes12]; omega) < ps[j + 1] := lt_of_le_of_lt hprev hlt
    have hp : ps[j + 1].Prime := hprime ps[j + 1] (List.getElem_mem hi)
    by_contra hnot
    push Not at hnot
    exact smallPrimes12_gap ⟨j, by omega⟩ ps[j + 1] hgt hnot hp

private lemma list_prod_le_prod_of_le :
    ∀ {l1 l2 : List ℕ}, l1.length = l2.length →
      (∀ i (hi1 : i < l1.length) (hi2 : i < l2.length), l1[i] ≤ l2[i]) →
      l1.prod ≤ l2.prod
  | [], [], _, _ => le_rfl
  | a :: l1, b :: l2, hlen, hle => by
    simp only [List.prod_cons]
    refine Nat.mul_le_mul (hle 0 (by simp) (by simp)) ?_
    refine list_prod_le_prod_of_le (by simpa using hlen) (fun i hi1 hi2 => ?_)
    exact hle (i + 1) (by simp; omega) (by simp; omega)

private lemma primeFactors_card_le_eleven {k : ℕ} (hk : 0 < k) (hkb : k ≤ BOUND) :
    k.primeFactors.card ≤ 11 := by
  by_contra hgt
  push Not at hgt
  let ps := k.primeFactors.sort (· ≤ ·)
  have hlen : ps.length = k.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hnodup : ps.Nodup := Finset.sort_nodup k.primeFactors (· ≤ ·)
  have hle_pw : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort k.primeFactors (· ≤ ·)
  have hlt_pw : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle_pw ⊢
    intro i j hi hj hij
    have hle := hle_pw i j hi hj hij
    have hne : ps[i] ≠ ps[j] := fun heq => by
      have hval : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
      omega
    exact lt_of_le_of_ne hle hne
  have hprime : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have h12_le : smallPrimes12.prod ≤ (ps.take 12).prod := by
    refine list_prod_le_prod_of_le (by simp [smallPrimes12]; omega) (fun i hi1 hi2 => ?_)
    have hi12 : i < 12 := by simpa [smallPrimes12] using hi1
    simp only [List.getElem_take]
    exact prime_ge_smallPrimes12 hlt_pw hprime i (by omega) hi12
  have htake_le : (ps.take 12).prod ≤ ps.prod := by
    have hsp := List.take_append_drop 12 ps
    have hdrop_pos : 1 ≤ (ps.drop 12).prod := by
      refine List.one_le_prod (fun x hx => ?_)
      exact (hprime x (List.mem_of_mem_drop hx)).one_le
    calc (ps.take 12).prod = (ps.take 12).prod * 1 := (mul_one _).symm
      _ ≤ (ps.take 12).prod * (ps.drop 12).prod := Nat.mul_le_mul_left _ hdrop_pos
      _ = (ps.take 12 ++ ps.drop 12).prod := (List.prod_append).symm
      _ = ps.prod := by rw [hsp]
  have hps_eq_rad : ps.prod = rad k := by
    unfold rad
    rw [← Finset.prod_toList]
    have hperm : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    exact hperm.prod_eq
  have hrad_le_k : rad k ≤ k := by
    refine Nat.le_of_dvd hk ?_
    exact rad_dvd_iff.mpr (fun p hp => Nat.dvd_of_mem_primeFactors hp)
  have hval : smallPrimes12.prod = 7420738134810 := by decide
  unfold BOUND at hkb
  omega

private lemma pow_swap_le {p q a b : ℕ} (hpq : p ≤ q) (hab : a ≤ b) :
    p ^ b * q ^ a ≤ p ^ a * q ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, pow_add]
  have hpd : p ^ d ≤ q ^ d := Nat.pow_le_pow_left hpq d
  calc p ^ a * p ^ d * q ^ a = p ^ d * (p ^ a * q ^ a) := by ring
    _ ≤ q ^ d * (p ^ a * q ^ a) := Nat.mul_le_mul_right _ hpd
    _ = p ^ a * (q ^ a * q ^ d) := by ring

private lemma zipPow_orderedInsert_le :
    ∀ (es ps : List ℕ) (p a : ℕ),
      (p :: ps).Pairwise (· ≤ ·) → ps.length = es.length →
      zipPow (p :: ps) (List.orderedInsert (· ≥ ·) a es) ≤ p ^ a * zipPow ps es
  | [], [], p, a, _, _ => by simp [zipPow, List.orderedInsert]
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | b :: bs, q :: qs, p, a, hpw, hlen => by
    simp only [List.orderedInsert]
    by_cases hab : a ≥ b
    · simp only [hab, ↓reduceIte, zipPow, List.zipWith_cons_cons, List.prod_cons]
      exact le_rfl
    · simp only [hab, ↓reduceIte]
      have hpw_tail : (q :: qs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have hpq : p ≤ q := (List.pairwise_cons.mp hpw).1 q (List.mem_cons_self ..)
      have hlen' : qs.length = bs.length := by simpa using hlen
      have ih := zipPow_orderedInsert_le bs qs q a hpw_tail hlen'
      have hle_ab : a ≤ b := Nat.le_of_not_ge hab
      change p ^ b * zipPow (q :: qs) (List.orderedInsert (· ≥ ·) a bs) ≤
        p ^ a * (q ^ b * zipPow qs bs)
      calc p ^ b * zipPow (q :: qs) (List.orderedInsert (· ≥ ·) a bs)
          ≤ p ^ b * (q ^ a * zipPow qs bs) := Nat.mul_le_mul_left _ ih
        _ = (p ^ b * q ^ a) * zipPow qs bs := by ring
        _ ≤ (p ^ a * q ^ b) * zipPow qs bs := Nat.mul_le_mul_right _ (pow_swap_le hpq hle_ab)
        _ = p ^ a * (q ^ b * zipPow qs bs) := by ring

private lemma zipPow_insertionSort_le :
    ∀ (es ps : List ℕ), ps.Pairwise (· ≤ ·) → ps.length = es.length →
      zipPow ps (es.insertionSort (· ≥ ·)) ≤ zipPow ps es
  | [], [], _, _ => le_rfl
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen
  | a :: as, p :: ps, hpw, hlen => by
    have hpw' : ps.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hlen' : ps.length = as.length := by simpa using hlen
    have hsort_len : (as.insertionSort (· ≥ ·)).length = as.length :=
      (List.perm_insertionSort (· ≥ ·) as).length_eq
    have ih := zipPow_insertionSort_le as ps hpw' hlen'
    change zipPow (p :: ps) (List.orderedInsert (· ≥ ·) a (as.insertionSort (· ≥ ·))) ≤
      p ^ a * zipPow ps as
    calc zipPow (p :: ps) (List.orderedInsert (· ≥ ·) a (as.insertionSort (· ≥ ·)))
        ≤ p ^ a * zipPow ps (as.insertionSort (· ≥ ·)) :=
          zipPow_orderedInsert_le (as.insertionSort (· ≥ ·)) ps p a hpw (by omega)
      _ ≤ p ^ a * zipPow ps as := Nat.mul_le_mul_left _ ih

private lemma evalPrimes_le_zipPow {ps L : List ℕ}
    (hlen : ps.length = L.length) (hL11 : L.length ≤ 11)
    (hle : ∀ i (hi : i < ps.length), smallPrimes[i]'(by simp [smallPrimes]; omega) ≤ ps[i]) :
    evalPrimes L ≤ zipPow ps L := by
  unfold evalPrimes zipPow
  refine list_prod_le_prod_of_le (by simp [smallPrimes]; omega) (fun i hi1 hi2 => ?_)
  simp only [List.getElem_zipWith]
  have hi_ps : i < ps.length := by simp at hi2; omega
  exact Nat.pow_le_pow_left (hle i hi_ps) _

private lemma zipPow_factorization_props :
    ∀ (ps es : List ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime) →
      (hlen : ps.length = es.length) → (∀ e ∈ es, 1 ≤ e) →
      0 < zipPow ps es ∧
      (zipPow ps es).primeFactors = ps.toFinset ∧
      (∀ i (hi : i < ps.length), (zipPow ps es).factorization ps[i] = es[i]'(by omega))
  | [], [], _, _, _, _ => by simp [zipPow]
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | p :: ps, e :: es, hnodup, hprime, hlen, he1 => by
    have hnd' : ps.Nodup := (List.nodup_cons.mp hnodup).2
    have hp_not_mem : p ∉ ps := (List.nodup_cons.mp hnodup).1
    have hp_prime : p.Prime := hprime p (List.mem_cons_self ..)
    have hprime' : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    have hlen' : ps.length = es.length := by simpa using hlen
    have he_pos : 1 ≤ e := he1 e (List.mem_cons_self ..)
    have he1' : ∀ x ∈ es, 1 ≤ x := fun x hx => he1 x (List.mem_cons_of_mem e hx)
    obtain ⟨hm_pos, hm_pf, hm_fac⟩ := zipPow_factorization_props ps es hnd' hprime' hlen' he1'
    have hpe_pos : 0 < p ^ e := pow_pos hp_prime.pos e
    have hval : zipPow (p :: ps) (e :: es) = p ^ e * zipPow ps es := by
      simp [zipPow]
    rw [hval]
    refine ⟨Nat.mul_pos hpe_pos hm_pos, ?_, ?_⟩
    · rw [Nat.primeFactors_mul (Nat.ne_of_gt hpe_pos) (Nat.ne_of_gt hm_pos),
        Nat.primeFactors_pow p (by omega : e ≠ 0), hp_prime.primeFactors, hm_pf]
      simp
    · intro i hi
      rw [Nat.factorization_mul (Nat.ne_of_gt hpe_pos) (Nat.ne_of_gt hm_pos),
        Finsupp.add_apply, hp_prime.factorization_pow, Finsupp.single_apply]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, ↓reduceIte]
        have hm_p0 : (zipPow ps es).factorization p = 0 := by
          by_contra hne
          have : p ∈ (zipPow ps es).primeFactors := Finsupp.mem_support_iff.mpr hne
          rw [hm_pf, List.mem_toFinset] at this
          exact hp_not_mem this
        omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hne : p ≠ ps[j]'(by simpa using hi) := by
          intro heq
          exact hp_not_mem (heq ▸ List.getElem_mem (by simpa using hi))
        rw [if_neg hne, zero_add]
        exact hm_fac j (by simpa using hi)

private lemma smallPrimes_nodup : smallPrimes.Nodup := by decide
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma evalPrimes_props {L : List ℕ} (hL11 : L.length ≤ 11) (he1 : ∀ e ∈ L, 1 ≤ e) :
    0 < evalPrimes L ∧
    (evalPrimes L).primeFactors = (smallPrimes.take L.length).toFinset ∧
    count (evalPrimes L) = formulaCount L := by
  let ps := smallPrimes.take L.length
  have hps_len : ps.length = L.length := by simp [ps, smallPrimes]; omega
  have hps_nd : ps.Nodup := smallPrimes_nodup.sublist (List.take_sublist _ _)
  have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp => smallPrimes_prime p (List.mem_of_mem_take hp)
  have heq_zp : evalPrimes L = zipPow ps L := by
    unfold evalPrimes zipPow
    congr 1
    refine List.ext_getElem (by simp [ps, smallPrimes]; omega) (fun i h1 h2 => ?_)
    simp [ps]
  rw [heq_zp]
  obtain ⟨hpos, hpf, hfac⟩ := zipPow_factorization_props ps L hps_nd hps_pr hps_len he1
  refine ⟨hpos, hpf, ?_⟩
  refine count_eq_formulaCount hpos ?_
  have hperm_pf : (zipPow ps L).primeFactors.toList.Perm ps := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hps_nd).mpr (fun x => ?_)
    rw [Finset.mem_toList, hpf, List.mem_toFinset]
  have hmap_eq : ps.map (zipPow ps L).factorization = L := by
    refine List.ext_getElem (by simp [hps_len]) (fun i h1 h2 => ?_)
    simp only [List.getElem_map]
    exact hfac i (by simpa using h1)
  have hperm2 := (hperm_pf.map (zipPow ps L).factorization).symm
  rwa [hmap_eq] at hperm2

private lemma evalPrimes_inA378767 {L : List ℕ}
    (hL2 : 2 ≤ L.length) (hL11 : L.length ≤ 11) (he1 : ∀ e ∈ L, 1 ≤ e) (he0 : 3 ≤ L.head!) :
    InA378767 (evalPrimes L) := by
  rcases L with _ | ⟨e0, _ | ⟨e1, rest⟩⟩
  · simp at hL2
  · simp at hL2
  · simp only [List.head!_cons] at he0
    obtain ⟨hpos, hpf, _⟩ := evalPrimes_props hL11 he1
    have h2_mem : 2 ∈ (evalPrimes (e0 :: e1 :: rest)).primeFactors := by
      rw [hpf, List.mem_toFinset]
      simp [smallPrimes]
    have h3_mem : 3 ∈ (evalPrimes (e0 :: e1 :: rest)).primeFactors := by
      rw [hpf, List.mem_toFinset]
      simp [smallPrimes]
    constructor
    · intro hpp
      rcases hpp with ⟨p, m, hp, hm, hpm⟩
      have hp_nat : p.Prime := Nat.prime_iff.mpr hp
      have hpf_eq : (evalPrimes (e0 :: e1 :: rest)).primeFactors = {p} := by
        rw [← hpm, Nat.primeFactors_pow p (Nat.ne_of_gt hm), hp_nat.primeFactors]
      rw [hpf_eq] at h2_mem h3_mem
      simp only [Finset.mem_singleton] at h2_mem h3_mem
      omega
    · refine ⟨2, by omega, ?_⟩
      have heval : evalPrimes (e0 :: e1 :: rest) =
          2 ^ e0 * (3 ^ e1 * zipPow remPrimes rest) := by
        simp [evalPrimes, zipPow, smallPrimes, remPrimes]
      rw [heval]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 he0) _

private lemma exists_canonical_of_inA378767 {k : ℕ} (hk : 0 < k) (hkb : k ≤ BOUND)
    (hA : InA378767 k) :
    ∃ L : List ℕ,
      2 ≤ L.length ∧ L.length ≤ 11 ∧ L.Pairwise (· ≥ ·) ∧
      (∀ e ∈ L, 1 ≤ e) ∧ 3 ≤ L.head! ∧
      evalPrimes L ≤ k ∧ count k = formulaCount L ∧
      count (evalPrimes L) = count k ∧ InA378767 (evalPrimes L) := by
  have hk_card11 : k.primeFactors.card ≤ 11 := primeFactors_card_le_eleven hk hkb
  let ps := k.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = k.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hps_nd : ps.Nodup := Finset.sort_nodup k.primeFactors (· ≤ ·)
  have hps_le : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort k.primeFactors (· ≤ ·)
  have hps_lt : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hps_le ⊢
    intro i j hi hj hij
    refine lt_of_le_of_ne (hps_le i j hi hj hij) (fun heq => by
      have hval : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hps_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
      omega)
  have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  let es := ps.map k.factorization
  have : Std.Total (fun a b : ℕ => a ≥ b) := ⟨fun a b => Nat.le_total b a⟩
  have : IsTrans ℕ (fun a b : ℕ => a ≥ b) := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  let L := es.insertionSort (· ≥ ·)
  have hL_perm : L.Perm es := List.perm_insertionSort (· ≥ ·) es
  have hL_pw : L.Pairwise (· ≥ ·) := List.pairwise_insertionSort (· ≥ ·) es
  have hL_len : L.length = k.primeFactors.card := by
    rw [hL_perm.length_eq, List.length_map, hps_len]
  have hL_ge1 : ∀ e ∈ L, 1 ≤ e := by
    intro e he
    have he' : e ∈ es := hL_perm.subset he
    rcases List.mem_map.mp he' with ⟨p, hp, rfl⟩
    have hp_k : p ∈ k.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_k)
  have hL_ge3_ex : ∃ e ∈ L, 3 ≤ e := by
    rcases hA.2 with ⟨m, hm1, hm_dvd⟩
    obtain ⟨p, hp_pr, hp_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp3_dvd : p ^ 3 ∣ k := dvd_trans (pow_dvd_pow_of_dvd hp_m 3) hm_dvd
    have hp_fac : 3 ≤ k.factorization p := by
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp_pr (Nat.ne_of_gt hk)).mp hp3_dvd
      exact this
    have hp_k : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_pow_self p (by omega)) hp3_dvd, Nat.ne_of_gt hk⟩
    have hp_ps : p ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hp_k
    exact ⟨k.factorization p, hL_perm.symm.subset (List.mem_map_of_mem hp_ps), hp_fac⟩
  have hL_len2 : 2 ≤ L.length := by
    by_contra hlt2
    push Not at hlt2
    have hcard_le1 : k.primeFactors.card ≤ 1 := by omega
    rcases hL_ge3_ex with ⟨e0, he0_mem, _⟩
    have hL_ne : L ≠ [] := List.ne_nil_of_mem he0_mem
    have hcard_pos : 0 < k.primeFactors.card := by
      have := List.length_pos_of_ne_nil hL_ne; omega
    have hcard_eq1 : k.primeFactors.card = 1 := by omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_eq1
    have hp_mem : p ∈ k.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hk_eq : k = p ^ k.factorization p := by
      have hfac_prod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hk)
      rw [Finsupp.prod] at hfac_prod
      change ∏ q ∈ k.primeFactors, q ^ k.factorization q = k at hfac_prod
      rw [hp_eq, Finset.prod_singleton] at hfac_prod
      exact hfac_prod.symm
    have hfac_pos : 0 < k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    exact hA.1 ⟨p, k.factorization p, hp_pr.prime, hfac_pos, hk_eq.symm⟩
  have hL_head3 : 3 ≤ L.head! := by
    rcases L with _ | ⟨a, as⟩
    · simp at hL_len2
    · simp only [List.head!_cons]
      rcases hL_ge3_ex with ⟨e, he, h3e⟩
      rcases List.mem_cons.mp he with rfl | he_as
      · exact h3e
      · have := (List.pairwise_cons.mp hL_pw).1 e he_as
        omega
  have hzip_k : zipPow ps es = k := by
    have hzw : List.zipWith (· ^ ·) ps es = ps.map (fun p => p ^ k.factorization p) := by
      refine List.ext_getElem (by simp [es]) (fun i h1 h2 => ?_)
      simp [es]
    unfold zipPow
    rw [hzw]
    have hperm_to : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hps_nd (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    rw [(hperm_to.map (fun p => p ^ k.factorization p)).prod_eq]
    have hfac_prod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hk)
    rw [Finsupp.prod] at hfac_prod
    simpa using hfac_prod
  have heval_le : evalPrimes L ≤ k := by
    have h1 : evalPrimes L ≤ zipPow ps L := by
      refine evalPrimes_le_zipPow (by rw [hps_len, hL_len]) (by omega) (fun i hi => ?_)
      have hi12 : i < 12 := by omega
      have hge := prime_ge_smallPrimes12 hps_lt hps_pr i hi hi12
      have hsp_eq : smallPrimes[i]'(by simp [smallPrimes]; omega) =
          smallPrimes12[i]'(by simp [smallPrimes12]; omega) := by
        have hi11 : i < 11 := by omega
        interval_cases i <;> rfl
      rw [hsp_eq]
      exact hge
    have h2 : zipPow ps L ≤ zipPow ps es := zipPow_insertionSort_le es ps hps_le (by simp [es])
    omega
  have hcount_k : count k = formulaCount L := by
    refine count_eq_formulaCount hk ?_
    have hperm_to : ps.Perm k.primeFactors.toList := by
      refine (List.perm_ext_iff_of_nodup hps_nd (Finset.nodup_toList _)).mpr (fun x => ?_)
      simp [ps]
    exact hL_perm.trans (hperm_to.map k.factorization)
  have hL11 : L.length ≤ 11 := by omega
  obtain ⟨_, _, hcount_eval⟩ := evalPrimes_props hL11 hL_ge1
  have hinA_eval : InA378767 (evalPrimes L) := evalPrimes_inA378767 hL_len2 hL11 hL_ge1 hL_head3
  exact ⟨L, hL_len2, hL11, hL_pw, hL_ge1, hL_head3, heval_le, hcount_k,
    by rw [hcount_eval, hcount_k], hinA_eval⟩

/-! ### Part 3: Record table, balanced BST, and kernel-verified DFS -/

inductive RTree where
  | leaf : RTree
  | node (v c : ℕ) (l r : RTree) : RTree

def recordTree : RTree :=
  (.node 95256000 98
  (.node 622080 30
    (.node 17280 13
      (.node 2160 6
        (.node 384 3
          (.node 96 2
            (.node 24 1 .leaf .leaf)
            .leaf)
          (.node 1080 5 .leaf .leaf))
        (.node 8640 10
          (.node 4320 9 .leaf .leaf)
          (.node 12960 11 .leaf .leaf)))
      (.node 108000 19
        (.node 69120 17
          (.node 38880 16
            (.node 34560 14 .leaf .leaf)
            .leaf)
          (.node 77760 18 .leaf .leaf))
        (.node 311040 25
          (.node 155520 23 .leaf .leaf)
          (.node 432000 26 .leaf .leaf))))
    (.node 12096000 61
      (.node 4536000 48
        (.node 2268000 42
          (.node 1512000 38
            (.node 756000 33 .leaf .leaf)
            .leaf)
          (.node 3024000 47 .leaf .leaf))
        (.node 6804000 57
          (.node 5292000 52 .leaf .leaf)
          (.node 9072000 60 .leaf .leaf)))
      (.node 47628000 86
        (.node 21168000 73
          (.node 13608000 66 .leaf .leaf)
          (.node 27216000 81 .leaf .leaf))
        (.node 74088000 93
          (.node 54432000 90 .leaf .leaf)
          (.node 81648000 94 .leaf .leaf)))))
  (.node 9779616000 228
    (.node 666792000 148
      (.node 333396000 129
        (.node 190512000 120
          (.node 148176000 112
            (.node 108864000 105 .leaf .leaf)
            .leaf)
          (.node 296352000 124 .leaf .leaf))
        (.node 444528000 138
          (.node 381024000 132 .leaf .leaf)
          (.node 592704000 143 .leaf .leaf)))
      (.node 2667168000 196
        (.node 1185408000 155
          (.node 762048000 154 .leaf .leaf)
          (.node 1333584000 177 .leaf .leaf))
        (.node 4889808000 204
          (.node 4000752000 203 .leaf .leaf)
          (.node 5334336000 225 .leaf .leaf))))
    (.node 58677696000 345
      (.node 23051952000 282
        (.node 17929296000 269
          (.node 14669424000 267
            (.node 10668672000 244 .leaf .leaf)
            .leaf)
          (.node 21337344000 273 .leaf .leaf))
        (.node 40340916000 318
          (.node 29338848000 300 .leaf .leaf)
          (.node 53787888000 342 .leaf .leaf)))
      (.node 107575776000 380
        (.node 73347120000 348
          (.node 71717184000 346 .leaf .leaf)
          (.node 80681832000 370 .leaf .leaf))
        (.node 161363664000 444
          (.node 146694240000 390 .leaf .leaf)
          (.node 293388480000 450 .leaf .leaf))))))

def recordExps : List (List ℕ) := [
  [3, 1],
  [5, 1],
  [7, 1],
  [3, 3, 1],
  [4, 3, 1],
  [5, 3, 1],
  [6, 3, 1],
  [5, 4, 1],
  [7, 3, 1],
  [8, 3, 1],
  [5, 5, 1],
  [9, 3, 1],
  [6, 5, 1],
  [5, 3, 3],
  [7, 5, 1],
  [8, 5, 1],
  [7, 3, 3],
  [9, 5, 1],
  [5, 3, 3, 1],
  [6, 3, 3, 1],
  [5, 4, 3, 1],
  [7, 3, 3, 1],
  [6, 4, 3, 1],
  [5, 3, 3, 2],
  [5, 5, 3, 1],
  [7, 4, 3, 1],
  [9, 3, 3, 1],
  [6, 5, 3, 1],
  [7, 3, 3, 2],
  [7, 5, 3, 1],
  [5, 5, 3, 2],
  [8, 5, 3, 1],
  [6, 3, 3, 3],
  [7, 6, 3, 1],
  [6, 5, 3, 2],
  [9, 5, 3, 1],
  [7, 3, 3, 3],
  [7, 5, 3, 2],
  [8, 3, 3, 3],
  [5, 5, 3, 3],
  [8, 5, 3, 2],
  [7, 4, 3, 3],
  [9, 3, 3, 3],
  [6, 5, 3, 3],
  [9, 5, 3, 2],
  [10, 3, 3, 3],
  [7, 5, 3, 3],
  [8, 5, 3, 3],
  [7, 6, 3, 3],
  [7, 4, 3, 3, 1],
  [9, 5, 3, 3],
  [8, 4, 3, 3, 1],
  [10, 5, 3, 3],
  [7, 5, 3, 3, 1],
  [7, 3, 3, 3, 2],
  [11, 5, 3, 3],
  [7, 5, 3, 2, 2],
  [8, 5, 3, 3, 1],
  [5, 5, 3, 3, 2],
  [7, 4, 3, 3, 2],
  [9, 5, 3, 3, 1],
  [9, 3, 3, 3, 2],
  [7, 5, 4, 3, 1],
  [6, 5, 3, 3, 2],
  [8, 4, 3, 3, 2],
  [8, 5, 4, 3, 1],
  [7, 5, 3, 3, 2],
  [9, 5, 4, 3, 1]
]

def rtreeDom (t : RTree) (v c : ℕ) : Bool :=
  match t with
  | .leaf => false
  | .node rv rc l r =>
    if Nat.ble rv v then
      Nat.ble c rc || rtreeDom r v c
    else
      rtreeDom l v c

def rtreeToList : RTree → List (ℕ × ℕ)
  | .leaf => []
  | .node rv rc l r => rtreeToList l ++ [(rv, rc)] ++ rtreeToList r

private lemma rtreeDom_sound (t : RTree) (v c : ℕ) (h : rtreeDom t v c = true) :
    ∃ p ∈ rtreeToList t, p.1 ≤ v ∧ c ≤ p.2 := by
  induction t with
  | leaf => simp [rtreeDom] at h
  | node rv rc l r ihl ihr =>
    simp only [rtreeDom] at h
    split at h
    · rename_i hble
      have hrv : rv ≤ v := Nat.le_of_ble_eq_true hble
      simp only [Bool.or_eq_true] at h
      rcases h with hcrc | hr
      · refine ⟨(rv, rc), ?_, hrv, Nat.le_of_ble_eq_true hcrc⟩
        simp [rtreeToList]
      · obtain ⟨p, hp, h1, h2⟩ := ihr hr
        exact ⟨p, by simp [rtreeToList, hp], h1, h2⟩
    · obtain ⟨p, hp, h1, h2⟩ := ihl h
      exact ⟨p, by simp [rtreeToList, hp], h1, h2⟩

def checkLoop (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (p : ℕ) (rem : ℕ) (curVal p1 p2 p3 p4 e pe : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    let nv := curVal * pe
    if Nat.ble nv BOUND then
      f e nv (p1 * e) (p2 * (e / 2)) (p3 * (e - 1)) (p4 * (e / 2 + 1)) &&
      checkLoop f p rem' curVal p1 p2 p3 p4 (e + 1) (pe * p)
    else true

def checkTail (ps : List ℕ) (maxE curVal p1 p2 p3 p4 : ℕ) : Bool :=
  rtreeDom recordTree curVal (p1 + p2 - p3 - p4) &&
  match ps with
  | [] => true
  | p :: ps' => checkLoop (checkTail ps') p maxE curVal p1 p2 p3 p4 1 p

def checkE1 (rem : ℕ) (v0 p1 p2 p3 p4 e1 p3e : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    let nv := v0 * p3e
    if Nat.ble nv BOUND then
      checkTail remPrimes e1 nv (p1 * e1) (p2 * (e1 / 2)) (p3 * (e1 - 1)) (p4 * (e1 / 2 + 1)) &&
      checkE1 rem' v0 p1 p2 p3 p4 (e1 + 1) (p3e * 3)
    else true

def checkE0 (rem : ℕ) (e0 p2e : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    checkE1 e0 p2e e0 (e0 / 2) (e0 - 1) (e0 / 2 + 1) 1 3 &&
    checkE0 rem' (e0 + 1) (p2e * 2)

def checkAll : Bool := checkE0 34 3 8

private theorem checkAll_eq_true : checkAll = true := rfl

private theorem recordExps_tree_eq :
    recordExps.map (fun R => (evalPrimes R, formulaCount R)) = rtreeToList recordTree := by
  decide

private theorem recordExps_len : recordExps.length = 68 := by decide

private theorem recordExps_vals_strict :
    (recordExps.map evalPrimes).Pairwise (· < ·) := by decide

private theorem recordExps_counts_strict :
    (recordExps.map formulaCount).Pairwise (· < ·) := by decide

private theorem recordExps_valid :
    recordExps.all (fun R =>
      Nat.ble 2 R.length && Nat.ble R.length 11 && R.all (fun e => Nat.ble 1 e) &&
      Nat.ble 3 R.head!) = true := by decide

private theorem recordExps_last :
    recordExps.getLast (by decide : recordExps ≠ []) = [9, 5, 4, 3, 1] := by decide

private theorem recordExps_head_count :
    1 ≤ formulaCount (recordExps.head (by decide : recordExps ≠ [])) := by decide

private theorem evalPrimes_last_eq : evalPrimes [9, 5, 4, 3, 1] = BOUND := by decide

private lemma checkLoop_sound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (p : ℕ) (hp : 1 ≤ p) :
    ∀ (rem curVal p1 p2 p3 p4 e0 : ℕ),
      checkLoop f p rem curVal p1 p2 p3 p4 e0 (p ^ e0) = true →
      ∀ e, e0 ≤ e → e < e0 + rem → curVal * p ^ e ≤ BOUND →
        f e (curVal * p ^ e) (p1 * e) (p2 * (e / 2)) (p3 * (e - 1)) (p4 * (e / 2 + 1)) = true
  | 0, _, _, _, _, _, _, _, _, h1, h2, _ => by omega
  | rem' + 1, curVal, p1, p2, p3, p4, e0, hloop, e, hge, hlt, hbd => by
    simp only [checkLoop] at hloop
    split at hloop
    · rename_i hble
      simp only [Bool.and_eq_true] at hloop
      by_cases heq : e = e0
      · subst heq; exact hloop.1
      · have hpow : p ^ e0 * p = p ^ (e0 + 1) := by rw [pow_succ]
        rw [hpow] at hloop
        exact checkLoop_sound f p hp rem' curVal p1 p2 p3 p4 (e0 + 1) hloop.2 e
          (by omega) (by omega) hbd
    · rename_i hnot
      have hgt : BOUND < curVal * p ^ e0 := by
        have hfb : Nat.ble (curVal * p ^ e0) BOUND = false := Bool.eq_false_iff.mpr hnot
        exact Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at hfb; cases hfb)
      have hmono : curVal * p ^ e0 ≤ curVal * p ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hge)
      omega

private lemma checkTail_sound :
    ∀ (ps : List ℕ), (∀ p ∈ ps, 1 ≤ p) →
      ∀ (maxE curVal p1 p2 p3 p4 : ℕ),
        checkTail ps maxE curVal p1 p2 p3 p4 = true →
        ∀ (rest : List ℕ), rest.length ≤ ps.length → rest.Pairwise (· ≥ ·) →
          (∀ e ∈ rest, 1 ≤ e ∧ e ≤ maxE) →
          curVal * zipPow ps rest ≤ BOUND →
          rtreeDom recordTree (curVal * zipPow ps rest)
            (p1 * rest.prod + p2 * (rest.map (· / 2)).prod -
             p3 * (rest.map (· - 1)).prod - p4 * (rest.map (fun e => e / 2 + 1)).prod) = true
  | ps, hps1, maxE, curVal, p1, p2, p3, p4, htail, [], _, _, _, _ => by
    simp only [zipPow, List.zipWith_nil_right, List.prod_nil, mul_one, List.map_nil]
    unfold checkTail at htail
    simp only [Bool.and_eq_true] at htail
    exact htail.1
  | [], _, _, _, _, _, _, _, _, _ :: _, hlen, _, _, _ => by simp at hlen
  | p :: ps', hps1, maxE, curVal, p1, p2, p3, p4, htail, e :: rest', hlen, hpw, hbounds, hbd => by
    simp only [checkTail, Bool.and_eq_true] at htail
    have hp1 : 1 ≤ p := hps1 p (List.mem_cons_self ..)
    have hps1' : ∀ q ∈ ps', 1 ≤ q := fun q hq => hps1 q (List.mem_cons_of_mem p hq)
    have he_b := hbounds e (List.mem_cons_self ..)
    have hzip_pos : 1 ≤ zipPow ps' rest' := by
      unfold zipPow
      refine List.one_le_prod (fun x hx => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_zipWith]
      have hq : ps'[i]'(by simp at hi; omega) ∈ ps' := List.getElem_mem _
      exact Nat.one_le_pow _ _ (hps1' _ hq)
    have hbd_step : curVal * p ^ e ≤ BOUND := by
      have h1 : curVal * zipPow (p :: ps') (e :: rest') = curVal * p ^ e * zipPow ps' rest' := by
        simp [zipPow, mul_assoc]
      have h2 : curVal * p ^ e ≤ curVal * p ^ e * zipPow ps' rest' :=
        Nat.le_mul_of_pos_right _ hzip_pos
      omega
    have hloop := checkLoop_sound (checkTail ps') p hp1 maxE curVal p1 p2 p3 p4 1
      (by simpa [pow_one] using htail.2) e he_b.1 (by omega) hbd_step
    have hpw' : rest'.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpw).2
    have hbounds' : ∀ x ∈ rest', 1 ≤ x ∧ x ≤ e := fun x hx =>
      ⟨(hbounds x (List.mem_cons_of_mem e hx)).1, (List.pairwise_cons.mp hpw).1 x hx⟩
    have hbd' : (curVal * p ^ e) * zipPow ps' rest' ≤ BOUND := by
      simpa [zipPow, mul_assoc] using hbd
    have ih := checkTail_sound ps' hps1' e (curVal * p ^ e)
      (p1 * e) (p2 * (e / 2)) (p3 * (e - 1)) (p4 * (e / 2 + 1)) hloop rest'
      (by simpa using hlen) hpw' hbounds' hbd'
    have hval_eq : (curVal * p ^ e) * zipPow ps' rest' = curVal * zipPow (p :: ps') (e :: rest') := by
      simp [zipPow, mul_assoc]
    have hprod_eq :
        p1 * e * rest'.prod + p2 * (e / 2) * (rest'.map (· / 2)).prod -
          p3 * (e - 1) * (rest'.map (· - 1)).prod -
          p4 * (e / 2 + 1) * (rest'.map (fun x => x / 2 + 1)).prod =
        p1 * (e :: rest').prod + p2 * ((e :: rest').map (· / 2)).prod -
          p3 * ((e :: rest').map (· - 1)).prod -
          p4 * ((e :: rest').map (fun x => x / 2 + 1)).prod := by
      simp [List.prod_cons, mul_assoc]
    rw [hval_eq, hprod_eq] at ih
    exact ih

private lemma checkE1_sound :
    ∀ (rem v0 p1 p2 p3 p4 e1_0 : ℕ),
      checkE1 rem v0 p1 p2 p3 p4 e1_0 (3 ^ e1_0) = true →
      ∀ e1, e1_0 ≤ e1 → e1 < e1_0 + rem → v0 * 3 ^ e1 ≤ BOUND →
        checkTail remPrimes e1 (v0 * 3 ^ e1)
          (p1 * e1) (p2 * (e1 / 2)) (p3 * (e1 - 1)) (p4 * (e1 / 2 + 1)) = true
  | 0, _, _, _, _, _, _, _, _, h1, h2, _ => by omega
  | rem' + 1, v0, p1, p2, p3, p4, e1_0, hcheck, e1, hge, hlt, hbd => by
    simp only [checkE1] at hcheck
    split at hcheck
    · rename_i hble
      simp only [Bool.and_eq_true] at hcheck
      by_cases heq : e1 = e1_0
      · subst heq; exact hcheck.1
      · have hpow : 3 ^ e1_0 * 3 = 3 ^ (e1_0 + 1) := by rw [pow_succ]
        rw [hpow] at hcheck
        exact checkE1_sound rem' v0 p1 p2 p3 p4 (e1_0 + 1) hcheck.2 e1
          (by omega) (by omega) hbd
    · rename_i hnot
      have hgt : BOUND < v0 * 3 ^ e1_0 := by
        have hfb : Nat.ble (v0 * 3 ^ e1_0) BOUND = false := Bool.eq_false_iff.mpr hnot
        exact Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at hfb; cases hfb)
      have hmono : v0 * 3 ^ e1_0 ≤ v0 * 3 ^ e1 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hge)
      omega

private lemma checkE0_sound :
    ∀ (rem e0_0 : ℕ),
      checkE0 rem e0_0 (2 ^ e0_0) = true →
      ∀ e0, e0_0 ≤ e0 → e0 < e0_0 + rem →
        checkE1 e0 (2 ^ e0) e0 (e0 / 2) (e0 - 1) (e0 / 2 + 1) 1 3 = true
  | 0, _, _, _, h1, h2 => by omega
  | rem' + 1, e0_0, hcheck, e0, hge, hlt => by
    simp only [checkE0, Bool.and_eq_true] at hcheck
    by_cases heq : e0 = e0_0
    · subst heq; exact hcheck.1
    · have hpow : 2 ^ e0_0 * 2 = 2 ^ (e0_0 + 1) := by rw [pow_succ]
      rw [hpow] at hcheck
      exact checkE0_sound rem' (e0_0 + 1) hcheck.2 e0 (by omega) (by omega)

private lemma canonical_dominated {L : List ℕ}
    (hL2 : 2 ≤ L.length) (hL11 : L.length ≤ 11) (hLpw : L.Pairwise (· ≥ ·))
    (he1 : ∀ e ∈ L, 1 ≤ e) (he0 : 3 ≤ L.head!) (hbd : evalPrimes L ≤ BOUND) :
    ∃ R ∈ recordExps, evalPrimes R ≤ evalPrimes L ∧ formulaCount L ≤ formulaCount R := by
  rcases L with _ | ⟨e0, _ | ⟨e1, rest⟩⟩
  · simp at hL2
  · simp at hL2
  · simp only [List.head!_cons] at he0
    have hrem1 : ∀ p ∈ remPrimes, 1 ≤ p := by decide
    have hzip_pos : 1 ≤ zipPow remPrimes rest := by
      unfold zipPow
      refine List.one_le_prod (fun x hx => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_zipWith]
      exact Nat.one_le_pow _ _ (hrem1 _ (List.getElem_mem _))
    have he1_ge1 : 1 ≤ e1 := he1 e1 (by simp)
    have he1_le : e1 ≤ e0 := (List.pairwise_cons.mp hLpw).1 e1 (List.mem_cons_self ..)
    have heval_eq : evalPrimes (e0 :: e1 :: rest) = (2 ^ e0 * 3 ^ e1) * zipPow remPrimes rest := by
      simp [evalPrimes, zipPow, smallPrimes, remPrimes, mul_assoc]
    have hbd_e1 : 2 ^ e0 * 3 ^ e1 ≤ BOUND := by
      have h1 : 2 ^ e0 * 3 ^ e1 ≤ (2 ^ e0 * 3 ^ e1) * zipPow remPrimes rest :=
        Nat.le_mul_of_pos_right _ hzip_pos
      omega
    have he0_lt37 : e0 < 37 := by
      by_contra hge37
      push Not at hge37
      have hpow2 : 2 ^ 37 ≤ 2 ^ e0 := Nat.pow_le_pow_right (by omega) hge37
      have hpow3 : 3 ≤ 3 ^ e1 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 3) he1_ge1
      have hmul : 2 ^ 37 * 3 ≤ 2 ^ e0 * 3 ^ e1 := Nat.mul_le_mul hpow2 hpow3
      unfold BOUND at hbd_e1
      omega
    have hE0 := checkE0_sound 34 3 (by simpa [checkAll] using checkAll_eq_true) e0 he0 (by omega)
    have hE1 := checkE1_sound e0 (2 ^ e0) e0 (e0 / 2) (e0 - 1) (e0 / 2 + 1) 1
      (by simpa [pow_one] using hE0) e1 he1_ge1 (by omega) hbd_e1
    have hrest_pw : rest.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2
    have hrest_b : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ e1 := fun x hx =>
      ⟨he1 x (by simp [hx]), (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).1 x hx⟩
    have hrest_len : rest.length ≤ remPrimes.length := by
      simp [remPrimes] at hL11 ⊢; omega
    have hdom := checkTail_sound remPrimes hrem1 e1 (2 ^ e0 * 3 ^ e1)
      (e0 * e1) (e0 / 2 * (e1 / 2)) ((e0 - 1) * (e1 - 1)) ((e0 / 2 + 1) * (e1 / 2 + 1))
      hE1 rest hrest_len hrest_pw hrest_b (by rw [← heval_eq]; exact hbd)
    have hfc_eq :
        e0 * e1 * rest.prod + e0 / 2 * (e1 / 2) * (rest.map (· / 2)).prod -
          (e0 - 1) * (e1 - 1) * (rest.map (· - 1)).prod -
          (e0 / 2 + 1) * (e1 / 2 + 1) * (rest.map (fun x => x / 2 + 1)).prod =
        formulaCount (e0 :: e1 :: rest) := by
      simp [formulaCount, List.prod_cons, mul_assoc]
    rw [← heval_eq, hfc_eq] at hdom
    obtain ⟨p, hp_mem, hp1, hp2⟩ := rtreeDom_sound recordTree _ _ hdom
    rw [← recordExps_tree_eq] at hp_mem
    rcases List.mem_map.mp hp_mem with ⟨R, hR, rfl⟩
    exact ⟨R, hR, hp1, hp2⟩

/-! ### Part 4: Exact characterization of `IsRecord` up to `BOUND` and disproof -/

private lemma recordExps_mem_props {R : List ℕ} (hR : R ∈ recordExps) :
    InA378767 (evalPrimes R) ∧ count (evalPrimes R) = formulaCount R := by
  have hall := List.all_eq_true.mp recordExps_valid R hR
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨h2, h11⟩, he1b⟩, h3⟩
  have hL2 : 2 ≤ R.length := Nat.le_of_ble_eq_true h2
  have hL11 : R.length ≤ 11 := Nat.le_of_ble_eq_true h11
  have he1 : ∀ e ∈ R, 1 ≤ e := fun e he => Nat.le_of_ble_eq_true (List.all_eq_true.mp he1b e he)
  have he0 : 3 ≤ R.head! := Nat.le_of_ble_eq_true h3
  exact ⟨evalPrimes_inA378767 hL2 hL11 he1 he0, (evalPrimes_props hL11 he1).2.2⟩

private lemma recordExps_lt_count_of_lt_val {R1 R2 : List ℕ}
    (hR1 : R1 ∈ recordExps) (hR2 : R2 ∈ recordExps)
    (hlt : evalPrimes R1 < evalPrimes R2) :
    formulaCount R1 < formulaCount R2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR2
  have hij : i < j := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hji
    · exact lt_irrefl _ hlt
    · have hgt := List.pairwise_iff_getElem.mp recordExps_vals_strict j i
        (by simpa using hj) (by simpa using hi) hji
      simp only [List.getElem_map] at hgt
      omega
  have hc := List.pairwise_iff_getElem.mp recordExps_counts_strict i j
    (by simpa using hi) (by simpa using hj) hij
  simpa using hc

private lemma recordExps_le_BOUND {R : List ℕ} (hR : R ∈ recordExps) :
    evalPrimes R ≤ BOUND := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
  have hlen := recordExps_len
  have hlast : recordExps[67]'(by omega) = [9, 5, 4, 3, 1] := by
    have := recordExps_last
    rw [List.getLast_eq_getElem] at this
    simpa [hlen] using this
  by_cases hi67 : i = 67
  · subst hi67; rw [hlast, evalPrimes_last_eq]
  · have hlt := List.pairwise_iff_getElem.mp recordExps_vals_strict i 67
      (by simpa using hi) (by simp [hlen]) (by omega)
    simp only [List.getElem_map] at hlt
    rw [hlast, evalPrimes_last_eq] at hlt
    exact le_of_lt hlt

private lemma recordExps_count_pos {R : List ℕ} (hR : R ∈ recordExps) :
    0 < formulaCount R := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
  have h0 : 1 ≤ formulaCount (recordExps[0]'(by rw [recordExps_len]; omega)) := by
    simpa [List.head_eq_getElem] using recordExps_head_count
  by_cases hi0 : i = 0
  · subst hi0; omega
  · have hlt := List.pairwise_iff_getElem.mp recordExps_counts_strict 0 i
      (by simp [recordExps_len]) (by simpa using hi) (by omega)
    simp only [List.getElem_map] at hlt
    omega

private lemma isRecord_zero : IsRecord 0 := by
  refine ⟨⟨?_, ⟨2, by omega, dvd_zero _⟩⟩, fun j hj _ => by omega⟩
  rintro ⟨p, m, hp, _, hpm⟩
  exact pow_ne_zero m (Nat.prime_iff.mpr hp).ne_zero hpm

private lemma count_zero : count 0 = 0 := by
  simp [count]

private lemma isRecord_of_mem_recordExps {R : List ℕ} (hR : R ∈ recordExps) :
    IsRecord (evalPrimes R) := by
  obtain ⟨hInA, hcnt⟩ := recordExps_mem_props hR
  refine ⟨hInA, fun j hj hAj => ?_⟩
  rw [hcnt]
  by_cases hj0 : j = 0
  · subst hj0
    rw [count_zero]
    exact recordExps_count_pos hR
  · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    have hj_bd : j ≤ BOUND := le_trans (le_of_lt hj) (recordExps_le_BOUND hR)
    obtain ⟨L, hL2, hL11, hLpw, he1, he0, heval_le, hcnt_j, _, _⟩ :=
      exists_canonical_of_inA378767 hj_pos hj_bd hAj
    obtain ⟨R', hR', hR'v, hR'c⟩ :=
      canonical_dominated hL2 hL11 hLpw he1 he0 (le_trans heval_le hj_bd)
    have hlt_v : evalPrimes R' < evalPrimes R := lt_of_le_of_lt (le_trans hR'v heval_le) hj
    have hlt_c : formulaCount R' < formulaCount R := recordExps_lt_count_of_lt_val hR' hR hlt_v
    omega

private lemma mem_recordExps_of_isRecord {k : ℕ} (hk : 0 < k) (hkb : k ≤ BOUND)
    (hrec : IsRecord k) : k ∈ recordExps.map evalPrimes := by
  obtain ⟨L, hL2, hL11, hLpw, he1, he0, heval_le, hcnt_k, hcnt_eval, hInA_eval⟩ :=
    exists_canonical_of_inA378767 hk hkb hrec.1
  have hk_eq : k = evalPrimes L := by
    by_contra hne
    have hlt : evalPrimes L < k := lt_of_le_of_ne heval_le (Ne.symm hne)
    have := hrec.2 (evalPrimes L) hlt hInA_eval
    omega
  obtain ⟨R, hR, hRv, hRc⟩ := canonical_dominated hL2 hL11 hLpw he1 he0 (hk_eq ▸ hkb)
  obtain ⟨hInA_R, hcnt_R⟩ := recordExps_mem_props hR
  have hRv_eq : evalPrimes R = k := by
    by_contra hne
    have hlt : evalPrimes R < k := lt_of_le_of_ne (hk_eq ▸ hRv) hne
    have hstrict := hrec.2 (evalPrimes R) hlt hInA_R
    rw [hcnt_R, hcnt_k] at hstrict
    omega
  exact List.mem_map.mpr ⟨R, hR, hRv_eq⟩

private def recordsBelowBound : List ℕ := 0 :: (recordExps.dropLast.map evalPrimes)

private theorem recordsBelowBound_nodup : recordsBelowBound.Nodup := by decide
private theorem recordsBelowBound_len : recordsBelowBound.length = 68 := by decide
private theorem recordsBelowBound_lt :
    recordsBelowBound.all (fun x => Nat.ble x (BOUND - 1)) = true := by decide

private theorem isRecord_BOUND : IsRecord BOUND := by
  have hmem : [9, 5, 4, 3, 1] ∈ recordExps := by
    rw [← recordExps_last]; exact List.getLast_mem _
  rw [← evalPrimes_last_eq]
  exact isRecord_of_mem_recordExps hmem

private theorem a_69_eq_BOUND : a 69 = BOUND := by
  classical
  have hcount : Nat.count IsRecord BOUND = 68 := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range BOUND).filter IsRecord = recordsBelowBound.toFinset := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hk_lt, hrec⟩
        by_cases hk0 : k = 0
        · subst hk0; simp [recordsBelowBound]
        · have hmem := mem_recordExps_of_isRecord (Nat.pos_of_ne_zero hk0) (le_of_lt hk_lt) hrec
          rcases List.mem_map.mp hmem with ⟨R, hR, rfl⟩
          have hne_last : R ≠ recordExps.getLast (by decide : recordExps ≠ []) := by
            intro heq
            rw [heq, recordExps_last, evalPrimes_last_eq] at hk_lt
            exact lt_irrefl _ hk_lt
          have hmem_dl : R ∈ recordExps.dropLast := by
            have hsp := List.dropLast_append_getLast (by decide : recordExps ≠ [])
            rw [← hsp] at hR
            rcases List.mem_append.mp hR with h1 | h2
            · exact h1
            · simp only [List.mem_singleton] at h2
              exact (hne_last h2).elim
          exact List.mem_cons_of_mem 0 (List.mem_map_of_mem hmem_dl)
      · intro hk_mem
        have hk_lt : k < BOUND := by
          have hble := List.all_eq_true.mp recordsBelowBound_lt k hk_mem
          have hle := Nat.le_of_ble_eq_true hble
          unfold BOUND at hle ⊢
          omega
        refine ⟨hk_lt, ?_⟩
        rcases List.mem_cons.mp hk_mem with rfl | hk_tail
        · exact isRecord_zero
        · rcases List.mem_map.mp hk_tail with ⟨R, hR, rfl⟩
          exact isRecord_of_mem_recordExps (List.dropLast_subset _ hR)
    rw [hset, List.toFinset_card_of_nodup recordsBelowBound_nodup, recordsBelowBound_len]
  unfold a
  change Nat.nth IsRecord 68 = BOUND
  rw [← hcount]
  exact Nat.nth_count isRecord_BOUND

theorem not_inA286708_a69 : ¬ InA286708 (a 69) := by
  rw [a_69_eq_BOUND]
  intro h
  have h11 : 11 ^ 2 ∣ BOUND := h.2.2 11 (by decide) (by decide)
  exact (by decide : ¬ (11 ^ 2 ∣ BOUND)) h11

end OMA.A379773Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379773.main) := by
  intro h
  exact OMA.A379773Disproof.not_inA286708_a69 (h 69 (by norm_num))
