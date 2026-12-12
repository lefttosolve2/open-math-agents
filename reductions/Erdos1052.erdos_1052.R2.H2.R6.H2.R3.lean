import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6

/-! Counts of Mersenne primes and prime shifts in one residue class control the number of disjoint Cunningham
chains needed for the fixed-core abundancy product. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R3

/-- Bound the number of simple Mersenne primes for each fixed core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ordCompl[2] (1+p) = 1)).card ≤ B

/-- Bound the simple primes congruent to seven modulo twelve whose
shift has another support prime as its odd part. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => p % 12 = 7 ∧ ordCompl[2] (1+p) ∈ S)).card ≤ B

/-- Products supported on a bounded number of Cunningham chains of the
second kind admit no infinite increasing sequence. For a chain starting
at r the terms are 1 + 2^i (r-1). At i = r-1 the term is composite by
Fermat, so only finitely many chains start at each odd prime r. Their
products telescope and are bounded above by (r+1)/(r-1), tending to one.
These facts give the descending subsequence property for one chain, and
successive extraction gives the same property for a bounded tuple. -/
def H3 : Prop :=
  ∀ (K : ℕ) (f : ℕ → ℚ), StrictMono f →
    {a : ℕ | ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) ∧
      (S.filter (fun p => (p+1)/2 ∉ S)).card ≤ K ∧
      f a = ∏ p ∈ S, (1 + 1 / (p : ℚ))}.Finite

-- Odd-part demand counting follows ubuwaits, R2.H2.R3.
open ArithmeticFunction

private lemma omega_prod (s : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ q ∈ s, d q ≠ 0) :
    cardFactors (∏ q ∈ s, d q) = ∑ q ∈ s, cardFactors (d q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, cardFactors_mul (hd q (by simp))
      (Finset.prod_ne_zero_iff.mpr fun r hr => hd r (by simp [hr])), ih (fun r hr => hd r (by simp [hr]))]

private lemma omega_mono {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    cardFactors x ≤ cardFactors y := by
  obtain ⟨z,rfl⟩ := hd
  rw [cardFactors_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

private lemma nonordinary_demands {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) :
    (S.filter (fun q => d q∉S)).card ≤
      2*cardFactors c + 2*(S.filter (fun q => d q=1)).card := by
  classical
  let V := S.filter (fun q => (d q).Prime ∧ d q∉S)
  have hV : V ⊆ S := Finset.filter_subset ..
  have div := (Finset.prod_dvd_prod_of_subset V S d hV).trans balance
  have cop : (∏ q ∈ V, d q).Coprime (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨hprime,hout⟩ := (Finset.mem_filter.mp hq).2
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply hprime.coprime_iff_not_dvd.mpr
    intro h
    exact hout (((hp _ hr).dvd_iff_eq hprime.ne_one).mp h ▸ hr)
  have hVC := omega_mono hc (cop.dvd_of_dvd_mul_right div)
  rw [omega_prod V d (fun q hq => hd q (hV hq))] at hVC
  have vone : ∑ q ∈ V, cardFactors (d q) = V.card := by
    exact (Finset.sum_congr rfl (fun q hq =>
      cardFactors_apply_prime (Finset.mem_filter.mp hq).2.1)).trans (by simp)
  rw [vone] at hVC
  have hsp := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have budget := omega_mono (mul_ne_zero hc hsp) balance
  rw [omega_prod S d hd, cardFactors_mul hc hsp,
    omega_prod S (fun q => q) (fun q hq => (hp q hq).ne_zero)] at budget
  have ones : ∑ q ∈ S, cardFactors q = S.card :=
    (Finset.sum_congr rfl (fun q hq => cardFactors_apply_prime (hp q hq))).trans (by simp)
  rw [ones] at budget
  have point (q : ℕ) (hq : q∈S) :
      (if d q∉S then 1 else 0) + 1 ≤ cardFactors (d q) +
      2*(if d q=1 then 1 else 0) + (if (d q).Prime ∧ d q∉S then 1 else 0) := by
    have zero := @cardFactors_eq_zero_iff_eq_zero_or_one (d q)
    have one := @cardFactors_eq_one_iff_prime (d q)
    have hz := hd q hq
    split_ifs <;> grind
  have hand := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ←Finset.mul_sum, ←Finset.card_filter] at hand
  dsimp only [V] at hVC
  omega

private lemma odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm

-- The rational balance and its monotonicity follow R2.H2.R1.H3.R2.
private lemma strictMono_core_ratio {K c : ℕ} (hc : 0 < c) (hK : 0 < K) :
    StrictMono (fun a : ℕ => (2*(c:ℚ)/(K:ℚ)) * (2:ℚ)^a / (2^a+1)) := by
  intro i j hij
  have hpow : (2:ℚ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hcoef : 0 < 2*(c:ℚ)/(K:ℚ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hpow hcoef]

private lemma ratio_of_balance {c K a : ℕ} {S : Finset ℕ}
    (hK : 0 < K) (pos : ∀ p ∈ S, 0 < p)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (2*(c:ℚ)/(K:ℚ))*(2:ℚ)^a/(2^a+1) = ∏ p ∈ S, (1+1/(p:ℚ)) := by
  have hcast : ((2:ℚ)^a+1)*K*(∏ p ∈ S, (1+(p:ℚ))) =
      2*(2^a*(c:ℚ))*(∏ p ∈ S, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) bal
  have hden : (∏ p ∈ S, (p:ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (pos p hp).ne')
  have hpterm (p : ℕ) (hp : p ∈ S) : 1+1/(p:ℚ) = (1+p)/(p:ℚ) := by
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
    ring
  rw [Finset.prod_congr rfl hpterm, Finset.prod_div_distrib]
  have hnK : (K:ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hseed : (2:ℚ)^a+1 ≠ 0 := by positivity
  field_simp [hnK, hden, hseed]
  linarith only [hcast]


private lemma chain_ends {c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hp : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hd : (∏ p ∈ S, ordCompl[2] (1+p)) ∣ c * ∏ p ∈ S, p) :
    (S.filter (fun p => (p+1)/2 ∉ S)).card ≤
      2 * cardFactors c + 2 * (S.filter (fun p => ordCompl[2] (1+p) = 1)).card +
      (S.filter (fun p => 4 ∣ 1+p ∧ ordCompl[2] (1+p) ∈ S)).card := by
  classical
  let d (p : ℕ) := ordCompl[2] (1+p)
  let T := S.filter (fun p => 4 ∣ 1+p ∧ d p ∈ S)
  have single {p : ℕ} (hs : p ∈ S) (h : ¬ 4 ∣ 1+p) : (p+1)/2 = d p := by
    have ho := (hp p hs).1.eq_two_or_odd.resolve_left (by have := (hp p hs).2; omega)
    have val : (1+p).factorization 2 = 1 := by
      have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p ≠ 0)
        (by omega : 2 ∣ 1+p)
      have small : ¬ 2 ≤ (1+p).factorization 2 := fun hh =>
        h ((Nat.pow_dvd_pow 2 hh).trans (Nat.ordProj_dvd (1+p) 2))
      omega
    have eqn : 2 ^ (1+p).factorization 2 * d p = 1+p :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    rw [val, pow_one] at eqn
    omega
  have ends : S.filter (fun p => (p+1)/2 ∉ S) ⊆ T ∪ S.filter (fun p => d p ∉ S) := by
    intro p hs
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hs
    by_cases hdS : d p ∈ S
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hm, ?_, hdS⟩
      by_contra hv
      exact he ((single hm hv).symm ▸ hdS)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hdS⟩)
  have count := nonordinary_demands (d := d) hc (fun p h => (hp p h).1)
    (fun p _ => (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne') hd
  have total := (Finset.card_le_card ends).trans (Finset.card_union_le _ _)
  change _ ≤ 2 * cardFactors c + 2 * (S.filter (fun p => d p = 1)).card + T.card
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6.H2 := by
  classical
  intro mersenne counts chains c hc powerful hthree
  obtain ⟨M, hM⟩ := mersenne c hc powerful hthree
  obtain ⟨B, hB⟩ := counts c hc powerful hthree
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hU : 0 < U := Finset.prod_pos fun p _ => by omega
  let K := 2 * cardFactors c + 2 * M + (B + c.factorization 3 + 2)
  apply (chains K _ (strictMono_core_ratio hc.pos hU)).subset
  rintro a ⟨ha, S, hcard, hsub, hp, bal⟩
  have prime (p : ℕ) (hs : p ∈ S) := (hp p hs).1
  have valid (p : ℕ) (hs : p ∈ S) : p.Prime ∧ 3 ≤ p :=
    ⟨prime p hs, (Finset.mem_Icc.mp (hsub hs)).1⟩
  have pure := hM a S ha hcard hsub hp bal
  have seven := hB a S ha hcard hsub hp bal
  let R := S.filter (fun p => p % 3 = 2)
  have budget := FixedCoreBudget.power_budget (T := R) hc.pos.ne'
    (by simp : 3 ^ 0 ∣ 2 ^ a + 1) prime
    (FixedCoreBudget.seed_dvd_u (by omega : 0 < a) hc) bal
    (Finset.filter_subset _ _) (fun p hs => (Finset.mem_filter.mp hs).2)
  have hr : R.card ≤ c.factorization 3 + 1 := by split_ifs at budget <;> omega
  have cover : S.filter (fun p => 4 ∣ 1+p ∧ ordCompl[2] (1+p) ∈ S) ⊆
      (S.filter (fun p => p % 12 = 7 ∧ ordCompl[2] (1+p) ∈ S)) ∪ R ∪ {3} := by
    intro p hs
    obtain ⟨hm, hv, hchild⟩ := Finset.mem_filter.mp hs
    by_cases he : p = 3
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he)
    have no : ¬ 3 ∣ p := fun h => he (((prime p hm).dvd_iff_eq (by decide : 3 ≠ 1)).mp h)
    apply Finset.mem_union_left
    by_cases h2 : p % 3 = 2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, by omega, hchild⟩)
  have high := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have both := Finset.card_union_le (S.filter (fun p => p % 12 = 7 ∧ ordCompl[2] (1+p) ∈ S)) R
  rw [Finset.card_singleton] at high
  have ends := chain_ends hc.pos.ne' valid (odd_demands_divide bal)
  refine ⟨S, valid, ?_, ratio_of_balance hU (fun p hs => (prime p hs).pos) ?_⟩
  · dsimp only [K]
    omega
  · rwa [FixedCoreIsolatedThree.sigma_power_two_times (by omega) hc hc.pos.ne'] at bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R3
