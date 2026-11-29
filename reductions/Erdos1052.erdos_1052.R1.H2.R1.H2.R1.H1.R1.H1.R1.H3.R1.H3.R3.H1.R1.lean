import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R3.H1
-- Credit: @proxical


-- uses note #231685
-- The note identifies 114689 as a seed in the level 12 case. At levels 12
-- and 13, we bound the contribution of all seed primes below 400000.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1

open scoped BigOperators

private theorem rejectSeed {p a k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 4096 ∣ a) (hd : p ∣ 2 ^ a + 1)
    (hbase : (2 : ZMod p) ^ (4096 * k) = 1)
    (hodd : (-1 : ZMod p) ^ k = -1) : False := by
  obtain ⟨u, rfl⟩ := ha
  have hcast : ((2 ^ (4096 * u) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hneg : (2 : ZMod p) ^ (4096 * u) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hpow : ((2 : ZMod p) ^ (4096 * u)) ^ k = 1 := by
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hbase, one_pow]
  rw [hneg, hodd] at hpow
  have htwo : (2 : ZMod p) = 0 := by linear_combination -hpow
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo)
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le)

private theorem notSeed65537 {a : ℕ} (hp : Nat.Prime 65537)
    (ha : 4096 ∣ a) (hd : 65537 ∣ 2 ^ a + 1) : False := by
  refine rejectSeed (k := 1) hp (by decide) ha hd ?_ (by simp)
  have h32 : (2 : ZMod 65537) ^ 32 = 1 := by
    have h : (((2 : ℕ) ^ 32 : ℕ) : ZMod 65537) = ((1 : ℕ) : ZMod 65537) := by
      rw [ZMod.natCast_eq_natCast_iff']
      decide
    push_cast at h
    exact h
  rw [show (4096 : ℕ) * 1 = 32 * 128 by decide, pow_mul, h32, one_pow]

private theorem notSeed147457 {a : ℕ} (hp : Nat.Prime 147457)
    (ha : 4096 ∣ a) (hd : 147457 ∣ 2 ^ a + 1) : False := by
  refine rejectSeed (k := 9) hp (by decide) ha hd ?_ (by norm_num)
  have castMod (x y : ℕ) (h : x % 147457 = y % 147457) :
      (x : ZMod 147457) = (y : ZMod 147457) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  have h32 : (2 : ZMod 147457) ^ 32 = 134714 := by
    have h := castMod (2 ^ 32) 134714 (by decide)
    push_cast at h
    exact h
  have h1024 : (134714 : ZMod 147457) ^ 32 = 22773 := by
    have h := castMod (134714 ^ 32) 22773 (by decide)
    push_cast at h
    exact h
  have h18432 : (22773 : ZMod 147457) ^ 18 = 1 := by
    have h := castMod (22773 ^ 18) 1 (by decide)
    push_cast at h
    exact h
  rw [show (4096 : ℕ) * 9 = ((32 * 32) * 18) * 2 by decide,
    pow_mul, pow_mul, pow_mul, h32, h1024, h18432, one_pow]

private theorem primeHasNoSmallDivisor {p d : ℕ} (hp : p.Prime)
    (hd : 2 ≤ d) (hsmall : d < p) (hdvd : d ∣ p) : False :=
  (ne_of_lt hsmall) ((Nat.dvd_prime_two_le hp hd).mp hdvd)

private theorem smallSeedCases {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 4096 ∣ a) (hd : p ∣ 2 ^ a + 1) (hsmall : p < 400000) :
    p = 114689 ∨ p = 163841 := by
  have hdiv : 16384 ∣ p - 1 := by
    obtain ⟨u, rfl⟩ := ha
    exact seed_prime_dvd_sub_one (t := 12) hp hp2 (by decide) hd
  obtain ⟨j, hj⟩ := hdiv
  have hpmin := hp.two_le
  have hjmin : 1 ≤ j := by omega
  have hjmax : j ≤ 24 := by omega
  have hpform : p = 16384 * j + 1 := by omega
  subst p
  clear hj hpmin hsmall hp2
  interval_cases j
  · exact (primeHasNoSmallDivisor (d := 5) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 3) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 13) hp (by decide) (by decide) (by decide)).elim
  · exact (notSeed65537 hp ha hd).elim
  · exact (primeHasNoSmallDivisor (d := 3) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 5) hp (by decide) (by decide) (by decide)).elim
  · exact Or.inl rfl
  · exact (primeHasNoSmallDivisor (d := 3) hp (by decide) (by decide) (by decide)).elim
  · exact (notSeed147457 hp ha hd).elim
  · exact Or.inr rfl
  · exact (primeHasNoSmallDivisor (d := 3) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 7) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 11) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 3) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 53) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 5) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 3) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 41) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 7) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 3) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 5) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 19) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 3) hp (by decide) (by decide) (by decide)).elim
  · exact (primeHasNoSmallDivisor (d := 11) hp (by decide) (by decide) (by decide)).elim

private theorem existsSmallNonseed {a : ℕ} (S : Finset ℕ) (ha : 4096 ∣ a)
    (hc : S.card ≤ 20) (hprime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hthick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    ∃ p ∈ S, p < 400000 ∧ ¬ p ∣ 2 ^ a + 1 := by
  classical
  by_contra hnone
  let exceptional : Finset ℕ := {114689, 163841}
  let F := S ∩ exceptional
  let f (p : ℕ) : ℚ := 1 + 5 / (p : ℚ)
  have hF : F ⊆ S := Finset.inter_subset_left
  have hFE : F ⊆ exceptional := Finset.inter_subset_right
  have hpos (p : ℕ) : 1 ≤ f p := by
    dsimp [f]
    exact le_add_of_nonneg_right (by positivity)
  have hlarge (p : ℕ) (hp : p ∈ S \ F) : 400000 ≤ p := by
    obtain ⟨hpS, hpF⟩ := Finset.mem_sdiff.mp hp
    by_contra! hlt
    have hdp : p ∣ 2 ^ a + 1 := by
      by_contra hnd
      exact hnone ⟨p, hpS, hlt, hnd⟩
    obtain ⟨hpp, hp2⟩ := hprime p hpS
    have hcase := smallSeedCases hpp hp2 ha hdp hlt
    apply hpF
    exact Finset.mem_inter.mpr ⟨hpS, by rcases hcase with rfl | rfl <;> simp [exceptional]⟩
  have hFbound : (∏ p ∈ F, f p) ≤ (1 + 5 / (114689 : ℚ)) * (1 + 5 / (163841 : ℚ)) := by
    calc
      _ ≤ ∏ p ∈ exceptional, f p := Finset.prod_le_prod_of_subset_of_one_le hFE
        (fun p _ => zero_le_one.trans (hpos p)) (fun p _ _ => hpos p)
      _ = _ := by norm_num [exceptional, f, Finset.prod_insert]
  have htail : (∏ p ∈ S \ F, f p) ≤ (1 + 5 / (400000 : ℚ)) ^ 20 := by
    calc
      _ ≤ ∏ _p ∈ S \ F, (1 + 5 / (400000 : ℚ)) := by
        refine Finset.prod_le_prod (fun p _ => zero_le_one.trans (hpos p)) ?_
        intro p hp
        have hpq : (400000 : ℚ) ≤ p := by exact_mod_cast hlarge p hp
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpq)
      _ = (1 + 5 / (400000 : ℚ)) ^ (S \ F).card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card Finset.sdiff_subset).trans hc)
  change 2501 / 2500 < ∏ p ∈ S, f p at hthick
  rw [← Finset.prod_sdiff hF (f := f)] at hthick
  have htotal := mul_le_mul htail hFbound
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (hpos p)) (by positivity)
  have hnumeric : (1 + 5 / (400000 : ℚ)) ^ 20 *
      ((1 + 5 / (114689 : ℚ)) * (1 + 5 / (163841 : ℚ))) ≤ 2501 / 2500 := by norm_num
  exact (not_lt_of_ge (htotal.trans hnumeric)) hthick

-- This uses the unitary-product supplier argument from the merged level-12 branch.
private theorem oddPrimeSupplier {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hnoseed : ¬ p ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ q ^ n.factorization q + 1 := by
  let f (q : ℕ) := 1 + q ^ n.factorization q
  have hdiv : p ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact hpn.trans (dvd_mul_left n 2)
  obtain ⟨q, hq, hqdiv⟩ := (hp.prime.dvd_finsetProd_iff f).mp hdiv
  have hd : p ∣ q ^ n.factorization q + 1 := by simpa only [f, add_comm] using hqdiv
  have hne2 : q ≠ 2 := by
    rintro rfl
    exact hnoseed (by simpa only [Nat.factorization_def n Nat.prime_two] using hd)
  have hnep : q ≠ p := by
    rintro rfl
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p hpos.ne')).mp hd)
  exact ⟨q, hq, hne2, hnep, hd⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 7 ≤ padicValNat 2 (padicValNat 2 n) →
    padicValNat 2 (padicValNat 2 n) ≤ 11 →
    S.card ≤ 20 → (∃ z ∈ S, z < 250050) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 12 ≤ padicValNat 2 (padicValNat 2 n) →
    padicValNat 2 (padicValNat 2 n) ≤ 13 →
    S.card ≤ 20 →
    (∃ z ∈ S, z < 400000 ∧ ¬ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ q ^ n.factorization q + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
    hlow h223 h991 h1783 h48 hthick htwo h7val h13val
  obtain ⟨hc, hsmall⟩ := Erdos1052Kernel.finite_kernel_range S
    (fun z hz => (hsize z hz).2) hupper hthick
  by_cases h11 : padicValNat 2 (padicValNat 2 n) ≤ 11
  · exact (hB n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo h7val h11 hc hsmall).trans (le_max_left B C)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h12 : 12 ≤ padicValNat 2 (padicValNat 2 n) := Nat.lt_of_not_ge h11
    have ha0 : padicValNat 2 n ≠ 0 := by omega
    have ha : 4096 ∣ padicValNat 2 n :=
      (padicValNat_dvd_iff_le (p := 2) (n := 12) ha0).mpr h12
    have hprime (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 :=
      ⟨((hS p).mp hp).1, ((hS p).mp hp).2.1⟩
    obtain ⟨z, hz, hzlt, hznot⟩ := existsSmallNonseed S ha hc hprime hthick
    have hzd : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hS z).mp hz).2.2
    have hsupply := oddPrimeSupplier hn (hprime z hz).1 hzd hznot
    exact (hC n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo h12 h13val hc
      ⟨z, hz, hzlt, hznot, hsupply⟩).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1
