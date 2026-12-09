import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1

/-! Further component divisors in the three next cases for the exponent at 1024006657. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1_H2_R1

open Finset FermatNineData FermatNineObstructions F9Supply
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

private theorem prime5234689 : Nat.Prime 5234689 := by norm_num
private theorem prime15605761 : Nat.Prime 15605761 := by norm_num
private theorem prime40961 : Nat.Prime 40961 := by norm_num
private theorem prime12289 : Nat.Prime 12289 := by norm_num

/-- A forbidden small divisor rules out an exact binary layer of an exponent. -/
private theorem ban_layer {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqlt : q < 2100) (hqnot : q ∉ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (hd : q ∣ p^d+1) : n.factorization p % (2*d) ≠ d := by
  apply excluded_residue hn hp hpn
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2) hd
  exact fun h => hqnot (small q hq h hqlt)

/-- The 512-modulo-1024 branch forces two further repeated primes. -/
theorem layer_nine {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hE : 1024006657 ∣ n) (he : n.factorization 1024006657 % 1024 = 512)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hg : ∀ z ∈ S, 2626 ≤ z) (h19 : 19 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) :
    5234689 ∈ S ∧ 16 ∣ n.factorization 5234689 ∧
      15605761 ∈ S ∧ 2 ∣ n.factorization 15605761 ∧
      n.factorization 15605761 % 32 ≠ 16 ∧ n.factorization 15605761 % 128 ≠ 64 := by
  have hp := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 5234689 2)
    (by decide +kernel : 5234689 ∣ 1024006657^512+1) he
  have hq := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 15605761 2)
    (by decide +kernel : 15605761 ∣ 1024006657^512+1) he
  have h1 := saturated_5 hn hs hg prime5234689 hp h19 (by decide) (by decide : 5 ∣ 5234689^1+1)
  have h2 := ban_layer hn prime5234689 hp (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
    small (by decide +kernel : 13 ∣ 5234689^2+1)
  have h4 := ban_layer hn prime5234689 hp (by decide : Nat.Prime 17) (by decide) (by decide) (by decide)
    small (by decide +kernel : 17 ∣ 5234689^4+1)
  have h8 := ban_layer hn prime5234689 hp (by norm_num : Nat.Prime 193) (by decide) (by decide) (by decide)
    small (by decide +kernel : 193 ∣ 5234689^8+1)
  have pp2 := lift_power_of_two (by decide) (one_dvd _) h1
  have pp4 := lift_power_of_two (by decide) pp2 h2
  have pp8 := lift_power_of_two (by decide) pp4 h4
  have pp16 := lift_power_of_two (by decide) pp8 h8
  have hq1 := ban_layer hn prime15605761 hq (by decide : Nat.Prime 17) (by decide) (by decide) (by decide)
    small (by decide +kernel : 17 ∣ 15605761^1+1)
  have hq16 := ban_layer hn prime15605761 hq (by norm_num : Nat.Prime 641) (by decide) (by decide) (by decide)
    small (by decide +kernel : 641 ∣ 15605761^16+1)
  have hq64 := ban_layer hn prime15605761 hq (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide)
    small (by decide +kernel : 257 ∣ 15605761^64+1)
  have qq2 := lift_power_of_two (by decide) (one_dvd _) hq1
  exact ⟨member hs prime5234689 (by decide) (power_divides hn prime5234689 hp pp16) (by decide),
    pp16, member hs prime15605761 (by decide) (power_divides hn prime15605761 hq qq2) (by decide),
    qq2, hq16, hq64⟩

/-- The 1024-modulo-2048 branch forces 40961 to be repeated. -/
theorem layer_ten {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hE : 1024006657 ∣ n) (he : n.factorization 1024006657 % 2048 = 1024)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hg : ∀ z ∈ S, 2626 ≤ z) (h5 : 5 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) :
    40961 ∈ S ∧ 2 ∣ n.factorization 40961 ∧ n.factorization 40961 % 8 ≠ 4 ∧
      n.factorization 40961 % 16 ≠ 8 ∧ n.factorization 40961 % 32 ≠ 16 ∧
      n.factorization 40961 % 128 ≠ 64 := by
  have hp := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 40961 2)
    (by decide +kernel : 40961 ∣ 1024006657^1024+1) he
  have h1 := saturated_3 hn hs hg prime40961 hp h5 (by decide) (by decide : 3 ∣ 40961^1+1)
  have hp2 := lift_power_of_two (by decide) (one_dvd _) h1
  have ex4 := ban_layer hn prime40961 hp (by decide : Nat.Prime 17) (by decide) (by decide) (by decide)
    small (by decide +kernel : 17 ∣ 40961^4+1)
  have ex8 := ban_layer hn prime40961 hp (by norm_num : Nat.Prime 97) (by decide) (by decide) (by decide)
    small (by decide +kernel : 97 ∣ 40961^8+1)
  have ex16 := ban_layer hn prime40961 hp (by norm_num : Nat.Prime 449) (by decide) (by decide) (by decide)
    small (by decide +kernel : 449 ∣ 40961^16+1)
  have ex64 := ban_layer hn prime40961 hp (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide)
    small (by decide +kernel : 257 ∣ 40961^64+1)
  exact ⟨member hs prime40961 (by decide) (power_divides hn prime40961 hp hp2) (by decide),
    hp2,ex4,ex8,ex16,ex64⟩

/-- The 2048-modulo-4096 branch forces 12289 to occur to a multiple of eight. -/
theorem layer_eleven {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hE : 1024006657 ∣ n) (he : n.factorization 1024006657 % 4096 = 2048)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) :
    12289 ∈ S ∧ 8 ∣ n.factorization 12289 ∧ n.factorization 12289 % 32 ≠ 16 ∧
      n.factorization 12289 % 256 ≠ 128 := by
  have hp := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 12289 2)
    (by decide +kernel : 12289 ∣ 1024006657^2048+1) he
  have h1 := ban_layer hn prime12289 hp (by norm_num : Nat.Prime 1229) (by decide) (by decide) (by decide)
    small (by decide +kernel : 1229 ∣ 12289^1+1)
  have h2 := ban_layer hn prime12289 hp (by norm_num : Nat.Prime 181) (by decide) (by decide) (by decide)
    small (by decide +kernel : 181 ∣ 12289^2+1)
  have h4 := ban_layer hn prime12289 hp (by decide : Nat.Prime 17) (by decide) (by decide) (by decide)
    small (by decide +kernel : 17 ∣ 12289^4+1)
  have ex16 := ban_layer hn prime12289 hp (by norm_num : Nat.Prime 97) (by decide) (by decide) (by decide)
    small (by decide +kernel : 97 ∣ 12289^16+1)
  have ex128 := ban_layer hn prime12289 hp (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide)
    small (by decide +kernel : 257 ∣ 12289^128+1)
  have h8 := lift_power_of_two (by decide)
    (lift_power_of_two (by decide) (lift_power_of_two (by decide) (one_dvd _) h1) h2) h4
  exact ⟨member hs prime12289 (by decide) (power_divides hn prime12289 hp h8) (by decide),h8,ex16,ex128⟩

private theorem subproduct_bound {S T : Finset ℕ} {k : ℕ} (hT : T ⊆ S) (hk : k ≤ S.card)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))) ≤ 2101 / 2097 := by
  let f (j z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (j : ℚ))
  have hkc : (k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
  have lower (z : ℕ) (hz : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hs z hz).2
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f S.card z := by
    have lo := lower z hz
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    linarith
  calc
    _ ≤ ∏ z ∈ T, f S.card z := by
      apply Finset.prod_le_prod
      · intro z hz
        have lo := lower z (hT hz)
        exact div_nonneg (by positivity) (by linarith)
      · intro z hz
        have lo := lower z (hT hz)
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ ≤ ∏ z ∈ S, f S.card z := Finset.prod_le_prod_of_subset_of_one_le hT
      (fun z hz => zero_le_one.trans (one z (hT hz))) (fun z hz _ => one z hz)
    _ ≤ _ := hprod

/-- With the two extra layer-nine primes, eight repeated primes cannot meet the thick-product lower bound. -/
theorem layer_nine_cardinality {S : Finset ℕ} :
    let M : ℕ := 7455602825647884208337395736200454918783366342657
    let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
    ({2424833,M,Q,278849,1024006657,5234689,15605761} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({2424833,M,Q,278849,1024006657} : Finset ℕ) ∧ 30000 < r ∧
      r ∣ (Q^16+1)/(2*278849*1024006657)) →
    5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ)) → 9 ≤ S.card := by
  intro M Q hK ⟨r,hr,hfresh,hbig,hd⟩ hthick
  let K : Finset ℕ := {2424833,M,Q,278849,1024006657,5234689,15605761}
  have hKcard : K.card = 7 := by decide +kernel
  have hrQ : r ∣ Q^16+1 := hd.trans (Nat.div_dvd_of_dvd
    (by decide +kernel : 2*278849*1024006657 ∣ Q^16+1))
  have hnot : r ∉ K := by
    intro h
    have hnew : r ∈ ({2424833,M,Q,278849,1024006657} : Finset ℕ) ∨ r = 5234689 ∨ r = 15605761 := by
      simpa only [K, Finset.mem_insert, Finset.mem_singleton, or_assoc] using h
    rcases hnew with h | rfl | rfl
    · exact hfresh h
    · exact (by decide +kernel : ¬ 5234689 ∣ Q^16+1) hrQ
    · exact (by decide +kernel : ¬ 15605761 ∣ Q^16+1) hrQ
  by_contra! hsmall
  have hsub : insert r K ⊆ S := Finset.insert_subset hr hK
  have hins : (insert r K).card = 8 := by rw [Finset.card_insert_of_notMem hnot,hKcard]
  have heq : insert r K = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq, Finset.prod_insert hnot] at hthick
  have hr' : (30001 : ℚ) ≤ r := by exact_mod_cast (show 30001 ≤ r by omega)
  have hrat : 1+5/(r:ℚ) ≤ 1+5/(30001:ℚ) := by
    gcongr
  have hpos : 0 ≤ ∏ z ∈ K, (1+5/(z:ℚ)) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hlimit : (1+5/(30001:ℚ)) * ∏ z ∈ K, (1+5/(z:ℚ)) ≤ 5001/5000 :=
    by decide +kernel
  exact (not_le_of_gt hthick) ((mul_le_mul_of_nonneg_right hrat hpos).trans hlimit)

/-- The forced 12289 component puts a smaller upper bound on support size. -/
theorem layer_eleven_cardinality {S : Finset ℕ} (hp : 12289 ∈ S) (hq : 278849 ∈ S)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hprod : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    S.card ≤ 19 := by
  by_contra! hcard
  have hsub : ({12289,278849} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have h := subproduct_bound hsub (show 20 ≤ S.card by omega) hadm hprod
  exact (by decide +kernel : ¬ (∏ z ∈ ({12289,278849} : Finset ℕ),
    (((z:ℚ)+1)/((z:ℚ)-2-20))) ≤ 2101/2097) h

/-- Binary valuation nine and the two new repeated primes. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
  let a := padicValNat 2 n
  let v := n.factorization
  let P := n.primeFactors.erase 2
  let supply (T : Finset ℕ) (p : ℕ) := ∑ u ∈ T, (1 + u ^ v u).factorization p
  let cost (T : Finset ℕ) := ∏ z ∈ T, ((z : ℚ) + 1) / ((z : ℚ) - 2 - T.card)
  let L : Finset ℕ := {2,3,5,7,19,31,223,607}
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  let E : ℕ := 1024006657
  ¬ Squarefree (n / 2 ^ a) →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) → cost S ≤ 2101 / 2097 →
  (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    cost N ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
  (∀ p ∈ L, p ∣ n) → (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p ∈ L) →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → a % 1024 = 512 →
  4 ∣ a → 16 ∣ a → a % 64 ≠ 32 → 48 ≤ a →
  2424833 ^ 4 ∣ n → v 2424833 % 16 ≠ 8 → M ^ 64 ∣ n → 64 ∣ v M → Q ^ 4 ∣ n →
  4 ∣ v Q → v Q % 16 ≠ 8 → v Q % 64 ≠ 32 → v Q % 256 ≠ 128 → v Q % 32 = 16 →
  (∀ p ∈ ({2424833,M,Q} : Finset ℕ), p ∈ S ∧ supply P p + 1 + a.factorization p = v p) →
  278849 ^ 2 ∣ n → 2 ∣ v 278849 → E ^ 64 ∣ n → 64 ∣ v E →
  (∃ r ∈ S, r ∉ ({2424833,M,Q,278849,E} : Finset ℕ) ∧ 30000 < r ∧ r % 3 = 2 ∧
    r ∣ (Q ^ 16 + 1) / (2 * 278849 * E)) →
  7 ≤ S.card → (¬ 4481 ∣ n) →
  (∀ p ∈ ({278849,E} : Finset ℕ), supply P p = v p ∧
    supply (P.erase Q) p + 1 + (v Q).factorization p = v p) →
  512 ∣ v E → E ^ 512 ∣ n → S.card ≤ 44 →
  v E % 1024 = 512 →
  5234689 ∈ S → 16 ∣ v 5234689 →
  15605761 ∈ S → 2 ∣ v 15605761 → v 15605761 % 32 ≠ 16 → v 15605761 % 128 ≠ 64 →
  9 ≤ S.card → a ≤ A

/-- Binary valuation ten and the forced repeated prime 40961. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
  let a := padicValNat 2 n
  let v := n.factorization
  let P := n.primeFactors.erase 2
  let supply (T : Finset ℕ) (p : ℕ) := ∑ u ∈ T, (1 + u ^ v u).factorization p
  let cost (T : Finset ℕ) := ∏ z ∈ T, ((z : ℚ) + 1) / ((z : ℚ) - 2 - T.card)
  let L : Finset ℕ := {2,3,5,7,19,31,223,607}
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  let E : ℕ := 1024006657
  ¬ Squarefree (n / 2 ^ a) →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) → cost S ≤ 2101 / 2097 →
  (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    cost N ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
  (∀ p ∈ L, p ∣ n) → (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p ∈ L) →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → a % 1024 = 512 →
  4 ∣ a → 16 ∣ a → a % 64 ≠ 32 → 48 ≤ a →
  2424833 ^ 4 ∣ n → v 2424833 % 16 ≠ 8 → M ^ 64 ∣ n → 64 ∣ v M → Q ^ 4 ∣ n →
  4 ∣ v Q → v Q % 16 ≠ 8 → v Q % 64 ≠ 32 → v Q % 256 ≠ 128 → v Q % 32 = 16 →
  (∀ p ∈ ({2424833,M,Q} : Finset ℕ), p ∈ S ∧ supply P p + 1 + a.factorization p = v p) →
  278849 ^ 2 ∣ n → 2 ∣ v 278849 → E ^ 64 ∣ n → 64 ∣ v E →
  (∃ r ∈ S, r ∉ ({2424833,M,Q,278849,E} : Finset ℕ) ∧ 30000 < r ∧ r % 3 = 2 ∧
    r ∣ (Q ^ 16 + 1) / (2 * 278849 * E)) →
  7 ≤ S.card → (¬ 4481 ∣ n) →
  (∀ p ∈ ({278849,E} : Finset ℕ), supply P p = v p ∧
    supply (P.erase Q) p + 1 + (v Q).factorization p = v p) →
  512 ∣ v E → E ^ 512 ∣ n → S.card ≤ 44 →
  v E % 2048 = 1024 →
  40961 ∈ S → 2 ∣ v 40961 → v 40961 % 8 ≠ 4 → v 40961 % 16 ≠ 8 →
  v 40961 % 32 ≠ 16 → v 40961 % 128 ≠ 64 → a ≤ A

/-- Binary valuation eleven and the stricter support bound. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
  let a := padicValNat 2 n
  let v := n.factorization
  let P := n.primeFactors.erase 2
  let supply (T : Finset ℕ) (p : ℕ) := ∑ u ∈ T, (1 + u ^ v u).factorization p
  let cost (T : Finset ℕ) := ∏ z ∈ T, ((z : ℚ) + 1) / ((z : ℚ) - 2 - T.card)
  let L : Finset ℕ := {2,3,5,7,19,31,223,607}
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  let E : ℕ := 1024006657
  ¬ Squarefree (n / 2 ^ a) →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) → cost S ≤ 2101 / 2097 →
  (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    cost N ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
  (∀ p ∈ L, p ∣ n) → (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p ∈ L) →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → a % 1024 = 512 →
  4 ∣ a → 16 ∣ a → a % 64 ≠ 32 → 48 ≤ a →
  2424833 ^ 4 ∣ n → v 2424833 % 16 ≠ 8 → M ^ 64 ∣ n → 64 ∣ v M → Q ^ 4 ∣ n →
  4 ∣ v Q → v Q % 16 ≠ 8 → v Q % 64 ≠ 32 → v Q % 256 ≠ 128 → v Q % 32 = 16 →
  (∀ p ∈ ({2424833,M,Q} : Finset ℕ), p ∈ S ∧ supply P p + 1 + a.factorization p = v p) →
  278849 ^ 2 ∣ n → 2 ∣ v 278849 → E ^ 64 ∣ n → 64 ∣ v E →
  (∃ r ∈ S, r ∉ ({2424833,M,Q,278849,E} : Finset ℕ) ∧ 30000 < r ∧ r % 3 = 2 ∧
    r ∣ (Q ^ 16 + 1) / (2 * 278849 * E)) →
  7 ≤ S.card → (¬ 4481 ∣ n) →
  (∀ p ∈ ({278849,E} : Finset ℕ), supply P p = v p ∧
    supply (P.erase Q) p + 1 + (v Q).factorization p = v p) →
  512 ∣ v E → E ^ 512 ∣ n → S.card ≤ 44 →
  v E % 4096 = 2048 →
  12289 ∈ S → 8 ∣ v 12289 → v 12289 % 32 ≠ 16 → v 12289 % 256 ≠ 128 →
  S.card ≤ 19 → a ≤ A

/-- The surviving tail with exponent divisible by 4096. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
  let a := padicValNat 2 n
  let v := n.factorization
  let P := n.primeFactors.erase 2
  let supply (T : Finset ℕ) (p : ℕ) := ∑ u ∈ T, (1 + u ^ v u).factorization p
  let cost (T : Finset ℕ) := ∏ z ∈ T, ((z : ℚ) + 1) / ((z : ℚ) - 2 - T.card)
  let L : Finset ℕ := {2,3,5,7,19,31,223,607}
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  let E : ℕ := 1024006657
  ¬ Squarefree (n / 2 ^ a) →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) → cost S ≤ 2101 / 2097 →
  (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    cost N ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
  (∀ p ∈ L, p ∣ n) → (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p ∈ L) →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → a % 1024 = 512 →
  4 ∣ a → 16 ∣ a → a % 64 ≠ 32 → 48 ≤ a →
  2424833 ^ 4 ∣ n → v 2424833 % 16 ≠ 8 → M ^ 64 ∣ n → 64 ∣ v M → Q ^ 4 ∣ n →
  4 ∣ v Q → v Q % 16 ≠ 8 → v Q % 64 ≠ 32 → v Q % 256 ≠ 128 → v Q % 32 = 16 →
  (∀ p ∈ ({2424833,M,Q} : Finset ℕ), p ∈ S ∧ supply P p + 1 + a.factorization p = v p) →
  278849 ^ 2 ∣ n → 2 ∣ v 278849 → E ^ 64 ∣ n → 64 ∣ v E →
  (∃ r ∈ S, r ∉ ({2424833,M,Q,278849,E} : Finset ℕ) ∧ 30000 < r ∧ r % 3 = 2 ∧
    r ∣ (Q ^ 16 + 1) / (2 * 278849 * E)) →
  7 ≤ S.card → (¬ 4481 ∣ n) →
  (∀ p ∈ ({278849,E} : Finset ℕ), supply P p = v p ∧
    supply (P.erase Q) p + 1 + (v Q).factorization p = v p) →
  512 ∣ v E → E ^ 512 ∣ n → S.card ≤ 44 →
  4096 ∣ v E → a ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hn S a v P supply cost L M Q E hns hs hadm hprod hg hex hN listed small hthick ha
    h4 h16 h64 h48 hfirst hfirstRes hMpow hMval hQpow hQval hQ8 hQ32 hQ128 hQ16 roots
    leftPow leftVal rightPow rightVal witness seven absent qSupply d512 ePow hc44
  have hE : 1024006657 ∣ n := (dvd_pow_self _ (by decide : 64 ≠ 0)).trans rightPow
  have hleft := member hs prime_278849 (by decide) leftPow (by decide)
  have hright := member hs prime_1024006657 (by decide) rightPow (by decide)
  by_cases h9 : v E % 1024 = 512
  · obtain ⟨hp,hp16,hq,hq2,hq16,hq64⟩ :=
      layer_nine hn hE h9 hs hg (listed 19 (by decide)) small
    have hknown : ({2424833,M,Q,278849,E,5234689,15605761} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(roots 2424833 (by simp)).1, (roots M (by simp)).1, (roots Q (by simp)).1,
        hleft, hright, hp, hq⟩
    have witnessCopy := witness
    obtain ⟨r,hr,hrnot,hrbig,_,hrd⟩ := witnessCopy
    have hnine := layer_nine_cardinality hknown ⟨r,hr,hrnot,hrbig,hrd⟩ hthick
    exact (hA n hn S hns hs hadm hprod hg hex hN listed small hthick ha h4 h16 h64 h48
      hfirst hfirstRes hMpow hMval hQpow hQval hQ8 hQ32 hQ128 hQ16 roots leftPow leftVal
      rightPow rightVal witness seven absent qSupply d512 ePow hc44 h9 hp hp16 hq hq2 hq16 hq64
      hnine).trans ((le_max_left A B).trans (le_max_left _ _))
  have d1024 : 1024 ∣ v E := lift_power_of_two (by decide) d512 h9
  by_cases h10 : v E % 2048 = 1024
  · obtain ⟨hp,hp2,ex4,ex8,ex16,ex64⟩ := layer_ten hn hE h10 hs hg (listed 5 (by decide)) small
    exact (hB n hn S hns hs hadm hprod hg hex hN listed small hthick ha h4 h16 h64 h48
      hfirst hfirstRes hMpow hMval hQpow hQval hQ8 hQ32 hQ128 hQ16 roots leftPow leftVal
      rightPow rightVal witness seven absent qSupply d512 ePow hc44 h10 hp hp2 ex4 ex8 ex16
      ex64).trans ((le_max_right A B).trans (le_max_left _ _))
  have d2048 : 2048 ∣ v E := lift_power_of_two (by decide) d1024 h10
  by_cases h11 : v E % 4096 = 2048
  · obtain ⟨hp,hp8,ex16,ex128⟩ := layer_eleven hn hE h11 hs small
    have hcard := layer_eleven_cardinality hp hleft hadm hprod
    exact (hC n hn S hns hs hadm hprod hg hex hN listed small hthick ha h4 h16 h64 h48
      hfirst hfirstRes hMpow hMval hQpow hQval hQ8 hQ32 hQ128 hQ16 roots leftPow leftVal
      rightPow rightVal witness seven absent qSupply d512 ePow hc44 h11 hp hp8 ex16 ex128
      hcard).trans ((le_max_left C D).trans (le_max_right _ _))
  have d4096 : 4096 ∣ v E := lift_power_of_two (by decide) d2048 h11
  exact (hD n hn S hns hs hadm hprod hg hex hN listed small hthick ha h4 h16 h64 h48
    hfirst hfirstRes hMpow hMval hQpow hQval hQ8 hQ32 hQ128 hQ16 roots leftPow leftVal
    rightPow rightVal witness seven absent qSupply d512 ePow hc44 d4096).trans
    ((le_max_right C D).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1_H2_R1
