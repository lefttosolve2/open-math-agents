import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1_H2_R2

namespace UnitaryFive

theorem seed {a : ℕ} (ha : a % 4 = 2) : (1 + 2 ^ a).factorization 5 = 1 + a.factorization 5 := by
  let hprime : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd (a / 2) := ⟨a / 4, by omega⟩
  have ha₂ : a = 2 * (a / 2) := by omega
  have hpow : 2 ^ a = 4 ^ (a / 2) := by
    calc
      2 ^ a = 2 ^ (2 * (a / 2)) := congrArg (fun n : ℕ => 2 ^ n) ha₂
      _ = 4 ^ (a / 2) := by rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  have hval : padicValNat 5 (4 ^ (a / 2) + 1) = 1 + padicValNat 5 (a / 2) := by
    simpa only [one_pow, show (4 : ℕ) + 1 = 5 by decide, padicValNat_self] using
      padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1) (by decide) (by decide)
        (by decide) hodd
  have hva : padicValNat 5 a = padicValNat 5 (a / 2) := by
    calc
      padicValNat 5 a = padicValNat 5 (2 * (a / 2)) := congrArg (padicValNat 5) ha₂
      _ = padicValNat 5 (a / 2) := by
        rw [padicValNat.mul (by decide) hodd.pos.ne',
          padicValNat.eq_zero_of_not_dvd (show ¬5 ∣ (2 : ℕ) by decide), zero_add]
  rw [Nat.factorization_def _ hprime.out, Nat.factorization_def _ hprime.out,
    hpow, add_comm 1, hval, hva]

end UnitaryFive

namespace UnitaryFive

private theorem five_dvd_one_add_iff (n : ℕ) : 5 ∣ 1 + n ↔ n % 5 = 4 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  change (1 + n % 5) % 5 = 0 ↔ n % 5 = 4
  have hn := Nat.mod_lt n (by decide : 0 < 5)
  omega

theorem donor_iff (p e : ℕ) :
    5 ∣ 1 + p ^ e ↔
      (p % 5 = 4 ∧ e % 2 = 1) ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ e % 4 = 2) := by
  rw [five_dvd_one_add_iff]
  by_cases hp0 : p % 5 = 0
  · rw [Nat.pow_mod p, hp0]
    cases e <;> simp
  have hp := Nat.mod_lt p (by decide : 0 < 5)
  have hp4 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    interval_cases h : p % 5 <;> first | contradiction | decide
  have he : p ^ e % 5 = p ^ (e % 4) % 5 := by
    conv_lhs => rw [← Nat.div_add_mod e 4]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 4), hp4]
    simp
  rw [he, Nat.pow_mod p]
  have he4 := Nat.mod_lt e (by decide : 0 < 4)
  interval_cases h : p % 5 <;> interval_cases j : e % 4 <;> norm_num <;> omega

private theorem factorization_five_one_add_pow {x e : ℕ}
    (hx : 5 ∣ 1 + x) (he : Odd e) :
    (1 + x ^ e).factorization 5 = (1 + x).factorization 5 + e.factorization 5 := by
  let hprime : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp only [Nat.factorization_def _ hprime.out]
  simpa only [one_pow] using
    padicValNat.pow_add_pow (p := 5) (x := 1) (y := x) (by norm_num) hx (by decide) he

theorem donor_order_two (p e : ℕ) (hp : p % 5 = 4) (he : e % 2 = 1) :
    (1 + p ^ e).factorization 5 = (1 + p).factorization 5 + e.factorization 5 :=
  factorization_five_one_add_pow ((five_dvd_one_add_iff p).mpr hp) (Nat.odd_iff.mpr he)

theorem donor_order_four (p e : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) (he : e % 4 = 2) :
    (1 + p ^ e).factorization 5 = (1 + p ^ 2).factorization 5 + e.factorization 5 := by
  have hdvd : 5 ∣ 1 + p ^ 2 := (donor_iff p 2).mpr (Or.inr ⟨hp, rfl⟩)
  have hodd : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have hdecomp : 2 * (e / 2) = e := by omega
  have hfac : e.factorization 5 = (e / 2).factorization 5 := by
    calc
      e.factorization 5 = (2 * (e / 2)).factorization 5 := by rw [hdecomp]
      _ = (e / 2).factorization 5 := by
        rw [Nat.factorization_mul (by decide) hodd.pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ (2 : ℕ)), zero_add]
  have hpow : (p ^ 2) ^ (e / 2) = p ^ e := by rw [← pow_mul, hdecomp]
  simpa only [hpow, ← hfac] using factorization_five_one_add_pow hdvd hodd

end UnitaryFive

namespace UnitaryFive

theorem support_sum (s : Finset ℕ) (f : ℕ → ℕ) :
    (s.filter fun p => 0 < f p).card ≤ ∑ p ∈ s, f p := by
  rw [Finset.card_filter]
  exact Finset.sum_le_sum fun p _ => by split_ifs <;> omega

theorem support_empty (s : Finset ℕ) (f : ℕ → ℕ) :
    (s.filter fun p => 0 < f p) = ∅ ↔ ∑ p ∈ s, f p = 0 := by
  simp [Finset.filter_eq_empty_iff, Finset.sum_eq_zero_iff_of_nonneg (fun p (_ : p ∈ s) => Nat.zero_le (f p))]

end UnitaryFive

namespace UnitaryFive

theorem balance {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 0 < padicValNat 2 n) :
    n.factorization 5 = (1+2^(padicValNat 2 n)).factorization 5 +
      ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 5 := by
  have hp := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have hs := congrArg (fun x : ℕ => x.factorization 5) hp
  have hn := hu.2.ne'
  have htwo := Nat.factorization_def n Nat.prime_two
  have hmem : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 5 = (2*n).factorization 5 at hs
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity), Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn,
    Finsupp.add_apply, show (2:ℕ).factorization 5=0 from Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add] at hs
  rw [← hs, ← Finset.add_sum_erase _ _ hmem, htwo]

end UnitaryFive

namespace UnitaryFive

/-- If the even component exhausts the available fives, every prime divisor congruent to four modulo five occurs to even exponent. -/
theorem saturated_even {n p : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 4 = 2)
    (hs : n.factorization 5 = 1+(padicValNat 2 n).factorization 5) (hp : p.Prime)
    (hd : p ∣ n) (h4 : p % 5 = 4) : Even (n.factorization p) := by
  have hb := balance hu (show 0 < padicValNat 2 n by omega)
  rw [seed ha, hs] at hb
  have hmem : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨hp,hd,hu.2.ne'⟩⟩
  have he := Finset.single_le_sum (f := fun q : ℕ => (1+q^n.factorization q).factorization 5) (fun q _ => Nat.zero_le _) hmem
  by_contra hodd
  have ho := Nat.not_even_iff_odd.mp hodd
  have hh : 5 ∣ p+1 := by omega
  have ht : 5 ∣ 1+p^n.factorization p := hh.trans (by simpa [add_comm] using ho.nat_add_dvd_pow_add_pow p 1)
  have pos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd (by positivity) ht
  omega

theorem forced_twenty_nine {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 28 = 14) (h5 : n.factorization 5 = 1)
    (hd : 2^(padicValNat 2 n)+1 ∣ n) : 29^2 ∣ n := by
  let a := padicValNat 2 n
  have hodd : Odd (a/14) := ⟨a/28,by dsimp [a]; omega⟩
  have ht : 2^14+1 ∣ 2^a+1 := by
    have hx : (2:ℕ)^a = (2^14)^(a/14) := by
      rw [← pow_mul, show 14*(a/14)=a by dsimp [a]; omega]
    rw [hx]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2^14) 1
  have h29 : 29 ∣ n := (show 29 ∣ 2^14+1 by decide).trans (ht.trans hd)
  have hm : padicValNat 2 n % 4=2 := by omega
  have hb := balance hu (show 0 < padicValNat 2 n by omega)
  rw [seed hm,h5] at hb
  have hsat : n.factorization 5 = 1+(padicValNat 2 n).factorization 5 := by omega
  have hp : Nat.Prime 29 := by decide
  obtain ⟨k,hk⟩ := saturated_even hu hm hsat hp h29 (by decide)
  apply (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr
  have := hp.factorization_pos_of_dvd hu.2.ne' h29
  omega

end UnitaryFive

open UnitaryFive

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1_H2_R2.H1 := by
  intro n hu hpos ha
  let s := n.primeFactors.erase 2
  let f (p : ℕ) := (1+p^n.factorization p).factorization 5
  have hb := balance hu hpos
  rw [seed ha] at hb
  change n.factorization 5 = 1+(padicValNat 2 n).factorization 5 + ∑ p ∈ s, f p at hb
  have how (p : ℕ) : ((p%5=4 ∧ n.factorization p%2=1) ∨ ((p%5=2 ∨ p%5=3) ∧ n.factorization p%4=2)) ↔ 0 < f p := by
    rw [← donor_iff]
    exact (show Nat.Prime 5 by decide).dvd_iff_one_le_factorization (by positivity)
  have heq := Finset.filter_congr (s := s) (fun p _ => how p)
  dsimp only
  rw [heq, support_empty]
  constructor
  · have hc := support_sum s f
    omega
  · omega
